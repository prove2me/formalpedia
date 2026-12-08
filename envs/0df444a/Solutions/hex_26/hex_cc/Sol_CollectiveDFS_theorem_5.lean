-- Prove2me | solution 1 for CollectiveDFS.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T03:54:18.621943+00:00
-- url     : https://prove2.me/submissions/704b817d-c0da-441a-aa8a-9e0c960f1dd7

import Mathlib
import Definitions.hex_68.hex_6d.Def_CollectiveDFS_SectorUniversal
import Theorems.hex_9b.hex_29.Thm_CollectiveDFS_exchange_commute_collective
import Theorems.hex_ca.hex_08.Thm_CollectiveDFS_dfs_finrank
import Theorems.hex_a0.hex_fc.Thm_CollectiveDFS_path_basis
import Theorems.hex_f6.hex_70.Thm_CollectiveDFS_base_three
import Theorems.hex_f5.hex_a8.Thm_CollectiveDFS_base_four
import Theorems.hex_ce.hex_00.Thm_CollectiveDFS_mix_any_su2
import Theorems.hex_69.hex_0b.Thm_CollectiveDFS_mixing_lemma
import Theorems.hex_1b.hex_c6.Thm_CollectiveDFS_special_top_sector

attribute [local instance 100] LieRing.ofAssociativeRing

open QAlgorithms CollectiveDFS
open scoped Matrix

local notation "toL" => Matrix.toEuclideanLin
local notation "CE" => casimirEigenspace
local notation "pCas" => partialCasimir
local notation "pS" => partialS
open Submodule (mem_orthogonal mem_sup isOrtho_iff_inner_eq)
open Complex (I)

private abbrev ESp (ι : Type*) := EuclideanSpace ℂ ι
private abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Qubits n)
private abbrev Mat (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

namespace Theorem5Aux

/-! ### Part 1: Basic matrix, Hermitian, `rankOne`, and `sectorSet` helpers -/

private lemma toL_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : ESp ι) :
    toL (A * B) ψ = toL A (toL B ψ) := by
  ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toL_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : ESp ι) :
    inner ℂ (toL A u) v = inner ℂ u (toL Aᴴ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma toL_hermitian_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u v : ESp ι) :
    inner ℂ (toL A u) v = inner ℂ u (toL A v) := by
  rw [inner_toL_left, hA.eq]

private noncomputable def rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ESp ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y => u x * star (v y)

private lemma rankOne_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v ψ : ESp ι) :
    toL (rankOne u v) ψ = inner ℂ v ψ • u := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma rankOne_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ESp ι) : (rankOne u v)ᴴ = rankOne v u := by
  ext x y; simp [rankOne, Matrix.conjTranspose_apply, mul_comm]

private lemma rankOne_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ESp ι) : (rankOne u v).trace = inner ℂ v u := by
  simp only [Matrix.trace, Matrix.diag, rankOne, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

private lemma exchange_mem_exchangeLie {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    I • exchange a b ∈ exchangeLie n :=
  LieSubalgebra.subset_lieSpan ⟨a, b, hab, rfl⟩

private lemma i_comm_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (I • (A * B - B * A)).IsHermitian := by
  change (I • (A * B - B * A))ᴴ = I • (A * B - B * A)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq]
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI, neg_smul, ← smul_neg, neg_sub]

private lemma i_comm_mem_exchangeLie {n : ℕ} {A B : Mat n}
    (hA : I • A ∈ exchangeLie n) (hB : I • B ∈ exchangeLie n) :
    I • (I • (A * B - B * A)) ∈ exchangeLie n := by
  have hbr : ⁅I • A, I • B⁆ ∈ exchangeLie n := (exchangeLie n).lie_mem hA hB
  have heq : ⁅I • A, I • B⁆ = I • (I • (A * B - B * A)) := by
    change (I • A) * (I • B) - (I • B) * (I • A) = _
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
  rwa [← heq]

private lemma i_comm_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) : (I • (A * B - B * A)).trace = 0 := by
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]

private lemma sectorSet_zero (n j2 : ℕ) : (0 : Mat n) ∈ sectorSet n j2 := by
  refine ⟨by simp [Matrix.IsHermitian], ?_, fun _ _ => by simp, by simp⟩
  rw [smul_zero]; exact (exchangeLie n).zero_mem

private lemma sectorSet_add {n j2 : ℕ} {A B : Mat n}
    (hA : A ∈ sectorSet n j2) (hB : B ∈ sectorSet n j2) :
    A + B ∈ sectorSet n j2 := by
  refine ⟨hA.1.add hB.1, ?_, fun ψ hψ => ?_, ?_⟩
  · rw [smul_add]; exact (exchangeLie n).add_mem hA.2.1 hB.2.1
  · rw [map_add, LinearMap.add_apply, hA.2.2.1 ψ hψ, hB.2.2.1 ψ hψ, add_zero]
  · rw [Matrix.trace_add, hA.2.2.2, hB.2.2.2, add_zero]

private lemma sectorSet_smul {n j2 : ℕ} (r : ℝ) {A : Mat n}
    (hA : A ∈ sectorSet n j2) :
    (r : ℂ) • A ∈ sectorSet n j2 := by
  refine ⟨?_, ?_, fun ψ hψ => ?_, ?_⟩
  · change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
    rw [Matrix.conjTranspose_smul, hA.1.eq, Complex.star_def, Complex.conj_ofReal]
  · have h1 : r • (I • A) ∈ exchangeLie n := (exchangeLie n).smul_mem r hA.2.1
    have h2 : r • (I • A) = I • ((r : ℂ) • A) := by
      change (r : ℂ) • (I • A) = I • ((r : ℂ) • A)
      rw [smul_smul, smul_smul, mul_comm]
    rwa [← h2]
  · rw [map_smul, LinearMap.smul_apply, hA.2.2.1 ψ hψ, smul_zero]
  · rw [Matrix.trace_smul, hA.2.2.2, smul_zero]

private lemma sectorSet_i_comm {n j2 : ℕ} {A B : Mat n}
    (hA : A ∈ sectorSet n j2) (hB : B ∈ sectorSet n j2) :
    I • (A * B - B * A) ∈ sectorSet n j2 := by
  refine ⟨i_comm_isHermitian hA.1 hB.1, i_comm_mem_exchangeLie hA.2.1 hB.2.1,
    fun ψ hψ => ?_, i_comm_trace A B⟩
  have hBmaps : ∀ φ ∈ (spinSector n j2)ᗮ, toL B φ = 0 := hB.2.2.1
  have hAmaps : ∀ φ ∈ (spinSector n j2)ᗮ, toL A φ = 0 := hA.2.2.1
  rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, toL_mul, toL_mul,
    hBmaps ψ hψ, hAmaps ψ hψ, map_zero, map_zero, sub_self, smul_zero]

/-! ### Part 2: Spin operators, ladder maps, `restrictMat`, and trace identities -/

private lemma pauli_isHermitian (α : Fin 3) : (pauli α).IsHermitian := by
  fin_cases α
  · change pauliXᴴ = pauliX; ext a b; cases a <;> cases b <;> simp [pauliX]
  · change pauliYᴴ = pauliY; ext a b; cases a <;> cases b <;> simp [pauliY]
  · change pauliZᴴ = pauliZ; ext a b; cases a <;> cases b <;> simp [pauliZ]

private lemma onWire_isHermitian {n : ℕ} (i : Fin n) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (onWire i A).IsHermitian := by
  change (onWire i A)ᴴ = onWire i A; ext x y
  simp only [Matrix.conjTranspose_apply, onWire, Matrix.of_apply]
  have hiff : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [if_pos (hiff.mpr h), if_pos h]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA (x i)) (y i)
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, star_zero]

private lemma partialS_isHermitian (n k : ℕ) (α : Fin 3) : (pS n k α).IsHermitian := by
  change (pS n k α)ᴴ = pS n k α
  simp only [partialS, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (onWire_isHermitian i (pauli_isHermitian α)).eq

private lemma partialCasimir_isHermitian (n k : ℕ) : (pCas n k).IsHermitian := by
  change (pCas n k)ᴴ = pCas n k
  simp only [partialCasimir, Matrix.conjTranspose_sum, sq, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [(partialS_isHermitian n k α).eq]; simp

private lemma toL_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ESp ι) :
    toL (1 : Matrix ι ι ℂ) v = v := by
  ext x; simp

private noncomputable def sz (n : ℕ) : Mat n := (1 / 2 : ℂ) • pS n n 2
private noncomputable def sPlus (n : ℕ) : Mat n := (1 / 2 : ℂ) • (pS n n 0 + I • pS n n 1)
private noncomputable def sMinus (n : ℕ) : Mat n := (1 / 2 : ℂ) • (pS n n 0 - I • pS n n 1)

private lemma mem_casimirEigenspace_iff {n k j2 : ℕ} {v : Vec n} :
    v ∈ CE n k j2 ↔
      toL (pCas n k) v = (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • v := by
  simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toL_one_apply, sub_eq_zero]

private lemma mem_szEigenspace_iff {n : ℕ} {m2 : ℤ} {v : Vec n} :
    v ∈ szEigenspace n m2 ↔ toL (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [szEigenspace, sz, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toL_one_apply, sub_eq_zero]

private lemma mem_pathSpace_iff {n : ℕ} {p : Fin n → ℕ} {m2 : ℤ} {v : Vec n} :
    v ∈ pathSpace p m2 ↔
      (∀ k : Fin n, toL (pCas n ((k : ℕ) + 1)) v =
        (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • v) ∧
      toL (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [pathSpace, Submodule.mem_inf, Submodule.mem_iInf, mem_casimirEigenspace_iff,
    mem_szEigenspace_iff]

private lemma casimir_ortho (n k j1 j2 : ℕ) (hne : j1 ≠ j2) :
    CE n k j1 ⟂ CE n k j2 := by
  rw [isOrtho_iff_inner_eq]; intro u hu v hv
  have h1 := toL_hermitian_inner (partialCasimir_isHermitian n k) u v
  rw [mem_casimirEigenspace_iff.mp hu, mem_casimirEigenspace_iff.mp hv,
    inner_smul_left, inner_smul_right] at h1
  have hconj : starRingEnd ℂ (((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1)) =
      ((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) := by
    have : ((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) =
        (((j1 : ℝ) / 2 * ((j1 : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.conj_ofReal]
  rw [hconj] at h1
  have hdiff : ((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) -
      ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) ≠ 0 := by
    have hfac : ((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) -
        ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) =
        (((j1 : ℂ) - (j2 : ℂ)) * ((j1 : ℂ) + (j2 : ℂ) + 2)) / 4 := by ring
    rw [hfac]
    refine div_ne_zero (mul_ne_zero ?_ ?_) (by norm_num)
    · exact sub_ne_zero.mpr (Nat.cast_injective.ne hne)
    · exact_mod_cast (show (j1 + j2 + 2 : ℕ) ≠ 0 by omega)
  have hmul : (((j1 : ℂ) / 2) * ((j1 : ℂ) / 2 + 1) -
      ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) * inner ℂ u v = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp hmul).resolve_left hdiff

private lemma sz_ortho (n : ℕ) {m1 m2 : ℤ} (hne : m1 ≠ m2) :
    szEigenspace n m1 ⟂ szEigenspace n m2 := by
  rw [isOrtho_iff_inner_eq]; intro u hu v hv
  have hsz_herm : (sz n).IsHermitian := by
    change ((1 / 2 : ℂ) • pS n n 2)ᴴ = (1 / 2 : ℂ) • pS n n 2
    rw [Matrix.conjTranspose_smul, partialS_isHermitian]; simp [one_div]
  have h1 := toL_hermitian_inner hsz_herm u v
  rw [mem_szEigenspace_iff.mp hu, mem_szEigenspace_iff.mp hv,
    inner_smul_left, inner_smul_right] at h1
  have hconj : starRingEnd ℂ ((m1 : ℂ) / 2) = (m1 : ℂ) / 2 := by
    have : (m1 : ℂ) / 2 = (((m1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.conj_ofReal]
  rw [hconj] at h1
  have hmul : ((m1 : ℂ) - (m2 : ℂ)) * inner ℂ u v = 0 := by linear_combination 2 * h1
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

private lemma sPlus_conjTranspose (n : ℕ) : (sPlus n)ᴴ = sMinus n := by
  simp only [sPlus, sMinus, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    (partialS_isHermitian n n 0).eq, (partialS_isHermitian n n 1).eq]
  have h12 : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hI : star Complex.I = -Complex.I := by simp
  rw [h12, hI, neg_smul, sub_eq_add_neg]

private lemma sMinus_conjTranspose (n : ℕ) : (sMinus n)ᴴ = sPlus n := by
  rw [← sPlus_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma onWire_mul_same {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire i B = onWire i (A * B) := by
  ext x y; simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
  by_cases hxy : ∀ k, k ≠ i → x k = y k
  · rw [if_pos hxy]
    have hsplit : ∀ z : Qubits n,
        (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
          (if ∀ k, k ≠ i → z k = y k then B (z i) (y i) else 0) =
        if z = Function.update x i (z i) then A (x i) (z i) * B (z i) (y i) else 0 := by
      intro z
      have hiff : (∀ k, k ≠ i → x k = z k) ↔ z = Function.update x i (z i) := by
        constructor
        · intro h; ext k; by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, (h k hk).symm]
        · intro h k hk; have := congrFun h k; simpa [Function.update_of_ne hk] using this.symm
      by_cases hz : ∀ k, k ≠ i → x k = z k
      · have hzy : ∀ k, k ≠ i → z k = y k := fun k hk => (hz k hk).symm.trans (hxy k hk)
        rw [if_pos hz, if_pos hzy, if_pos (hiff.mp hz)]
      · rw [if_neg hz, zero_mul, if_neg (mt hiff.mpr hz)]
    simp_rw [hsplit]
    rw [Finset.sum_eq_add (Function.update x i false) (Function.update x i true)]
    · simp [add_comm]
    · intro h; have := congrFun h i; simp at this
    · intro z _ ⟨hzf, hzt⟩
      have hne : z ≠ Function.update x i (z i) := by
        cases hzi : z i
        · simpa [hzi] using hzf
        · simpa [hzi] using hzt
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]; refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k, k ≠ i → x k = z k
    · have h2 : ¬ ∀ k, k ≠ i → z k = y k := fun h2 => hxy (fun k hk => (h1 k hk).trans (h2 k hk))
      simp [h2]
    · simp [h1]

private lemma onWire_mul_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire j B =
      Matrix.of fun x y =>
        if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  ext x y; simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
  by_cases hxy : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos hxy]
    let z0 : Qubits n := Function.update x i (y i)
    rw [Finset.sum_eq_single z0]
    · have hx : ∀ k, k ≠ i → x k = z0 k := fun k hk => by simp [z0, Function.update_of_ne hk]
      have hy : ∀ k, k ≠ j → z0 k = y k := fun k hk => by
        by_cases hki : k = i
        · subst hki; simp [z0]
        · simp [z0, Function.update_of_ne hki, hxy k hki hk]
      rw [if_pos hx, if_pos hy]; simp [z0, Function.update_of_ne hij.symm]
    · intro z _ hz
      by_cases hxz : ∀ k, k ≠ i → x k = z k
      · by_cases hzy : ∀ k, k ≠ j → z k = y k
        · exfalso; apply hz; ext k
          by_cases hki : k = i
          · rw [hki]; simp [z0, hzy i hij]
          · simp [z0, Function.update_of_ne hki, (hxz k hki).symm]
        · simp [hzy]
      · simp [hxz]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hxy]; refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ k, k ≠ i → x k = z k
    · have hzy : ¬ ∀ k, k ≠ j → z k = y k := fun h => hxy (fun k hki hkj => (hxz k hki).trans (h k hkj))
      simp [hzy]
    · simp [hxz]

private lemma onWire_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire j B = onWire j B * onWire i A := by
  rw [onWire_mul_ne hij, onWire_mul_ne hij.symm]
  ext x y; simp only [Matrix.of_apply]
  have hiff : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    ⟨fun h k h1 h2 => h k h2 h1, fun h k h1 h2 => h k h2 h1⟩
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma partialS_comm (n k : ℕ) (α β γ : Fin 3)
    (hpauli : pauli α * pauli β - pauli β * pauli α = (2 * I) • pauli γ) :
    pS n k α * pS n k β - pS n k β * pS n k α = (2 * I) • pS n k γ := by
  let S := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  change (∑ i ∈ S, onWire i (pauli α)) * (∑ j ∈ S, onWire j (pauli β)) -
      (∑ j ∈ S, onWire j (pauli β)) * (∑ i ∈ S, onWire i (pauli α)) =
      (2 * I) • ∑ i ∈ S, onWire i (pauli γ)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun j i => onWire j (pauli β) * onWire i (pauli α)),
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [onWire_mul_same, onWire_mul_same]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, onWire, Matrix.of_apply, smul_eq_mul]
    split_ifs
    · have := congrFun (congrFun hpauli (x i)) (y i)
      simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using this
    · simp
  · intro j _ hji; rw [onWire_commute_of_ne (Ne.symm hji), sub_self]
  · intro h; exact absurd hi h

private lemma pauli_comm_01 : pauli 0 * pauli 1 - pauli 1 * pauli 0 = (2 * I) • pauli 2 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

private lemma pauli_comm_12 : pauli 1 * pauli 2 - pauli 2 * pauli 1 = (2 * I) • pauli 0 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

private lemma pauli_comm_20 : pauli 2 * pauli 0 - pauli 0 * pauli 2 = (2 * I) • pauli 1 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;>
    (rw [mul_assoc, Complex.I_mul_I]; ring)

private lemma sz_sMinus_comm (n : ℕ) :
    sz n * sMinus n = sMinus n * sz n - sMinus n := by
  unfold sz sMinus
  set X := pS n n 0; set Y := pS n n 1; set Z := pS n n 2
  have hZX : Z * X - X * Z = (2 * I) • Y := partialS_comm n n 2 0 1 pauli_comm_20
  have hZY : Z * Y - Y * Z = -(2 * I) • X := by
    have := congrArg Neg.neg (partialS_comm n n 1 2 0 pauli_comm_12)
    simpa [sub_eq_add_neg, add_comm, neg_smul] using this
  have hcomm : Z * (X - I • Y) - (X - I • Y) * Z = (-2 : ℂ) • (X - I • Y) := by
    have hstep1 : Z * (X - I • Y) - (X - I • Y) * Z =
        (Z * X - X * Z) - I • (Z * Y - Y * Z) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    rw [hstep1, hZX, hZY, smul_smul, smul_sub, smul_smul]
    have h1 : I * -(2 * I) = 2 := by ring_nf; rw [Complex.I_sq]; ring
    have h2 : (-2 : ℂ) * I = -(2 * I) := by ring
    rw [h1, h2, neg_smul, neg_smul]; abel
  have hscaled := congrArg ((1 / 4 : ℂ) • ·) hcomm
  have hlhs : (1 / 4 : ℂ) • (Z * (X - I • Y) - (X - I • Y) * Z) =
      (1 / 2 : ℂ) • Z * ((1 / 2 : ℂ) • (X - I • Y)) -
      (1 / 2 : ℂ) • (X - I • Y) * ((1 / 2 : ℂ) • Z) := by
    rw [smul_sub, smul_mul_smul_comm, smul_mul_smul_comm]; norm_num
  have hrhs : (1 / 4 : ℂ) • ((-2 : ℂ) • (X - I • Y)) = -((1 / 2 : ℂ) • (X - I • Y)) := by
    rw [smul_smul, ← neg_smul]; congr 1; norm_num
  rw [hlhs, hrhs] at hscaled
  rw [sub_eq_iff_eq_add.mp hscaled]; abel

private lemma sMinus_mul_sPlus (n : ℕ) :
    sMinus n * sPlus n = pCas n n - sz n ^ 2 - sz n := by
  unfold sMinus sPlus sz partialCasimir
  rw [Fin.sum_univ_three]
  set X := pS n n 0; set Y := pS n n 1; set Z := pS n n 2
  have hXY : X * Y - Y * X = (2 * I) • Z := partialS_comm n n 0 1 2 pauli_comm_01
  have hI2 : I * I = -1 := Complex.I_mul_I
  have hexp : (X - I • Y) * (X + I • Y) = X ^ 2 + Y ^ 2 + I • (X * Y - Y * X) := by
    simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hI2, neg_smul, one_smul,
      sq, smul_sub]; abel
  rw [smul_mul_smul_comm, hexp, hXY, smul_smul]
  have hII : I * (2 * I) = -2 := by ring_nf; rw [Complex.I_sq]; ring
  rw [hII]
  have hsq : ∀ A : Mat n, ((1 / 2 : ℂ) • A) ^ 2 = (1 / 4 : ℂ) • A ^ 2 := fun A => by
    rw [sq, sq, smul_mul_smul_comm]; norm_num
  rw [hsq X, hsq Y, hsq Z]
  have hq : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
  rw [hq, smul_add, smul_add, smul_smul]
  have h2 : (1 / 4 : ℂ) * (-2) = -(1 / 2) := by norm_num
  rw [h2, neg_smul]; abel

private lemma sPlus_mul_sMinus (n : ℕ) :
    sPlus n * sMinus n = pCas n n - sz n ^ 2 + sz n := by
  have hsub : sPlus n * sMinus n - sMinus n * sPlus n = (2 : ℂ) • sz n := by
    unfold sPlus sMinus sz
    set X := pS n n 0; set Y := pS n n 1; set Z := pS n n 2
    have hXY : X * Y - Y * X = (2 * I) • Z := partialS_comm n n 0 1 2 pauli_comm_01
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
    have h1 : (X + I • Y) * (X - I • Y) - (X - I • Y) * (X + I • Y) =
        (-2 * I) • (X * Y - Y * X) := by
      simp only [add_mul, mul_sub, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_sub, smul_add]
      have hc : (-2 * I : ℂ) = -(I + I) := by ring
      rw [hc, neg_smul, neg_smul, add_smul, add_smul]; abel
    rw [h1, hXY, smul_smul, smul_smul, smul_smul]; congr 1; ring_nf; rw [Complex.I_sq]; norm_num
  have h2 : sPlus n * sMinus n = sMinus n * sPlus n + (2 : ℂ) • sz n := sub_eq_iff_eq_add'.mp hsub
  rw [h2, sMinus_mul_sPlus, two_smul]; abel

private lemma casimir_comm_helper {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] (X Y Z : R) (c : ℂ)
    (hXY : X * Y - Y * X = c • Z) (hZX : Z * X - X * Z = c • Y) :
    Commute (X ^ 2 + Y ^ 2 + Z ^ 2) X := by
  unfold Commute SemiconjBy
  have h1 : Y ^ 2 * X - X * Y ^ 2 = -(c • (Y * Z + Z * Y)) := by
    have hYX : Y * X - X * Y = -(c • Z) := by
      have := congrArg Neg.neg hXY; simpa [sub_eq_add_neg, add_comm] using this
    calc Y ^ 2 * X - X * Y ^ 2
        = Y * (Y * X - X * Y) + (Y * X - X * Y) * Y := by noncomm_ring
      _ = Y * (-(c • Z)) + (-(c • Z)) * Y := by rw [hYX]
      _ = -(c • (Y * Z + Z * Y)) := by
          simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_add]; abel
  have h2 : Z ^ 2 * X - X * Z ^ 2 = c • (Z * Y + Y * Z) := by
    calc Z ^ 2 * X - X * Z ^ 2
        = Z * (Z * X - X * Z) + (Z * X - X * Z) * Z := by noncomm_ring
      _ = Z * (c • Y) + (c • Y) * Z := by rw [hZX]
      _ = c • (Z * Y + Y * Z) := by simp [smul_add, mul_smul_comm, smul_mul_assoc]
  have hdiff : (X ^ 2 + Y ^ 2 + Z ^ 2) * X - X * (X ^ 2 + Y ^ 2 + Z ^ 2) = 0 := by
    have hX : X ^ 2 * X - X * X ^ 2 = 0 := by noncomm_ring
    calc (X ^ 2 + Y ^ 2 + Z ^ 2) * X - X * (X ^ 2 + Y ^ 2 + Z ^ 2)
        = (X ^ 2 * X - X * X ^ 2) + (Y ^ 2 * X - X * Y ^ 2) + (Z ^ 2 * X - X * Z ^ 2) := by
            noncomm_ring
      _ = 0 + -(c • (Y * Z + Z * Y)) + c • (Z * Y + Y * Z) := by rw [hX, h1, h2]
      _ = 0 := by rw [add_comm (Z * Y) (Y * Z)]; abel
  exact sub_eq_zero.mp hdiff

private lemma partialCasimir_comm_partialS (n : ℕ) (α : Fin 3) :
    Commute (pCas n n) (pS n n α) := by
  have hC : pCas n n = (1 / 4 : ℂ) • (pS n n 0 ^ 2 + pS n n 1 ^ 2 + pS n n 2 ^ 2) := by
    unfold partialCasimir; rw [Fin.sum_univ_three]
    simp only [sq, smul_mul_smul_comm, ← smul_add]; congr 1; norm_num
  rw [hC]; refine Commute.smul_left ?_ (1 / 4 : ℂ)
  fin_cases α
  · exact casimir_comm_helper _ _ _ _ (partialS_comm n n 0 1 2 pauli_comm_01)
      (partialS_comm n n 2 0 1 pauli_comm_20)
  · have h := casimir_comm_helper _ _ _ _ (partialS_comm n n 1 2 0 pauli_comm_12)
      (partialS_comm n n 0 1 2 pauli_comm_01)
    have heq : pS n n 0 ^ 2 + pS n n 1 ^ 2 + pS n n 2 ^ 2 =
        pS n n 1 ^ 2 + pS n n 2 ^ 2 + pS n n 0 ^ 2 := by abel
    rwa [heq]
  · have h := casimir_comm_helper _ _ _ _ (partialS_comm n n 2 0 1 pauli_comm_20)
      (partialS_comm n n 1 2 0 pauli_comm_12)
    have heq : pS n n 0 ^ 2 + pS n n 1 ^ 2 + pS n n 2 ^ 2 =
        pS n n 2 ^ 2 + pS n n 0 ^ 2 + pS n n 1 ^ 2 := by abel
    rwa [heq]

private lemma partialCasimir_comm_sMinus (n : ℕ) : Commute (pCas n n) (sMinus n) := by
  have h0 := partialCasimir_comm_partialS n 0
  have h1 := partialCasimir_comm_partialS n 1
  unfold sMinus
  exact ((h0.sub_right (h1.smul_right I)).smul_right (1 / 2 : ℂ))

private lemma commute_partialS_of_mem_exchangeLie {n : ℕ} {X : Mat n}
    (hX : I • X ∈ exchangeLie n) (α : Fin 3) : Commute X (pS n n α) := by
  have h := (exchange_commute_collective n).2.2.2 (I • X) hX α
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm] at h
  exact smul_right_injective _ Complex.I_ne_zero h

private lemma commute_partialCasimir_of_mem_exchangeLie {n : ℕ} {X : Mat n}
    (hX : I • X ∈ exchangeLie n) : Commute X (pCas n n) := by
  unfold partialCasimir
  refine Commute.sum_right _ _ _ fun α _ => ?_
  have h := (commute_partialS_of_mem_exchangeLie hX α).smul_right (1 / 2 : ℂ)
  exact h.pow_right 2

private lemma commute_sMinus_of_mem_exchangeLie {n : ℕ} {X : Mat n}
    (hX : I • X ∈ exchangeLie n) : Commute X (sMinus n) := by
  unfold sMinus
  exact (((commute_partialS_of_mem_exchangeLie hX 0).sub_right
    ((commute_partialS_of_mem_exchangeLie hX 1).smul_right I)).smul_right (1 / 2 : ℂ))

private lemma mapsTo_spinSector_of_commute {n j2 : ℕ} {A : Mat n}
    (hA : Commute A (pCas n n)) {v : Vec n} (hv : v ∈ spinSector n j2) :
    toL A v ∈ spinSector n j2 := by
  change toL A v ∈ CE n n j2
  rw [mem_casimirEigenspace_iff, ← toL_mul, ← hA.eq, toL_mul,
    mem_casimirEigenspace_iff.mp hv, map_smul]

private lemma mapsTo_dfs_of_mem_exchangeLie {n j2 : ℕ} {m2 : ℤ} {A : Mat n}
    (hA : I • A ∈ exchangeLie n) {v : Vec n} (hv : v ∈ dfs n j2 m2) :
    toL A v ∈ dfs n j2 m2 := by
  refine ⟨mapsTo_spinSector_of_commute (commute_partialCasimir_of_mem_exchangeLie hA) hv.1, ?_⟩
  change toL A v ∈ szEigenspace n m2
  rw [mem_szEigenspace_iff]
  have hsz : Commute (sz n) A := (commute_partialS_of_mem_exchangeLie hA 2).symm.smul_left (1 / 2 : ℂ)
  rw [← toL_mul, hsz.eq, toL_mul, mem_szEigenspace_iff.mp hv.2, map_smul]

private lemma sMinus_mem_dfs {n j2 : ℕ} {m2 : ℤ} {v : Vec n}
    (hv : v ∈ dfs n j2 m2) :
    toL (sMinus n) v ∈ dfs n j2 (m2 - 2) := by
  refine ⟨mapsTo_spinSector_of_commute (partialCasimir_comm_sMinus n).symm hv.1, ?_⟩
  change toL (sMinus n) v ∈ szEigenspace n (m2 - 2)
  rw [mem_szEigenspace_iff]
  have hsz : toL (sz n) (toL (sMinus n) v) =
      toL (sMinus n) (toL (sz n) v) - toL (sMinus n) v := by
    rw [← toL_mul, sz_sMinus_comm, map_sub, LinearMap.sub_apply, toL_mul]
  have hvz : toL (sz n) v = ((m2 : ℂ) / 2) • v := mem_szEigenspace_iff.mp hv.2
  rw [hsz, hvz, map_smul]
  have hsub : ((m2 : ℂ) / 2) • toL (sMinus n) v - toL (sMinus n) v =
      (((m2 - 2 : ℤ) : ℂ) / 2) • toL (sMinus n) v := by
    have h1 : (((m2 - 2 : ℤ) : ℂ) / 2) = ((m2 : ℂ) / 2) - 1 := by push_cast; ring
    rw [h1, sub_smul, one_smul]
  exact hsub

private lemma ladder_mem_dfs {n j2 : ℕ} {m2 : ℤ} {v : Vec n}
    (hv : v ∈ dfs n j2 m2) (r : ℕ) :
    (toL (sMinus n))^[r] v ∈ dfs n j2 (m2 - 2 * (r : ℤ)) := by
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h := sMinus_mem_dfs ih
    have heq : m2 - 2 * (r : ℤ) - 2 = m2 - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rwa [heq] at h

private lemma sPlus_eq_zero_of_dfs_highest {n j2 : ℕ} {v : Vec n}
    (hv : v ∈ dfs n j2 (j2 : ℤ)) : toL (sPlus n) v = 0 := by
  have h1 : inner ℂ (toL (sPlus n) v) (toL (sPlus n) v) = 0 := by
    rw [inner_toL_left, sPlus_conjTranspose, ← toL_mul, sMinus_mul_sPlus,
      map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply,
      mem_casimirEigenspace_iff.mp hv.1]
    have hsz : toL (sz n) v = ((j2 : ℂ) / 2) • v := by
      have h := mem_szEigenspace_iff.mp hv.2; simp only [Int.cast_natCast] at h; exact h
    have hsz2 : toL (sz n ^ 2) v = (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2)) • v := by
      rw [sq, toL_mul, hsz, map_smul, hsz, smul_smul]
    rw [hsz2, hsz, ← sub_smul, ← sub_smul]
    have h0 : ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) - ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2) -
        ((j2 : ℂ) / 2) = 0 := by ring
    rw [h0, zero_smul, inner_zero_right]
  exact inner_self_eq_zero.mp h1

private lemma inner_sMinus_dfs {n j2 : ℕ} {m2 : ℤ} {u v : Vec n}
    (hu : u ∈ dfs n j2 m2) (hv : v ∈ dfs n j2 m2) :
    inner ℂ (toL (sMinus n) u) (toL (sMinus n) v) =
      (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) - ((m2 : ℂ) / 2) * ((m2 : ℂ) / 2 - 1)) *
        inner ℂ u v := by
  rw [inner_toL_left, sMinus_conjTranspose, ← toL_mul, sPlus_mul_sMinus,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    mem_casimirEigenspace_iff.mp hv.1]
  have hsz : toL (sz n) v = ((m2 : ℂ) / 2) • v := mem_szEigenspace_iff.mp hv.2
  have hsz2 : toL (sz n ^ 2) v = (((m2 : ℂ) / 2) * ((m2 : ℂ) / 2)) • v := by
    rw [sq, toL_mul, hsz, map_smul, hsz, smul_smul]
  rw [hsz2, hsz, ← sub_smul, ← add_smul, inner_smul_right]
  congr 1; ring

private noncomputable def ladderFactor (j2 r : ℕ) : ℝ :=
  ∏ k ∈ Finset.range r,
    (((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) -
      (((j2 : ℝ) - 2 * (k : ℝ)) / 2) * (((j2 : ℝ) - 2 * (k : ℝ)) / 2 - 1))

private lemma ladderFactor_pos {j2 r : ℕ} (hr : r ≤ j2) : 0 < ladderFactor j2 r := by
  unfold ladderFactor
  refine Finset.prod_pos fun k hk => ?_
  have hk_lt : k < j2 := lt_of_lt_of_le (Finset.mem_range.mp hk) hr
  have hfac : ((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) -
      (((j2 : ℝ) - 2 * (k : ℝ)) / 2) * (((j2 : ℝ) - 2 * (k : ℝ)) / 2 - 1) =
      ((k : ℝ) + 1) * ((j2 : ℝ) - (k : ℝ)) := by ring
  rw [hfac]
  exact mul_pos (by positivity) (by have : (k : ℝ) < (j2 : ℝ) := Nat.cast_lt.mpr hk_lt; linarith)

private lemma inner_ladder_dfs {n j2 : ℕ} {u v : Vec n}
    (hu : u ∈ dfs n j2 j2) (hv : v ∈ dfs n j2 j2) (r : ℕ) :
    inner ℂ ((toL (sMinus n))^[r] u) ((toL (sMinus n))^[r] v) =
      (ladderFactor j2 r : ℂ) * inner ℂ u v := by
  induction r with
  | zero => simp [ladderFactor]
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      inner_sMinus_dfs (ladder_mem_dfs hu r) (ladder_mem_dfs hv r), ih]
    unfold ladderFactor
    rw [Finset.prod_range_succ, Complex.ofReal_mul, ← mul_assoc]
    congr 1; rw [mul_comm]; congr 1; push_cast; ring

private noncomputable def ladderMap (n j2 r : ℕ) : Vec n →ₗ[ℂ] Vec n :=
  (((Real.sqrt (ladderFactor j2 r))⁻¹ : ℝ) : ℂ) • (toL (sMinus n)) ^ r

private lemma ladderMap_apply (n j2 r : ℕ) (v : Vec n) :
    ladderMap n j2 r v =
      (((Real.sqrt (ladderFactor j2 r))⁻¹ : ℝ) : ℂ) • (toL (sMinus n))^[r] v := by
  simp only [ladderMap, LinearMap.smul_apply, Module.End.pow_apply]

private lemma ladderMap_inner {n j2 r : ℕ} (hr : r ≤ j2) {u v : Vec n}
    (hu : u ∈ dfs n j2 j2) (hv : v ∈ dfs n j2 j2) :
    inner ℂ (ladderMap n j2 r u) (ladderMap n j2 r v) = inner ℂ u v := by
  rw [ladderMap_apply, ladderMap_apply, inner_smul_left, inner_smul_right,
    inner_ladder_dfs hu hv r, Complex.conj_ofReal]
  have hpos : 0 < ladderFactor j2 r := ladderFactor_pos hr
  have hsq : (((Real.sqrt (ladderFactor j2 r))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (ladderFactor j2 r))⁻¹ : ℝ) : ℂ) * (ladderFactor j2 r : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    have h1 : (Real.sqrt (ladderFactor j2 r))⁻¹ * (Real.sqrt (ladderFactor j2 r))⁻¹ *
        ladderFactor j2 r = 1 := by
      have hs : Real.sqrt (ladderFactor j2 r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp; exact (Real.sq_sqrt hpos.le).symm
    rw [h1, Complex.ofReal_one]
  calc (((Real.sqrt (ladderFactor j2 r))⁻¹ : ℝ) : ℂ) *
        ((((Real.sqrt (ladderFactor j2 r))⁻¹ : ℝ) : ℂ) *
          ((ladderFactor j2 r : ℂ) * inner ℂ u v))
      = ((((Real.sqrt (ladderFactor j2 r))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (ladderFactor j2 r))⁻¹ : ℝ) : ℂ) * (ladderFactor j2 r : ℂ)) *
          inner ℂ u v := by ring
    _ = inner ℂ u v := by rw [hsq, one_mul]

private lemma ladderMap_commute_exchangeLie {n j2 r : ℕ} {A : Mat n}
    (hA : I • A ∈ exchangeLie n) (v : Vec n) :
    toL A (ladderMap n j2 r v) = ladderMap n j2 r (toL A v) := by
  rw [ladderMap_apply, ladderMap_apply, map_smul]
  congr 1
  have hcomm := commute_sMinus_of_mem_exchangeLie hA
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih,
      ← toL_mul, ← toL_mul, hcomm.eq]

private lemma ladderSteps_spec {j2 : ℕ} {m2 : ℤ} (hm : LegalM j2 m2) :
    ∃ r : ℕ, r ≤ j2 ∧ (j2 : ℤ) - 2 * (r : ℤ) = m2 := by
  rcases hm with ⟨habs, k, hk⟩
  have hle : -(j2 : ℤ) ≤ m2 ∧ m2 ≤ (j2 : ℤ) := abs_le.mp habs
  have hk_nn : 0 ≤ k := by omega
  refine ⟨k.toNat, by omega, by omega⟩

private lemma ladderMap_surj_dfs {n j2 r : ℕ} (hJ : LegalJ n j2)
    {m2 : ℤ} (hm : LegalM j2 m2) (hr : r ≤ j2) (hrm : (j2 : ℤ) - 2 * (r : ℤ) = m2) :
    ∀ u ∈ dfs n j2 m2, ∃ v ∈ dfs n j2 j2, ladderMap n j2 r v = u := by
  have hdim_eq : Module.finrank ℂ (dfs n j2 j2) = Module.finrank ℂ (dfs n j2 m2) := by
    have h1 := (dfs_finrank n).1 j2 hJ j2 ⟨by simp, ⟨0, by ring⟩⟩
    have h2 := (dfs_finrank n).1 j2 hJ m2 hm
    have hpos : 0 < ((n + j2) / 2 + 1).factorial * ((n - j2) / 2).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  let V := dfs n j2 j2
  let U := dfs n j2 m2
  have hmaps : ∀ v ∈ V, ladderMap n j2 r v ∈ U := fun v hv => by
    rw [ladderMap_apply]
    refine Submodule.smul_mem _ _ ?_
    change (toL (sMinus n))^[r] v ∈ dfs n j2 m2
    rw [← hrm]; exact ladder_mem_dfs hv r
  let f : V →ₗ[ℂ] U := LinearMap.codRestrict U ((ladderMap n j2 r).comp V.subtype)
    (fun x => hmaps x.1 x.2)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h0 : ladderMap n j2 r (x.1 - y.1) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
    have hi := ladderMap_inner hr (V.sub_mem x.2 y.2) (V.sub_mem x.2 y.2)
    rw [h0, inner_zero_left] at hi
    exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hi.symm))
  have hrange : LinearMap.range f = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [LinearMap.finrank_range_of_inj hf_inj, hdim_eq]
  intro u hu
  have hmem : (⟨u, hu⟩ : U) ∈ LinearMap.range f := by rw [hrange]; trivial
  rcases hmem with ⟨⟨v, hv⟩, hfv⟩
  exact ⟨v, hv, congrArg Subtype.val hfv⟩

private lemma eq_on_spinSector_of_eq_on_highest {n j2 : ℕ} (hJ : LegalJ n j2)
    {A B : Mat n} (hA : I • A ∈ exchangeLie n) (hB : I • B ∈ exchangeLie n)
    (heq : ∀ v ∈ dfs n j2 j2, toL A v = toL B v) :
    ∀ v ∈ spinSector n j2, toL A v = toL B v := by
  have hker : spinSector n j2 ≤ LinearMap.ker (toL (A - B)) := by
    rw [← (dfs_finrank n).2.2.2.2 j2 hJ, iSup_le_iff]; intro m2; rw [iSup_le_iff]; intro hm2
    obtain ⟨r, hr_le, hr_eq⟩ := ladderSteps_spec hm2
    intro u hu
    obtain ⟨v, hv, rfl⟩ := ladderMap_surj_dfs hJ hm2 hr_le hr_eq u hu
    simp only [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
    rw [ladderMap_commute_exchangeLie hA, ladderMap_commute_exchangeLie hB, heq v hv]
  intro v hv
  have h0 := hker hv
  simp only [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
  exact h0

private noncomputable def restrictMat {n : ℕ} (U : Submodule ℂ (Vec n)) (L : Mat n) : Mat n :=
  let e := stdOrthonormalBasis ℂ U
  ∑ k, ∑ l, inner ℂ (e k : Vec n) (toL L (e l : Vec n)) • rankOne (e k : Vec n) (e l : Vec n)

private lemma restrictMat_apply_mem {n : ℕ} {U : Submodule ℂ (Vec n)} {L : Mat n}
    (hL : ∀ u ∈ U, toL L u ∈ U) {u : Vec n} (hu : u ∈ U) :
    toL (restrictMat U L) u = toL L u := by
  let e := stdOrthonormalBasis ℂ U
  have hexp : ∀ v ∈ U, v = ∑ k, inner ℂ (e k : Vec n) v • (e k : Vec n) := fun v hv => by
    have h2 := congrArg (Subtype.val : U → Vec n) (e.sum_repr ⟨v, hv⟩)
    simpa [OrthonormalBasis.repr_apply_apply] using h2.symm
  simp only [restrictMat, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, smul_smul]
  have hrhs : ∑ k, ∑ l, (inner ℂ (e k : Vec n) (toL L (e l : Vec n)) *
        inner ℂ (e l : Vec n) u) • (e k : Vec n) =
      ∑ k, inner ℂ (e k : Vec n) (toL L u) • (e k : Vec n) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]; congr 1
    conv_rhs => rw [hexp u hu]; rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, inner_smul_right, mul_comm]
  rw [hrhs]; exact (hexp _ (hL u hu)).symm

private lemma restrictMat_apply_orth {n : ℕ} {U : Submodule ℂ (Vec n)} (L : Mat n)
    {w : Vec n} (hw : w ∈ Uᗮ) :
    toL (restrictMat U L) w = 0 := by
  let e := stdOrthonormalBasis ℂ U
  rw [mem_orthogonal] at hw
  simp only [restrictMat, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
  exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
    rw [hw (e l : Vec n) (e l).2, zero_smul, smul_zero]

private lemma restrictMat_isHermitian {n : ℕ} (U : Submodule ℂ (Vec n)) {L : Mat n}
    (hL : L.IsHermitian) : (restrictMat U L).IsHermitian := by
  change (restrictMat U L)ᴴ = restrictMat U L
  simp only [restrictMat, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, rankOne_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [← inner_conj_symm, toL_hermitian_inner hL, Complex.star_def, starRingEnd_self_apply]

private lemma restrictMat_trace {n : ℕ} (U : Submodule ℂ (Vec n)) (L : Mat n) :
    (restrictMat U L).trace =
      ∑ k, inner ℂ ((stdOrthonormalBasis ℂ U) k : Vec n)
        (toL L ((stdOrthonormalBasis ℂ U) k : Vec n)) := by
  let e := stdOrthonormalBasis ℂ U
  simp only [restrictMat, Matrix.trace_sum, Matrix.trace_smul, rankOne_trace, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · have hk : inner ℂ (e k : Vec n) (e k : Vec n) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, show ‖(e k : Vec n)‖ = 1 from e.orthonormal.1 k]; simp
    rw [hk, mul_one]
  · intro l _ hlk
    have h0 : inner ℂ (e l : Vec n) (e k : Vec n) = 0 := e.orthonormal.2 hlk
    rw [h0, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma restrictMat_trace_of_iso {m n : ℕ}
    {V : Submodule ℂ (Vec m)} {U : Submodule ℂ (Vec n)}
    (Φ : Vec m →ₗ[ℂ] Vec n)
    (hΦ_mem : ∀ v ∈ V, Φ v ∈ U)
    (hΦ_iso : ∀ v ∈ V, ∀ w ∈ V, inner ℂ (Φ v) (Φ w) = inner ℂ v w)
    (hΦ_surj : ∀ u ∈ U, ∃ v ∈ V, Φ v = u)
    {M : Mat m} {L : Mat n}
    (hM : ∀ v ∈ V, toL M v ∈ V) (hL : ∀ u ∈ U, toL L u ∈ U)
    (hint : ∀ v ∈ V, toL L (Φ v) = Φ (toL M v)) :
    (restrictMat U L).trace = (restrictMat V M).trace := by
  let e := stdOrthonormalBasis ℂ V
  let ev : Fin (Module.finrank ℂ V) → Vec m := fun k => (e k : Vec m)
  let eu : Fin (Module.finrank ℂ V) → Vec n := fun k => Φ (ev k)
  have hev_mem : ∀ k, ev k ∈ V := fun k => (e k).2
  have heu_mem : ∀ k, eu k ∈ U := fun k => hΦ_mem _ (hev_mem k)
  have heu_inner : ∀ k l, inner ℂ (eu k) (eu l) = if k = l then 1 else 0 := fun k l => by
    rw [hΦ_iso _ (hev_mem k) _ (hev_mem l)]
    by_cases h : k = l
    · subst h; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, show ‖ev k‖ = 1 from e.orthonormal.1 k]; simp
    · rw [if_neg h]; exact e.orthonormal.2 h
  have hv_exp : ∀ v ∈ V, v = ∑ k, inner ℂ (ev k) v • ev k := fun v hv => by
    have h2 := congrArg (Subtype.val : V → Vec m) (e.sum_repr ⟨v, hv⟩)
    simpa [ev, OrthonormalBasis.repr_apply_apply] using h2.symm
  have hu_exp : ∀ u ∈ U, u = ∑ k, inner ℂ (eu k) u • eu k := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := hΦ_surj u hu
    conv_lhs => rw [hv_exp v hv]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hΦ_iso _ (hev_mem k) v hv]
  have hEq : restrictMat U L =
      ∑ k, ∑ l, inner ℂ (eu k) (toL L (eu l)) • rankOne (eu k) (eu l) := by
    apply Matrix.toEuclideanLin.injective; ext ψ : 1
    have hmem : ψ ∈ U ⊔ Uᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rw [mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, restrictMat_apply_mem hL hu, restrictMat_apply_orth L hw, add_zero]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, smul_smul]
    rw [mem_orthogonal] at hw
    have hrhs : ∑ k, ∑ l, (inner ℂ (eu k) (toL L (eu l)) * inner ℂ (eu l) (u + w)) • eu k =
        ∑ k, inner ℂ (eu k) (toL L u) • eu k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_smul]; congr 1
      conv_rhs => rw [hu_exp u hu]; rw [map_sum, inner_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, inner_smul_right, inner_add_right, hw (eu l) (heu_mem l), add_zero, mul_comm]
    rw [hrhs]; exact hu_exp _ (hL u hu)
  rw [hEq, restrictMat_trace]
  simp only [Matrix.trace_sum, Matrix.trace_smul, rankOne_trace, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · rw [heu_inner k k, if_pos rfl, mul_one]; dsimp only [eu]
    rw [hint _ (hev_mem k), hΦ_iso _ (hev_mem k) _ (hM _ (hev_mem k))]
  · intro l _ hlk; rw [heu_inner l k, if_neg hlk, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma restrictMat_dfs_trace_eq {n j2 : ℕ} (hJ : LegalJ n j2) {m2 : ℤ} (hm : LegalM j2 m2)
    {L : Mat n} (hL : I • L ∈ exchangeLie n) :
    (restrictMat (dfs n j2 m2) L).trace = (restrictMat (dfs n j2 j2) L).trace := by
  obtain ⟨r, hr_le, hr_eq⟩ := ladderSteps_spec hm
  exact restrictMat_trace_of_iso (ladderMap n j2 r)
    (fun v hv => by rw [ladderMap_apply]; exact Submodule.smul_mem _ _ (hr_eq ▸ ladder_mem_dfs hv r))
    (fun v hv w hw => ladderMap_inner hr_le hv hw)
    (ladderMap_surj_dfs hJ hm hr_le hr_eq)
    (fun v hv => mapsTo_dfs_of_mem_exchangeLie hL hv)
    (fun u hu => mapsTo_dfs_of_mem_exchangeLie hL hu)
    (fun v _ => ladderMap_commute_exchangeLie hL v)

private lemma restrictMat_spinSector_trace {n j2 : ℕ} (hJ : LegalJ n j2)
    {L : Mat n} (hL : I • L ∈ exchangeLie n) :
    (restrictMat (spinSector n j2) L).trace =
      ((j2 + 1 : ℕ) : ℂ) * (restrictMat (dfs n j2 j2) L).trace := by
  have hL_spin : ∀ v ∈ spinSector n j2, toL L v ∈ spinSector n j2 := fun v hv =>
    mapsTo_spinSector_of_commute (commute_partialCasimir_of_mem_exchangeLie hL) hv
  have hsum : restrictMat (spinSector n j2) L =
      ∑ r ∈ Finset.range (j2 + 1), restrictMat (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ))) L := by
    apply Matrix.toEuclideanLin.injective; ext ψ : 1
    have hmem : ψ ∈ spinSector n j2 ⊔ (spinSector n j2)ᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rw [mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, restrictMat_apply_mem hL_spin hu, restrictMat_apply_orth L hw, add_zero,
      map_sum, LinearMap.sum_apply]
    have hker : spinSector n j2 ≤ LinearMap.ker (toL L -
        ∑ r ∈ Finset.range (j2 + 1), toL (restrictMat (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ))) L)) := by
      rw [← (dfs_finrank n).2.2.2.2 j2 hJ, iSup_le_iff]; intro m'; rw [iSup_le_iff]; intro hm'
      obtain ⟨r0, hr0_le, hr0_eq⟩ := ladderSteps_spec hm'
      intro v hv
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero]
      rw [Finset.sum_eq_single r0]
      · rw [hr0_eq, restrictMat_apply_mem (fun x hx => mapsTo_dfs_of_mem_exchangeLie hL hx) hv]
      · intro r _ hrr0
        refine restrictMat_apply_orth L ?_
        rw [mem_orthogonal]; intro x hx
        exact (isOrtho_iff_inner_eq.mp (sz_ortho n (by omega))) x hx.2 v hv.2
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hu_eq : toL L u =
        ∑ r ∈ Finset.range (j2 + 1),
          toL (restrictMat (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ))) L) u := by
      have h0 := hker hu
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero] at h0
      exact h0
    rw [hu_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_add, restrictMat_apply_orth L (show w ∈ (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ)))ᗮ from
      Submodule.orthogonal_le inf_le_left hw), add_zero]
  rw [hsum, Matrix.trace_sum]
  have hterm : ∀ r ∈ Finset.range (j2 + 1),
      (restrictMat (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ))) L).trace =
        (restrictMat (dfs n j2 j2) L).trace := by
    intro r hr
    have hr_le : r ≤ j2 := by have := Finset.mem_range.mp hr; omega
    have hm' : LegalM j2 ((j2 : ℤ) - 2 * (r : ℤ)) :=
      ⟨abs_le.mpr ⟨by omega, by omega⟩, ⟨(r : ℤ), by ring⟩⟩
    exact restrictMat_dfs_trace_eq hJ hm' hL
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Part 3: Converse direction (Part (b) of Theorem 5) -/

private lemma theorem_5_converse (n j2 : ℕ) (hJ : LegalJ n j2) (m2 : ℤ) (hm : LegalM j2 m2)
    (X : Mat n) (hX : X ∈ sectorSet n j2) :
    ∃ A : Mat n, IsSuOn (dfs n j2 m2) A ∧ ∀ ψ ∈ dfs n j2 m2, toL X ψ = toL A ψ := by
  let D := dfs n j2 m2
  let A := restrictMat D X
  have hX_D : ∀ ψ ∈ D, toL X ψ ∈ D := fun ψ hψ => mapsTo_dfs_of_mem_exchangeLie hX.2.1 hψ
  have hX_spin : ∀ ψ ∈ spinSector n j2, toL X ψ ∈ spinSector n j2 := fun ψ hψ =>
    mapsTo_spinSector_of_commute (commute_partialCasimir_of_mem_exchangeLie hX.2.1) hψ
  have hX_eq_spin : X = restrictMat (spinSector n j2) X := by
    apply Matrix.toEuclideanLin.injective; ext ψ : 1
    have hmem : ψ ∈ spinSector n j2 ⊔ (spinSector n j2)ᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rw [mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, map_add, restrictMat_apply_mem hX_spin hu, restrictMat_apply_orth X hw,
      hX.2.2.1 w hw]
  have htr : A.trace = 0 := by
    have h0 : (0 : ℂ) = ((j2 + 1 : ℕ) : ℂ) * (restrictMat (dfs n j2 j2) X).trace := by
      rw [← hX.2.2.2]
      conv_lhs => rw [hX_eq_spin]
      rw [restrictMat_spinSector_trace hJ hX.2.1]
    have hne : ((j2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j2)
    have htop0 : (restrictMat (dfs n j2 j2) X).trace = 0 :=
      (mul_eq_zero.mp h0.symm).resolve_left hne
    rw [show A.trace = (restrictMat (dfs n j2 m2) X).trace from rfl,
      restrictMat_dfs_trace_eq hJ hm hX.2.1, htop0]
  refine ⟨A, ⟨restrictMat_isHermitian D hX.1,
    fun ψ hψ => by rw [restrictMat_apply_mem hX_D hψ]; exact hX_D ψ hψ,
    fun ψ hψ => restrictMat_apply_orth X hψ, htr⟩,
    fun ψ hψ => (restrictMat_apply_mem hX_D hψ).symm⟩

/-! ### Part 4: One-dimensional DFSs and base case `n = 2` -/

private lemma eq_smul_of_finrank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (ESp ι)} (hdim : Module.finrank ℂ U = 1)
    {u : ESp ι} (hu : u ∈ U) (hne : u ≠ 0)
    {v : ESp ι} (hv : v ∈ U) :
    ∃ c : ℂ, v = c • u := by
  have hspan : Submodule.span ℂ {u} = U := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact hu
    · rw [finrank_span_singleton hne, hdim]
  rw [← hspan, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩; exact ⟨c, rfl⟩

private lemma exists_unit_of_finrank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (ESp ι)} (hdim : Module.finrank ℂ U = 1) :
    ∃ u ∈ U, ‖u‖ = 1 := by
  have hne : U ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(((‖v‖⁻¹ : ℝ) : ℂ)) • v, U.smul_mem _ hv, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

private lemma reachesSu_of_finrank_eq_one {n j2 : ℕ} {m2 : ℤ}
    (hdim : Module.finrank ℂ (dfs n j2 m2) = 1) : ReachesSu n j2 m2 := by
  intro A hA
  obtain ⟨u, hu, hnu⟩ := exists_unit_of_finrank_eq_one hdim
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hnu; norm_num at hnu
  obtain ⟨c, hc⟩ := eq_smul_of_finrank_eq_one hdim hu hu_ne (hA.2.1 u hu)
  have hA_eq : A = c • rankOne u u := by
    apply Matrix.toEuclideanLin.injective; ext ψ : 1
    have hmem : ψ ∈ dfs n j2 m2 ⊔ (dfs n j2 m2)ᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rw [mem_sup] at hmem; rcases hmem with ⟨d, hd, w, hw, rfl⟩
    obtain ⟨a, rfl⟩ := eq_smul_of_finrank_eq_one hdim hu hu_ne hd
    rw [map_add, map_add, hA.2.2.1 w hw, add_zero, map_smul, hc, smul_smul]
    rw [mem_orthogonal] at hw
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, rankOne_apply, rankOne_apply,
      hw u hu, zero_smul, smul_zero, add_zero, inner_self_eq_norm_sq_to_K,
      hnu, RCLike.ofReal_one, one_pow, one_smul, smul_smul, mul_comm]
  have hc0 : c = 0 := by
    have htr := hA.2.2.2
    rw [hA_eq, Matrix.trace_smul, rankOne_trace, inner_self_eq_norm_sq_to_K, hnu,
      RCLike.ofReal_one, one_pow, smul_eq_mul, mul_one] at htr
    exact htr
  refine ⟨0, sectorSet_zero n j2, fun ψ hψ => ?_⟩
  obtain ⟨a, rfl⟩ := eq_smul_of_finrank_eq_one hdim hu hu_ne hψ
  rw [map_zero, LinearMap.zero_apply, map_smul, hc, hc0, zero_smul, smul_zero]

private lemma dfs_finrank_top (n : ℕ) (m2 : ℤ) (hm : LegalM n m2) :
    Module.finrank ℂ (dfs n n m2) = 1 := by
  have h1 := (dfs_finrank n).1 n ⟨le_refl n, rfl⟩ m2 hm
  have ha : (n + n) / 2 + 1 = n + 1 := by omega
  have hb : (n - n) / 2 = 0 := by omega
  rw [ha, hb, Nat.factorial_zero, mul_one, ← Nat.factorial_succ] at h1
  have h2 : Module.finrank ℂ (dfs n n m2) * (n + 1).factorial = 1 * (n + 1).factorial := by
    simpa [one_mul] using h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n + 1)) h2

private lemma sectorUniversal_two : SectorUniversal 2 := by
  intro j2 hJ m2 hm
  have hj_cases : j2 = 0 ∨ j2 = 2 := by have := hJ.1; have := hJ.2; omega
  rcases hj_cases with rfl | rfl
  · refine reachesSu_of_finrank_eq_one ?_
    have h1 := (dfs_finrank 2).1 0 hJ m2 hm
    norm_num at h1; exact h1
  · exact reachesSu_of_finrank_eq_one (dfs_finrank_top 2 m2 hm)

/-! ### Part 5: Middle sectors (`1 ≤ j2 ≤ n - 4`) via `mix_any_su2` + `mixing_lemma` -/

private lemma pathSpace_le_dfs_of_end {n j2 : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hend : p ⟨n - 1, by omega⟩ = j2) {m2 : ℤ} :
    pathSpace p m2 ≤ dfs n j2 m2 := by
  intro v hv
  refine ⟨?_, hv.2⟩
  have h1 := (mem_pathSpace_iff.mp hv).1 ⟨n - 1, by omega⟩
  have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
  rw [hn1, hend] at h1; exact mem_casimirEigenspace_iff.mpr h1

private lemma exists_path_ending (k j : ℕ) (hk : 1 ≤ k) (hJ : LegalJ k j) :
    ∃ p : Fin k → ℕ, IsPath p ∧ p ⟨k - 1, by omega⟩ = j := by
  have hjle := hJ.1; have hjmod := hJ.2
  let r := (k - j) / 2
  have hr2 : 2 * r + j = k := by omega
  let p : Fin k → ℕ := fun i =>
    if (i : ℕ) < 2 * r then (if (i : ℕ) % 2 = 0 then 1 else 0) else (i : ℕ) - 2 * r + 1
  refine ⟨p, ⟨fun _ => ?_, fun i hi => ?_⟩, ?_⟩
  · dsimp only [p]; split_ifs <;> omega
  · dsimp only [p]; split_ifs <;> omega
  · dsimp only [p]
    by_cases hlt : k - 1 < 2 * r
    · rw [if_pos hlt, if_neg (by omega)]; omega
    · rw [if_neg hlt]; omega

private lemma exists_path_step {n j j2 : ℕ} (hn : 2 ≤ n) (hJ : LegalJ (n - 1) j)
    (hstep : j2 = j + 1 ∨ j2 + 1 = j) :
    ∃ p : Fin n → ℕ, IsPath p ∧ p ⟨n - 2, by omega⟩ = j ∧ p ⟨n - 1, by omega⟩ = j2 := by
  obtain ⟨q, hq, hqend⟩ := exists_path_ending (n - 1) j (by omega) hJ
  let p : Fin n → ℕ := fun i => if h : (i : ℕ) < n - 1 then q ⟨i, h⟩ else j2
  refine ⟨p, ⟨fun _ => ?_, fun i hi => ?_⟩, ?_, ?_⟩
  · dsimp only [p]; rw [dif_pos (by omega)]; exact hq.1 (by omega)
  · dsimp only [p]
    by_cases h1 : (i : ℕ) + 1 < n - 1
    · rw [dif_pos h1, dif_pos (by omega)]
      exact hq.2 ⟨i, by omega⟩ (by dsimp; omega)
    · rw [dif_neg h1, dif_pos (by omega)]
      have heq : (⟨(i : ℕ), by omega⟩ : Fin (n - 1)) = ⟨n - 1 - 1, by omega⟩ := by
        ext; dsimp; omega
      rw [heq, hqend]; exact hstep
  · dsimp only [p]; rw [dif_pos (by omega)]
    convert hqend using 2; ext; dsimp; omega
  · dsimp only [p]; rw [dif_neg (by omega)]

private lemma reachesSu_middle {n jB : ℕ} (hn : 5 ≤ n) (hjtop : jB + 3 < n)
    (hJ : LegalJ n (jB + 1)) (hind : SectorUniversal (n - 1))
    {m2 : ℤ} (hm : LegalM (jB + 1) m2) :
    ReachesSu n (jB + 1) m2 := by
  let D := dfs n (jB + 1) m2
  let B := D ⊓ CE n (n - 1) jB
  let T := D ⊓ CE n (n - 1) (jB + 2)
  have hBT_ortho : B ⟂ T := by
    rw [isOrtho_iff_inner_eq]; intro u hu v hv
    exact (isOrtho_iff_inner_eq.mp (casimir_ortho n (n - 1) jB (jB + 2) (by omega))) u hu.2 v hv.2
  have hD_split : B ⊔ T = D := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    have hpb := (path_basis n (by omega)).2.2 (jB + 1) hJ m2 hm
    change dfs n (jB + 1) m2 ≤ B ⊔ T
    conv_lhs => rw [← hpb]
    rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨hp, hp1⟩
    have hst := hp.2 ⟨n - 2, by omega⟩ (by dsimp; omega)
    have hlast : p ⟨(⟨n - 2, by omega⟩ : Fin n).1 + 1, by dsimp; omega⟩ = jB + 1 := by
      convert hp1 using 2; ext; dsimp; omega
    rw [hlast] at hst; intro v hv
    have hv_cas : v ∈ CE n (n - 1) (p ⟨n - 2, by omega⟩) := by
      have hk := (mem_pathSpace_iff.mp hv).1 ⟨n - 2, by omega⟩
      have hn1 : (⟨n - 2, by omega⟩ : Fin n).1 + 1 = n - 1 := by dsimp; omega
      rw [hn1] at hk; exact mem_casimirEigenspace_iff.mpr hk
    rcases hst with hup | hdn
    · exact Submodule.mem_sup_left ⟨pathSpace_le_dfs_of_end (by omega) hp1 hv,
        by rwa [show p ⟨n - 2, by omega⟩ = jB by omega] at hv_cas⟩
    · exact Submodule.mem_sup_right ⟨pathSpace_le_dfs_of_end (by omega) hp1 hv,
        by rwa [show p ⟨n - 2, by omega⟩ = jB + 2 by omega] at hv_cas⟩
  have hdB_pos : 0 < Module.finrank ℂ B := by
    have hJB : LegalJ (n - 1) jB := ⟨by omega, by have := hJ.2; omega⟩
    obtain ⟨pB, hpB, hpB2, hpB1⟩ := exists_path_step (by omega) hJB (Or.inl rfl)
    have hdim1 : Module.finrank ℂ (pathSpace pB m2) = 1 :=
      (path_basis n (by omega)).1 pB hpB m2 (hpB1 ▸ hm)
    have hle : pathSpace pB m2 ≤ B := fun v hv => by
      refine ⟨pathSpace_le_dfs_of_end (by omega) hpB1 hv, ?_⟩
      have hk := (mem_pathSpace_iff.mp hv).1 ⟨n - 2, by omega⟩
      have hn1 : (⟨n - 2, by omega⟩ : Fin n).1 + 1 = n - 1 := by dsimp; omega
      rw [hn1, hpB2] at hk; exact mem_casimirEigenspace_iff.mpr hk
    have h := Submodule.finrank_mono hle; omega
  have hdT_pos : 0 < Module.finrank ℂ T := by
    have hJT : LegalJ (n - 1) (jB + 2) := ⟨by omega, by have := hJ.2; omega⟩
    obtain ⟨pT, hpT, hpT2, hpT1⟩ := exists_path_step (by omega) hJT (Or.inr rfl)
    have hdim1 : Module.finrank ℂ (pathSpace pT m2) = 1 :=
      (path_basis n (by omega)).1 pT hpT m2 (hpT1 ▸ hm)
    have hle : pathSpace pT m2 ≤ T := fun v hv => by
      refine ⟨pathSpace_le_dfs_of_end (by omega) hpT1 hv, ?_⟩
      have hk := (mem_pathSpace_iff.mp hv).1 ⟨n - 2, by omega⟩
      have hn1 : (⟨n - 2, by omega⟩ : Fin n).1 + 1 = n - 1 := by dsimp; omega
      rw [hn1, hpT2] at hk; exact mem_casimirEigenspace_iff.mpr hk
    have h := Submodule.finrank_mono hle; omega
  let eB := stdOrthonormalBasis ℂ B
  let eT := stdOrthonormalBasis ℂ T
  let ι := Fin (Module.finrank ℂ B) ⊕ Fin (Module.finrank ℂ T)
  let e : ι → Vec n := Sum.elim (fun i => (eB i : Vec n)) (fun j => (eT j : Vec n))
  have he_mem : ∀ k : ι, e k ∈ D := fun k => by
    cases k with
    | inl i => exact (eB i).2.1
    | inr j => exact (eT j).2.1
  have he_inner : ∀ a b : ι, inner ℂ (e a) (e b) = if a = b then 1 else 0 := by
    intro a b
    cases a with
    | inl i =>
      cases b with
      | inl i' =>
        dsimp only [e, Sum.elim_inl]
        by_cases h : i = i'
        · subst h; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, show ‖(eB i : Vec n)‖ = 1 from eB.orthonormal.1 i]; simp
        · rw [if_neg (fun hc => h (Sum.inl.inj hc))]; exact eB.orthonormal.2 h
      | inr j' =>
        rw [if_neg (by simp)]
        exact (isOrtho_iff_inner_eq.mp hBT_ortho) (eB i : Vec n) (eB i).2 (eT j' : Vec n) (eT j').2
    | inr j =>
      cases b with
      | inl i' =>
        rw [if_neg (by simp)]
        exact (isOrtho_iff_inner_eq.mp hBT_ortho.symm) (eT j : Vec n) (eT j).2 (eB i' : Vec n) (eB i').2
      | inr j' =>
        dsimp only [e, Sum.elim_inr]
        by_cases h : j = j'
        · subst h; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, show ‖(eT j : Vec n)‖ = 1 from eT.orthonormal.1 j]; simp
        · rw [if_neg (fun hc => h (Sum.inr.inj hc))]; exact eT.orthonormal.2 h
  have he_expand : ∀ ψ ∈ D, ψ = ∑ k : ι, inner ℂ (e k) ψ • e k := by
    intro ψ hψ
    have hmem : ψ ∈ B ⊔ T := by rw [hD_split]; exact hψ
    rw [mem_sup] at hmem; rcases hmem with ⟨b, hb, t, ht, rfl⟩
    have hb_exp : b = ∑ i, inner ℂ (eB i : Vec n) b • (eB i : Vec n) := by
      have h2 := congrArg (Subtype.val : B → Vec n) (eB.sum_repr ⟨b, hb⟩)
      simpa [OrthonormalBasis.repr_apply_apply] using h2.symm
    have ht_exp : t = ∑ j, inner ℂ (eT j : Vec n) t • (eT j : Vec n) := by
      have h2 := congrArg (Subtype.val : T → Vec n) (eT.sum_repr ⟨t, ht⟩)
      simpa [OrthonormalBasis.repr_apply_apply] using h2.symm
    rw [Fintype.sum_sum_type]
    have h1 : ∑ i, inner ℂ (e (Sum.inl i)) (b + t) • e (Sum.inl i) = b := by
      conv_rhs => rw [hb_exp]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [e, Sum.elim_inl]
      rw [inner_add_right, (isOrtho_iff_inner_eq.mp hBT_ortho) _ (eB i).2 t ht, add_zero]
    have h2 : ∑ j, inner ℂ (e (Sum.inr j)) (b + t) • e (Sum.inr j) = t := by
      conv_rhs => rw [ht_exp]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [e, Sum.elim_inr]
      rw [inner_add_right, (isOrtho_iff_inner_eq.mp hBT_ortho.symm) _ (eT j).2 b hb, zero_add]
    rw [h1, h2]
  let extD : Matrix ι ι ℂ → Mat n := fun M =>
    ∑ r : ι, ∑ s : ι, M r s • rankOne (e r) (e s)
  have hextD_apply : ∀ (M : Matrix ι ι ℂ) (k : ι),
      toL (extD M) (e k) = ∑ r : ι, M r k • e r := fun M k => by
    simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [he_inner k k, if_pos rfl, one_smul]
    · intro s _ hsk; rw [he_inner s k, if_neg hsk, zero_smul, smul_zero]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hextD_add : ∀ M N : Matrix ι ι ℂ, extD (M + N) = extD M + extD N := fun M N => by
    simp only [extD, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  have hextD_sub : ∀ M N : Matrix ι ι ℂ, extD (M - N) = extD M - extD N := fun M N => by
    simp only [extD, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hextD_smul : ∀ (c : ℂ) (M : Matrix ι ι ℂ), extD (c • M) = c • extD M := fun c M => by
    simp only [extD, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hextD_maps : ∀ (M : Matrix ι ι ℂ) (ψ : Vec n), toL (extD M) ψ ∈ D := fun M ψ => by
    simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
    exact D.sum_mem fun r _ => D.sum_mem fun s _ => D.smul_mem _ (D.smul_mem _ (he_mem r))
  have hextD_mul : ∀ (M N : Matrix ι ι ℂ) (ψ : Vec n),
      ψ ∈ D → toL (extD (M * N)) ψ = toL (extD M) (toL (extD N) ψ) := by
    intro M N ψ hψ
    conv_lhs => rw [he_expand ψ hψ]
    conv_rhs => rw [he_expand ψ hψ]
    simp only [map_sum, map_smul, hextD_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; simp only [Matrix.mul_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  have hextD_trace : ∀ M : Matrix ι ι ℂ, (extD M).trace = M.trace := fun M => by
    simp only [extD, Matrix.trace_sum, Matrix.trace_smul, rankOne_trace, smul_eq_mul]
    change ∑ r : ι, ∑ s : ι, M r s * inner ℂ (e s) (e r) = ∑ r : ι, M r r
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [he_inner r r, if_pos rfl, mul_one]
    · intro s _ hsr; rw [he_inner s r, if_neg hsr, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  let L_sub : LieSubalgebra ℝ (Matrix ι ι ℂ) :=
    { carrier := {M | ∃ X ∈ sectorSet n (jB + 1),
        ∀ ψ ∈ D, toL (I • X) ψ = toL (extD M) ψ}
      zero_mem' := ⟨0, sectorSet_zero n (jB + 1), fun ψ _ => by
        rw [smul_zero, map_zero]; simp [extD]⟩
      add_mem' := by
        rintro M N ⟨X, hX, hXeq⟩ ⟨Y, hY, hYeq⟩
        refine ⟨X + Y, sectorSet_add hX hY, fun ψ hψ => ?_⟩
        rw [smul_add, map_add, LinearMap.add_apply, hXeq ψ hψ, hYeq ψ hψ, hextD_add, map_add, LinearMap.add_apply]
      smul_mem' := by
        rintro r M ⟨X, hX, hXeq⟩
        refine ⟨(r : ℂ) • X, sectorSet_smul r hX, fun ψ hψ => ?_⟩
        change toL (I • ((r : ℂ) • X)) ψ = toL (extD ((r : ℂ) • M)) ψ
        rw [smul_comm, map_smul, LinearMap.smul_apply, hXeq ψ hψ, hextD_smul, map_smul, LinearMap.smul_apply]
      lie_mem' := by
        rintro M N ⟨X, hX, hXeq⟩ ⟨Y, hY, hYeq⟩
        refine ⟨I • (X * Y - Y * X), sectorSet_i_comm hX hY, fun ψ hψ => ?_⟩
        have h1 : I • (I • (X * Y - Y * X)) = (I • X) * (I • Y) - (I • Y) * (I • X) := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
        change toL (I • (I • (X * Y - Y * X))) ψ = toL (extD (M * N - N * M)) ψ
        rw [h1, map_sub, LinearMap.sub_apply, toL_mul, toL_mul]
        have hYψ : toL (I • Y) ψ ∈ D := by rw [hYeq ψ hψ]; exact hextD_maps N ψ
        have hXψ : toL (I • X) ψ ∈ D := by rw [hXeq ψ hψ]; exact hextD_maps M ψ
        rw [hXeq _ hYψ, hYeq _ hXψ, hYeq ψ hψ, hXeq ψ hψ,
          ← hextD_mul M N ψ hψ, ← hextD_mul N M ψ hψ,
          hextD_sub, map_sub, LinearMap.sub_apply] }
  let S : Set ι := {x | x.isLeft}
  have hS : S.Nonempty := ⟨Sum.inl ⟨0, hdB_pos⟩, rfl⟩
  have hSc : Sᶜ.Nonempty := ⟨Sum.inr ⟨0, hdT_pos⟩, by simp [S]⟩
  have hextD_single : ∀ (a b : ι) (ψ : Vec n), ψ ∈ D →
      toL (extD (Matrix.single a b (1 : ℂ))) ψ = inner ℂ (e b) ψ • e a := by
    intro a b ψ hψ
    simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp [Matrix.single]
      · intro s _ hsb; simp [Matrix.single, hsb.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro r _ hra
      exact Finset.sum_eq_zero fun s _ => by simp [Matrix.single, hra.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hspan_le : LieSubalgebra.lieSpan ℝ (Matrix ι ι ℂ)
      {M | ∃ i ∈ S, ∃ j ∉ S,
        M = I • (Matrix.single i j (1 : ℂ) + Matrix.single j i 1) ∨
        M = I • (I • Matrix.single i j (1 : ℂ) - I • Matrix.single j i 1) ∨
        M = I • (Matrix.single i i (1 : ℂ) - Matrix.single j j 1)} ≤ L_sub := by
    rw [LieSubalgebra.lieSpan_le]
    rintro M ⟨i, hiS, j, hjS, hM⟩
    cases i with
    | inr _ => simp [S] at hiS
    | inl i0 =>
    cases j with
    | inl _ => simp [S] at hjS
    | inr j0 =>
    have hni : ‖e (Sum.inl i0)‖ = 1 := eB.orthonormal.1 i0
    have hnj : ‖e (Sum.inr j0)‖ = 1 := eT.orthonormal.1 j0
    obtain ⟨X, hX, Y, hY, Z, hZ, hXYZ⟩ :=
      mix_any_su2 n jB hjtop hind m2 (e (Sum.inl i0)) (e (Sum.inr j0))
        (eB i0).2 (eT j0).2 hni hnj
    rcases hM with rfl | rfl | rfl
    · refine ⟨X, hX, fun ψ hψ => ?_⟩
      rw [map_smul, LinearMap.smul_apply, (hXYZ ψ hψ).1, hextD_smul, hextD_add,
        map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply,
        hextD_single _ _ ψ hψ, hextD_single _ _ ψ hψ]
    · refine ⟨Y, hY, fun ψ hψ => ?_⟩
      rw [map_smul, LinearMap.smul_apply, (hXYZ ψ hψ).2.1, hextD_smul, map_smul, LinearMap.smul_apply]
      congr 1
      rw [hextD_sub, hextD_smul, hextD_smul, map_sub, map_smul, map_smul,
        LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hextD_single _ _ ψ hψ, hextD_single _ _ ψ hψ, smul_sub]
    · refine ⟨Z, hZ, fun ψ hψ => ?_⟩
      rw [map_smul, LinearMap.smul_apply, (hXYZ ψ hψ).2.2, hextD_smul, map_smul, LinearMap.smul_apply]
      congr 1
      rw [hextD_sub, map_sub, LinearMap.sub_apply, hextD_single _ _ ψ hψ, hextD_single _ _ ψ hψ]
  intro A hA
  let Bmat : Matrix ι ι ℂ := Matrix.of fun r s => inner ℂ (e r) (toL A (e s))
  have hBmat_ext : ∀ ψ ∈ D, toL (extD Bmat) ψ = toL A ψ := by
    intro ψ hψ
    conv_lhs => rw [he_expand ψ hψ]
    conv_rhs => rw [he_expand ψ hψ]
    simp only [map_sum, map_smul, hextD_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; exact (he_expand _ (hA.2.1 (e k) (he_mem k))).symm
  have hBmat_herm : Bmat.IsHermitian := by
    change Bmatᴴ = Bmat; ext r s
    simp only [Bmat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [← inner_conj_symm, toL_hermitian_inner hA.1, Complex.star_def, starRingEnd_self_apply]
  have hBmat_trace : Bmat.trace = 0 := by
    have hA_eq : A = extD Bmat := by
      apply Matrix.toEuclideanLin.injective; ext ψ : 1
      have hmem : ψ ∈ D ⊔ Dᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      rw [mem_sup] at hmem; rcases hmem with ⟨d, hd, w, hw, rfl⟩
      rw [map_add, map_add, hA.2.2.1 w hw, add_zero]
      have h0 : toL (extD Bmat) w = 0 := by
        rw [mem_orthogonal] at hw
        simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
        exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by
          rw [hw (e s) (he_mem s), zero_smul, smul_zero]
      rw [h0, add_zero, hBmat_ext d hd]
    rw [← hextD_trace, ← hA_eq, hA.2.2.2]
  have hmem_L : I • Bmat ∈ L_sub :=
    hspan_le ((mixing_lemma S hS hSc Bmat).mpr ⟨hBmat_herm, hBmat_trace⟩)
  obtain ⟨X, hX_mem, hX_eq⟩ := hmem_L
  refine ⟨X, hX_mem, fun ψ hψ => ?_⟩
  have h1 := hX_eq ψ hψ
  rw [hextD_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hBmat_ext ψ hψ] at h1
  exact smul_right_injective _ Complex.I_ne_zero h1

/-! ### Part 6: Singlet sector (`j2 = 0`, `n = m + 1 ≥ 6` even) via `lift` + `cgSinglet` -/

private def snocBits {m : ℕ} (x : Qubits m) (b : Bool) : Qubits (m + 1) :=
  Fin.snoc x b

private def splitQubits (m : ℕ) : Qubits (m + 1) ≃ Qubits m × Bool where
  toFun x := (Fin.init x, x (Fin.last m))
  invFun p := snocBits p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by
    rcases p with ⟨y, b⟩
    ext i
    · simp [snocBits, Fin.init]
    · simp [snocBits]

private noncomputable def embed {m : ℕ} (b : Bool) : Vec m →ₗ[ℂ] Vec (m + 1) where
  toFun ψ := WithLp.toLp 2 (fun x => if x (Fin.last m) = b then ψ (Fin.init x) else 0)
  map_add' u v := by ext x; simp; split_ifs <;> simp
  map_smul' c u := by ext x; simp

private lemma embed_apply {m : ℕ} (b : Bool) (ψ : Vec m) (x : Qubits (m + 1)) :
    embed b ψ x = if x (Fin.last m) = b then ψ (Fin.init x) else 0 := rfl

private lemma inner_embed_same {m : ℕ} (b : Bool) (u v : Vec m) :
    inner ℂ (embed b u) (embed b v) = inner ℂ u v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, embed_apply]
  have heq :
      ∑ x : Qubits (m + 1),
        (if x (Fin.last m) = b then v (Fin.init x) else 0) *
          star (if x (Fin.last m) = b then u (Fin.init x) else 0) =
      ∑ p : Qubits m × Bool,
        (if p.2 = b then v p.1 else 0) * star (if p.2 = b then u p.1 else 0) :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases b <;> simp

private lemma inner_embed_ne {m : ℕ} {b1 b2 : Bool} (hne : b1 ≠ b2) (u v : Vec m) :
    inner ℂ (embed b1 u) (embed b2 v) = 0 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, embed_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h1 : x (Fin.last m) = b1 <;> by_cases h2 : x (Fin.last m) = b2 <;> simp_all

private def lift {m : ℕ} (M : Mat m) : Mat (m + 1) :=
  Matrix.of fun x y => if x (Fin.last m) = y (Fin.last m) then M (Fin.init x) (Fin.init y) else 0

private lemma lift_embed {m : ℕ} (M : Mat m) (b : Bool) (ψ : Vec m) :
    toL (lift M) (embed b ψ) = embed b (toL M ψ) := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, lift, Matrix.of_apply, embed_apply]
  have heq :
      ∑ y : Qubits (m + 1),
        (if x (Fin.last m) = y (Fin.last m) then M (Fin.init x) (Fin.init y) else 0) *
          (if y (Fin.last m) = b then ψ (Fin.init y) else 0) =
      ∑ p : Qubits m × Bool,
        (if x (Fin.last m) = p.2 then M (Fin.init x) p.1 else 0) *
          (if p.2 = b then ψ p.1 else 0) :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  by_cases hx : x (Fin.last m) = b
  · rw [if_pos hx]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hx]; cases b <;> simp
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun z _ => ?_
    cases hb : b <;> cases hxl : x (Fin.last m) <;> simp_all

private lemma lift_add {m : ℕ} (A B : Mat m) : lift (A + B) = lift A + lift B := by
  ext x y; simp only [lift, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma lift_smul {m : ℕ} (c : ℂ) (A : Mat m) : lift (c • A) = c • lift A := by
  ext x y; simp only [lift, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma lift_mul {m : ℕ} (A B : Mat m) : lift (A * B) = lift A * lift B := by
  ext x y
  simp only [lift, Matrix.mul_apply, Matrix.of_apply]
  have heq :
      ∑ z : Qubits (m + 1),
        (if x (Fin.last m) = z (Fin.last m) then A (Fin.init x) (Fin.init z) else 0) *
          (if z (Fin.last m) = y (Fin.last m) then B (Fin.init z) (Fin.init y) else 0) =
      ∑ p : Qubits m × Bool,
        (if x (Fin.last m) = p.2 then A (Fin.init x) p.1 else 0) *
          (if p.2 = y (Fin.last m) then B p.1 (Fin.init y) else 0) :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  by_cases hxy : x (Fin.last m) = y (Fin.last m)
  · rw [if_pos hxy]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hxy]; cases y (Fin.last m) <;> simp
  · rw [if_neg hxy]; symm
    refine Finset.sum_eq_zero fun z _ => ?_
    cases hx : x (Fin.last m) <;> cases hy : y (Fin.last m) <;> simp_all

private lemma lift_trace {m : ℕ} (A : Mat m) : (lift A).trace = 2 * A.trace := by
  simp only [Matrix.trace, Matrix.diag, lift, Matrix.of_apply, ↓reduceIte]
  have heq : ∑ x : Qubits (m + 1), A (Fin.init x) (Fin.init x) =
      ∑ p : Qubits m × Bool, A p.1 p.1 :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  simp [Finset.sum_add_distrib, two_mul]

private lemma lift_isHermitian {m : ℕ} {A : Mat m} (hA : A.IsHermitian) :
    (lift A).IsHermitian := by
  change (lift A)ᴴ = lift A; ext x y
  simp only [Matrix.conjTranspose_apply, lift, Matrix.of_apply]
  by_cases h : x (Fin.last m) = y (Fin.last m)
  · rw [if_pos h.symm, if_pos h]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA (Fin.init x)) (Fin.init y)
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private lemma lift_exchange {m : ℕ} (a b : Fin m) :
    lift (exchange a b) = exchange a.castSucc b.castSucc := by
  ext x y; simp only [lift, exchange, Matrix.of_apply]
  have hiff : (x (Fin.last m) = y (Fin.last m) ∧ Fin.init x = Fin.init y ∘ Equiv.swap a b) ↔
      x = y ∘ Equiv.swap a.castSucc b.castSucc := by
    constructor
    · rintro ⟨hlast, hinit⟩; ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne']
        exact hlast
      · have hj := congrFun hinit j
        simp only [Fin.init, Function.comp_apply] at hj ⊢; rw [hj]
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp
          · have h1 : j.castSucc ≠ a.castSucc := fun h => hja (Fin.castSucc_inj.mp h)
            have h2 : j.castSucc ≠ b.castSucc := fun h => hjb (Fin.castSucc_inj.mp h)
            simp [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro h; refine ⟨?_, ?_⟩
      · have hl := congrFun h (Fin.last m); simp only [Function.comp_apply] at hl
        rwa [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne'] at hl
      · ext j; have hj := congrFun h j.castSucc
        simp only [Fin.init, Function.comp_apply] at hj ⊢; rw [hj]
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp
          · have h1 : j.castSucc ≠ a.castSucc := fun h => hja (Fin.castSucc_inj.mp h)
            have h2 : j.castSucc ≠ b.castSucc := fun h => hjb (Fin.castSucc_inj.mp h)
            simp [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]
  by_cases h1 : x (Fin.last m) = y (Fin.last m)
  · by_cases h2 : Fin.init x = Fin.init y ∘ Equiv.swap a b
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 (hiff.mpr hc).2)]
  · rw [if_neg h1, if_neg (fun hc => h1 (hiff.mpr hc).1)]

private lemma lift_mem_exchangeLie {m : ℕ} {A : Mat m} (hA : I • A ∈ exchangeLie m) :
    I • lift A ∈ exchangeLie (m + 1) := by
  let φ : LieHom ℝ (Mat m) (Mat (m + 1)) :=
    { toFun := lift
      map_add' := lift_add
      map_smul' := fun r M => by
        change lift ((r : ℂ) • M) = (r : ℂ) • lift M; exact lift_smul (r : ℂ) M
      map_lie' := fun {X Y} => by
        change lift (X * Y - Y * X) = lift X * lift Y - lift Y * lift X
        rw [sub_eq_add_neg, lift_add, ← neg_one_smul ℂ, lift_smul, neg_one_smul, ← sub_eq_add_neg,
          lift_mul, lift_mul] }
  have hle : exchangeLie m ≤ (exchangeLie (m + 1)).comap φ := by
    rw [exchangeLie, LieSubalgebra.lieSpan_le]
    rintro _ ⟨a, b, hab, rfl⟩
    change lift (I • exchange a b) ∈ exchangeLie (m + 1)
    rw [lift_smul, lift_exchange]
    exact exchange_mem_exchangeLie (fun h => hab (Fin.castSucc_inj.mp h))
  rw [← lift_smul]; exact hle hA

private lemma lift_onWire {m : ℕ} (i : Fin m) (A : Matrix Bool Bool ℂ) :
    lift (onWire i A) = onWire i.castSucc A := by
  ext x y; simp only [lift, onWire, Matrix.of_apply]
  have hiff : (x (Fin.last m) = y (Fin.last m) ∧ ∀ k : Fin m, k ≠ i → Fin.init x k = Fin.init y k) ↔
      ∀ k : Fin (m + 1), k ≠ i.castSucc → x k = y k := by
    constructor
    · rintro ⟨hl, hi⟩ k
      refine Fin.lastCases (fun _ => hl) (fun j hj => ?_) k
      exact hi j (fun h => hj (by rw [h]))
    · intro h
      refine ⟨h (Fin.last m) (Fin.castSucc_lt_last i).ne', fun j hj => ?_⟩
      exact h j.castSucc (fun hc => hj (Fin.castSucc_inj.mp hc))
  by_cases h1 : x (Fin.last m) = y (Fin.last m)
  · by_cases h2 : ∀ k : Fin m, k ≠ i → Fin.init x k = Fin.init y k
    · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩)]; rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 (hiff.mpr hc).2)]
  · rw [if_neg h1, if_neg (fun hc => h1 (hiff.mpr hc).1)]

private lemma lift_pS {m k : ℕ} (hk : k ≤ m) (α : Fin 3) :
    lift (pS m k α) = pS (m + 1) k α := by
  unfold partialS
  have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → Mat m),
      lift (∑ i ∈ s, f i) = ∑ i ∈ s, lift (f i) := by
    intro s f; induction s using Finset.induction_on with
    | empty => ext x y; simp [lift]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add, ih]
  rw [hsum]
  refine Finset.sum_nbij (fun i : Fin m => i.castSucc) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢; exact hi
  · intro a _ b _ h; exact Fin.castSucc_inj.mp h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, by omega⟩, ?_, by ext; simp⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; exact hj
  · intro i _; exact lift_onWire i (pauli α)

private lemma lift_pCas {m k : ℕ} (hk : k ≤ m) : lift (pCas m k) = pCas (m + 1) k := by
  unfold partialCasimir
  rw [Fin.sum_univ_three, Fin.sum_univ_three, lift_add, lift_add]
  simp only [sq, lift_mul, lift_smul, lift_pS hk]

private lemma partialS_succ_split (m : ℕ) (α : Fin 3) :
    pS (m + 1) (m + 1) α = lift (pS m m α) + onWire (Fin.last m) (pauli α) := by
  rw [lift_pS (le_refl m)]; unfold partialS
  have hfilt1 : Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < m + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  have hfilt2 : Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < m) =
      Finset.univ.erase (Fin.last m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff, Fin.val_last]
    have hi : (i : ℕ) < m + 1 := i.isLt; constructor <;> intro h <;> omega
  rw [hfilt1, hfilt2, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

private lemma onWire_last_embed {m : ℕ} (A : Matrix Bool Bool ℂ) (b : Bool) (ψ : Vec m) :
    toL (onWire (Fin.last m) A) (embed b ψ) =
      A false b • embed false ψ + A true b • embed true ψ := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, onWire, Matrix.of_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embed_apply]
  have heq :
      ∑ y : Qubits (m + 1),
        (if ∀ k, k ≠ Fin.last m → x k = y k then A (x (Fin.last m)) (y (Fin.last m)) else 0) *
          (if y (Fin.last m) = b then ψ (Fin.init y) else 0) =
      A (x (Fin.last m)) b * ψ (Fin.init x) := by
    let y0 : Qubits (m + 1) := snocBits (Fin.init x) b
    rw [Finset.sum_eq_single y0]
    · have h1 : ∀ k, k ≠ Fin.last m → x k = y0 k := fun k =>
        Fin.lastCases (fun h => absurd rfl h) (fun j _ => by simp [y0, snocBits, Fin.init]) k
      have h2 : y0 (Fin.last m) = b := by simp [y0, snocBits]
      have h3 : Fin.init y0 = Fin.init x := by ext i; simp [y0, snocBits, Fin.init]
      rw [if_pos h1, h2, if_pos rfl, h3]
    · intro y _ hy
      by_cases h1 : ∀ k, k ≠ Fin.last m → x k = y k
      · by_cases h2 : y (Fin.last m) = b
        · exfalso; apply hy; ext k
          refine Fin.lastCases ?_ (fun j => ?_) k
          · simp [y0, snocBits, h2]
          · simp [y0, snocBits, Fin.init, (h1 j.castSucc (Fin.castSucc_lt_last j).ne).symm]
        · simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]; cases x (Fin.last m) <;> simp

private lemma sz_embed {m : ℕ} (b : Bool) (ψ : Vec m) :
    toL (sz (m + 1)) (embed b ψ) =
      embed b (toL (sz m) ψ) +
        (if b then (-1 / 2 : ℂ) else (1 / 2 : ℂ)) • embed b ψ := by
  have hsplit : sz (m + 1) = lift (sz m) + (1 / 2 : ℂ) • onWire (Fin.last m) (pauli 2) := by
    unfold sz; rw [lift_smul, ← smul_add, partialS_succ_split]
  rw [hsplit, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, lift_embed, onWire_last_embed]
  cases b
  · simp [pauli, pauliZ]
  · simp [pauli, pauliZ]; rw [neg_div, neg_smul, one_div]

private lemma sPlus_embed_false {m : ℕ} (ψ : Vec m) :
    toL (sPlus (m + 1)) (embed false ψ) = embed false (toL (sPlus m) ψ) := by
  have hsplit : sPlus (m + 1) = lift (sPlus m) +
      (1 / 2 : ℂ) • (onWire (Fin.last m) (pauli 0) + I • onWire (Fin.last m) (pauli 1)) := by
    unfold sPlus
    rw [lift_smul, lift_add, lift_smul, partialS_succ_split m 0, partialS_succ_split m 1,
      smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]; abel
  rw [hsplit, map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, lift_embed, onWire_last_embed, onWire_last_embed]
  simp only [pauli, Matrix.cons_val_zero, Matrix.cons_val_one,
    pauliX, pauliY, Matrix.of_apply, ↓reduceIte, Bool.true_eq_false,
    zero_smul, one_smul, zero_add, add_zero, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero]

private lemma sPlus_embed_true {m : ℕ} (ψ : Vec m) :
    toL (sPlus (m + 1)) (embed true ψ) =
      embed true (toL (sPlus m) ψ) + embed false ψ := by
  have hsplit : sPlus (m + 1) = lift (sPlus m) +
      (1 / 2 : ℂ) • (onWire (Fin.last m) (pauli 0) + I • onWire (Fin.last m) (pauli 1)) := by
    unfold sPlus
    rw [lift_smul, lift_add, lift_smul, partialS_succ_split m 0, partialS_succ_split m 1,
      smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]; abel
  rw [hsplit, map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, lift_embed, onWire_last_embed, onWire_last_embed]
  simp only [pauli, Matrix.cons_val_zero, Matrix.cons_val_one,
    pauliX, pauliY, Matrix.of_apply, ↓reduceIte, Bool.false_eq_true,
    zero_smul, one_smul, add_zero, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    ← two_smul ℂ (embed false ψ)]
  norm_num

private lemma mem_dfs_highest_of_sPlus_zero {n j2 : ℕ} {v : Vec n}
    (hsp : toL (sPlus n) v = 0)
    (hsz : toL (sz n) v = ((j2 : ℂ) / 2) • v) :
    v ∈ dfs n j2 j2 := by
  refine ⟨?_, mem_szEigenspace_iff.mpr (by simpa using hsz)⟩
  change v ∈ CE n n j2
  rw [mem_casimirEigenspace_iff]
  have hcas : pCas n n = sMinus n * sPlus n + sz n ^ 2 + sz n := by
    rw [sMinus_mul_sPlus]; abel
  rw [hcas, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    toL_mul, hsp, map_zero, zero_add, sq, toL_mul,
    hsz, map_smul, hsz, smul_smul, ← add_smul]
  congr 1; ring

private lemma lift_vanish_of_mem_sectorSet {m j j' : ℕ}
    {M : Mat m} (hM : M ∈ sectorSet m j) (hne : j' ≠ j)
    {ψ : Vec (m + 1)} (hψ : ψ ∈ CE (m + 1) m j') :
    toL (lift M) ψ = 0 := by
  let sl : Bool → Vec m := fun b => WithLp.toLp 2 (fun x => ψ (snocBits x b))
  have hdecomp : ψ = embed false (sl false) + embed true (sl true) := by
    ext x; simp only [PiLp.add_apply, embed_apply, sl]
    have hx : snocBits (Fin.init x) (x (Fin.last m)) = x := Fin.snoc_init_self x
    cases hb : x (Fin.last m) <;> simp [← hb, hx]
  have hcas_split : ∀ (u : Vec m) (b : Bool),
      toL (pCas (m + 1) m) (embed b u) = embed b (toL (pCas m m) u) := fun u b => by
    rw [← lift_pCas (le_refl m), lift_embed]
  have hsl_orth : ∀ b : Bool, sl b ∈ (spinSector m j)ᗮ := fun b => by
    have hmem : sl b ∈ spinSector m j' := by
      rw [spinSector, mem_casimirEigenspace_iff]
      have h1 := mem_casimirEigenspace_iff.mp hψ
      rw [hdecomp, map_add, hcas_split, hcas_split, smul_add, ← map_smul, ← map_smul] at h1
      ext x
      have hx := congrFun (congrArg WithLp.ofLp h1) (snocBits x b)
      have hinit : Fin.init (snocBits x b) = x := by ext i; simp [Fin.init, snocBits]
      have hlast : snocBits x b (Fin.last m) = b := by simp [snocBits]
      cases b <;> simpa [embed_apply, hinit, hlast] using hx
    rw [mem_orthogonal]; intro u hu
    exact (isOrtho_iff_inner_eq.mp (casimir_ortho m m j j' hne.symm)) u hu (sl b) hmem
  rw [hdecomp, map_add, lift_embed, lift_embed, hM.2.2.1 _ (hsl_orth false),
    hM.2.2.1 _ (hsl_orth true), map_zero, map_zero, add_zero]

private lemma lift_vanish_other_spinSector {m j j2' : ℕ} (hm : 1 ≤ m) (hJ' : LegalJ (m + 1) j2')
    {M : Mat m} (hM : M ∈ sectorSet m j)
    (hne1 : j2' ≠ j + 1) (hne2 : j2' + 1 ≠ j)
    {v : Vec (m + 1)} (hv : v ∈ spinSector (m + 1) j2') :
    toL (lift M) v = 0 := by
  have hker : spinSector (m + 1) j2' ≤ LinearMap.ker (toL (lift M)) := by
    rw [← (dfs_finrank (m + 1)).2.2.2.2 j2' hJ', iSup_le_iff]; intro m'; rw [iSup_le_iff]; intro hm'
    rw [← (path_basis (m + 1) (by omega)).2.2 j2' hJ' m' hm', iSup_le_iff]; intro p
    rw [iSup_le_iff]; rintro ⟨hp, hpend⟩; intro w hw
    have hstep := hp.2 ⟨m - 1, by omega⟩ (by dsimp; omega)
    have hlast : p ⟨(⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1, by dsimp; omega⟩ = j2' := by
      convert hpend using 2; ext; dsimp; omega
    rw [hlast] at hstep
    have hne_mid : p ⟨m - 1, by omega⟩ ≠ j := by omega
    have hw_cas : w ∈ CE (m + 1) m (p ⟨m - 1, by omega⟩) := by
      have hk := (mem_pathSpace_iff.mp hw).1 ⟨m - 1, by omega⟩
      have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
      rw [hm1] at hk; exact mem_casimirEigenspace_iff.mpr hk
    exact lift_vanish_of_mem_sectorSet hM hne_mid hw_cas
  exact hker hv

private noncomputable def cgSinglet (m : ℕ) : Vec m →ₗ[ℂ] Vec (m + 1) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (embed true - (embed false).comp (toL (sMinus m)))

private lemma cgSinglet_spec {m : ℕ} (hm5 : 5 ≤ m) (hodd : m % 2 = 1) :
    (∀ v ∈ dfs m 1 1, cgSinglet m v ∈ dfs (m + 1) 0 0) ∧
    (∀ v ∈ dfs m 1 1, ∀ w ∈ dfs m 1 1, inner ℂ (cgSinglet m v) (cgSinglet m w) = inner ℂ v w) ∧
    (∀ u ∈ dfs (m + 1) 0 0, ∃ v ∈ dfs m 1 1, cgSinglet m v = u) := by
  let V := dfs m 1 1
  let U := dfs (m + 1) 0 0
  let Φ := cgSinglet m
  have hJ1 : LegalJ m 1 := ⟨by omega, by omega⟩
  have hJ0 : LegalJ (m + 1) 0 := ⟨by omega, by omega⟩
  have hΦ_mem : ∀ v ∈ V, Φ v ∈ U := by
    intro v hv
    have hv_sz : toL (sz m) v = (1 / 2 : ℂ) • v := by
      have h := mem_szEigenspace_iff.mp hv.2; simpa using h
    have hv_sp : toL (sPlus m) v = 0 := sPlus_eq_zero_of_dfs_highest hv
    have hsm_sz : toL (sz m) (toL (sMinus m) v) = (-1 / 2 : ℂ) • toL (sMinus m) v := by
      have h := mem_szEigenspace_iff.mp (sMinus_mem_dfs hv).2
      have h1 : (((1 : ℤ) - 2 : ℤ) : ℂ) / 2 = (-1 / 2 : ℂ) := by norm_num
      rwa [h1] at h
    have hsp_sm : toL (sPlus m) (toL (sMinus m) v) = v := by
      rw [← toL_mul, sPlus_mul_sMinus, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
        mem_casimirEigenspace_iff.mp hv.1]
      have hsz2 : toL (sz m ^ 2) v = ((1 / 2 : ℂ) * (1 / 2 : ℂ)) • v := by
        rw [sq, toL_mul, hv_sz, map_smul, hv_sz, smul_smul]
      rw [hsz2, hv_sz, ← sub_smul, ← add_smul]
      have hc : ((1 : ℂ) / 2) * ((1 : ℂ) / 2 + 1) - (1 / 2) * (1 / 2) + (1 / 2) = 1 := by norm_num
      rw [Nat.cast_one, hc, one_smul]
    refine Submodule.smul_mem _ _ ?_
    refine mem_dfs_highest_of_sPlus_zero ?_ ?_
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, sPlus_embed_true, sPlus_embed_false,
        hv_sp, map_zero, zero_add, hsp_sm, sub_self]
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, sz_embed, hv_sz, hsm_sz, map_smul]
      simp only [↓reduceIte, Bool.false_eq_true, ← add_smul]
      have h1 : (1 / 2 : ℂ) + (-1 / 2 : ℂ) = 0 := by norm_num
      have h2' : (-1 / 2 : ℂ) + (1 / 2 : ℂ) = 0 := by norm_num
      rw [h1, h2', zero_smul, zero_smul, sub_self]; simp
  have hΦ_iso : ∀ v ∈ V, ∀ w ∈ V, inner ℂ (Φ v) (Φ w) = inner ℂ v w := by
    intro v hv w hw
    simp only [Φ, cgSinglet, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      inner_sub_left, inner_sub_right, inner_embed_same,
      inner_embed_ne (show true ≠ false by decide),
      inner_embed_ne (show false ≠ true by decide),
      sub_zero, zero_sub]
    have hsm : inner ℂ (toL (sMinus m) v) (toL (sMinus m) w) = inner ℂ v w := by
      rw [inner_sMinus_dfs hv hw]; norm_num
    rw [hsm]
    have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * 2 = 1 := by
      rw [← Complex.ofReal_mul]
      have hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      rw [hr]; push_cast; norm_num
    linear_combination inner ℂ v w * hsq
  have hdim_eq : Module.finrank ℂ V = Module.finrank ℂ U := by
    have h1 := (dfs_finrank m).1 1 hJ1 1 ⟨by simp, ⟨0, by ring⟩⟩
    have h2 := (dfs_finrank (m + 1)).1 0 hJ0 0 ⟨by simp, ⟨0, by ring⟩⟩
    have ha1 : (m + 1) / 2 + 1 = (m + 1 + 0) / 2 + 1 := by omega
    have hb : (m + 1 - 0) / 2 = (m - 1) / 2 + 1 := by omega
    have hm1 : 2 * ((m - 1) / 2 + 1) = m + 1 := by omega
    rw [ha1] at h1
    have h1' : Module.finrank ℂ V *
        (((m + 1 + 0) / 2 + 1).factorial * ((m + 1 - 0) / 2).factorial) =
        (0 + 1) * (m + 1).factorial := by
      rw [hb, Nat.factorial_succ]
      calc Module.finrank ℂ V *
            (((m + 1 + 0) / 2 + 1).factorial * (((m - 1) / 2 + 1) * ((m - 1) / 2).factorial))
          = (Module.finrank ℂ V *
              (((m + 1 + 0) / 2 + 1).factorial * ((m - 1) / 2).factorial)) *
              ((m - 1) / 2 + 1) := by ring
        _ = ((1 + 1) * m.factorial) * ((m - 1) / 2 + 1) := by rw [h1]
        _ = (2 * ((m - 1) / 2 + 1)) * m.factorial := by ring
        _ = (m + 1) * m.factorial := by rw [hm1]
        _ = (0 + 1) * (m + 1).factorial := by rw [Nat.factorial_succ, zero_add, one_mul]
    have hpos : 0 < ((m + 1 + 0) / 2 + 1).factorial * ((m + 1 - 0) / 2).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_right hpos (h1'.trans h2.symm)
  have hΦ_surj : ∀ u ∈ U, ∃ v ∈ V, Φ v = u := by
    let f : V →ₗ[ℂ] U := LinearMap.codRestrict U (Φ.comp V.subtype) (fun x => hΦ_mem x.1 x.2)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have h0 : Φ (x.1 - y.1) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have hi := hΦ_iso _ (V.sub_mem x.2 y.2) _ (V.sub_mem x.2 y.2)
      rw [h0, inner_zero_left] at hi
      exact Subtype.ext (sub_eq_zero.mp (inner_self_eq_zero.mp hi.symm))
    have hrange : LinearMap.range f = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [LinearMap.finrank_range_of_inj hf_inj, hdim_eq]
    intro u hu
    have hmem : (⟨u, hu⟩ : U) ∈ LinearMap.range f := by rw [hrange]; trivial
    rcases hmem with ⟨⟨v, hv⟩, hfv⟩
    exact ⟨v, hv, congrArg Subtype.val hfv⟩
  exact ⟨hΦ_mem, hΦ_iso, hΦ_surj⟩

private lemma cgSinglet_lift {m : ℕ} (hm5 : 5 ≤ m) (hodd : m % 2 = 1)
    (hind : SectorUniversal m) {A : Mat (m + 1)} (hA : IsSuOn (dfs (m + 1) 0 0) A) :
    ∃ M ∈ sectorSet m 1, ∀ u ∈ dfs (m + 1) 0 0, toL (lift M) u = toL A u := by
  let V := dfs m 1 1
  let U := dfs (m + 1) 0 0
  let Φ := cgSinglet m
  obtain ⟨hΦ_mem, hΦ_iso, hΦ_surj⟩ := cgSinglet_spec hm5 hodd
  have hJ1 : LegalJ m 1 := ⟨by omega, by omega⟩
  let e := stdOrthonormalBasis ℂ V
  let ev : Fin (Module.finrank ℂ V) → Vec m := fun k => (e k : Vec m)
  let eu : Fin (Module.finrank ℂ V) → Vec (m + 1) := fun k => Φ (ev k)
  have hev_mem : ∀ k, ev k ∈ V := fun k => (e k).2
  have hv_exp : ∀ v ∈ V, v = ∑ k, inner ℂ (ev k) v • ev k := fun v hv => by
    have h2 := congrArg (Subtype.val : V → Vec m) (e.sum_repr ⟨v, hv⟩)
    simpa [ev, OrthonormalBasis.repr_apply_apply] using h2.symm
  have hu_exp : ∀ u ∈ U, u = ∑ k, inner ℂ (eu k) u • eu k := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := hΦ_surj u hu
    conv_lhs => rw [hv_exp v hv]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hΦ_iso _ (hev_mem k) v hv]
  let Am : Mat m := ∑ k, ∑ l, inner ℂ (eu k) (toL A (eu l)) • rankOne (ev k) (ev l)
  have hAm_apply : ∀ ψ, toL Am ψ =
      ∑ k, ∑ l, (inner ℂ (eu k) (toL A (eu l)) * inner ℂ (ev l) ψ) • ev k := fun ψ => by
    simp only [Am, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, smul_smul]
  have hAm_int : ∀ v ∈ V, toL A (Φ v) = Φ (toL Am v) := by
    intro v hv
    rw [hAm_apply, map_sum, hu_exp _ (hA.2.1 _ (hΦ_mem v hv))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    have hterm : ∀ l, Φ ((inner ℂ (eu k) (toL A (eu l)) * inner ℂ (ev l) v) • ev k) =
        (inner ℂ (eu k) (toL A (eu l)) * inner ℂ (ev l) v) • eu k := fun l => map_smul Φ _ _
    simp_rw [hterm, ← Finset.sum_smul]; congr 1
    conv_lhs => rw [hv_exp v hv]; rw [map_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, inner_smul_right, mul_comm]
  have hAm_maps : ∀ ψ ∈ V, toL Am ψ ∈ V := fun ψ _ => by
    rw [hAm_apply]; exact V.sum_mem fun k _ => V.sum_mem fun l _ => V.smul_mem _ (hev_mem k)
  have hAm_orth : ∀ ψ ∈ Vᗮ, toL Am ψ = 0 := fun ψ hψ => by
    rw [mem_orthogonal] at hψ; rw [hAm_apply]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
      rw [hψ (ev l) (hev_mem l), mul_zero, zero_smul]
  have hAm_su : IsSuOn V Am := by
    refine ⟨?_, hAm_maps, hAm_orth, ?_⟩
    · change Amᴴ = Am
      simp only [Am, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, rankOne_conjTranspose]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      congr 1; rw [← inner_conj_symm, toL_hermitian_inner hA.1, Complex.star_def, starRingEnd_self_apply]
    · have hAm_eq : restrictMat V Am = Am := by
        apply Matrix.toEuclideanLin.injective; ext ψ : 1
        have hmem : ψ ∈ V ⊔ Vᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
        rw [mem_sup] at hmem; rcases hmem with ⟨v, hv, w, hw, rfl⟩
        rw [map_add, map_add, restrictMat_apply_mem hAm_maps hv, restrictMat_apply_orth Am hw, hAm_orth w hw]
      have hA_eq : restrictMat U A = A := by
        apply Matrix.toEuclideanLin.injective; ext ψ : 1
        have hmem : ψ ∈ U ⊔ Uᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
        rw [mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
        rw [map_add, map_add, restrictMat_apply_mem hA.2.1 hu, restrictMat_apply_orth A hw, hA.2.2.1 w hw]
      rw [← hAm_eq, ← restrictMat_trace_of_iso Φ hΦ_mem hΦ_iso hΦ_surj hAm_maps hA.2.1 hAm_int,
        hA_eq, hA.2.2.2]
  obtain ⟨M, hM_mem, hM_eq⟩ := hind 1 hJ1 1 ⟨by simp, ⟨0, by ring⟩⟩ Am hAm_su
  refine ⟨M, hM_mem, fun u hu => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hΦ_surj u hu
  have hint : toL (lift M) (Φ v) = Φ (toL M v) := by
    simp only [Φ, cgSinglet, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      map_smul, map_sub, lift_embed]
    congr 2; rw [← toL_mul, ← toL_mul, (commute_sMinus_of_mem_exchangeLie hM_mem.2.1).eq]
  rw [hint, hM_eq v hv, ← hAm_int v hv]

private lemma reachesSu_zero {m : ℕ} (hm5 : 5 ≤ m) (hodd : m % 2 = 1)
    (hind : SectorUniversal m) (h2 : ReachesSu (m + 1) 2 2) :
    ReachesSu (m + 1) 0 0 := by
  let U := dfs (m + 1) 0 0
  have hJ0 : LegalJ (m + 1) 0 := ⟨by omega, by omega⟩
  have hJ2 : LegalJ (m + 1) 2 := ⟨by omega, by omega⟩
  intro A hA
  obtain ⟨M, hM_mem, hL_U⟩ := cgSinglet_lift hm5 hodd hind hA
  let L := lift M
  have hL_herm : L.IsHermitian := lift_isHermitian hM_mem.1
  have hL_lie : I • L ∈ exchangeLie (m + 1) := lift_mem_exchangeLie hM_mem.2.1
  have hL_tr : L.trace = 0 := by rw [lift_trace, hM_mem.2.2.2, mul_zero]
  -- Show restrictMat (dfs (m+1) 2 2) L is traceless
  let D2 := dfs (m + 1) 2 2
  let A2 := restrictMat D2 L
  have hL_D2 : ∀ ψ ∈ D2, toL L ψ ∈ D2 := fun ψ hψ => mapsTo_dfs_of_mem_exchangeLie hL_lie hψ
  have hL_split : L = restrictMat (spinSector (m + 1) 0) L + restrictMat (spinSector (m + 1) 2) L := by
    apply Matrix.toEuclideanLin.injective; ext ψ : 1
    have hker : (⊤ : Submodule ℂ (Vec (m + 1))) ≤
        LinearMap.ker (toL L - toL (restrictMat (spinSector (m + 1) 0) L +
          restrictMat (spinSector (m + 1) 2) L)) := by
      rw [← (dfs_finrank (m + 1)).2.2.1, iSup_le_iff]; intro j'; rw [iSup_le_iff]; intro hj'
      intro v hv
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, map_add, LinearMap.add_apply, sub_eq_zero]
      by_cases h0 : j' = 0
      · subst h0
        have hv_orth : v ∈ (spinSector (m + 1) 2)ᗮ := by
          rw [mem_orthogonal]; intro u hu
          exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) 2 0 (by omega))) u hu v hv
        rw [restrictMat_apply_mem (fun x hx => mapsTo_spinSector_of_commute
            (commute_partialCasimir_of_mem_exchangeLie hL_lie) hx) hv,
          restrictMat_apply_orth L hv_orth, add_zero]
      · by_cases h2' : j' = 2
        · subst h2'
          have hv_orth : v ∈ (spinSector (m + 1) 0)ᗮ := by
            rw [mem_orthogonal]; intro u hu
            exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) 0 2 (by omega))) u hu v hv
          rw [restrictMat_apply_orth L hv_orth, zero_add,
            restrictMat_apply_mem (fun x hx => mapsTo_spinSector_of_commute
              (commute_partialCasimir_of_mem_exchangeLie hL_lie) hx) hv]
        · have hv0 : toL L v = 0 := lift_vanish_other_spinSector (by omega) hj' hM_mem
            (by omega) (by omega) hv
          have hv_o0 : v ∈ (spinSector (m + 1) 0)ᗮ := by
            rw [mem_orthogonal]; intro u hu
            exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) 0 j' (by omega))) u hu v hv
          have hv_o2 : v ∈ (spinSector (m + 1) 2)ᗮ := by
            rw [mem_orthogonal]; intro u hu
            exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) 2 j' (by omega))) u hu v hv
          rw [hv0, restrictMat_apply_orth L hv_o0, restrictMat_apply_orth L hv_o2, add_zero]
    have h0 := @hker ψ trivial
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h0; exact h0
  have htr0 : (restrictMat (dfs (m + 1) 0 0) L).trace = 0 := by
    have hEq : restrictMat U L = A := by
      apply Matrix.toEuclideanLin.injective; ext ψ : 1
      have hmem : ψ ∈ U ⊔ Uᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      rw [mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
      rw [map_add, map_add, restrictMat_apply_mem (fun x hx => mapsTo_dfs_of_mem_exchangeLie hL_lie hx) hu,
        restrictMat_apply_orth L hw, hA.2.2.1 w hw, hL_U u hu]
    rw [hEq, hA.2.2.2]
  have hA2_tr : A2.trace = 0 := by
    have htr_sum : (0 : ℂ) = ((0 + 1 : ℕ) : ℂ) * (restrictMat (dfs (m + 1) 0 0) L).trace +
        ((2 + 1 : ℕ) : ℂ) * A2.trace := by
      conv_lhs => rw [← hL_tr, hL_split]
      rw [Matrix.trace_add,
        restrictMat_spinSector_trace hJ0 hL_lie, restrictMat_spinSector_trace hJ2 hL_lie]
      rfl
    rw [htr0, mul_zero, zero_add] at htr_sum
    exact (mul_eq_zero.mp htr_sum.symm).resolve_left (by norm_num)
  have hA2_su : IsSuOn D2 A2 :=
    ⟨restrictMat_isHermitian D2 hL_herm,
      fun ψ hψ => by rw [restrictMat_apply_mem hL_D2 hψ]; exact hL_D2 ψ hψ,
      fun ψ hψ => restrictMat_apply_orth L hψ, hA2_tr⟩
  obtain ⟨Y, hY_mem, hY_eq⟩ := h2 A2 hA2_su
  have hLY_spin2 : ∀ v ∈ spinSector (m + 1) 2, toL L v = toL Y v :=
    eq_on_spinSector_of_eq_on_highest hJ2 hL_lie hY_mem.2.1 (fun v hv => by
      rw [hY_eq v hv, restrictMat_apply_mem hL_D2 hv])
  refine ⟨L - Y, ⟨hL_herm.sub hY_mem.1, ?_, ?_, ?_⟩, fun ψ hψ => ?_⟩
  · rw [smul_sub]; exact (exchangeLie (m + 1)).sub_mem hL_lie hY_mem.2.1
  · intro ψ hψ
    have hker : (spinSector (m + 1) 0)ᗮ ≤ LinearMap.ker (toL (L - Y)) := by
      have hsup : (spinSector (m + 1) 0)ᗮ ≤
          ⨆ (j' : ℕ) (_ : LegalJ (m + 1) j' ∧ j' ≠ 0), spinSector (m + 1) j' := by
        intro w hw
        have hmem : w ∈ (⨆ (j' : ℕ) (_ : LegalJ (m + 1) j'), spinSector (m + 1) j') := by
          rw [(dfs_finrank (m + 1)).2.2.1]; trivial
        let S_nz := ⨆ (j' : ℕ) (_ : LegalJ (m + 1) j' ∧ j' ≠ 0), spinSector (m + 1) j'
        have htop : spinSector (m + 1) 0 ⊔ S_nz = ⊤ := by
          rw [← (dfs_finrank (m + 1)).2.2.1]
          apply le_antisymm
          · refine sup_le (le_iSup₂_of_le 0 hJ0 le_rfl) ?_
            rw [iSup_le_iff]; intro j'; rw [iSup_le_iff]; rintro ⟨hj', _⟩
            exact le_iSup₂_of_le j' hj' le_rfl
          · rw [iSup_le_iff]; intro j'; rw [iSup_le_iff]; intro hj'
            by_cases h0 : j' = 0
            · subst h0; exact le_sup_left
            · exact le_trans (le_iSup₂_of_le j' ⟨hj', h0⟩ le_rfl) le_sup_right
        have hmem2 : w ∈ spinSector (m + 1) 0 ⊔ S_nz := by rw [htop]; trivial
        rw [mem_sup] at hmem2; rcases hmem2 with ⟨s0, hs0, snz, hsnz, rfl⟩
        have hsnz_orth : snz ∈ (spinSector (m + 1) 0)ᗮ := by
          have hle : S_nz ≤ (spinSector (m + 1) 0)ᗮ := by
            rw [iSup_le_iff]; intro j'; rw [iSup_le_iff]; rintro ⟨_, hne⟩
            intro v hv; rw [mem_orthogonal]; intro u hu
            exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) 0 j' (Ne.symm hne))) u hu v hv
          exact hle hsnz
        have hs0_orth : s0 ∈ (spinSector (m + 1) 0)ᗮ := by
          have : s0 = (s0 + snz) - snz := by abel
          rw [this]; exact (spinSector (m + 1) 0)ᗮ.sub_mem hw hsnz_orth
        rw [mem_orthogonal] at hs0_orth
        have hs0_zero : s0 = 0 := inner_self_eq_zero.mp (hs0_orth s0 hs0)
        simpa [hs0_zero] using hsnz
      refine le_trans hsup ?_
      rw [iSup_le_iff]; intro j'; rw [iSup_le_iff]; rintro ⟨hj', hne0⟩
      intro v hv
      simp only [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
      by_cases h2' : j' = 2
      · subst h2'; exact hLY_spin2 v hv
      · have hLv : toL L v = 0 := lift_vanish_other_spinSector (by omega) hj' hM_mem
          (by omega) (by omega) hv
        have hYv : toL Y v = 0 := hY_mem.2.2.1 v (by
          rw [mem_orthogonal]; intro u hu
          exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) 2 j' (Ne.symm h2'))) u hu v hv)
        rw [hLv, hYv]
    exact hker hψ
  · rw [Matrix.trace_sub, hL_tr, hY_mem.2.2.2, sub_self]
  · have hYψ : toL Y ψ = 0 := hY_mem.2.2.1 ψ (by
      rw [mem_orthogonal]; intro u hu
      exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) 2 0 (by omega))) u hu ψ hψ.1)
    rw [map_sub, LinearMap.sub_apply, hL_U ψ hψ, hYψ, sub_zero]

/-! ### Part 7: Inductive step and full `SectorUniversal n` for `n ≥ 2` -/

private lemma sectorUniversal_step (n : ℕ) (hn : 5 ≤ n) (hind : SectorUniversal (n - 1)) :
    SectorUniversal n := by
  have hmid : ∀ j2 : ℕ, LegalJ n j2 → 1 ≤ j2 → j2 + 2 < n →
      ∀ m2 : ℤ, LegalM j2 m2 → ReachesSu n j2 m2 := by
    intro j2 hJ hj1 hjtop m2 hm
    have hj_eq : j2 - 1 + 1 = j2 := by omega
    rw [← hj_eq] at hJ hm ⊢
    exact reachesSu_middle hn (by omega) hJ hind hm
  intro j2 hJ m2 hm
  have hjle := hJ.1; have hjmod := hJ.2
  by_cases htop : j2 = n
  · rw [htop] at hm ⊢; exact reachesSu_of_finrank_eq_one (dfs_finrank_top n m2 hm)
  · by_cases htop2 : j2 = n - 2
    · subst htop2
      have hbelow : ∀ m' : ℤ, LegalM (n - 4) m' → ReachesSu n (n - 4) m' :=
        hmid (n - 4) ⟨by omega, by omega⟩ (by omega) (by omega)
      exact (special_top_sector n hn hind hbelow).2 m2 hm
    · by_cases hz : j2 = 0
      · subst hz
        have hm0 : m2 = 0 := by have := abs_le.mp hm.1; omega
        subst hm0
        cases n with
        | zero => omega
        | succ m =>
          have hm5 : 5 ≤ m := by omega
          have hodd : m % 2 = 1 := by omega
          have h2 : ReachesSu (m + 1) 2 2 :=
            hmid 2 ⟨by omega, by omega⟩ (by omega) (by omega) 2 ⟨by simp, ⟨0, by ring⟩⟩
          exact reachesSu_zero hm5 hodd (by simpa using hind) h2
      · exact hmid j2 hJ (by omega) (by omega) m2 hm

private lemma sectorUniversal_all (n : ℕ) (hn : 2 ≤ n) : SectorUniversal n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h2 : k + 1 = 2
    · rw [h2]; exact sectorUniversal_two
    · by_cases h3 : k + 1 = 3
      · rw [h3]; exact base_three.1
      · by_cases h4 : k + 1 = 4
        · rw [h4]; exact base_four.2.2.2
        · exact sectorUniversal_step (k + 1) (by omega) (by simpa using ih (by omega))

end Theorem5Aux

open Theorem5Aux

theorem solution (n : ℕ) (hn : 2 ≤ n) (j2 : ℕ) (hJ : LegalJ n j2) (m2 : ℤ)
    (hm : LegalM j2 m2) :
    (∀ A : Matrix (Qubits n) (Qubits n) ℂ, IsSuOn (dfs n j2 m2) A →
      ∃ X ∈ sectorSet n j2, ∀ ψ ∈ dfs n j2 m2,
        Matrix.toEuclideanLin X ψ = Matrix.toEuclideanLin A ψ) ∧
    (∀ X ∈ sectorSet n j2, ∃ A : Matrix (Qubits n) (Qubits n) ℂ, IsSuOn (dfs n j2 m2) A ∧
      ∀ ψ ∈ dfs n j2 m2, Matrix.toEuclideanLin X ψ = Matrix.toEuclideanLin A ψ) :=
  ⟨sectorUniversal_all n hn j2 hJ m2 hm, theorem_5_converse n j2 hJ m2 hm⟩
