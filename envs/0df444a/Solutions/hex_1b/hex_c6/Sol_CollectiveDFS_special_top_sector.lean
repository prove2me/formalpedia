-- Prove2me | solution 1 for CollectiveDFS.special_top_sector
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T03:55:49.374602+00:00
-- url     : https://prove2.me/submissions/8073430f-6eec-45fd-bd1e-0b38f98978e1

import Mathlib
import Definitions.hex_68.hex_6d.Def_CollectiveDFS_SectorUniversal
import Theorems.hex_9b.hex_29.Thm_CollectiveDFS_exchange_commute_collective
import Theorems.hex_ca.hex_08.Thm_CollectiveDFS_dfs_finrank
import Theorems.hex_a0.hex_fc.Thm_CollectiveDFS_path_basis
import Theorems.hex_c2.hex_f8.Thm_CollectiveDFS_exchange_last_two
import Theorems.hex_09.hex_a3.Thm_CollectiveDFS_enlarging_lemma

attribute [local instance 100] LieRing.ofAssociativeRing

open QAlgorithms CollectiveDFS
open scoped Matrix

local notation "toL" => Matrix.toEuclideanLin
local notation "CE" => casimirEigenspace
local notation "pCas" => partialCasimir
local notation "pS" => partialS
open Submodule (mem_orthogonal mem_sup isOrtho_iff_inner_eq)
open Complex (I)
open Matrix (conjTranspose_apply of_apply)
open Module (finrank)

private abbrev ESp (ι : Type*) := EuclideanSpace ℂ ι
private abbrev Vec (n : ℕ) := ESp (Qubits n)
private abbrev Mat (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

namespace SpecialTopSectorAux

/-! ### Part 1: Basic matrix, Hermitian, `rankOne`, and `sectorSet` helpers -/

private lemma toL_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ESp ι) :
    toL (1 : Matrix ι ι ℂ) v = v := by
  ext x; simp

private lemma toL_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : ESp ι) :
    toL (A * B) ψ = toL A (toL B ψ) := by
  ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : ESp ι) :
    inner ℂ (toL A u) v = inner ℂ u (toL Aᴴ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Pi.star_apply, Matrix.mulVec, conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma toL_herm_in {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u v : ESp ι) :
    inner ℂ (toL A u) v = inner ℂ u (toL A v) := by
  rw [inner_toEuclideanLin_left, hA.eq]

private noncomputable def rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ESp ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y => u x * star (v y)

private lemma rankOne_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v ψ : ESp ι) :
    toL (rankOne u v) ψ = inner ℂ v ψ • u := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOne, of_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma rankOne_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ESp ι) : (rankOne u v)ᴴ = rankOne v u := by
  ext x y; simp [rankOne, conjTranspose_apply, mul_comm]

private lemma rankOne_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ESp ι) : (rankOne u v).trace = inner ℂ v u := by
  simp only [Matrix.trace, Matrix.diag, rankOne, of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

private lemma exchange_isHermitian {n : ℕ} (a b : Fin n) : (exchange a b).IsHermitian := by
  change (exchange a b)ᴴ = exchange a b
  ext x y
  simp only [conjTranspose_apply, exchange, of_apply]
  have hiff : (y = x ∘ Equiv.swap a b) ↔ (x = y ∘ Equiv.swap a b) := by
    constructor <;> intro h <;> subst h <;> ext i <;> simp
  by_cases h : x = y ∘ Equiv.swap a b
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, star_zero]

private lemma exchange_mem_exchangeLie {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    I • exchange a b ∈ exchangeLie n :=
  LieSubalgebra.subset_lieSpan ⟨a, b, hab, rfl⟩

private lemma i_comm_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (I • (A * B - B * A)).IsHermitian := by
  change (I • (A * B - B * A))ᴴ = I • (A * B - B * A)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq]
  have hI : star I = -I := by simp
  rw [hI, neg_smul, ← smul_neg, neg_sub]

private lemma i_comm_mem_exchangeLie {n : ℕ} {A B : Mat n}
    (hA : I • A ∈ exchangeLie n) (hB : I • B ∈ exchangeLie n) :
    I • (I • (A * B - B * A)) ∈ exchangeLie n := by
  have hbr : ⁅I • A, I • B⁆ ∈ exchangeLie n :=
    (exchangeLie n).lie_mem hA hB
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
  refine ⟨hA.1.add hB.1, ?_, ?_, ?_⟩
  · rw [smul_add]; exact (exchangeLie n).add_mem hA.2.1 hB.2.1
  · intro ψ hψ; simp [hA.2.2.1 ψ hψ, hB.2.2.1 ψ hψ]
  · rw [Matrix.trace_add, hA.2.2.2, hB.2.2.2, add_zero]

private lemma sectorSet_real_smul {n j2 : ℕ} (r : ℝ) {A : Mat n}
    (hA : A ∈ sectorSet n j2) :
    ((r : ℂ) • A) ∈ sectorSet n j2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1.eq]
  · have heq : I • ((r : ℂ) • A) = r • (I • A) := by
      rw [smul_smul, mul_comm, ← smul_smul, Complex.coe_smul]
    rw [heq]; exact (exchangeLie n).smul_mem r hA.2.1
  · intro ψ hψ; rw [map_smul, LinearMap.smul_apply, hA.2.2.1 ψ hψ, smul_zero]
  · rw [Matrix.trace_smul, hA.2.2.2, smul_zero]

private lemma sectorSet_sub {n j2 : ℕ} {A B : Mat n}
    (hA : A ∈ sectorSet n j2) (hB : B ∈ sectorSet n j2) :
    A - B ∈ sectorSet n j2 := by
  rw [sub_eq_add_neg]
  have hneg : -B = ((-1 : ℝ) : ℂ) • B := by simp
  rw [hneg]; exact sectorSet_add hA (sectorSet_real_smul (-1 : ℝ) hB)

private lemma comm_pS {n : ℕ}
    {M : Mat n} (hM : I • M ∈ exchangeLie n) (α : Fin 3) :
    Commute M (pS n n α) := by
  have hc := (exchange_commute_collective n).2.2.2 (I • M) hM α
  change (I • M) * pS n n α = pS n n α * (I • M) at hc
  rw [smul_mul_assoc, mul_smul_comm] at hc
  exact smul_right_injective _ Complex.I_ne_zero hc

private lemma comm_pCas {n : ℕ}
    {M : Mat n} (hM : I • M ∈ exchangeLie n) :
    Commute M (pCas n n) := by
  unfold partialCasimir
  refine Commute.sum_right _ _ _ fun α _ => ?_
  exact ((comm_pS hM α).smul_right (1 / 2 : ℂ)).pow_right 2

private lemma maps_spin {n j2 : ℕ} {A : Mat n}
    (hc : Commute A (pCas n n)) {ψ : Vec n}
    (hψ : ψ ∈ spinSector n j2) :
    toL A ψ ∈ spinSector n j2 := by
  simp only [spinSector, casimirEigenspace, LinearMap.mem_ker, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, toL_one, sub_eq_zero] at hψ ⊢
  rw [← toL_mul, ← hc.eq, toL_mul, hψ, map_smul]

private lemma mapsTo_orth_of_hermitian_mapsTo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {U : Submodule ℂ (ESp ι)}
    (hU : ∀ ψ ∈ U, toL A ψ ∈ U) {φ : ESp ι} (hφ : φ ∈ Uᗮ) :
    toL A φ ∈ Uᗮ := by
  rw [mem_orthogonal] at hφ ⊢
  intro u hu
  rw [← toL_herm_in hA]
  exact hφ (toL A u) (hU u hu)

private lemma sectorSet_i_comm_right {n j2 : ℕ} {A B : Mat n}
    (hA : A ∈ sectorSet n j2) (hBherm : B.IsHermitian)
    (hBlie : I • B ∈ exchangeLie n) :
    I • (A * B - B * A) ∈ sectorSet n j2 := by
  refine ⟨i_comm_isHermitian hA.1 hBherm, i_comm_mem_exchangeLie hA.2.1 hBlie, ?_,
    i_comm_trace A B⟩
  intro ψ hψ
  have hBorth : toL B ψ ∈ (spinSector n j2)ᗮ :=
    mapsTo_orth_of_hermitian_mapsTo hBherm
      (fun u hu => maps_spin (comm_pCas hBlie) hu)
      hψ
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    toL_mul, hA.2.2.1 ψ hψ, hA.2.2.1 _ hBorth, map_zero, sub_self, smul_zero]

private lemma sectorSet_i_comm_left {n j2 : ℕ} {A B : Mat n}
    (hAherm : A.IsHermitian) (hAlie : I • A ∈ exchangeLie n)
    (hB : B ∈ sectorSet n j2) :
    I • (A * B - B * A) ∈ sectorSet n j2 := by
  have heq : I • (A * B - B * A) = ((-1 : ℝ) : ℂ) • (I • (B * A - A * B)) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, smul_sub]; abel
  rw [heq]
  exact sectorSet_real_smul (-1 : ℝ) (sectorSet_i_comm_right hB hAherm hAlie)

/-! ### Part 2: `su(2)` ladder algebra, `lift`, `embed`, `phiB`, `phiT` -/

private lemma pauli_isHermitian (α : Fin 3) : (pauli α).IsHermitian := by
  fin_cases α <;>
  · ext a b; cases a <;> cases b <;>
      simp [conjTranspose_apply, pauli, pauliX, pauliY, pauliZ]

private lemma onWire_isHermitian {n : ℕ} (i : Fin n) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (onWire i A).IsHermitian := by
  ext x y
  simp only [conjTranspose_apply, onWire, of_apply]
  have hiff : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [if_pos (hiff.mpr h), if_pos h]
    simpa [conjTranspose_apply] using congrFun (congrFun hA (x i)) (y i)
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

private lemma partialS_isHermitian (n k : ℕ) (α : Fin 3) :
    (pS n k α).IsHermitian := by
  unfold partialS
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => onWire_isHermitian i (pauli_isHermitian α)

private lemma partialCasimir_isHermitian (n k : ℕ) : (pCas n k).IsHermitian := by
  unfold partialCasimir
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, partialS_isHermitian n k α]

private lemma onWire_mul_same {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire i B = onWire i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, onWire, of_apply]
  by_cases hxy : ∀ k, k ≠ i → x k = y k
  · rw [if_pos hxy]
    have hsplit : ∀ z : Qubits n,
        (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
          (if ∀ k, k ≠ i → z k = y k then B (z i) (y i) else 0) =
        if z = Function.update x i (z i) then A (x i) (z i) * B (z i) (y i) else 0 := by
      intro z
      have hiff : (∀ k, k ≠ i → x k = z k) ↔ z = Function.update x i (z i) := by
        constructor
        · intro h; ext k
          by_cases hk : k = i
          · subst hk; simp
          · simp [Function.update_of_ne hk, (h k hk).symm]
        · intro h k hk
          have := congrFun h k
          simpa [Function.update_of_ne hk] using this.symm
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
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ k, k ≠ i → x k = z k
    · have h2 : ¬ ∀ k, k ≠ i → z k = y k := fun h2 =>
        hxy (fun k hk => (h1 k hk).trans (h2 k hk))
      simp [h2]
    · simp [h1]

private lemma onWire_mul_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire j B =
      Matrix.of fun x y =>
        if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
  ext x y; simp only [Matrix.mul_apply, onWire, of_apply]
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
  · rw [if_neg hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ k, k ≠ i → x k = z k
    · have hzy : ¬ ∀ k, k ≠ j → z k = y k := fun h =>
        hxy (fun k hki hkj => (hxz k hki).trans (h k hkj))
      simp [hzy]
    · simp [hxz]

private lemma onWire_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    Commute (onWire i A) (onWire j B) := by
  unfold Commute SemiconjBy
  rw [onWire_mul_ne hij, onWire_mul_ne hij.symm]
  ext x y; simp only [of_apply]
  have hiff : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    ⟨fun h k h1 h2 => h k h2 h1, fun h k h1 h2 => h k h2 h1⟩
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma onWire_smul {n : ℕ} (i : Fin n) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    onWire i (c • A) = c • onWire i A := by
  ext x y; simp only [onWire, of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma onWire_sub {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i (A - B) = onWire i A - onWire i B := by
  ext x y; simp only [onWire, of_apply, Matrix.sub_apply]; split_ifs <;> simp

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

private lemma partialS_comm_gen (n k : ℕ) (α β γ : Fin 3)
    (hcomm : pauli α * pauli β - pauli β * pauli α = (2 * I) • pauli γ) :
    pS n k α * pS n k β - pS n k β * pS n k α =
      (2 * I) • pS n k γ := by
  unfold partialS
  set S := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => onWire i (pauli β) * onWire j (pauli α))]
  rw [← Finset.sum_sub_distrib]
  have hinner : ∀ i ∈ S,
      (∑ j ∈ S, onWire i (pauli α) * onWire j (pauli β)) -
      (∑ j ∈ S, onWire j (pauli β) * onWire i (pauli α)) =
      (2 * I) • onWire i (pauli γ) := by
    intro i hi
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [onWire_mul_same, onWire_mul_same, ← onWire_sub, hcomm, onWire_smul]
    · intro j _ hji
      rw [(onWire_commute_of_ne (Ne.symm hji) (pauli α) (pauli β)).eq, sub_self]
    · intro h; exact absurd hi h
  rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum]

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

private lemma partialCasimir_commute_partialS_same (n k : ℕ) (α : Fin 3) :
    Commute (pCas n k) (pS n k α) := by
  have hC : pCas n k =
      (1 / 4 : ℂ) • (pS n k 0 ^ 2 + pS n k 1 ^ 2 + pS n k 2 ^ 2) := by
    unfold partialCasimir; rw [Fin.sum_univ_three]
    simp only [sq, smul_mul_smul_comm, ← smul_add]; congr 1; norm_num
  rw [hC]; refine Commute.smul_left ?_ (1 / 4 : ℂ)
  fin_cases α
  · exact casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 0 1 2 pauli_comm_01)
      (partialS_comm_gen n k 2 0 1 pauli_comm_20)
  · have h := casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 1 2 0 pauli_comm_12)
      (partialS_comm_gen n k 0 1 2 pauli_comm_01)
    have heq : pS n k 0 ^ 2 + pS n k 1 ^ 2 + pS n k 2 ^ 2 =
        pS n k 1 ^ 2 + pS n k 2 ^ 2 + pS n k 0 ^ 2 := by abel
    rwa [heq]
  · have h := casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 2 0 1 pauli_comm_20)
      (partialS_comm_gen n k 1 2 0 pauli_comm_12)
    have heq : pS n k 0 ^ 2 + pS n k 1 ^ 2 + pS n k 2 ^ 2 =
        pS n k 2 ^ 2 + pS n k 0 ^ 2 + pS n k 1 ^ 2 := by abel
    rwa [heq]

private lemma partialCasimir_commute_partialS_total (n k : ℕ) (α : Fin 3) :
    Commute (pCas n k) (pS n n α) := by
  have hsplit : pS n n α = pS n k α +
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < k), onWire i (pauli α) := by
    unfold partialS
    have hfilt : Finset.univ.filter (fun i : Fin n => (i : ℕ) < n) = Finset.univ := by
      ext i; simp
    rw [hfilt]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => (i : ℕ) < k) (fun i => onWire i (pauli α))).symm
  rw [hsplit]
  refine (partialCasimir_commute_partialS_same n k α).add_right ?_
  refine Commute.sum_right _ _ _ fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold partialCasimir
  refine Commute.sum_left _ _ _ fun β _ => ?_
  refine ((Commute.sum_left _ _ _ fun j hj => ?_).smul_left (1 / 2 : ℂ)).pow_left 2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hji : j ≠ i := fun h => hi (by subst h; exact hj)
  exact onWire_commute_of_ne hji (pauli β) (pauli α)

private noncomputable def sz (n : ℕ) : Mat n :=
  (1 / 2 : ℂ) • pS n n 2

private noncomputable def sPlus (n : ℕ) : Mat n :=
  (1 / 2 : ℂ) • (pS n n 0 + I • pS n n 1)

private noncomputable def sMinus (n : ℕ) : Mat n :=
  (1 / 2 : ℂ) • (pS n n 0 - I • pS n n 1)

private lemma sPlus_conjTranspose (n : ℕ) : (sPlus n)ᴴ = sMinus n := by
  unfold sPlus sMinus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    partialS_isHermitian n n 0, partialS_isHermitian n n 1]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hI : star I = -I := by simp
  rw [hhalf, hI, neg_smul, ← sub_eq_add_neg]

private lemma sMinus_conjTranspose (n : ℕ) : (sMinus n)ᴴ = sPlus n := by
  rw [← sPlus_conjTranspose, Matrix.conjTranspose_conjTranspose]

private lemma partialCasimir_commute_sMinus (n k : ℕ) :
    Commute (pCas n k) (sMinus n) := by
  unfold sMinus
  exact ((partialCasimir_commute_partialS_total n k 0).sub_right
    ((partialCasimir_commute_partialS_total n k 1).smul_right I)).smul_right (1 / 2 : ℂ)

private lemma comm_sM {n : ℕ}
    {M : Mat n} (hM : I • M ∈ exchangeLie n) :
    Commute M (sMinus n) := by
  unfold sMinus
  exact ((comm_pS hM 0).sub_right
    ((comm_pS hM 1).smul_right I)).smul_right (1 / 2 : ℂ)

private lemma sz_mul_sMinus (n : ℕ) : sz n * sMinus n = sMinus n * (sz n - 1) := by
  unfold sz sMinus
  set X := pS n n 0
  set Y := pS n n 1
  set Z := pS n n 2
  have hZX : Z * X - X * Z = (2 * I) • Y := partialS_comm_gen n n 2 0 1 pauli_comm_20
  have hZY : Z * Y - Y * Z = -(2 * I) • X := by
    have := congrArg Neg.neg (partialS_comm_gen n n 1 2 0 pauli_comm_12)
    simpa [sub_eq_add_neg, add_comm, neg_smul] using this
  have hcomm : Z * (X - I • Y) - (X - I • Y) * Z = (-2 : ℂ) • (X - I • Y) := by
    have hstep1 : Z * (X - I • Y) - (X - I • Y) * Z =
        (Z * X - X * Z) - I • (Z * Y - Y * Z) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    rw [hstep1, hZX, hZY, smul_smul, smul_sub, smul_smul]
    have h1 : I * -(2 * I) = 2 := by
      calc I * -(2 * I) = -2 * (I * I) := by ring
        _ = -2 * (-1) := by rw [Complex.I_mul_I]
        _ = 2 := by ring
    have h2 : (-2 : ℂ) * I = -(2 * I) := by ring
    rw [h1, h2, neg_smul, neg_smul]; abel
  have hscaled := congrArg ((1 / 4 : ℂ) • ·) hcomm
  have hlhs : (1 / 4 : ℂ) • (Z * (X - I • Y) - (X - I • Y) * Z) =
      (1 / 2 : ℂ) • Z * ((1 / 2 : ℂ) • (X - I • Y)) -
      (1 / 2 : ℂ) • (X - I • Y) * ((1 / 2 : ℂ) • Z) := by
    rw [smul_sub, smul_mul_smul_comm, smul_mul_smul_comm]; norm_num
  have hrhs : (1 / 4 : ℂ) • ((-2 : ℂ) • (X - I • Y)) =
      -((1 / 2 : ℂ) • (X - I • Y)) := by
    rw [smul_smul, ← neg_smul]; congr 1; norm_num
  rw [hlhs, hrhs] at hscaled
  rw [mul_sub, mul_one, sub_eq_iff_eq_add.mp hscaled]; abel

private lemma sPlus_mul_sMinus_sub (n : ℕ) :
    sPlus n * sMinus n - sMinus n * sPlus n = (2 : ℂ) • sz n := by
  unfold sPlus sMinus sz
  set X := pS n n 0
  set Y := pS n n 1
  set Z := pS n n 2
  have hXY : X * Y - Y * X = (2 * I) • Z := partialS_comm_gen n n 0 1 2 pauli_comm_01
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
  have h1 : (X + I • Y) * (X - I • Y) -
      (X - I • Y) * (X + I • Y) = (-2 * I) • (X * Y - Y * X) := by
    simp only [add_mul, mul_sub, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_add]
    have hc : (-2 * I : ℂ) = -(I + I) := by ring
    rw [hc, neg_smul, neg_smul, add_smul, add_smul]; abel
  rw [h1, hXY, smul_smul, smul_smul, smul_smul]
  congr 1
  calc (1 / 2 : ℂ) * (1 / 2) * (-2 * I) * (2 * I)
      = -(I * I) := by ring
    _ = -(-1) := by rw [Complex.I_mul_I]
    _ = 2 * (1 / 2) := by norm_num

private lemma sMinus_mul_sPlus (n : ℕ) :
    sMinus n * sPlus n = pCas n n - sz n ^ 2 - sz n := by
  unfold sMinus sPlus sz partialCasimir
  rw [Fin.sum_univ_three]
  set X := pS n n 0
  set Y := pS n n 1
  set Z := pS n n 2
  have hXY : X * Y - Y * X = (2 * I) • Z := partialS_comm_gen n n 0 1 2 pauli_comm_01
  have hI2 : I * I = -1 := Complex.I_mul_I
  have hexp : (X - I • Y) * (X + I • Y) =
      X ^ 2 + Y ^ 2 + I • (X * Y - Y * X) := by
    simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hI2, neg_smul, one_smul,
      sq, smul_sub]; abel
  rw [smul_mul_smul_comm, hexp, hXY, smul_smul]
  have hII : I * (2 * I) = -2 := by
    calc I * (2 * I) = 2 * (I * I) := by ring
      _ = 2 * (-1) := by rw [hI2]
      _ = -2 := by ring
  rw [hII]
  have hsq : ∀ A : Mat n, ((1 / 2 : ℂ) • A) ^ 2 = (1 / 4 : ℂ) • A ^ 2 := by
    intro A; rw [sq, sq, smul_mul_smul_comm]; norm_num
  rw [hsq X, hsq Y, hsq Z]
  have hq : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
  rw [hq, smul_add, smul_add, smul_smul]
  have h2 : (1 / 4 : ℂ) * (-2) = -(1 / 2) := by norm_num
  rw [h2, neg_smul]; abel

private lemma mem_CE {n k j2 : ℕ} {v : Vec n} :
    v ∈ CE n k j2 ↔
      toL (pCas n k) v =
        (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • v := by
  simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toL_one, sub_eq_zero]

private lemma mem_sz {n : ℕ} {m2 : ℤ} {v : Vec n} :
    v ∈ szEigenspace n m2 ↔
      toL (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [szEigenspace, sz, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toL_one, sub_eq_zero]

private lemma mem_pSp {n : ℕ} {p : Fin n → ℕ} {m2 : ℤ}
    {v : Vec n} :
    v ∈ pathSpace p m2 ↔
      (∀ k : Fin n, toL (pCas n ((k : ℕ) + 1)) v =
        (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • v) ∧
      toL (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [pathSpace, Submodule.mem_inf, Submodule.mem_iInf, mem_CE,
    mem_sz]

private lemma casimir_ortho (n k j2 j2' : ℕ) (hne : j2 ≠ j2') :
    CE n k j2 ⟂ CE n k j2' := by
  rw [isOrtho_iff_inner_eq]
  intro u hu v hv
  have h1 := toL_herm_in (partialCasimir_isHermitian n k) u v
  rw [mem_CE.mp hu, mem_CE.mp hv,
    inner_smul_left, inner_smul_right] at h1
  have hconj : starRingEnd ℂ (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) =
      ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) := by
    have hreal : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) =
        ((((j2 : ℝ) / 2) * ((j2 : ℝ) / 2 + 1) : ℝ) : ℂ) := by push_cast; rfl
    rw [hreal, Complex.conj_ofReal]
  rw [hconj] at h1
  have hmul : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) -
      ((j2' : ℂ) / 2) * ((j2' : ℂ) / 2 + 1)) * inner ℂ u v = 0 := by linear_combination h1
  have hneC : (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) -
      ((j2' : ℂ) / 2) * ((j2' : ℂ) / 2 + 1)) ≠ 0 := by
    intro h0
    have hf' : ((j2 : ℂ) - (j2' : ℂ)) * ((j2 : ℂ) + (j2' : ℂ) + 2) = 0 := by
      linear_combination 4 * h0
    rcases mul_eq_zero.mp hf' with hsub | hsum'
    · exact hne (Nat.cast_injective (sub_eq_zero.mp hsub))
    · have hre := congrArg Complex.re hsum'; simp at hre; linarith
  exact (mul_eq_zero.mp hmul).resolve_left hneC

private lemma maps_dfs {n j2 : ℕ} {m2 : ℤ}
    {M : Mat n} (hM : I • M ∈ exchangeLie n)
    {v : Vec n} (hv : v ∈ dfs n j2 m2) :
    toL M v ∈ dfs n j2 m2 := by
  refine ⟨maps_spin (comm_pCas hM) hv.1, ?_⟩
  change toL M v ∈ szEigenspace n m2
  have hsz : Commute (sz n) M := (comm_pS hM 2).symm.smul_left (1 / 2 : ℂ)
  rw [mem_sz, ← toL_mul, hsz.eq, toL_mul, mem_sz.mp hv.2, map_smul]

private lemma sMinus_mem_dfs {n j2 : ℕ} {m2 : ℤ} {v : Vec n}
    (hv : v ∈ dfs n j2 m2) :
    toL (sMinus n) v ∈ dfs n j2 (m2 - 2) := by
  refine ⟨?_, ?_⟩
  · change toL (sMinus n) v ∈ CE n n j2
    rw [mem_CE, ← toL_mul, (partialCasimir_commute_sMinus n n).eq,
      toL_mul, mem_CE.mp hv.1, map_smul]
  · change toL (sMinus n) v ∈ szEigenspace n (m2 - 2)
    rw [mem_sz, ← toL_mul, sz_mul_sMinus, toL_mul,
      map_sub, LinearMap.sub_apply, toL_one, mem_sz.mp hv.2]
    have hsub : ((m2 : ℂ) / 2) • v - v = (((m2 - 2 : ℤ) : ℂ) / 2) • v := by
      have : (((m2 - 2 : ℤ) : ℂ) / 2) = (m2 : ℂ) / 2 - 1 := by push_cast; ring
      rw [this, sub_smul, one_smul]
    rw [hsub, map_smul]

private lemma sMinus_mem_CE {n k j : ℕ} {v : Vec n}
    (hv : v ∈ CE n k j) :
    toL (sMinus n) v ∈ CE n k j := by
  rw [mem_CE] at hv ⊢
  rw [← toL_mul, (partialCasimir_commute_sMinus n k).eq,
    toL_mul, hv, map_smul]

private lemma sPlus_eq_zero_of_dfs_highest {n j2 : ℕ} {v : Vec n}
    (hv : v ∈ dfs n j2 j2) :
    toL (sPlus n) v = 0 := by
  have hcas := mem_CE.mp hv.1
  have hsz := mem_sz.mp hv.2
  simp only [Int.cast_natCast] at hsz
  have hinner : inner ℂ (toL (sPlus n) v) (toL (sPlus n) v) = 0 := by
    rw [inner_toEuclideanLin_left, sPlus_conjTranspose, ← toL_mul, sMinus_mul_sPlus]
    have hsz2 : toL (sz n ^ 2) v =
        (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2)) • v := by
      rw [sq, toL_mul, hsz, map_smul, hsz, smul_smul]
    simp only [map_sub, LinearMap.sub_apply, hcas, hsz2, hsz, ← sub_smul]
    have hzero : ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1) -
        ((j2 : ℂ) / 2) * ((j2 : ℂ) / 2) - ((j2 : ℂ) / 2) = 0 := by ring
    rw [hzero, zero_smul, inner_zero_right]
  exact inner_self_eq_zero.mp hinner

private lemma ladder_mem_dfs {n j2 : ℕ} {v0 : Vec n}
    (hv0 : v0 ∈ dfs n j2 j2) :
    ∀ r : ℕ, (toL (sMinus n))^[r] v0 ∈ dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ)) := by
  intro r
  induction r with
  | zero => simpa using hv0
  | succ r ih =>
    have hstep := sMinus_mem_dfs ih
    have heq : (j2 : ℤ) - 2 * (r : ℤ) - 2 = (j2 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hstep
    simpa [Function.iterate_succ_apply'] using hstep

private lemma ladder_sPlus_dfs {n j2 : ℕ} {v0 : Vec n}
    (hv0 : v0 ∈ dfs n j2 j2) :
    ∀ r : ℕ, toL (sPlus n) ((toL (sMinus n))^[r + 1] v0) =
      (((r + 1 : ℕ) : ℂ) * ((j2 : ℂ) - (r : ℂ))) •
        (toL (sMinus n))^[r] v0 := by
  have hcomm : sPlus n * sMinus n = sMinus n * sPlus n + (2 : ℂ) • sz n :=
    sub_eq_iff_eq_add'.mp (sPlus_mul_sMinus_sub n)
  intro r
  induction r with
  | zero =>
    have hsp := sPlus_eq_zero_of_dfs_highest hv0
    have hsz := mem_sz.mp hv0.2
    rw [Function.iterate_one, Function.iterate_zero_apply, ← toL_mul, hcomm,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toL_mul,
      hsp, map_zero, zero_add, hsz, smul_smul]
    congr 1; push_cast; ring
  | succ r ih =>
    have hsz := mem_sz.mp (ladder_mem_dfs hv0 (r + 1)).2
    rw [Function.iterate_succ_apply' (toL (sMinus n)) (r + 1),
      ← toL_mul, hcomm, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, toL_mul, ih, map_smul, hsz, smul_smul]
    have hstep : toL (sMinus n) ((toL (sMinus n))^[r] v0) =
        (toL (sMinus n))^[r + 1] v0 :=
      (Function.iterate_succ_apply' _ r v0).symm
    rw [hstep, ← add_smul]
    congr 1; push_cast; ring

private noncomputable def ladderFactor (j2 r : ℕ) : ℝ :=
  ∏ t ∈ Finset.range r, (((t + 1 : ℕ) : ℝ) * ((j2 : ℝ) - (t : ℝ)))

private lemma ladderFactor_pos {j2 r : ℕ} (hr : r ≤ j2) : 0 < ladderFactor j2 r := by
  unfold ladderFactor
  refine Finset.prod_pos fun t ht => ?_
  have htr : t < r := Finset.mem_range.mp ht
  have h1 : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < (j2 : ℝ) - (t : ℝ) := by
    have : (t : ℝ) < (j2 : ℝ) := Nat.cast_lt.mpr (by omega)
    linarith
  exact mul_pos h1 h2

private lemma inner_ladder_dfs {n j2 : ℕ} {v w : Vec n}
    (hv : v ∈ dfs n j2 j2) (hw : w ∈ dfs n j2 j2) :
    ∀ r : ℕ, inner ℂ ((toL (sMinus n))^[r] v)
        ((toL (sMinus n))^[r] w) =
      (ladderFactor j2 r : ℂ) * inner ℂ v w := by
  intro r
  induction r with
  | zero => simp [ladderFactor]
  | succ r ih =>
    rw [Function.iterate_succ_apply' (toL (sMinus n)) r v,
      inner_toEuclideanLin_left, sMinus_conjTranspose, ladder_sPlus_dfs hw r,
      inner_smul_right, ih]
    simp only [ladderFactor, Finset.prod_range_succ, Complex.ofReal_mul]
    push_cast; ring

private lemma legalM_self (j2 : ℕ) : LegalM j2 (j2 : ℤ) := ⟨by simp, ⟨0, by ring⟩⟩

private lemma ladderSteps_spec {j2 : ℕ} {m2 : ℤ} (hm2 : LegalM j2 m2) :
    ∃ r : ℕ, r ≤ j2 ∧ (j2 : ℤ) - 2 * (r : ℤ) = m2 := by
  obtain ⟨k, hk⟩ := hm2.2
  have ⟨h1, h2⟩ := abs_le.mp hm2.1
  refine ⟨k.toNat, by omega, by omega⟩

private noncomputable def ladderMap (n j2 r : ℕ) :
    Vec n →ₗ[ℂ] Vec n :=
  ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) • (toL (sMinus n)) ^ r

private lemma ladderMap_apply (n j2 r : ℕ) (v : Vec n) :
    ladderMap n j2 r v =
      ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) • (toL (sMinus n))^[r] v := by
  simp only [ladderMap, LinearMap.smul_apply, Module.End.pow_apply]

private lemma ladderMap_inner {n j2 r : ℕ} (hr : r ≤ j2) {v w : Vec n}
    (hv : v ∈ dfs n j2 j2) (hw : w ∈ dfs n j2 j2) :
    inner ℂ (ladderMap n j2 r v) (ladderMap n j2 r w) = inner ℂ v w := by
  rw [ladderMap_apply, ladderMap_apply, inner_smul_left, inner_smul_right,
    inner_ladder_dfs hv hw r, Complex.conj_ofReal]
  have hpos : 0 < ladderFactor j2 r := ladderFactor_pos hr
  have hsq : Real.sqrt (ladderFactor j2 r)⁻¹ * Real.sqrt (ladderFactor j2 r)⁻¹ * ladderFactor j2 r = 1 := by
    rw [Real.mul_self_sqrt (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have hsqC : ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) *
      ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) * (ladderFactor j2 r : ℂ) = 1 := by
    exact_mod_cast hsq
  calc ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) * ((ladderFactor j2 r : ℂ) * inner ℂ v w))
      = (((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) *
          ((Real.sqrt (ladderFactor j2 r)⁻¹ : ℝ) : ℂ) * (ladderFactor j2 r : ℂ)) * inner ℂ v w := by ring
    _ = 1 * inner ℂ v w := by rw [hsqC]
    _ = inner ℂ v w := one_mul _

private lemma lMap_comm {n j2 r : ℕ}
    {M : Mat n} (hM : I • M ∈ exchangeLie n)
    (v : Vec n) :
    toL M (ladderMap n j2 r v) = ladderMap n j2 r (toL M v) := by
  rw [ladderMap_apply, ladderMap_apply, map_smul]
  congr 1
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ← toL_mul, (comm_sM hM).eq,
      toL_mul, ih]

private lemma ladderMap_surj_dfs {n j2 : ℕ} (hJ : LegalJ n j2) {m2 : ℤ} (hm2 : LegalM j2 m2)
    {r : ℕ} (hr_le : r ≤ j2) (hr_eq : (j2 : ℤ) - 2 * (r : ℤ) = m2) :
    ∀ u ∈ dfs n j2 m2, ∃ v ∈ dfs n j2 j2, ladderMap n j2 r v = u := by
  have hle : Submodule.map (ladderMap n j2 r) (dfs n j2 j2) ≤ dfs n j2 m2 := by
    rintro _ ⟨v, hv, rfl⟩
    rw [ladderMap_apply]
    refine Submodule.smul_mem _ _ ?_
    rw [← hr_eq]; exact ladder_mem_dfs hv r
  have hinj : Function.Injective ((ladderMap n j2 r).domRestrict (dfs n j2 j2)) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ hv0
    have h0 : inner ℂ v v = 0 := by
      have hv0' : ladderMap n j2 r v = 0 := hv0
      rw [← ladderMap_inner hr_le hv hv, hv0', inner_zero_left]
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  have hdim_eq : finrank ℂ (dfs n j2 j2) = finrank ℂ (dfs n j2 m2) := by
    have h1 := (dfs_finrank n).1 j2 hJ j2 (legalM_self j2)
    have h2 := (dfs_finrank n).1 j2 hJ m2 hm2
    have hpos : 0 < ((n + j2) / 2 + 1).factorial * ((n - j2) / 2).factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  have hmap_dim : finrank ℂ (Submodule.map (ladderMap n j2 r) (dfs n j2 j2)) =
      finrank ℂ (dfs n j2 m2) := by
    rw [← hdim_eq]
    have hrange : LinearMap.range ((ladderMap n j2 r).domRestrict (dfs n j2 j2)) =
        Submodule.map (ladderMap n j2 r) (dfs n j2 j2) := by
      ext x; simp [LinearMap.mem_range, Submodule.mem_map]
    rw [← hrange]
    exact LinearMap.finrank_range_of_inj hinj
  have heq : Submodule.map (ladderMap n j2 r) (dfs n j2 j2) = dfs n j2 m2 :=
    Submodule.eq_of_le_of_finrank_eq hle hmap_dim
  intro u hu
  rw [← heq] at hu
  exact hu

private lemma eq_on_spin_of_top {n j2 : ℕ} (hJ : LegalJ n j2)
    {A B : Mat n}
    (hAlie : I • A ∈ exchangeLie n) (hBlie : I • B ∈ exchangeLie n)
    (heq : ∀ v ∈ dfs n j2 j2, toL A v = toL B v) :
    ∀ ψ ∈ spinSector n j2, toL A ψ = toL B ψ := by
  have hker : spinSector n j2 ≤ LinearMap.ker (toL (A - B)) := by
    rw [← (dfs_finrank n).2.2.2.2 j2 hJ, iSup_le_iff]; intro m'
    rw [iSup_le_iff]; intro hm'
    obtain ⟨r, hr_le, hr_eq⟩ := ladderSteps_spec hm'
    intro u hu
    obtain ⟨v, hv, rfl⟩ := ladderMap_surj_dfs hJ hm' hr_le hr_eq u hu
    simp only [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
    rw [lMap_comm hAlie, lMap_comm hBlie, heq v hv]
  intro ψ hψ
  have h0 := hker hψ
  simp only [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
  exact h0

private lemma ladderMap_mem_pathSpace {n j2 r : ℕ} {p : Fin n → ℕ}
    {v : Vec n} (hv : v ∈ pathSpace p (j2 : ℤ)) :
    ladderMap n j2 r v ∈ pathSpace p ((j2 : ℤ) - 2 * (r : ℤ)) := by
  rw [ladderMap_apply]
  refine Submodule.smul_mem _ _ ?_
  induction r with
  | zero => simpa using hv
  | succ r ih =>
    have hstep : toL (sMinus n) ((toL (sMinus n))^[r] v) ∈
        pathSpace p ((j2 : ℤ) - 2 * (r : ℤ) - 2) := by
      rw [mem_pSp] at ih ⊢
      refine ⟨fun k => ?_, ?_⟩
      · rw [← toL_mul, (partialCasimir_commute_sMinus n ((k : ℕ) + 1)).eq,
          toL_mul, ih.1 k, map_smul]
      · rw [← toL_mul, sz_mul_sMinus, toL_mul, map_sub,
          LinearMap.sub_apply, toL_one, ih.2]
        have hsub : ((((j2 : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) / 2) • ((toL (sMinus n))^[r] v) -
            (toL (sMinus n))^[r] v =
            ((((j2 : ℤ) - 2 * (r : ℤ) - 2 : ℤ) : ℂ) / 2) • ((toL (sMinus n))^[r] v) := by
          have : (((j2 : ℤ) - 2 * (r : ℤ) - 2 : ℤ) : ℂ) / 2 =
              (((j2 : ℤ) - 2 * (r : ℤ) : ℤ) : ℂ) / 2 - 1 := by push_cast; ring
          rw [this, sub_smul, one_smul]
        rw [hsub, map_smul]
    have heq : (j2 : ℤ) - 2 * (r : ℤ) - 2 = (j2 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hstep
    simpa [Function.iterate_succ_apply'] using hstep

private lemma eq_zero_orth_spin {n j2 : ℕ}
    {A : Mat n}
    (hother : ∀ j2' : ℕ, LegalJ n j2' → j2' ≠ j2 →
      ∀ ψ ∈ spinSector n j2', toL A ψ = 0)
    {ψ : Vec n} (hψ : ψ ∈ (spinSector n j2)ᗮ) :
    toL A ψ = 0 := by
  have htop := (dfs_finrank n).2.2.1
  set U : Submodule ℂ (Vec n) :=
    ⨆ (j2' : ℕ) (_ : LegalJ n j2' ∧ j2' ≠ j2), spinSector n j2'
  have hsum : U ⊔ spinSector n j2 = ⊤ := by
    rw [eq_top_iff, ← htop, iSup_le_iff]
    intro j2'; rw [iSup_le_iff]; intro hJ'
    by_cases hEq : j2' = j2
    · subst hEq; exact le_sup_right
    · have hle : spinSector n j2' ≤ U :=
        le_iSup₂_of_le j2' (⟨hJ', hEq⟩ : LegalJ n j2' ∧ j2' ≠ j2) le_rfl
      exact hle.trans le_sup_left
  have hmem : ψ ∈ U ⊔ spinSector n j2 := by rw [hsum]; trivial
  rw [mem_sup] at hmem
  rcases hmem with ⟨u, hu, w, hw, hψeq⟩
  have hU_orth : U ≤ (spinSector n j2)ᗮ := by
    rw [iSup_le_iff]; intro j2'; rw [iSup_le_iff]; rintro ⟨_, hne⟩
    intro x hx; rw [mem_orthogonal]; intro y hy
    exact (isOrtho_iff_inner_eq.mp (casimir_ortho n n j2 j2' hne.symm)) y hy x hx
  have hw_orth : w ∈ (spinSector n j2)ᗮ := by
    have : w = (u + w) - u := by abel
    rw [this, hψeq]; exact (spinSector n j2)ᗮ.sub_mem hψ (hU_orth hu)
  rw [mem_orthogonal] at hw_orth
  have hw0 : w = 0 := inner_self_eq_zero.mp (hw_orth w hw)
  have hker : U ≤ LinearMap.ker (toL A) := by
    rw [iSup_le_iff]; intro j2'; rw [iSup_le_iff]; rintro ⟨hJ', hne⟩
    intro v hv; exact hother j2' hJ' hne v hv
  rw [← hψeq, hw0, add_zero]
  exact hker hu

/-! ### Part 3: Lifting, `embed`, `phiB`, `phiT`, and subtracting the lower sector -/

private def snocBits {m : ℕ} (x : Qubits m) (b : Bool) : Qubits (m + 1) :=
  Fin.snoc (α := fun _ => Bool) x b

private def splitQubits (m : ℕ) : Qubits (m + 1) ≃ Qubits m × Bool where
  toFun x := (Fin.init x, x (Fin.last m))
  invFun p := snocBits p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := Prod.ext (by ext i; simp [Fin.init, snocBits]) (by simp [snocBits])

private def lift {m : ℕ} (M : Mat m) :
    Mat (m + 1) :=
  Matrix.of fun x y => if x (Fin.last m) = y (Fin.last m) then M (Fin.init x) (Fin.init y) else 0

private noncomputable def embed {m : ℕ} (b : Bool) :
    Vec m →ₗ[ℂ] Vec (m + 1) where
  toFun ψ := WithLp.toLp 2 (fun x : Qubits (m + 1) => if x (Fin.last m) = b then ψ (Fin.init x) else 0)
  map_add' ψ φ := by ext x; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c ψ := by ext x; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp

private lemma embed_apply {m : ℕ} (b : Bool) (ψ : Vec m) (x : Qubits (m + 1)) :
    embed b ψ x = if x (Fin.last m) = b then ψ (Fin.init x) else 0 := rfl

private lemma inner_embed_same {m : ℕ} (b : Bool) (ψ φ : Vec m) :
    inner ℂ (embed b ψ) (embed b φ) = inner ℂ ψ φ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, embed_apply]
  have heq :
      ∑ x : Qubits (m + 1),
        (if x (Fin.last m) = b then φ (Fin.init x) else 0) *
          star (if x (Fin.last m) = b then ψ (Fin.init x) else 0) =
      ∑ p : Qubits m × Bool,
        (if p.2 = b then φ p.1 else 0) * star (if p.2 = b then ψ p.1 else 0) :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases b <;> simp

private lemma lift_embed {m : ℕ} (M : Mat m) (b : Bool)
    (ψ : Vec m) :
    toL (lift M) (embed b ψ) = embed b (toL M ψ) := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, lift, of_apply, embed_apply]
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

private lemma lift_add {m : ℕ} (A B : Mat m) :
    lift (A + B) = lift A + lift B := by
  ext x y; simp only [lift, of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma lift_smul {m : ℕ} (c : ℂ) (A : Mat m) :
    lift (c • A) = c • lift A := by
  ext x y; simp only [lift, of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma lift_mul {m : ℕ} (A B : Mat m) :
    lift (A * B) = lift A * lift B := by
  ext x y
  simp only [lift, Matrix.mul_apply, of_apply]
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
  · rw [if_neg hxy]
    symm
    refine Finset.sum_eq_zero fun z _ => ?_
    cases hx : x (Fin.last m) <;> cases hy : y (Fin.last m) <;> simp_all

private lemma lift_trace {m : ℕ} (A : Mat m) :
    (lift A).trace = 2 * A.trace := by
  simp only [Matrix.trace, Matrix.diag, lift, of_apply, ↓reduceIte]
  have heq : ∑ x : Qubits (m + 1), A (Fin.init x) (Fin.init x) =
      ∑ p : Qubits m × Bool, A p.1 p.1 :=
    Fintype.sum_equiv (splitQubits m) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  simp [Finset.sum_add_distrib, two_mul]

private lemma lift_isHermitian {m : ℕ} {A : Mat m}
    (hA : A.IsHermitian) : (lift A).IsHermitian := by
  change (lift A)ᴴ = lift A
  ext x y
  simp only [conjTranspose_apply, lift, of_apply]
  by_cases h : x (Fin.last m) = y (Fin.last m)
  · rw [if_pos h.symm, if_pos h]
    simpa [conjTranspose_apply] using congrFun (congrFun hA (Fin.init x)) (Fin.init y)
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private lemma lift_exchange {m : ℕ} (a b : Fin m) :
    lift (exchange a b) = exchange a.castSucc b.castSucc := by
  ext x y
  simp only [lift, exchange, of_apply]
  have hiff : (x (Fin.last m) = y (Fin.last m) ∧ Fin.init x = Fin.init y ∘ Equiv.swap a b) ↔
      x = y ∘ Equiv.swap a.castSucc b.castSucc := by
    constructor
    · rintro ⟨hlast, hinit⟩; ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne']
        exact hlast
      · have hj := congrFun hinit j
        simp only [Fin.init, Function.comp_apply] at hj ⊢
        rw [hj]
        by_cases hja : j = a
        · subst hja; simp
        · by_cases hjb : j = b
          · subst hjb; simp
          · have h1 : j.castSucc ≠ a.castSucc := fun h => hja (Fin.castSucc_inj.mp h)
            have h2 : j.castSucc ≠ b.castSucc := fun h => hjb (Fin.castSucc_inj.mp h)
            simp [Equiv.swap_apply_of_ne_of_ne hja hjb, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro h; refine ⟨?_, ?_⟩
      · have hl := congrFun h (Fin.last m)
        simp only [Function.comp_apply] at hl
        rwa [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last a).ne' (Fin.castSucc_lt_last b).ne'] at hl
      · ext j
        have hj := congrFun h j.castSucc
        simp only [Fin.init, Function.comp_apply] at hj ⊢
        rw [hj]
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

private lemma lift_mem_exchangeLie {m : ℕ} {A : Mat m}
    (hA : I • A ∈ exchangeLie m) :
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
  ext x y
  simp only [lift, onWire, of_apply]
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
    intro s f
    induction s using Finset.induction_on with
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

private lemma lift_pCas {m k : ℕ} (hk : k ≤ m) :
    lift (pCas m k) = pCas (m + 1) k := by
  unfold partialCasimir
  rw [Fin.sum_univ_three, Fin.sum_univ_three, lift_add, lift_add]
  simp only [sq, lift_mul, lift_smul, lift_pS hk]

private lemma partialS_succ_split (m : ℕ) (α : Fin 3) :
    pS (m + 1) (m + 1) α = lift (pS m m α) + onWire (Fin.last m) (pauli α) := by
  rw [lift_pS (le_refl m)]
  unfold partialS
  have hfilt1 : Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < m + 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
  have hfilt2 : Finset.univ.filter (fun i : Fin (m + 1) => (i : ℕ) < m) =
      Finset.univ.erase (Fin.last m) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff, Fin.val_last]
    have hi : (i : ℕ) < m + 1 := i.isLt
    constructor <;> intro h <;> omega
  rw [hfilt1, hfilt2, Finset.sum_erase_add _ _ (Finset.mem_univ _)]

private lemma onWire_last_embed {m : ℕ} (A : Matrix Bool Bool ℂ) (b : Bool)
    (ψ : Vec m) :
    toL (onWire (Fin.last m) A) (embed b ψ) =
      A false b • embed false ψ + A true b • embed true ψ := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, onWire, of_apply,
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
  rw [hsplit, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, lift_embed,
    onWire_last_embed]
  cases b
  · simp [pauli, pauliZ]
  · simp [pauli, pauliZ]; rw [neg_div, neg_smul, one_div]

private lemma sPlus_embed_false {m : ℕ} (ψ : Vec m) :
    toL (sPlus (m + 1)) (embed false ψ) =
      embed false (toL (sPlus m) ψ) := by
  have hsplit : sPlus (m + 1) = lift (sPlus m) +
      (1 / 2 : ℂ) • (onWire (Fin.last m) (pauli 0) + I • onWire (Fin.last m) (pauli 1)) := by
    unfold sPlus
    rw [lift_smul, lift_add, lift_smul, partialS_succ_split m 0, partialS_succ_split m 1,
      smul_add, smul_add, smul_add, smul_add, smul_add, smul_add]; abel
  rw [hsplit, map_add, map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.smul_apply, lift_embed, onWire_last_embed, onWire_last_embed]
  simp only [pauli, Matrix.cons_val_zero, Matrix.cons_val_one,
    pauliX, pauliY, of_apply, ↓reduceIte, Bool.true_eq_false,
    zero_smul, one_smul, zero_add, add_zero, smul_smul, Complex.I_mul_I, neg_one_smul,
    add_neg_cancel, smul_zero]

private lemma mem_dfs_highest_of_sPlus_zero {n j2 : ℕ} {v : Vec n}
    (hsp : toL (sPlus n) v = 0)
    (hsz : toL (sz n) v = ((j2 : ℂ) / 2) • v) :
    v ∈ dfs n j2 j2 := by
  refine ⟨?_, mem_sz.mpr (by simpa using hsz)⟩
  change v ∈ CE n n j2
  rw [mem_CE]
  have hcas : pCas n n = sMinus n * sPlus n + sz n ^ 2 + sz n := by
    rw [sMinus_mul_sPlus]; abel
  rw [hcas, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    toL_mul, hsp, map_zero, zero_add, sq, toL_mul,
    hsz, map_smul, hsz, smul_smul, ← add_smul]
  congr 1; ring

private lemma lift_CE_emb {m k j : ℕ} (hk : k ≤ m) (b : Bool)
    {v : Vec m} (hv : v ∈ CE m k j) :
    embed b v ∈ CE (m + 1) k j := by
  rw [mem_CE] at hv ⊢
  rw [← lift_pCas hk, lift_embed, hv, map_smul]

private lemma lift_van_sec {m j j' : ℕ}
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
      rw [spinSector, mem_CE]
      have h1 := mem_CE.mp hψ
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

private lemma pathSpace_le_dfs {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ} {m2 : ℤ} :
    pathSpace p m2 ≤ dfs n (p ⟨n - 1, by omega⟩) m2 := by
  intro v hv
  refine ⟨?_, hv.2⟩
  have h1 := (mem_pSp.mp hv).1 ⟨n - 1, by omega⟩
  have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
  rw [hn1] at h1; exact mem_CE.mpr h1

private lemma pSp_le_dfs_end {n j2 : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hend : p ⟨n - 1, by omega⟩ = j2) {m2 : ℤ} :
    pathSpace p m2 ≤ dfs n j2 m2 :=
  hend ▸ pathSpace_le_dfs hn

private lemma eq_smul_1d {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (ESp ι)} (hdim : finrank ℂ U = 1)
    {u : ESp ι} (hu : u ∈ U) (hne : u ≠ 0)
    {v : ESp ι} (hv : v ∈ U) :
    ∃ c : ℂ, v = c • u := by
  have hspan : Submodule.span ℂ {u} = U := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact hu
    · rw [finrank_span_singleton hne, hdim]
  rw [← hspan, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩; exact ⟨c, rfl⟩

private lemma ex_unit_1d {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (ESp ι)} (hdim : finrank ℂ U = 1) :
    ∃ u ∈ U, ‖u‖ = 1 := by
  have hne : U ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(((‖v‖⁻¹ : ℝ) : ℂ)) • v, U.smul_mem _ hv, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

private lemma isPath_init {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : IsPath p) :
    IsPath (Fin.init p) := by
  refine ⟨fun h => hp.1 (by omega), fun k hk => ?_⟩
  have h2 := hp.2 k.castSucc (by dsimp; omega)
  simpa [Fin.init] using h2

private lemma dfs_inf_CE {m j2 j : ℕ} (hm : 1 ≤ m)
    (hJ : LegalJ (m + 1) j2) {m2 : ℤ} (hm2 : LegalM j2 m2) :
    dfs (m + 1) j2 m2 ⊓ CE (m + 1) m j =
      ⨆ (p : Fin (m + 1) → ℕ)
        (_ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ = j), pathSpace p m2 := by
  set S_in : Submodule ℂ (Vec (m + 1)) :=
    ⨆ (p : Fin (m + 1) → ℕ)
      (_ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ = j), pathSpace p m2
  set S_out : Submodule ℂ (Vec (m + 1)) :=
    ⨆ (p : Fin (m + 1) → ℕ)
      (_ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ ≠ j), pathSpace p m2
  have hSin_le : S_in ≤ dfs (m + 1) j2 m2 ⊓ CE (m + 1) m j := by
    rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨_, h1, h2⟩
    intro v hv
    refine ⟨pSp_le_dfs_end (by omega) h1 hv, ?_⟩
    have hk := (mem_pSp.mp hv).1 ⟨m - 1, by omega⟩
    have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
    rw [hm1, h2] at hk; exact mem_CE.mpr hk
  have hSout_orth : S_out ≤ (CE (m + 1) m j)ᗮ := by
    rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨_, _, hne⟩
    intro v hv; rw [mem_orthogonal]; intro u hu
    have hv_cas : v ∈ CE (m + 1) m (p ⟨m - 1, by omega⟩) := by
      have hk := (mem_pSp.mp hv).1 ⟨m - 1, by omega⟩
      have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
      rw [hm1] at hk; exact mem_CE.mpr hk
    exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) m j _ hne.symm)) u hu v hv_cas
  have hsup : S_in ⊔ S_out = dfs (m + 1) j2 m2 := by
    apply le_antisymm
    · refine sup_le (hSin_le.trans inf_le_left) ?_
      rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨_, h1, _⟩
      exact pSp_le_dfs_end (by omega) h1
    · rw [← (path_basis (m + 1) (by omega)).2.2 j2 hJ m2 hm2, iSup_le_iff]
      intro p; rw [iSup_le_iff]; rintro ⟨hp, h1⟩
      by_cases h2 : p ⟨m - 1, by omega⟩ = j
      · have hle : pathSpace p m2 ≤ S_in :=
          le_iSup₂_of_le p (⟨hp, h1, h2⟩ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ = j) le_rfl
        exact hle.trans le_sup_left
      · have hle : pathSpace p m2 ≤ S_out :=
          le_iSup₂_of_le p (⟨hp, h1, h2⟩ : IsPath p ∧ p ⟨m, by omega⟩ = j2 ∧ p ⟨m - 1, by omega⟩ ≠ j) le_rfl
        exact hle.trans le_sup_right
  apply le_antisymm _ hSin_le
  intro v hv
  have hmem : v ∈ S_in ⊔ S_out := by rw [hsup]; exact hv.1
  rw [mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
  have hw_cas : w ∈ CE (m + 1) m j := by
    have : w = (u + w) - u := by abel
    rw [this]; exact (CE (m + 1) m j).sub_mem hv.2 (hSin_le hu).2
  have hw_orth := hSout_orth hw
  rw [mem_orthogonal] at hw_orth
  have hw0 : w = 0 := inner_self_eq_zero.mp (hw_orth w hw_cas)
  simpa [hw0] using hu

private noncomputable def restrictMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℂ (ESp ι)) (L : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let e : OrthonormalBasis (Fin (finrank ℂ U)) ℂ U := stdOrthonormalBasis ℂ U
  ∑ k, ∑ l, inner ℂ (e k : ESp ι)
      (toL L (e l : ESp ι)) •
    rankOne (e k : ESp ι) (e l : ESp ι)

private lemma rMat_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (ESp ι)} {L : Matrix ι ι ℂ}
    (hL : ∀ v ∈ U, toL L v ∈ U) {v : ESp ι} (hv : v ∈ U) :
    toL (restrictMat U L) v = toL L v := by
  let e : OrthonormalBasis (Fin (finrank ℂ U)) ℂ U := stdOrthonormalBasis ℂ U
  have hexp : ∀ u ∈ U, u = ∑ k, inner ℂ (e k : ESp ι) u • (e k : ESp ι) := fun u hu => by
    have h2 := congrArg (Subtype.val : U → ESp ι) (e.sum_repr ⟨u, hu⟩)
    simpa [OrthonormalBasis.repr_apply_apply] using h2.symm
  simp only [restrictMat, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    rankOne_apply, smul_smul]
  rw [hexp _ (hL v hv)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]; congr 1
  conv_rhs => rw [hexp v hv]; rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

private lemma rMat_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (ESp ι)} (L : Matrix ι ι ℂ)
    {v : ESp ι} (hv : v ∈ Uᗮ) :
    toL (restrictMat U L) v = 0 := by
  rw [mem_orthogonal] at hv
  simp only [restrictMat, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
  exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
    rw [hv _ (stdOrthonormalBasis ℂ U l).2, zero_smul, smul_zero]

private lemma restrictMat_mapsTo {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℂ (ESp ι)) (L : Matrix ι ι ℂ) (v : ESp ι) :
    toL (restrictMat U L) v ∈ U := by
  simp only [restrictMat, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
  exact U.sum_mem fun k _ => U.sum_mem fun l _ =>
    U.smul_mem _ (U.smul_mem _ (stdOrthonormalBasis ℂ U k).2)

private lemma restrictMat_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℂ (ESp ι)) {L : Matrix ι ι ℂ} (hL : L.IsHermitian) :
    (restrictMat U L).IsHermitian := by
  change (restrictMat U L)ᴴ = restrictMat U L
  simp only [restrictMat, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, rankOne_conjTranspose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  congr 1; rw [← inner_conj_symm, toL_herm_in hL, Complex.star_def,
    starRingEnd_self_apply]

private lemma restrictMat_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℂ (ESp ι)) (L : Matrix ι ι ℂ) :
    (restrictMat U L).trace =
      ∑ k : Fin (finrank ℂ U),
        inner ℂ ((stdOrthonormalBasis ℂ U k : ESp ι))
          (toL L (stdOrthonormalBasis ℂ U k : ESp ι)) := by
  let e := stdOrthonormalBasis ℂ U
  simp only [restrictMat, Matrix.trace_sum, Matrix.trace_smul, rankOne_trace, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k]
  · have hn : ‖(e k : ESp ι)‖ = 1 := e.orthonormal.1 k
    rw [inner_self_eq_norm_sq_to_K, hn]; simp
  · intro l _ hlk
    have h0 : inner ℂ (e l : ESp ι) (e k : ESp ι) = 0 := e.orthonormal.2 hlk
    rw [h0, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma rMat_iso_tr {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {V : Submodule ℂ (ESp ι)} {U : Submodule ℂ (ESp κ)}
    (Φ : ESp ι →ₗ[ℂ] ESp κ)
    {M : Matrix ι ι ℂ} {L : Matrix κ κ ℂ}
    (hΦ_mem : ∀ v ∈ V, Φ v ∈ U)
    (hΦ_iso : ∀ v ∈ V, ∀ w ∈ V, inner ℂ (Φ v) (Φ w) = inner ℂ v w)
    (hΦ_surj : ∀ u ∈ U, ∃ v ∈ V, Φ v = u)
    (hM : ∀ v ∈ V, toL M v ∈ V)
    (hL : ∀ u ∈ U, toL L u ∈ U)
    (hint : ∀ v ∈ V, toL L (Φ v) = Φ (toL M v)) :
    (restrictMat U L).trace = (restrictMat V M).trace := by
  let e := stdOrthonormalBasis ℂ V
  let ev : Fin (finrank ℂ V) → ESp ι := fun k => (e k : ESp ι)
  let eu : Fin (finrank ℂ V) → ESp κ := fun k => Φ (ev k)
  have hev_mem : ∀ k, ev k ∈ V := fun k => (e k).2
  have heu_mem : ∀ k, eu k ∈ U := fun k => hΦ_mem _ (hev_mem k)
  have hev_inner : ∀ k l, inner ℂ (ev k) (ev l) = if k = l then 1 else 0 := fun k l => by
    by_cases hkl : k = l
    · subst hkl; rw [if_pos rfl, inner_self_eq_norm_sq_to_K, show ‖ev k‖ = 1 from e.orthonormal.1 k]; simp
    · rw [if_neg hkl]; exact e.orthonormal.2 hkl
  have heu_inner : ∀ k l, inner ℂ (eu k) (eu l) = if k = l then 1 else 0 := fun k l => by
    rw [hΦ_iso _ (hev_mem k) _ (hev_mem l), hev_inner]
  have hv_exp : ∀ v ∈ V, v = ∑ k, inner ℂ (ev k) v • ev k := fun v hv => by
    have h2 := congrArg (Subtype.val : V → ESp ι) (e.sum_repr ⟨v, hv⟩)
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
    rw [map_add, rMat_mem hL hu, rMat_orth L hw, add_zero]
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

private lemma sz_ortho (n : ℕ) {m1 m2 : ℤ} (hne : m1 ≠ m2) :
    szEigenspace n m1 ⟂ szEigenspace n m2 := by
  rw [isOrtho_iff_inner_eq]; intro u hu v hv
  have hsz_herm : (sz n).IsHermitian := by
    change ((1 / 2 : ℂ) • pS n n 2)ᴴ = (1 / 2 : ℂ) • pS n n 2
    rw [Matrix.conjTranspose_smul, partialS_isHermitian]; simp [one_div]
  have h1 := toL_herm_in hsz_herm u v
  rw [mem_sz.mp hu, mem_sz.mp hv, inner_smul_left, inner_smul_right] at h1
  have hconj : starRingEnd ℂ ((m1 : ℂ) / 2) = (m1 : ℂ) / 2 := by
    have : (m1 : ℂ) / 2 = (((m1 : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.conj_ofReal]
  rw [hconj] at h1
  have hmul : ((m1 : ℂ) - (m2 : ℂ)) * inner ℂ u v = 0 := by linear_combination 2 * h1
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))

private lemma rMat_spin_tr {n j2 : ℕ} (hJ : LegalJ n j2)
    {L : Mat n} (hL : I • L ∈ exchangeLie n) :
    (restrictMat (spinSector n j2) L).trace =
      ((j2 + 1 : ℕ) : ℂ) * (restrictMat (dfs n j2 j2) L).trace := by
  have hL_spin : ∀ v ∈ spinSector n j2, toL L v ∈ spinSector n j2 := fun v hv =>
    maps_spin (comm_pCas hL) hv
  have hsum : restrictMat (spinSector n j2) L =
      ∑ r ∈ Finset.range (j2 + 1), restrictMat (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ))) L := by
    apply Matrix.toEuclideanLin.injective; ext ψ : 1
    have hmem : ψ ∈ spinSector n j2 ⊔ (spinSector n j2)ᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rw [mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
    rw [map_add, rMat_mem hL_spin hu, rMat_orth L hw, add_zero,
      map_sum, LinearMap.sum_apply]
    have hker : spinSector n j2 ≤ LinearMap.ker (toL L -
        ∑ r ∈ Finset.range (j2 + 1), toL (restrictMat (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ))) L)) := by
      rw [← (dfs_finrank n).2.2.2.2 j2 hJ, iSup_le_iff]; intro m'; rw [iSup_le_iff]; intro hm'
      obtain ⟨r0, hr0_le, hr0_eq⟩ := ladderSteps_spec hm'
      intro v hv
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sum_apply, sub_eq_zero]
      rw [Finset.sum_eq_single r0]
      · rw [hr0_eq, rMat_mem (fun x hx => maps_dfs hL hx) hv]
      · intro r _ hrr0
        refine rMat_orth L ?_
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
    rw [map_add, rMat_orth L (show w ∈ (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ)))ᗮ from
      Submodule.orthogonal_le inf_le_left hw), add_zero]
  rw [hsum, Matrix.trace_sum]
  have hterm : ∀ r ∈ Finset.range (j2 + 1),
      (restrictMat (dfs n j2 ((j2 : ℤ) - 2 * (r : ℤ))) L).trace =
        (restrictMat (dfs n j2 j2) L).trace := by
    intro r hr
    have hr_le : r ≤ j2 := by have := Finset.mem_range.mp hr; omega
    have hm' : LegalM j2 ((j2 : ℤ) - 2 * (r : ℤ)) :=
      ⟨abs_le.mpr ⟨by omega, by omega⟩, ⟨(r : ℤ), by ring⟩⟩
    exact rMat_iso_tr (ladderMap n j2 r)
      (fun v hv => by rw [ladderMap_apply]; exact Submodule.smul_mem _ _ (ladder_mem_dfs hv r))
      (fun v hv w hw => ladderMap_inner hr_le hv hw)
      (ladderMap_surj_dfs hJ hm' hr_le rfl)
      (fun v hv => maps_dfs hL hv)
      (fun u hu => maps_dfs hL hu)
      (fun v _ => lMap_comm hL v)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma lift_reachesSu_B {m j : ℕ} (hm : 1 ≤ m) (hJ : LegalJ m j)
    (hind : SectorUniversal m) {m2 : ℤ} (hm2 : LegalM (j + 1) m2)
    {H0 : Mat (m + 1)}
    (hH0 : IsSuOn (dfs (m + 1) (j + 1) m2 ⊓ CE (m + 1) m j) H0) :
    ∃ M ∈ sectorSet m j,
      ∀ u ∈ dfs (m + 1) (j + 1) m2 ⊓ CE (m + 1) m j,
        toL (lift M) u = toL H0 u := by
  obtain ⟨r, hr_le, hr_eq⟩ := ladderSteps_spec hm2
  let Φ : Vec m →ₗ[ℂ] Vec (m + 1) :=
    (ladderMap (m + 1) (j + 1) r).comp (embed false)
  let U := dfs (m + 1) (j + 1) m2 ⊓ CE (m + 1) m j
  let V := dfs m j j
  have hJn : LegalJ (m + 1) (j + 1) := ⟨by have := hJ.1; omega, by have := hJ.2; omega⟩
  have hEmbed_dfs : ∀ v ∈ V, embed false v ∈ dfs (m + 1) (j + 1) (j + 1) := by
    intro v hv
    refine mem_dfs_highest_of_sPlus_zero ?_ ?_
    · rw [sPlus_embed_false, sPlus_eq_zero_of_dfs_highest hv, map_zero]
    · rw [sz_embed, mem_sz.mp hv.2, map_smul, if_neg (by decide), ← add_smul]
      congr 1; push_cast; ring
  have hΦ_mem : ∀ v ∈ V, Φ v ∈ U := by
    intro v hv
    have h1 : Φ v ∈ dfs (m + 1) (j + 1) m2 := by
      dsimp only [Φ, LinearMap.comp_apply]; rw [ladderMap_apply]
      refine Submodule.smul_mem _ _ ?_; rw [← hr_eq]; exact ladder_mem_dfs (hEmbed_dfs v hv) r
    have h2 : Φ v ∈ CE (m + 1) m j := by
      dsimp only [Φ, LinearMap.comp_apply]; rw [ladderMap_apply]
      refine Submodule.smul_mem _ _ ?_
      have h0 : embed false v ∈ CE (m + 1) m j :=
        lift_CE_emb (le_refl m) false hv.1
      clear hr_eq hr_le h1
      induction r with
      | zero => exact h0
      | succ t ih => rw [Function.iterate_succ_apply']; exact sMinus_mem_CE ih
    exact ⟨h1, h2⟩
  have hΦ_iso : ∀ v ∈ V, ∀ w ∈ V, inner ℂ (Φ v) (Φ w) = inner ℂ v w := fun v hv w hw => by
    dsimp only [Φ, LinearMap.comp_apply]
    rw [ladderMap_inner hr_le (hEmbed_dfs v hv) (hEmbed_dfs w hw), inner_embed_same]
  have hΦ_surj : ∀ u ∈ U, ∃ v ∈ V, Φ v = u := by
    intro u hu
    have hu' : u ∈ dfs (m + 1) (j + 1) m2 ⊓ CE (m + 1) m j := hu
    rw [dfs_inf_CE hm hJn hm2] at hu'
    have hle : (⨆ (p : Fin (m + 1) → ℕ)
        (_ : IsPath p ∧ p ⟨m, by omega⟩ = j + 1 ∧ p ⟨m - 1, by omega⟩ = j), pathSpace p m2) ≤
        Submodule.map Φ V := by
      rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨hp, hp1, hp2⟩
      have hpi := isPath_init hp
      have hpi_end : Fin.init p ⟨m - 1, by omega⟩ = j := by simpa [Fin.init] using hp2
      have hdim_m : finrank ℂ (pathSpace (Fin.init p) j) = 1 :=
        (path_basis m hm).1 _ hpi j (hpi_end ▸ legalM_self j)
      have hdim_n : finrank ℂ (pathSpace p m2) = 1 :=
        (path_basis (m + 1) (by omega)).1 p hp m2
          (by rw [show p ⟨m + 1 - 1, by omega⟩ = j + 1 from hp1]; exact hm2)
      obtain ⟨v0, hv0, hnv0⟩ := ex_unit_1d hdim_m
      have hv0_dfs : v0 ∈ V := pSp_le_dfs_end hm hpi_end hv0
      have hΦv0_path : Φ v0 ∈ pathSpace p m2 := by
        dsimp only [Φ, LinearMap.comp_apply]; rw [← hr_eq]
        refine ladderMap_mem_pathSpace ?_
        have hcas_all : ∀ k : Fin (m + 1),
            toL (pCas (m + 1) ((k : ℕ) + 1)) (embed false v0) =
              (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • embed false v0 := by
          intro k
          refine Fin.lastCases ?_ (fun i => ?_) k
          · have hlast : p (Fin.last m) = j + 1 := by convert hp1 using 2; ext; simp
            rw [hlast]; exact mem_CE.mp (hEmbed_dfs v0 hv0_dfs).1
          · exact mem_CE.mp
              (lift_CE_emb (by simp) false
                (mem_CE.mpr ((mem_pSp.mp hv0).1 i)))
        exact mem_pSp.mpr ⟨hcas_all, mem_sz.mp (hEmbed_dfs v0 hv0_dfs).2⟩
      have hΦv0_ne : Φ v0 ≠ 0 := by
        intro h0; have hi := hΦ_iso v0 hv0_dfs v0 hv0_dfs
        rw [h0, inner_zero_left, inner_self_eq_norm_sq_to_K, hnv0] at hi; norm_num at hi
      intro w hw
      obtain ⟨c, rfl⟩ := eq_smul_1d hdim_n hΦv0_path hΦv0_ne hw
      exact ⟨c • v0, V.smul_mem c hv0_dfs, map_smul Φ c v0⟩
    exact hle hu'
  let e := stdOrthonormalBasis ℂ V
  let ev : Fin (finrank ℂ V) → Vec m := fun k => (e k : Vec m)
  let eu : Fin (finrank ℂ V) → Vec (m + 1) := fun k => Φ (ev k)
  have hev_mem : ∀ k, ev k ∈ V := fun k => (e k).2
  have hv_exp : ∀ v ∈ V, v = ∑ k, inner ℂ (ev k) v • ev k := fun v hv => by
    have h2 := congrArg (Subtype.val : V → Vec m) (e.sum_repr ⟨v, hv⟩)
    simpa [ev, OrthonormalBasis.repr_apply_apply] using h2.symm
  have hu_exp : ∀ u ∈ U, u = ∑ k, inner ℂ (eu k) u • eu k := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := hΦ_surj u hu
    conv_lhs => rw [hv_exp v hv]
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hΦ_iso _ (hev_mem k) v hv]
  let A : Mat m :=
    ∑ k, ∑ l, inner ℂ (eu k) (toL H0 (eu l)) • rankOne (ev k) (ev l)
  have hA_apply : ∀ ψ, toL A ψ =
      ∑ k, ∑ l, (inner ℂ (eu k) (toL H0 (eu l)) * inner ℂ (ev l) ψ) • ev k := fun ψ => by
    simp only [A, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, smul_smul]
  have hA_int : ∀ v ∈ V, toL H0 (Φ v) = Φ (toL A v) := by
    intro v hv
    rw [hA_apply, map_sum, hu_exp _ (hH0.2.1 _ (hΦ_mem v hv))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum]
    have hterm : ∀ l, Φ ((inner ℂ (eu k) (toL H0 (eu l)) * inner ℂ (ev l) v) • ev k) =
        (inner ℂ (eu k) (toL H0 (eu l)) * inner ℂ (ev l) v) • eu k := fun l => map_smul Φ _ _
    simp_rw [hterm, ← Finset.sum_smul]; congr 1
    conv_lhs => rw [hv_exp v hv]; rw [map_sum, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, inner_smul_right, mul_comm]
  have hA_maps : ∀ ψ ∈ V, toL A ψ ∈ V := fun ψ _ => by
    rw [hA_apply]; exact V.sum_mem fun k _ => V.sum_mem fun l _ => V.smul_mem _ (hev_mem k)
  have hA_orth : ∀ ψ ∈ Vᗮ, toL A ψ = 0 := fun ψ hψ => by
    rw [mem_orthogonal] at hψ; rw [hA_apply]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by rw [hψ (ev l) (hev_mem l), mul_zero, zero_smul]
  have hA_su : IsSuOn V A := by
    refine ⟨?_, hA_maps, hA_orth, ?_⟩
    · change Aᴴ = A
      simp only [A, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, rankOne_conjTranspose]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      congr 1; rw [← inner_conj_symm, toL_herm_in hH0.1, Complex.star_def, starRingEnd_self_apply]
    · have hA_eq : restrictMat V A = A := by
        apply Matrix.toEuclideanLin.injective; ext ψ : 1
        have hmem : ψ ∈ V ⊔ Vᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
        rw [mem_sup] at hmem; rcases hmem with ⟨v, hv, w, hw, rfl⟩
        rw [map_add, map_add, rMat_mem hA_maps hv, rMat_orth A hw, hA_orth w hw]
      have hH0_eq : restrictMat U H0 = H0 := by
        apply Matrix.toEuclideanLin.injective; ext ψ : 1
        have hmem : ψ ∈ U ⊔ Uᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
        rw [mem_sup] at hmem; rcases hmem with ⟨u, hu, w, hw, rfl⟩
        rw [map_add, map_add, rMat_mem hH0.2.1 hu, rMat_orth H0 hw, hH0.2.2.1 w hw]
      rw [← hA_eq, ← rMat_iso_tr Φ hΦ_mem hΦ_iso hΦ_surj hA_maps hH0.2.1 hA_int,
        hH0_eq, hH0.2.2.2]
  obtain ⟨M, hM_mem, hM_eq⟩ := hind j hJ j (legalM_self j) A hA_su
  refine ⟨M, hM_mem, fun u hu => ?_⟩
  obtain ⟨v, hv, rfl⟩ := hΦ_surj u hu
  have hint : toL (lift M) (Φ v) = Φ (toL M v) := by
    dsimp only [Φ, LinearMap.comp_apply]
    rw [lMap_comm (lift_mem_exchangeLie hM_mem.2.1), lift_embed]
  rw [hint, hM_eq v hv, ← hA_int v hv]

private lemma lift_van_oth {m j j2' : ℕ} (hm : 1 ≤ m) (hJ' : LegalJ (m + 1) j2')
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
      have hk := (mem_pSp.mp hw).1 ⟨m - 1, by omega⟩
      have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
      rw [hm1] at hk; exact mem_CE.mpr hk
    exact lift_van_sec hM hne_mid hw_cas
  exact hker hv

private lemma lift_trace_zero_on_below {m : ℕ} (hm4 : 4 ≤ m) {m2 : ℤ} (hm2 : LegalM (m - 1) m2)
    {M : Mat m} (hM_mem : M ∈ sectorSet m (m - 2))
    {H0 : Mat (m + 1)}
    (hH0 : IsSuOn (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2)) H0)
    (hMB : ∀ u ∈ dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2),
      toL (lift M) u = toL H0 u) :
    ∃ Ab : Mat (m + 1),
      IsSuOn (dfs (m + 1) (m - 3) ((m - 3 : ℕ) : ℤ)) Ab ∧
      ∀ ψ ∈ dfs (m + 1) (m - 3) ((m - 3 : ℕ) : ℤ),
        toL Ab ψ = toL (lift M) ψ := by
  let L := lift M
  have hL_herm : L.IsHermitian := lift_isHermitian hM_mem.1
  have hL_lie : I • L ∈ exchangeLie (m + 1) := lift_mem_exchangeLie hM_mem.2.1
  let Dlow := dfs (m + 1) (m - 3) ((m - 3 : ℕ) : ℤ)
  let Ab := restrictMat Dlow L
  have hL_split : L = restrictMat (spinSector (m + 1) (m - 1)) L +
      restrictMat (spinSector (m + 1) (m - 3)) L := by
    apply Matrix.toEuclideanLin.injective; ext ψ : 1
    have hker : (⊤ : Submodule ℂ (Vec (m + 1))) ≤
        LinearMap.ker (toL L -
          toL (restrictMat (spinSector (m + 1) (m - 1)) L +
            restrictMat (spinSector (m + 1) (m - 3)) L)) := by
      rw [← (dfs_finrank (m + 1)).2.2.1, iSup_le_iff]; intro j2'; rw [iSup_le_iff]; intro hJ'
      intro v hv
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, map_add, LinearMap.add_apply, sub_eq_zero]
      by_cases h1 : j2' = m - 1
      · subst h1
        rw [rMat_mem (fun x hx => maps_spin (comm_pCas hL_lie) hx) hv,
          rMat_orth L (by
            rw [mem_orthogonal]; intro u hu
            exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) (m - 3) (m - 1) (by omega))) u hu v hv),
          add_zero]
      · by_cases h3 : j2' = m - 3
        · subst h3
          rw [rMat_orth L (by
              rw [mem_orthogonal]; intro u hu
              exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) (m - 1) (m - 3) (by omega))) u hu v hv),
            rMat_mem (fun x hx => maps_spin (comm_pCas hL_lie) hx) hv,
            zero_add]
        · rw [lift_van_oth (by omega) hJ' hM_mem (by omega) (by omega) hv,
            rMat_orth L (by
              rw [mem_orthogonal]; intro u hu
              exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) (m - 1) j2' (Ne.symm h1))) u hu v hv),
            rMat_orth L (by
              rw [mem_orthogonal]; intro u hu
              exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) (m - 3) j2' (Ne.symm h3))) u hu v hv),
            add_zero]
    have h0 := hker (Submodule.mem_top : ψ ∈ ⊤)
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at h0
    exact h0
  have htr_top : (restrictMat (dfs (m + 1) (m - 1) ((m - 1 : ℕ) : ℤ)) L).trace = 0 := by
    have hJn : LegalJ (m + 1) (m - 1) := ⟨by omega, by omega⟩
    obtain ⟨r, hr_le, hr_eq⟩ := ladderSteps_spec hm2
    have htr_eq := rMat_iso_tr (ladderMap (m + 1) (m - 1) r)
      (fun v hv => by rw [ladderMap_apply]; refine Submodule.smul_mem _ _ ?_; rw [← hr_eq]; exact ladder_mem_dfs hv r)
      (fun v hv w hw => ladderMap_inner hr_le hv hw)
      (ladderMap_surj_dfs hJn hm2 hr_le hr_eq)
      (fun v hv => maps_dfs hL_lie hv)
      (fun u hu => maps_dfs hL_lie hu)
      (fun v _ => lMap_comm hL_lie v)
    rw [← htr_eq]
    have hEqH0 : restrictMat (dfs (m + 1) (m - 1) m2) L = H0 := by
      apply Matrix.toEuclideanLin.injective; ext ψ : 1
      have hmem : ψ ∈ dfs (m + 1) (m - 1) m2 ⊔ (dfs (m + 1) (m - 1) m2)ᗮ := by
        rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
      rw [mem_sup] at hmem; rcases hmem with ⟨d, hd, w, hw, rfl⟩
      rw [map_add, map_add, rMat_orth L hw, hH0.2.2.1 w (Submodule.orthogonal_le inf_le_left hw),
        add_zero, add_zero, rMat_mem (fun x hx => maps_dfs hL_lie hx) hd]
      have hker : dfs (m + 1) (m - 1) m2 ≤ LinearMap.ker (toL (L - H0)) := by
        rw [← (path_basis (m + 1) (by omega)).2.2 (m - 1) hJn m2 hm2, iSup_le_iff]; intro p
        rw [iSup_le_iff]; rintro ⟨hp, hp1⟩; intro v hv
        simp only [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero]
        have hv_cas : v ∈ CE (m + 1) m (p ⟨m - 1, by omega⟩) := by
          have hk := (mem_pSp.mp hv).1 ⟨m - 1, by omega⟩
          have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
          rw [hm1] at hk; exact mem_CE.mpr hk
        by_cases hmid : p ⟨m - 1, by omega⟩ = m - 2
        · exact hMB v ⟨pSp_le_dfs_end (by omega) hp1 hv, by rwa [hmid] at hv_cas⟩
        · rw [lift_van_sec hM_mem hmid hv_cas, hH0.2.2.1 v (by
            rw [mem_orthogonal]; intro u hu
            exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) m (m - 2) _ (Ne.symm hmid))) u hu.2 v hv_cas)]
      have h0 := hker hd
      simp only [LinearMap.mem_ker, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
      exact h0
    rw [hEqH0, hH0.2.2.2]
  have htr_Ab : Ab.trace = 0 := by
    have htrL : L.trace = 0 := by simp [L, lift_trace, hM_mem.2.2.2]
    have htr_sum : L.trace = ((m - 1 + 1 : ℕ) : ℂ) * (restrictMat (dfs (m + 1) (m - 1) ((m - 1 : ℕ) : ℤ)) L).trace +
        ((m - 3 + 1 : ℕ) : ℂ) * Ab.trace := by
      conv_lhs => rw [hL_split]
      rw [Matrix.trace_add, rMat_spin_tr ⟨by omega, by omega⟩ hL_lie,
        rMat_spin_tr ⟨by omega, by omega⟩ hL_lie]
    rw [htrL, htr_top, mul_zero, zero_add] at htr_sum
    have hne : ((m - 3 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (mul_eq_zero.mp htr_sum.symm).resolve_left hne
  exact ⟨Ab, ⟨restrictMat_isHermitian Dlow hL_herm, fun ψ _ => restrictMat_mapsTo Dlow L ψ,
      fun ψ hψ => rMat_orth L hψ, htr_Ab⟩,
    fun ψ hψ => rMat_mem (fun x hx => maps_dfs hL_lie hx) hψ⟩

private lemma reaches_su_B_independent {m : ℕ} (hm4 : 4 ≤ m) (hind : SectorUniversal m)
    (hbelow : ∀ m2 : ℤ, LegalM (m - 3) m2 → ReachesSu (m + 1) (m - 3) m2)
    {m2 : ℤ} (hm2 : LegalM (m - 1) m2)
    {H0 : Mat (m + 1)}
    (hH0 : IsSuOn (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2)) H0) :
    ∃ X ∈ sectorSet (m + 1) (m - 1),
      (∀ u ∈ dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2),
        toL X u = toL H0 u) ∧
      (∀ u ∈ dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m m,
        toL X u = 0) := by
  have hm_eq : m - 2 + 1 = m - 1 := by omega
  have hJm : LegalJ m (m - 2) := ⟨by omega, by omega⟩
  have hH0' : IsSuOn (dfs (m + 1) (m - 2 + 1) m2 ⊓ CE (m + 1) m (m - 2)) H0 := by
    rwa [hm_eq]
  obtain ⟨M, hM_mem, hM_B⟩ := lift_reachesSu_B (by omega) hJm hind (by rwa [hm_eq]) hH0'
  have hM_B' : ∀ u ∈ dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2),
      toL (lift M) u = toL H0 u := fun u hu => hM_B u (by rwa [hm_eq])
  obtain ⟨Ab, hAb_su, hAb_eq⟩ := lift_trace_zero_on_below hm4 hm2 hM_mem hH0 hM_B'
  obtain ⟨Y, hY_mem, hY_eq⟩ := hbelow ((m - 3 : ℕ) : ℤ) (legalM_self (m - 3)) Ab hAb_su
  set L := lift M
  have hL_lie : I • L ∈ exchangeLie (m + 1) := lift_mem_exchangeLie hM_mem.2.1
  have hL_eq_Y_below : ∀ ψ ∈ spinSector (m + 1) (m - 3),
      toL L ψ = toL Y ψ :=
    eq_on_spin_of_top ⟨by omega, by omega⟩ hL_lie hY_mem.2.1 fun v hv => by
      rw [← hAb_eq v hv, ← hY_eq v hv]
  let X := L - Y
  have hX_mem : X ∈ sectorSet (m + 1) (m - 1) := by
    refine ⟨(lift_isHermitian hM_mem.1).sub hY_mem.1, ?_, ?_, ?_⟩
    · rw [smul_sub]; exact (exchangeLie (m + 1)).sub_mem hL_lie hY_mem.2.1
    · intro ψ hψ
      refine eq_zero_orth_spin (j2 := m - 1) ?_ hψ
      intro j2' hJ' hne' v hv
      by_cases hj_below : j2' = m - 3
      · subst hj_below
        simp only [X, map_sub, LinearMap.sub_apply, hL_eq_Y_below v hv, sub_self]
      · have hYv : toL Y v = 0 := by
          refine hY_mem.2.2.1 v ?_
          rw [mem_orthogonal]; intro u hu
          exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) (m - 3) j2' (Ne.symm hj_below))) u hu v hv
        have hLv : toL L v = 0 :=
          lift_van_oth (by omega) hJ' hM_mem (by omega) (by omega) hv
        simp [X, hLv, hYv]
    · rw [Matrix.trace_sub, lift_trace, hM_mem.2.2.2, hY_mem.2.2.2]; ring
  have hY_zero_D : ∀ u ∈ dfs (m + 1) (m - 1) m2, toL Y u = 0 := by
    intro u hu; refine hY_mem.2.2.1 u ?_
    rw [mem_orthogonal]; intro w hw
    exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) (m + 1) (m - 3) (m - 1) (by omega))) w hw u hu.1
  refine ⟨X, hX_mem, fun u hu => ?_, fun u hu => ?_⟩
  · simp only [X, map_sub, LinearMap.sub_apply, hY_zero_D u hu.1, sub_zero]
    exact hM_B' u hu
  · simp only [X, map_sub, LinearMap.sub_apply, hY_zero_D u hu.1, sub_zero]
    exact lift_van_sec hM_mem (by omega) hu.2

/-! ### Part 4: Path structure of `DFS_n(n/2 - 1)` and `su(2)` between `vi` and `vj` -/

private lemma path_up_to_top {k : ℕ} (hk : 1 ≤ k) {p : Fin k → ℕ} (hp : IsPath p)
    (hend : p ⟨k - 1, by omega⟩ = k) :
    ∀ i : Fin k, p i = (i : ℕ) + 1 := by
  have hle : ∀ t : ℕ, (ht : t < k) → p ⟨t, ht⟩ ≤ t + 1 := by
    intro t
    induction t with
    | zero => intro ht; rw [hp.1 ht]
    | succ t ih =>
      intro ht; have h1 := ih (by omega); have hst := hp.2 ⟨t, by omega⟩ ht; dsimp at hst
      rcases hst with h | h <;> omega
  -- Backward induction from k - 1 down to 0
  have hge : ∀ d : ℕ, (hd : d < k) → p ⟨k - 1 - d, by omega⟩ = k - d := by
    intro d
    induction d with
    | zero => intro hd; convert hend using 2; ext; dsimp; omega
    | succ d ih =>
      intro hd
      have hnext := ih (by omega)
      have hst := hp.2 ⟨k - 1 - (d + 1), by omega⟩ (by dsimp; omega)
      have hidx : p ⟨(⟨k - 1 - (d + 1), by omega⟩ : Fin k).1 + 1, by dsimp; omega⟩ = k - d := by
        convert hnext using 2; ext; dsimp; omega
      rw [hidx] at hst
      have hbound := hle (k - 1 - (d + 1)) (by omega)
      omega
  intro i
  have h := hge (k - 1 - i.1) (by omega)
  have hidx : (⟨k - 1 - (k - 1 - i.1), by omega⟩ : Fin k) = i := by ext; dsimp; omega
  rw [hidx] at h; omega

private lemma other_path_is_BB {m : ℕ} (hm4 : 4 ≤ m)
    {pT pB r : Fin (m + 1) → ℕ} (hpT : IsPath pT) (hpB : IsPath pB) (hr : IsPath r)
    (hpre : ∀ k : Fin (m + 1), (k : ℕ) < m - 1 → pT k = pB k)
    (hT3 : pT ⟨m - 2, by omega⟩ = m - 1) (hT2 : pT ⟨m - 1, by omega⟩ = m) (hT1 : pT ⟨m, by omega⟩ = m - 1)
    (hB2 : pB ⟨m - 1, by omega⟩ = m - 2) (hB1 : pB ⟨m, by omega⟩ = m - 1)
    (hrend : r ⟨m, by omega⟩ = m - 1) (hrT : r ≠ pT) (hrB : r ≠ pB) :
    r ⟨m - 1, by omega⟩ = m - 2 ∧ r ⟨m - 2, by omega⟩ + 2 = m - 1 := by
  have hr_mid : r ⟨m - 1, by omega⟩ = m - 2 := by
    have hst := hr.2 ⟨m - 1, by omega⟩ (by dsimp; omega)
    have hlast : r ⟨(⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1, by dsimp; omega⟩ = m - 1 := by
      convert hrend using 2; ext; dsimp; omega
    rw [hlast] at hst
    rcases hst with hup | hdn
    · omega
    · exfalso; apply hrT
      have hrm : Fin.init r ⟨m - 1, by omega⟩ = m := by
        have hcs : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := by ext; simp
        simp only [Fin.init, hcs]; omega
      have hup_all := path_up_to_top (k := m) (by omega) (isPath_init hr) hrm
      have hup_T := path_up_to_top (k := m) (by omega) (isPath_init hpT) (by simpa [Fin.init] using hT2)
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · have h1 : r (Fin.last m) = m - 1 := by convert hrend using 2; ext; simp
        have h2 : pT (Fin.last m) = m - 1 := by convert hT1 using 2; ext; simp
        rw [h1, h2]
      · simpa [Fin.init] using (hup_all j).trans (hup_T j).symm
  have hr_prev : r ⟨m - 2, by omega⟩ + 2 = m - 1 := by
    have hst := hr.2 ⟨m - 2, by omega⟩ (by dsimp; omega)
    have hnext : r ⟨(⟨m - 2, by omega⟩ : Fin (m + 1)).1 + 1, by dsimp; omega⟩ = m - 2 := by
      convert hr_mid using 2; ext; dsimp; omega
    rw [hnext] at hst
    rcases hst with hup | hdn
    · omega
    · exfalso; apply hrB
      let r_pre : Fin (m - 1) → ℕ := fun i => r ⟨i.1, by omega⟩
      let pB_pre : Fin (m - 1) → ℕ := fun i => pB ⟨i.1, by omega⟩
      have hr_pre_path : IsPath r_pre :=
        ⟨fun _ => hr.1 (by omega), fun k hk => hr.2 ⟨k.1, by omega⟩ (by dsimp; omega)⟩
      have hpB_pre_path : IsPath pB_pre :=
        ⟨fun _ => hpB.1 (by omega), fun k hk => hpB.2 ⟨k.1, by omega⟩ (by dsimp; omega)⟩
      have hup_r := path_up_to_top (k := m - 1) (by omega) hr_pre_path (by
        show r ⟨m - 1 - 1, by omega⟩ = m - 1
        have hidx : (⟨m - 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ := by ext; dsimp; omega
        rw [hidx]; omega)
      have hup_B := path_up_to_top (k := m - 1) (by omega) hpB_pre_path (by
        show pB ⟨m - 1 - 1, by omega⟩ = m - 1
        have hidx : (⟨m - 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ := by ext; dsimp; omega
        rw [hidx]; exact (hpre ⟨m - 2, by omega⟩ (by dsimp; omega)).symm.trans hT3)
      ext i
      by_cases hi : (i : ℕ) < m - 1
      · exact (hup_r ⟨i.1, hi⟩).trans (hup_B ⟨i.1, hi⟩).symm
      · by_cases hi1 : (i : ℕ) = m - 1
        · have : i = ⟨m - 1, by omega⟩ := Fin.ext hi1; rw [this, hr_mid, hB2]
        · have hi_lt : (i : ℕ) < m + 1 := i.isLt
          have : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega); rw [this, hrend, hB1]
  exact ⟨hr_mid, hr_prev⟩

private lemma su2_from_K_K' {m : ℕ} (hm4 : 4 ≤ m) {m2 : ℤ} (hm2 : LegalM (m - 1) m2)
    {pT pB : Fin (m + 1) → ℕ} {vi vj : Vec (m + 1)}
    (hvi : vi ∈ pathSpace pT m2) (hvj : vj ∈ pathSpace pB m2)
    (hnvi : ‖vi‖ = 1) (hnvj : ‖vj‖ = 1)
    (hvi_vj_orth : inner ℂ vi vj = 0) (hvj_vi_orth : inner ℂ vj vi = 0)
    (hpT : IsPath pT) (hpB : IsPath pB)
    (hdim_pT : finrank ℂ (pathSpace pT m2) = 1)
    (hdim_pB : finrank ℂ (pathSpace pB m2) = 1)
    {α : ℂ} (hα_pos : 0 < ‖α‖)
    {K K' : Mat (m + 1)}
    (hK_mem : K ∈ sectorSet (m + 1) (m - 1)) (hK'_mem : K' ∈ sectorSet (m + 1) (m - 1))
    (hKvi : toL K vi = (-(I * α)) • vj) (hKvj : toL K vj = (I * starRingEnd ℂ α) • vi)
    (hK'vi : toL K' vi = (-α) • vj) (hK'vj : toL K' vj = (-starRingEnd ℂ α) • vi)
    (hother_zero : ∀ r : Fin (m + 1) → ℕ, IsPath r → r ⟨m, by omega⟩ = m - 1 →
      r ≠ pT → r ≠ pB → ∀ v ∈ pathSpace r m2, toL K v = 0 ∧ toL K' v = 0) :
    ∃ X ∈ sectorSet (m + 1) (m - 1), ∃ Y ∈ sectorSet (m + 1) (m - 1), ∃ Z ∈ sectorSet (m + 1) (m - 1),
      ∀ ψ ∈ dfs (m + 1) (m - 1) m2,
        toL X ψ = inner ℂ vj ψ • vi + inner ℂ vi ψ • vj ∧
        toL Y ψ = I • (inner ℂ vj ψ • vi - inner ℂ vi ψ • vj) ∧
        toL Z ψ = inner ℂ vi ψ • vi - inner ℂ vj ψ • vj := by
  have hJn : LegalJ (m + 1) (m - 1) := ⟨by omega, by omega⟩
  have hvi_ne : vi ≠ 0 := by intro h; rw [h, norm_zero] at hnvi; norm_num at hnvi
  have hvj_ne : vj ≠ 0 := by intro h; rw [h, norm_zero] at hnvj; norm_num at hnvj
  let u : ℝ := α.re; let v : ℝ := α.im; let r2 : ℝ := u ^ 2 + v ^ 2
  have hr2_pos : 0 < r2 := by
    have hns : ‖α‖ ^ 2 = r2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hns]; positivity
  have hr2_ne : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  have hα_eq : α = (u : ℂ) + (v : ℂ) * I := (Complex.re_add_im α).symm
  have hα_conj : starRingEnd ℂ α = (u : ℂ) - (v : ℂ) * I := by rw [hα_eq]; simp [sub_eq_add_neg]
  let X : Mat (m + 1) := ((-u / r2 : ℝ) : ℂ) • K' + ((v / r2 : ℝ) : ℂ) • K
  let Y : Mat (m + 1) := ((v / r2 : ℝ) : ℂ) • K' + ((u / r2 : ℝ) : ℂ) • K
  let Z : Mat (m + 1) := ((1 / 2 : ℝ) : ℂ) • (I • (X * Y - Y * X))
  have hX_mem : X ∈ sectorSet (m + 1) (m - 1) :=
    sectorSet_add (sectorSet_real_smul _ hK'_mem) (sectorSet_real_smul _ hK_mem)
  have hY_mem : Y ∈ sectorSet (m + 1) (m - 1) :=
    sectorSet_add (sectorSet_real_smul _ hK'_mem) (sectorSet_real_smul _ hK_mem)
  have hZ_mem : Z ∈ sectorSet (m + 1) (m - 1) :=
    sectorSet_real_smul (1 / 2 : ℝ) (sectorSet_i_comm_right hX_mem hY_mem.1 hY_mem.2.1)
  have hXvi : toL X vi = vj := by
    simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hK'vi, hKvi, smul_smul, ← add_smul]
    have hc : (((-u / r2 : ℝ) : ℂ) * -α + ((v / r2 : ℝ) : ℂ) * -(I * α)) = 1 := by
      rw [hα_eq]; push_cast; field_simp [hr2_ne]; dsimp [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, one_smul]
  have hXvj : toL X vj = vi := by
    simp only [X, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hK'vj, hKvj, smul_smul, ← add_smul]
    have hc : (((-u / r2 : ℝ) : ℂ) * -starRingEnd ℂ α + ((v / r2 : ℝ) : ℂ) * (I * starRingEnd ℂ α)) = 1 := by
      rw [hα_conj]; push_cast; field_simp [hr2_ne]; dsimp [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, one_smul]
  have hYvi : toL Y vi = (-I) • vj := by
    simp only [Y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hK'vi, hKvi, smul_smul, ← add_smul]
    have hc : (((v / r2 : ℝ) : ℂ) * -α + ((u / r2 : ℝ) : ℂ) * -(I * α)) = -I := by
      rw [hα_eq]; push_cast; field_simp [hr2_ne]; dsimp [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc]
  have hYvj : toL Y vj = I • vi := by
    simp only [Y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hK'vj, hKvj, smul_smul, ← add_smul]
    have hc : (((v / r2 : ℝ) : ℂ) * -starRingEnd ℂ α + ((u / r2 : ℝ) : ℂ) * (I * starRingEnd ℂ α)) = I := by
      rw [hα_conj]; push_cast; field_simp [hr2_ne]; dsimp [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc]
  have hZvi : toL Z vi = vi := by
    simp only [Z, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toL_mul, hYvi, hXvi, hXvj, hYvj, smul_smul, ← sub_smul]
    have hc : ((1 / 2 : ℝ) : ℂ) * I * (-I - I) = 1 := by push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, one_smul]
  have hZvj : toL Z vj = -vj := by
    simp only [Z, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toL_mul, hYvj, hXvj, hXvi, hYvi, smul_smul, ← sub_smul]
    have hc : ((1 / 2 : ℝ) : ℂ) * I * (I - -I) = -1 := by push_cast; ring_nf; rw [Complex.I_sq]
    rw [hc, neg_one_smul]
  refine ⟨X, hX_mem, Y, hY_mem, Z, hZ_mem, ?_⟩
  let P_prop : Submodule ℂ (Vec (m + 1)) :=
    { carrier := {ψ |
        toL X ψ = inner ℂ vj ψ • vi + inner ℂ vi ψ • vj ∧
        toL Y ψ = I • (inner ℂ vj ψ • vi - inner ℂ vi ψ • vj) ∧
        toL Z ψ = inner ℂ vi ψ • vi - inner ℂ vj ψ • vj}
      add_mem' := by
        rintro ψ1 ψ2 ⟨h1X, h1Y, h1Z⟩ ⟨h2X, h2Y, h2Z⟩; refine ⟨?_, ?_, ?_⟩
        · simp only [map_add, h1X, h2X, inner_add_right, add_smul]; abel
        · simp only [map_add, h1Y, h2Y, inner_add_right, add_smul, smul_sub, smul_add]; abel
        · simp only [map_add, h1Z, h2Z, inner_add_right, add_smul]; abel
      zero_mem' := by simp
      smul_mem' := by
        rintro c ψ ⟨hX, hY, hZ⟩; refine ⟨?_, ?_, ?_⟩
        · simp only [map_smul, hX, inner_smul_right, smul_add, smul_smul]
        · simp only [map_smul, hY, inner_smul_right, smul_sub, smul_smul]; congr 1 <;> congr 1 <;> ring
        · simp only [map_smul, hZ, inner_smul_right, smul_sub, smul_smul] }
  have hle : dfs (m + 1) (m - 1) m2 ≤ P_prop := by
    rw [← (path_basis (m + 1) (by omega)).2.2 (m - 1) hJn m2 hm2, iSup_le_iff]
    intro r; rw [iSup_le_iff]; rintro ⟨hr, hrend⟩; intro ψ hψ
    by_cases hrT : r = pT
    · subst hrT; obtain ⟨c, rfl⟩ := eq_smul_1d hdim_pT hvi hvi_ne hψ
      refine P_prop.smul_mem c ?_
      change toL X vi = _ ∧ toL Y vi = _ ∧ toL Z vi = _
      rw [hXvi, hYvi, hZvi, inner_self_eq_norm_sq_to_K, hnvi, hvj_vi_orth]; simp [neg_smul]
    · by_cases hrB : r = pB
      · subst hrB; obtain ⟨c, rfl⟩ := eq_smul_1d hdim_pB hvj hvj_ne hψ
        refine P_prop.smul_mem c ?_
        change toL X vj = _ ∧ toL Y vj = _ ∧ toL Z vj = _
        rw [hXvj, hYvj, hZvj, inner_self_eq_norm_sq_to_K, hnvj, hvi_vj_orth]; simp
      · obtain ⟨hKψ, hK'ψ⟩ := hother_zero r hr hrend hrT hrB ψ hψ
        have hXψ : toL X ψ = 0 := by simp [X, hKψ, hK'ψ]
        have hYψ : toL Y ψ = 0 := by simp [Y, hKψ, hK'ψ]
        have hZψ : toL Z ψ = 0 := by
          dsimp only [Z]
          rw [map_smul, map_smul, map_sub, LinearMap.smul_apply, LinearMap.smul_apply,
            LinearMap.sub_apply, toL_mul, toL_mul, hXψ, hYψ, map_zero, map_zero, sub_self, smul_zero, smul_zero]
        have ho1 : inner ℂ vi ψ = 0 :=
          (isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pT r hpT hr (Ne.symm hrT) m2)) vi hvi ψ hψ
        have ho2 : inner ℂ vj ψ = 0 :=
          (isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pB r hpB hr (Ne.symm hrB) m2)) vj hvj ψ hψ
        change toL X ψ = _ ∧ toL Y ψ = _ ∧ toL Z ψ = _
        rw [hXψ, hYψ, hZψ, ho1, ho2]; simp
  exact fun ψ hψ => hle hψ

private lemma top_sector_su2_on_pair {m : ℕ} (hm4 : 4 ≤ m) (hind : SectorUniversal m)
    (hbelow : ∀ m2 : ℤ, LegalM (m - 3) m2 → ReachesSu (m + 1) (m - 3) m2)
    {m2 : ℤ} (hm2 : LegalM (m - 1) m2)
    {pT pB : Fin (m + 1) → ℕ} (hpT : IsPath pT) (hpB : IsPath pB)
    (hpre : ∀ k : Fin (m + 1), (k : ℕ) < m - 1 → pT k = pB k)
    (hT3 : pT ⟨m - 2, by omega⟩ = m - 1) (hT2 : pT ⟨m - 1, by omega⟩ = m) (hT1 : pT ⟨m, by omega⟩ = m - 1)
    (hB2 : pB ⟨m - 1, by omega⟩ = m - 2) (hB1 : pB ⟨m, by omega⟩ = m - 1)
    {vi vj : Vec (m + 1)}
    (hvi : vi ∈ pathSpace pT m2) (hvj : vj ∈ pathSpace pB m2)
    (hnvi : ‖vi‖ = 1) (hnvj : ‖vj‖ = 1) :
    ∃ X ∈ sectorSet (m + 1) (m - 1), ∃ Y ∈ sectorSet (m + 1) (m - 1), ∃ Z ∈ sectorSet (m + 1) (m - 1),
      ∀ ψ ∈ dfs (m + 1) (m - 1) m2,
        toL X ψ = inner ℂ vj ψ • vi + inner ℂ vi ψ • vj ∧
        toL Y ψ = I • (inner ℂ vj ψ • vi - inner ℂ vi ψ • vj) ∧
        toL Z ψ = inner ℂ vi ψ • vi - inner ℂ vj ψ • vj := by
  have hJn : LegalJ (m + 1) (m - 1) := ⟨by omega, by omega⟩
  -- Construct a BB path qK in DFS_{m+1}(m - 1): starts 1, 0, 1, 2, ..., m - 2, m - 1? Wait: length m+1!
  -- At i=0: 1; i=1: 0; i≥2: i - 1! Check: at i = m - 2 -> m - 3; i = m - 1 -> m - 2; i = m -> m - 1!
  let qK : Fin (m + 1) → ℕ := fun i => if (i : ℕ) = 0 then 1 else (i : ℕ) - 1
  have hqK : IsPath qK := by
    refine ⟨fun _ => by simp [qK], fun k hk => ?_⟩
    dsimp [qK]
    by_cases hk0 : (k : ℕ) = 0
    · simp [hk0]
    · simp [hk0]; left; omega
  have hqK_end : qK ⟨m, by omega⟩ = m - 1 := by dsimp [qK]; rw [if_neg (by omega)]
  have hqK_mid : qK ⟨m - 1, by omega⟩ = m - 2 := by dsimp [qK]; rw [if_neg (by omega)]; omega
  have hqK_prev : qK ⟨m - 2, by omega⟩ = m - 3 := by dsimp [qK]; rw [if_neg (by omega)]; omega
  have hdim_qK : finrank ℂ (pathSpace qK m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 qK hqK m2
      (by rw [show qK ⟨m + 1 - 1, by omega⟩ = m - 1 from hqK_end]; exact hm2)
  obtain ⟨vk, hvk, hnvk⟩ := ex_unit_1d hdim_qK
  set B := dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2)
  set T := dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m m
  have hmem_B : ∀ (r : Fin (m + 1) → ℕ), r ⟨m, by omega⟩ = m - 1 → r ⟨m - 1, by omega⟩ = m - 2 →
      ∀ v ∈ pathSpace r m2, v ∈ B := by
    intro r h1 h2 v hv
    refine ⟨pSp_le_dfs_end (by omega) h1 hv, ?_⟩
    have hk := (mem_pSp.mp hv).1 ⟨m - 1, by omega⟩
    have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
    rw [hm1, h2] at hk; exact mem_CE.mpr hk
  have hvj_B : vj ∈ B := hmem_B pB hB1 hB2 vj hvj
  have hvk_B : vk ∈ B := hmem_B qK hqK_end hqK_mid vk hvk
  have hvi_T : vi ∈ T := by
    refine ⟨pSp_le_dfs_end (by omega) hT1 hvi, ?_⟩
    have hk := (mem_pSp.mp hvi).1 ⟨m - 1, by omega⟩
    have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
    rw [hm1, hT2] at hk; exact mem_CE.mpr hk
  have hC0_su : IsSuOn B (rankOne vj vj - rankOne vk vk) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (rankOne vj vj - rankOne vk vk)ᴴ = _
      rw [Matrix.conjTranspose_sub, rankOne_conjTranspose, rankOne_conjTranspose]
    · intro ψ _; simp only [map_sub, LinearMap.sub_apply, rankOne_apply]
      exact B.sub_mem (B.smul_mem _ hvj_B) (B.smul_mem _ hvk_B)
    · intro ψ hψ; rw [mem_orthogonal] at hψ
      simp [rankOne_apply, hψ vj hvj_B, hψ vk hvk_B]
    · rw [Matrix.trace_sub, rankOne_trace, rankOne_trace,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnvj, hnvk, sub_self]
  obtain ⟨C, hC_mem, hC_B, hC_T⟩ := reaches_su_B_independent hm4 hind hbelow hm2 hC0_su
  set E : Mat (m + 1) := exchange ⟨m - 1, by omega⟩ ⟨m, by omega⟩
  have hE_herm : E.IsHermitian := exchange_isHermitian _ _
  have hE_ne : (⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hE_lie : I • E ∈ exchangeLie (m + 1) := exchange_mem_exchangeLie hE_ne
  set K := I • (E * C - C * E)
  set K' := I • (K * C - C * K)
  have hK_mem : K ∈ sectorSet (m + 1) (m - 1) := sectorSet_i_comm_left hE_herm hE_lie hC_mem
  have hK'_mem : K' ∈ sectorSet (m + 1) (m - 1) := sectorSet_i_comm_right hK_mem hC_mem.1 hC_mem.2.1
  -- Compute K and K' on vi and vj
  have hpBT_ne : pB ≠ pT := fun h => by have := congrFun h ⟨m - 1, by omega⟩; omega
  have hpB_qK_ne : pB ≠ qK := fun h => by
    have h1 := congrFun h ⟨m - 2, by omega⟩
    have hB3 : pB ⟨m - 2, by omega⟩ = m - 1 := (hpre ⟨m - 2, by omega⟩ (by dsimp; omega)).symm.trans hT3
    omega
  have hvi_vj_orth : inner ℂ vi vj = 0 :=
    (isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pT pB hpT hpB hpBT_ne.symm m2)) vi hvi vj hvj
  have hvj_vi_orth : inner ℂ vj vi = 0 := by rw [← inner_conj_symm, hvi_vj_orth, map_zero]
  have hvj_vk_orth : inner ℂ vj vk = 0 :=
    (isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pB qK hpB hqK hpB_qK_ne m2)) vj hvj vk hvk
  have hvk_vj_orth : inner ℂ vk vj = 0 := by rw [← inner_conj_symm, hvj_vk_orth, map_zero]
  have hlast := (exchange_last_two (m + 1) (by omega) (m - 1) m2 hm2).2.2.2 (by omega)
    pT pB hpT hpB (fun k hk => hpre k (by omega))
    (by have h : (⟨m + 1 - 3, by omega⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ := by ext; dsimp; omega
        rw [h]; exact hT3)
    (by have h : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
        rw [h]; omega)
    hT1
    (by have h : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
        rw [h]; omega)
    hB1
  have hE_pres : ∀ v ∈ pathSpace pT m2 ⊔ pathSpace pB m2,
      toL E v ∈ pathSpace pT m2 ⊔ pathSpace pB m2 := fun v hv => by
    simpa [E] using hlast.1 v hv
  set α : ℂ := inner ℂ vj (toL E vi)
  have hα_pos : 0 < ‖α‖ := by
    have hnorm : ‖α‖ = Real.sin (Real.arctan (2 * Real.sqrt (((m - 1 : ℕ) : ℝ) / 2 *
        (((m - 1 : ℕ) : ℝ) / 2 + 1)))) := by simpa [α, E] using (hlast.2 vi hvi vj hvj hnvi hnvj).2.2
    rw [hnorm]
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have harg : 0 < 2 * Real.sqrt (((m - 1 : ℕ) : ℝ) / 2 * (((m - 1 : ℕ) : ℝ) / 2 + 1)) := by positivity
    exact Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.mpr harg)
      ((Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos]))
  have hdim_pT : finrank ℂ (pathSpace pT m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pT hpT m2
      (by rw [show pT ⟨m + 1 - 1, by omega⟩ = m - 1 from hT1]; exact hm2)
  have hdim_pB : finrank ℂ (pathSpace pB m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pB hpB m2
      (by rw [show pB ⟨m + 1 - 1, by omega⟩ = m - 1 from hB1]; exact hm2)
  have hvi_ne : vi ≠ 0 := by intro h; rw [h, norm_zero] at hnvi; norm_num at hnvi
  have hvj_ne : vj ≠ 0 := by intro h; rw [h, norm_zero] at hnvj; norm_num at hnvj
  have hexpand : ∀ v ∈ pathSpace pT m2 ⊔ pathSpace pB m2,
      v = inner ℂ vi v • vi + inner ℂ vj v • vj := by
    intro v hv; rw [mem_sup] at hv; rcases hv with ⟨v1, hv1, v2, hv2, rfl⟩
    obtain ⟨c1, rfl⟩ := eq_smul_1d hdim_pT hvi hvi_ne hv1
    obtain ⟨c2, rfl⟩ := eq_smul_1d hdim_pB hvj hvj_ne hv2
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      hnvi, hnvj, hvi_vj_orth, hvj_vi_orth]; simp
  have hEvi : toL E vi = inner ℂ vi (toL E vi) • vi + α • vj :=
    hexpand _ (hE_pres vi (Submodule.mem_sup_left hvi))
  have hEvj : toL E vj = starRingEnd ℂ α • vi + inner ℂ vj (toL E vj) • vj := by
    have h1 := hexpand _ (hE_pres vj (Submodule.mem_sup_right hvj))
    have hconj : inner ℂ vi (toL E vj) = starRingEnd ℂ α := by
      rw [← toL_herm_in hE_herm, inner_conj_symm]
    rwa [hconj] at h1
  have hCvi : toL C vi = 0 := hC_T vi hvi_T
  have hCvj : toL C vj = vj := by
    rw [hC_B vj hvj_B]; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, hnvj, hvk_vj_orth]
  have hKvi : toL K vi = (-(I * α)) • vj := by
    dsimp only [K]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toL_mul, toL_mul, hCvi, map_zero, zero_sub, hEvi, map_add, map_smul, map_smul,
      hCvi, hCvj, smul_zero, zero_add, smul_neg, smul_smul, ← neg_smul]
  have hKvj : toL K vj = (I * starRingEnd ℂ α) • vi := by
    dsimp only [K]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toL_mul, toL_mul, hCvj, hEvj, map_add, map_smul, map_smul,
      hCvi, hCvj, smul_zero, zero_add, add_sub_cancel_right, smul_smul]
  have hK'vi : toL K' vi = (-α) • vj := by
    dsimp only [K']
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toL_mul, toL_mul, hCvi, map_zero, zero_sub, hKvi, map_smul, hCvj,
      smul_neg, smul_smul, ← neg_smul]
    congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hK'vj : toL K' vj = (-starRingEnd ℂ α) • vi := by
    dsimp only [K']
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toL_mul, toL_mul, hCvj, hKvj, map_smul, hCvi, smul_zero, sub_zero, smul_smul]
    congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hEvk : toL E vk = vk := by
    have hlt := (exchange_last_two (m + 1) (by omega) (m - 1) m2 hm2).2.1 qK hqK
      (by have : (⟨m + 1 - 3, by omega⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ := by ext; dsimp; omega
          rw [this]; omega)
      (by have : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
          rw [this]; omega)
      hqK_end vk hvk
    simpa [E] using hlt
  have hKvk : toL K vk = 0 := by
    have hCvk : toL C vk = -vk := by
      rw [hC_B vk hvk_B]; simp [rankOne_apply, hvj_vk_orth, inner_self_eq_norm_sq_to_K, hnvk]
    dsimp only [K]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toL_mul, toL_mul, hCvk, map_neg, hEvk, hCvk, sub_self, smul_zero]
  have hother_zero : ∀ r : Fin (m + 1) → ℕ, IsPath r → r ⟨m, by omega⟩ = m - 1 →
      r ≠ pT → r ≠ pB → ∀ v ∈ pathSpace r m2,
        toL K v = 0 ∧ toL K' v = 0 := by
    intro r hr hrend hrT hrB v hv
    obtain ⟨hr_mid, hr_prev⟩ := other_path_is_BB hm4 hpT hpB hr hpre hT3 hT2 hT1 hB2 hB1 hrend hrT hrB
    have hEv : toL E v = v := by
      have hlt := (exchange_last_two (m + 1) (by omega) (m - 1) m2 hm2).2.1 r hr
        (by have : (⟨m + 1 - 3, by omega⟩ : Fin (m + 1)) = ⟨m - 2, by omega⟩ := by ext; dsimp; omega
            rw [this]; exact hr_prev)
        (by have : (⟨m + 1 - 2, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by ext; dsimp; omega
            rw [this]; omega)
        hrend v hv
      simpa [E] using hlt
    have hv_B : v ∈ B := hmem_B r hrend hr_mid v hv
    have hoj : inner ℂ vj v = 0 :=
      (isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pB r hpB hr hrB.symm m2)) vj hvj v hv
    have hCv : toL C v = -(inner ℂ vk v) • vk := by
      rw [hC_B v hv_B, map_sub, LinearMap.sub_apply, rankOne_apply, rankOne_apply, hoj, zero_smul,
        zero_sub, neg_smul]
    have hKv : toL K v = 0 := by
      dsimp only [K]
      rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        toL_mul, toL_mul, hEv, hCv, map_smul, hEvk, sub_self, smul_zero]
    have hK'v : toL K' v = 0 := by
      dsimp only [K']
      rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        toL_mul, toL_mul, hKv, map_zero, hCv, map_smul, hKvk, smul_zero, sub_self, smul_zero]
    exact ⟨hKv, hK'v⟩
  exact su2_from_K_K' hm4 hm2 hvi hvj hnvi hnvj hvi_vj_orth hvj_vi_orth hpT hpB hdim_pT hdim_pB
    hα_pos hK_mem hK'_mem hKvi hKvj hK'vi hK'vj hother_zero

/-! ### Part 5: Applying `enlarging_lemma` via an orthonormal basis with `e 0 = vi`, `e 1 = vj` -/

private lemma exists_onb_with_pair {m : ℕ} (hm4 : 4 ≤ m) {D : Submodule ℂ (Vec (m + 1))}
    (hdimD : finrank ℂ D = m) {vi vj : Vec (m + 1)}
    (hvi : vi ∈ D) (hvj : vj ∈ D) (hnvi : ‖vi‖ = 1) (hnvj : ‖vj‖ = 1) (horth : inner ℂ vi vj = 0) :
    ∃ e : Fin m → Vec (m + 1),
      e ⟨0, by omega⟩ = vi ∧ e ⟨1, by omega⟩ = vj ∧
      (∀ k, e k ∈ D) ∧ (∀ k l, inner ℂ (e k) (e l) = if k = l then 1 else 0) ∧
      (∀ ψ ∈ D, ψ = ∑ k : Fin m, inner ℂ (e k) ψ • e k) := by
  let P2 : Submodule ℂ (Vec (m + 1)) := Submodule.span ℂ {vi, vj}
  let W := D ⊓ P2ᗮ
  have hP2_le : P2 ≤ D := by
    rw [Submodule.span_le]; rintro x (rfl | rfl) <;> assumption
  have hP2_dim : finrank ℂ P2 = 2 := by
    have hli : LinearIndependent ℂ (![vi, vj] : Fin 2 → Vec (m + 1)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have h1 := congrArg (inner ℂ vi) hg; have h2 := congrArg (inner ℂ vj) hg
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnvi,
        horth, inner_zero_right] at h1
      rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hnvj,
        ← inner_conj_symm, horth, map_zero, inner_zero_right] at h2
      simp only [RCLike.ofReal_one, one_pow, mul_one, mul_zero, add_zero, zero_add] at h1 h2
      intro i; fin_cases i
      · exact h1
      · exact h2
    have hP2_eq : P2 = Submodule.span ℂ (Set.range ![vi, vj]) := by
      dsimp only [P2]; congr 1; ext x; simp [Fin.exists_fin_two, or_comm]
    rw [hP2_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hD_sup : P2 ⊔ W = D := by
    apply le_antisymm (sup_le hP2_le inf_le_left)
    intro d hd
    have hmem : d ∈ P2 ⊔ P2ᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rw [mem_sup] at hmem; rcases hmem with ⟨p, hp, w, hw, rfl⟩
    have hwD : w ∈ D := by
      have : w = (p + w) - p := by abel
      rw [this]; exact D.sub_mem hd (hP2_le hp)
    exact Submodule.add_mem_sup hp ⟨hwD, hw⟩
  have hW_dim : finrank ℂ W = m - 2 := by
    have hinf : P2 ⊓ W = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hx1, _, hx2⟩
      change x ∈ P2ᗮ at hx2; rw [mem_orthogonal] at hx2
      change x = 0; exact inner_self_eq_zero.mp (hx2 x hx1)
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq P2 W
    rw [hD_sup, hinf, finrank_bot, add_zero, hP2_dim, hdimD] at hsum; omega
  let eW0 : OrthonormalBasis (Fin (finrank ℂ W)) ℂ W := stdOrthonormalBasis ℂ W
  let e : Fin m → Vec (m + 1) := fun k =>
    if (k : ℕ) = 0 then vi else if (k : ℕ) = 1 then vj else (eW0 ⟨k.1 - 2, by omega⟩ : Vec (m + 1))
  have he_mem : ∀ k, e k ∈ D := fun k => by
    dsimp only [e]; split_ifs
    · exact hvi
    · exact hvj
    · exact (eW0 _).2.1
  have he_inner : ∀ k l, inner ℂ (e k) (e l) = if k = l then 1 else 0 := by
    have horth_W : ∀ x, inner ℂ vi (eW0 x : Vec (m + 1)) = 0 ∧ inner ℂ vj (eW0 x : Vec (m + 1)) = 0 := fun x => by
      have hx : (eW0 x : Vec (m + 1)) ∈ P2ᗮ := (eW0 x).2.2; rw [mem_orthogonal] at hx
      exact ⟨hx vi (Submodule.subset_span (by simp)), hx vj (Submodule.subset_span (by simp))⟩
    have hji : inner ℂ vj vi = 0 := by rw [← inner_conj_symm, horth, map_zero]
    intro k l; dsimp only [e]
    by_cases hkl : k = l
    · subst hkl; rw [if_pos rfl, inner_self_eq_norm_sq_to_K]; split_ifs
      · simp [hnvi]
      · simp [hnvj]
      · have h1 : ‖(eW0 ⟨k.1 - 2, by omega⟩ : Vec (m + 1))‖ = 1 := eW0.orthonormal.1 _; simp [h1]
    · rw [if_neg hkl]; split_ifs with hk0 hl0 hk1 hl1
      · exact absurd (Fin.ext (by omega)) hkl
      · exact horth
      · exact (horth_W _).1
      · exact hji
      · exact absurd (Fin.ext (by omega)) hkl
      · exact (horth_W _).2
      · rw [← inner_conj_symm, (horth_W _).1, map_zero]
      · rw [← inner_conj_symm, (horth_W _).2, map_zero]
      · exact eW0.orthonormal.2 (fun h => hkl (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  have he_expand : ∀ ψ ∈ D, ψ = ∑ k : Fin m, inner ℂ (e k) ψ • e k := by
    have hli : LinearIndependent ℂ (fun k : Fin m => (⟨e k, he_mem k⟩ : D)) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hval := congrArg (Subtype.val : D → Vec (m + 1)) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero] at hval
      intro k; have hk := congrArg (inner ℂ (e k)) hval
      rw [inner_sum, inner_zero_right, Finset.sum_eq_single k] at hk
      · rw [inner_smul_right, he_inner k k, if_pos rfl, mul_one] at hk; exact hk
      · intro l _ hlk; rw [inner_smul_right, he_inner k l, if_neg hlk.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hspan : Submodule.span ℂ (Set.range e) = D := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact he_mem k
      · have hli' : LinearIndependent ℂ e := by
          rw [Fintype.linearIndependent_iff]; intro g hg
          exact Fintype.linearIndependent_iff.mp hli g (Subtype.ext (by simpa using hg))
        rw [finrank_span_eq_card hli', Fintype.card_fin, hdimD]
    intro ψ hψ
    have hdiff_orth : ψ - ∑ k : Fin m, inner ℂ (e k) ψ • e k ∈ (Submodule.span ℂ (Set.range e))ᗮ := by
      rw [mem_orthogonal]; intro u hu
      have hle : Submodule.span ℂ (Set.range e) ≤
          LinearMap.ker ((innerSL ℂ (ψ - ∑ k : Fin m, inner ℂ (e k) ψ • e k)).toLinearMap) := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        change inner ℂ (ψ - ∑ l : Fin m, inner ℂ (e l) ψ • e l) (e k) = 0
        rw [← inner_conj_symm]
        have h0 : inner ℂ (e k) (ψ - ∑ l : Fin m, inner ℂ (e l) ψ • e l) = 0 := by
          rw [inner_sub_right, inner_sum, Finset.sum_eq_single k]
          · rw [inner_smul_right, he_inner k k, if_pos rfl, mul_one, sub_self]
          · intro l _ hlk; rw [inner_smul_right, he_inner k l, if_neg hlk.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ k) h
        rw [h0, map_zero]
      have h1 : inner ℂ (ψ - ∑ k : Fin m, inner ℂ (e k) ψ • e k) u = 0 := hle hu
      rw [← inner_conj_symm, h1, map_zero]
    rw [hspan] at hdiff_orth
    have hdiff_mem : ψ - ∑ k : Fin m, inner ℂ (e k) ψ • e k ∈ D :=
      D.sub_mem hψ (D.sum_mem fun k _ => D.smul_mem _ (he_mem k))
    rw [mem_orthogonal] at hdiff_orth
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff_orth _ hdiff_mem))
  exact ⟨e, by simp [e], by simp [e], he_mem, he_inner, he_expand⟩

private lemma reaches_su_via_enlarging {m : ℕ} (hm4 : 4 ≤ m) {m2 : ℤ}
    (hdimD : finrank ℂ (dfs (m + 1) (m - 1) m2) = m)
    {vi vj : Vec (m + 1)}
    (hvi : vi ∈ dfs (m + 1) (m - 1) m2) (hvj : vj ∈ dfs (m + 1) (m - 1) m2)
    (hnvi : ‖vi‖ = 1) (hnvj : ‖vj‖ = 1) (horth : inner ℂ vi vj = 0)
    (hsu_B : ∀ H0 : Mat (m + 1),
      IsSuOn (dfs (m + 1) (m - 1) m2 ⊓ (Submodule.span ℂ {vi})ᗮ) H0 →
      ∃ X ∈ sectorSet (m + 1) (m - 1),
        ∀ ψ ∈ dfs (m + 1) (m - 1) m2, toL X ψ = toL H0 ψ)
    (hsu_pair : ∃ X ∈ sectorSet (m + 1) (m - 1), ∃ Y ∈ sectorSet (m + 1) (m - 1),
      ∃ Z ∈ sectorSet (m + 1) (m - 1),
      ∀ ψ ∈ dfs (m + 1) (m - 1) m2,
        toL X ψ = inner ℂ vj ψ • vi + inner ℂ vi ψ • vj ∧
        toL Y ψ = I • (inner ℂ vj ψ • vi - inner ℂ vi ψ • vj) ∧
        toL Z ψ = inner ℂ vi ψ • vi - inner ℂ vj ψ • vj) :
    ReachesSu (m + 1) (m - 1) m2 := by
  let D := dfs (m + 1) (m - 1) m2
  obtain ⟨e, he0_eq, he1_eq, he_mem, he_inner, he_expand⟩ :=
    exists_onb_with_pair hm4 hdimD hvi hvj hnvi hnvj horth
  -- Extension map extD : Matrix (Fin m) (Fin m) ℂ → Matrix (Qubits (m+1)) (Qubits (m+1)) ℂ
  let extD : Matrix (Fin m) (Fin m) ℂ → Mat (m + 1) :=
    fun M => ∑ r : Fin m, ∑ s : Fin m, M r s • rankOne (e r) (e s)
  have hextD_apply : ∀ M : Matrix (Fin m) (Fin m) ℂ, ∀ k : Fin m,
      toL (extD M) (e k) = ∑ r : Fin m, M r k • e r := by
    intro M k
    simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, smul_smul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [he_inner k k, if_pos rfl, mul_one]
    · intro s _ hsk; rw [he_inner s k, if_neg hsk, mul_zero, zero_smul]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hextD_add : ∀ M N, extD (M + N) = extD M + extD N := fun M N => by
    simp only [extD, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  have hextD_smul : ∀ (c : ℂ) M, extD (c • M) = c • extD M := fun c M => by
    simp only [extD, Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum]
  have hextD_mul : ∀ M N, extD (M * N) = extD M * extD N := fun M N => by
    apply Matrix.toEuclideanLin.injective; ext ψ : 1
    have hmem : ψ ∈ D ⊔ Dᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
    rw [mem_sup] at hmem; rcases hmem with ⟨d, hd, w, hw, rfl⟩
    have hzero : ∀ B, toL (extD B) w = 0 := fun B => by
      rw [mem_orthogonal] at hw
      simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
      exact Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => by rw [hw (e s) (he_mem s), zero_smul, smul_zero]
    rw [map_add, toL_mul, map_add, hzero, hzero, add_zero, add_zero]
    conv_lhs => rw [he_expand d hd]
    conv_rhs => rw [he_expand d hd]
    simp only [map_sum, map_smul, hextD_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Matrix.mul_apply, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Finset.smul_sum, smul_smul, mul_comm]
  have hextD_herm : ∀ M, M.IsHermitian → (extD M).IsHermitian := fun M hM => by
    change (extD M)ᴴ = extD M
    simp only [extD, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, rankOne_conjTranspose]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1; simpa [conjTranspose_apply] using congrFun (congrFun hM r) s
  have hextD_trace : ∀ M, (extD M).trace = M.trace := fun M => by
    simp only [extD, Matrix.trace_sum, Matrix.trace_smul, rankOne_trace, smul_eq_mul]
    change ∑ r : Fin m, ∑ s : Fin m, M r s * inner ℂ (e s) (e r) = ∑ r : Fin m, M r r
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [he_inner r r, if_pos rfl, mul_one]
    · intro s _ hsr; rw [he_inner s r, if_neg hsr, mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  -- Define Lie subalgebra L_sub of Matrix (Fin m) (Fin m) ℂ realized by i X for X ∈ sectorSet (m+1) (m-1)
  let L_sub : LieSubalgebra ℝ (Matrix (Fin m) (Fin m) ℂ) :=
    { carrier := {M | ∃ X ∈ sectorSet (m + 1) (m - 1),
        ∀ ψ ∈ D, toL (I • X) ψ = toL (extD M) ψ}
      zero_mem' := ⟨0, sectorSet_zero _ _, fun _ _ => by simp [extD]⟩
      add_mem' := by
        rintro M1 M2 ⟨X1, hX1, h1⟩ ⟨X2, hX2, h2⟩
        refine ⟨X1 + X2, sectorSet_add hX1 hX2, fun ψ hψ => ?_⟩
        rw [smul_add, map_add, LinearMap.add_apply, h1 ψ hψ, h2 ψ hψ, hextD_add, map_add, LinearMap.add_apply]
      smul_mem' := by
        rintro r M ⟨X, hX, h⟩
        refine ⟨(r : ℂ) • X, sectorSet_real_smul r hX, fun ψ hψ => ?_⟩
        have h1 : I • ((r : ℂ) • X) = (r : ℂ) • (I • X) := by rw [smul_smul, smul_smul, mul_comm]
        have h2 : r • M = (r : ℂ) • M := rfl
        rw [h1, h2, hextD_smul]
        rw [map_smul (Matrix.toEuclideanLin) (r : ℂ), map_smul (Matrix.toEuclideanLin) (r : ℂ),
          LinearMap.smul_apply, LinearMap.smul_apply, h ψ hψ]
      lie_mem' := by
        rintro M1 M2 ⟨X1, hX1, h1⟩ ⟨X2, hX2, h2⟩
        refine ⟨I • (X1 * X2 - X2 * X1), sectorSet_i_comm_right hX1 hX2.1 hX2.2.1, fun ψ hψ => ?_⟩
        have hbr : I • (I • (X1 * X2 - X2 * X1)) =
            (I • X1) * (I • X2) - (I • X2) * (I • X1) := by
          rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
        have hM1_maps : toL (I • X1) ψ ∈ D := by
          rw [map_smul, LinearMap.smul_apply]; exact D.smul_mem _ (maps_dfs hX1.2.1 hψ)
        have hM2_maps : toL (I • X2) ψ ∈ D := by
          rw [map_smul, LinearMap.smul_apply]; exact D.smul_mem _ (maps_dfs hX2.2.1 hψ)
        change toL (I • (I • (X1 * X2 - X2 * X1))) ψ =
          toL (extD (M1 * M2 - M2 * M1)) ψ
        rw [hbr, sub_eq_add_neg (M1 * M2), ← neg_one_smul ℂ, hextD_add, hextD_smul, neg_one_smul,
          ← sub_eq_add_neg, hextD_mul, hextD_mul, map_sub, map_sub, LinearMap.sub_apply,
          LinearMap.sub_apply, toL_mul, toL_mul,
          toL_mul, toL_mul,
          h1 _ hM2_maps, h2 _ hM1_maps, h1 ψ hψ, h2 ψ hψ] }
  -- Show every a with IsSuOn (span {ket 0})ᗮ a satisfies i a ∈ L_sub
  let k0 : ESp (Fin m) := ket (⟨0, by omega⟩ : Fin m)
  let k1 : ESp (Fin m) := ket (⟨1, by omega⟩ : Fin m)
  have hL_contains_a : ∀ a : Matrix (Fin m) (Fin m) ℂ,
      IsSuOn (Submodule.span ℂ {k0})ᗮ a → I • a ∈ L_sub := by
    intro a ha
    have ha0_col : ∀ r : Fin m, a r ⟨0, by omega⟩ = 0 := by
      intro r
      have hk0_orth : k0 ∈ ((Submodule.span ℂ {k0})ᗮ)ᗮ := by
        rw [mem_orthogonal]; intro u hu
        rw [mem_orthogonal] at hu; rw [← inner_conj_symm, hu k0 (Submodule.mem_span_singleton_self _), map_zero]
      have h0 : toL a k0 = 0 := ha.2.2.1 k0 hk0_orth
      have hr := congrFun (congrArg WithLp.ofLp h0) r
      simpa [k0, ket, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hr
    have ha0_row : ∀ s : Fin m, a ⟨0, by omega⟩ s = 0 := by
      intro s
      have hh := congrFun (congrFun ha.1.eq s) ⟨0, by omega⟩
      simp only [conjTranspose_apply] at hh
      rw [ha0_col s] at hh; exact star_eq_zero.mp hh
    have hext_su : IsSuOn (D ⊓ (Submodule.span ℂ {vi})ᗮ) (extD a) := by
      refine ⟨hextD_herm a ha.1, ?_, ?_, by rw [hextD_trace, ha.2.2.2]⟩
      · intro ψ hψ
        have hmemD : toL (extD a) ψ ∈ D := by
          simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
          exact D.sum_mem fun r _ => D.sum_mem fun s _ => D.smul_mem _ (D.smul_mem _ (he_mem r))
        refine ⟨hmemD, ?_⟩
        change toL (extD a) ψ ∈ (Submodule.span ℂ {vi})ᗮ
        rw [mem_orthogonal]; intro u hu
        rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨c, rfl⟩
        rw [inner_smul_left]
        have h0 : inner ℂ vi (toL (extD a) ψ) = 0 := by
          rw [← he0_eq]
          simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            rankOne_apply, inner_sum, inner_smul_right]
          refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
          by_cases hr0 : r = ⟨0, by omega⟩
          · subst hr0; rw [ha0_row s, zero_mul]
          · rw [he_inner ⟨0, by omega⟩ r, if_neg (Ne.symm hr0), mul_zero, mul_zero]
        rw [h0, mul_zero]
      · intro ψ hψ
        have hmem1 : ψ ∈ D ⊔ Dᗮ := by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial
        rw [mem_sup] at hmem1; rcases hmem1 with ⟨d, hd, w, hw, rfl⟩
        rw [mem_orthogonal] at hψ hw
        have hdw : ∀ k : Fin m, (k : ℕ) ≠ 0 → inner ℂ (e k) (d + w) = 0 := by
          intro k hk0
          have hek_in : e k ∈ D ⊓ (Submodule.span ℂ {vi})ᗮ := by
            refine ⟨he_mem k, ?_⟩
            change e k ∈ (Submodule.span ℂ {vi})ᗮ
            rw [mem_orthogonal]; intro u hu
            rw [Submodule.mem_span_singleton] at hu; rcases hu with ⟨c, rfl⟩
            rw [inner_smul_left, ← he0_eq, he_inner ⟨0, by omega⟩ k,
              if_neg (fun h => hk0 (congrArg Fin.val h).symm), mul_zero]
          exact hψ (e k) hek_in
        simp only [extD, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
        by_cases hs0 : (s : ℕ) = 0
        · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
          rw [hs_eq, ha0_col r, zero_smul]
        · rw [hdw s hs0, zero_smul, smul_zero]
    obtain ⟨X, hX_mem, hX_eq⟩ := hsu_B (extD a) hext_su
    refine ⟨X, hX_mem, fun ψ hψ => ?_⟩
    rw [hextD_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hX_eq ψ hψ]
  -- Show every b with IsSuOn (span {ket 0, ket 1}) b satisfies i b ∈ L_sub
  obtain ⟨Xp, hXp, Yp, hYp, Zp, hZp, hact_p⟩ := hsu_pair
  have hL_contains_b : ∀ b : Matrix (Fin m) (Fin m) ℂ,
      IsSuOn (Submodule.span ℂ {k0, k1}) b → I • b ∈ L_sub := by
    intro b hb
    have hb_col : ∀ s : Fin m, (s : ℕ) ≠ 0 → (s : ℕ) ≠ 1 → ∀ r : Fin m, b r s = 0 := by
      intro s hs0 hs1 r
      have hks_orth : ket s ∈ (Submodule.span ℂ {k0, k1})ᗮ := by
        rw [mem_orthogonal]; intro u hu
        have hle : Submodule.span ℂ ({k0, k1} : Set (ESp (Fin m))) ≤
            LinearMap.ker ((innerSL ℂ (ket s)).toLinearMap) := by
          rw [Submodule.span_le]; rintro _ (rfl | rfl)
          · change inner ℂ (ket s) k0 = 0
            have hne0 : s ≠ ⟨0, by omega⟩ := fun h => hs0 (congrArg Fin.val h)
            simp [k0, ket, EuclideanSpace.inner_single_left, hne0]
          · change inner ℂ (ket s) k1 = 0
            have hne1 : s ≠ ⟨1, by omega⟩ := fun h => hs1 (congrArg Fin.val h)
            simp [k1, ket, EuclideanSpace.inner_single_left, hne1]
        have h0 : inner ℂ (ket s) u = 0 := hle hu
        rw [← inner_conj_symm, h0, map_zero]
      have h0 := congrFun (congrArg WithLp.ofLp (hb.2.2.1 (ket s) hks_orth)) r
      simpa [ket, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using h0
    have hb_row : ∀ r : Fin m, (r : ℕ) ≠ 0 → (r : ℕ) ≠ 1 → ∀ s : Fin m, b r s = 0 := by
      intro r hr0 hr1 s
      have hh := congrFun (congrFun hb.1.eq s) r
      simp only [conjTranspose_apply] at hh
      rw [hb_col r hr0 hr1 s] at hh; exact star_eq_zero.mp hh
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hb00_im : (b i0 i0).im = 0 := by
      have hh := congrFun (congrFun hb.1.eq i0) i0
      simp only [conjTranspose_apply, Complex.star_def] at hh
      have := congrArg Complex.im hh; simp at this; linarith
    have hb11_eq : b i1 i1 = -b i0 i0 := by
      have htr : ∑ r : Fin m, b r r = 0 := hb.2.2.2
      have hsum : ∑ r : Fin m, b r r = b i0 i0 + b i1 i1 := by
        rw [Finset.sum_eq_add i0 i1]
        · intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
        · intro r _ ⟨hr0, hr1⟩
          exact hb_col r (fun h => hr0 (Fin.ext h)) (fun h => hr1 (Fin.ext h)) r
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at htr; exact eq_neg_of_add_eq_zero_right htr
    have hb10_eq : b i1 i0 = starRingEnd ℂ (b i0 i1) := by
      have hh := congrFun (congrFun hb.1.eq i1) i0
      simpa [conjTranspose_apply] using hh.symm
    let cx : ℝ := (b i0 i1).re
    let cy : ℝ := (b i0 i1).im
    let cz : ℝ := (b i0 i0).re
    let Xb := (cx : ℂ) • Xp + (cy : ℂ) • Yp + (cz : ℂ) • Zp
    have hXb_mem : Xb ∈ sectorSet (m + 1) (m - 1) :=
      sectorSet_add (sectorSet_add (sectorSet_real_smul cx hXp) (sectorSet_real_smul cy hYp))
        (sectorSet_real_smul cz hZp)
    refine ⟨Xb, hXb_mem, fun ψ hψ => ?_⟩
    rw [hextD_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1
    -- Verify Xb ψ = extD b ψ on D by checking on basis vectors e k!
    have hact_k : ∀ k : Fin m, toL Xb (e k) = toL (extD b) (e k) := by
      have he0 : e i0 = vi := he0_eq
      have he1 : e i1 = vj := he1_eq
      have hi01_ne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hb00_eq : b i0 i0 = (cz : ℂ) := Complex.ext rfl (by simp [cz, hb00_im])
      have hb01_val : b i0 i1 = (cx : ℂ) + I * (cy : ℂ) := by
        rw [← Complex.re_add_im (b i0 i1)]; dsimp only [cx, cy]; ring
      have hb10_val : b i1 i0 = (cx : ℂ) - I * (cy : ℂ) := by rw [hb10_eq, hb01_val]; simp [sub_eq_add_neg]
      intro k; rw [hextD_apply]; have hact := hact_p (e k) (he_mem k)
      by_cases hk0 : k = i0
      · subst hk0; rw [Finset.sum_eq_add i0 i1 hi01_ne (fun r _ ⟨h0, h1⟩ => by rw [hb_row r (fun h => h0 (Fin.ext h)) (fun h => h1 (Fin.ext h)), zero_smul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
        have hi00 : inner ℂ vi (e i0) = 1 := by rw [← he0, he_inner, if_pos rfl]
        have hi10 : inner ℂ vj (e i0) = 0 := by rw [← he1, he_inner, if_neg hi01_ne.symm]
        simp only [Xb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
        rw [hact.1, hact.2.1, hact.2.2, hi00, hi10, he0, he1, hb00_eq, hb10_val]
        simp only [zero_smul, one_smul, zero_add, zero_sub, smul_neg, sub_zero, sub_smul, smul_smul]
        rw [mul_comm (cy : ℂ) I]; abel
      · by_cases hk1 : k = i1
        · subst hk1; rw [Finset.sum_eq_add i0 i1 hi01_ne (fun r _ ⟨h0, h1⟩ => by rw [hb_row r (fun h => h0 (Fin.ext h)) (fun h => h1 (Fin.ext h)), zero_smul]) (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
          have hi01 : inner ℂ vi (e i1) = 0 := by rw [← he0, he_inner, if_neg hi01_ne]
          have hi11 : inner ℂ vj (e i1) = 1 := by rw [← he1, he_inner, if_pos rfl]
          simp only [Xb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
          rw [hact.1, hact.2.1, hact.2.2, hi01, hi11, he0, he1, hb11_eq, hb00_eq, hb01_val]
          simp only [zero_smul, one_smul, add_zero, sub_zero, zero_sub, smul_neg, add_smul, neg_smul, smul_smul]
          rw [mul_comm (cy : ℂ) I]
        · have hi0k : inner ℂ vi (e k) = 0 := by rw [← he0, he_inner, if_neg (Ne.symm hk0)]
          have hi1k : inner ℂ vj (e k) = 0 := by rw [← he1, he_inner, if_neg (Ne.symm hk1)]
          simp only [Xb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hact.1, hact.2.1, hact.2.2, hi0k, hi1k, zero_smul, add_zero, sub_self, smul_zero]
          exact (Finset.sum_eq_zero fun r _ => by rw [hb_col k (fun h => hk0 (Fin.ext h)) (fun h => hk1 (Fin.ext h)) r, zero_smul]).symm
    conv_lhs => rw [he_expand ψ hψ]
    conv_rhs => rw [he_expand ψ hψ]
    simp only [map_sum, map_smul, hact_k]
  -- Apply M14 (enlarging_lemma)
  have hon : Orthonormal ℂ ![k0, k1] := by
    rw [orthonormal_iff_ite]
    intro a b
    fin_cases a <;> fin_cases b <;>
      simp [k0, k1, ket, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hspan_le : LieSubalgebra.lieSpan ℝ (Matrix (Fin m) (Fin m) ℂ)
      {M | ∃ a b : Matrix (Fin m) (Fin m) ℂ, IsSuOn (Submodule.span ℂ {k0})ᗮ a ∧
        IsSuOn (Submodule.span ℂ {k0, k1}) b ∧ M = ⁅I • a, I • b⁆} ≤ L_sub := by
    rw [LieSubalgebra.lieSpan_le]
    rintro M ⟨a, b, ha, hb, rfl⟩
    exact L_sub.lie_mem (hL_contains_a a ha) (hL_contains_b b hb)
  -- Finally prove ReachesSu (m + 1) (m - 1) m2
  intro A hA
  let Bmat : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r s => inner ℂ (e r) (toL A (e s))
  have hBmat_ext : ∀ ψ ∈ D, toL (extD Bmat) ψ = toL A ψ := by
    intro ψ hψ
    conv_lhs => rw [he_expand ψ hψ]
    conv_rhs => rw [he_expand ψ hψ]
    simp only [map_sum, map_smul, hextD_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; exact (he_expand _ (hA.2.1 (e k) (he_mem k))).symm
  have hBmat_herm : Bmat.IsHermitian := by
    change Bmatᴴ = Bmat; ext r s
    simp only [Bmat, conjTranspose_apply, of_apply]
    rw [← inner_conj_symm, toL_herm_in hA.1, Complex.star_def, starRingEnd_self_apply]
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
    hspan_le ((enlarging_lemma (ι := Fin m) (by simp; omega) k0 k1 hon Bmat).mpr ⟨hBmat_herm, hBmat_trace⟩)
  obtain ⟨X, hX_mem, hX_eq⟩ := hmem_L
  refine ⟨X, hX_mem, fun ψ hψ => ?_⟩
  have h1 := hX_eq ψ hψ
  rw [hextD_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hBmat_ext ψ hψ] at h1
  exact smul_right_injective _ Complex.I_ne_zero h1

end SpecialTopSectorAux

open SpecialTopSectorAux

theorem solution (n : ℕ) (hn : 5 ≤ n) (hind : SectorUniversal (n - 1))
    (hbelow : ∀ m2 : ℤ, LegalM (n - 4) m2 → ReachesSu n (n - 4) m2) :
    (∀ m2 : ℤ, LegalM (n - 2) m2 → Module.finrank ℂ (dfs n (n - 2) m2) = n - 1) ∧
    (∀ m2 : ℤ, LegalM (n - 2) m2 → ReachesSu n (n - 2) m2) := by
  cases n with
  | zero => omega
  | succ m =>
  have hm4 : 4 ≤ m := by omega
  have hm_eq1 : m + 1 - 1 = m := by omega
  have hm_eq2 : m + 1 - 2 = m - 1 := by omega
  have hm_eq4 : m + 1 - 4 = m - 3 := by omega
  rw [hm_eq1] at hind
  rw [hm_eq4] at hbelow
  have hdim : ∀ m2 : ℤ, LegalM (m - 1) m2 → finrank ℂ (dfs (m + 1) (m - 1) m2) = m := by
    intro m2 hm2
    have hJ : LegalJ (m + 1) (m - 1) := ⟨by omega, by omega⟩
    have h1 := (dfs_finrank (m + 1)).1 (m - 1) hJ m2 hm2
    have ha : (m + 1 + (m - 1)) / 2 + 1 = m + 1 := by omega
    have hb : (m + 1 - (m - 1)) / 2 = 1 := by omega
    have hc : m - 1 + 1 = m := by omega
    rw [ha, hb, hc, Nat.factorial_one, mul_one] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (m + 1)) h1
  refine ⟨fun m2 hm2 => by rw [hm_eq2, hm_eq1]; exact hdim m2 (by rwa [← hm_eq2]),
    fun m2 hm2 => ?_⟩
  rw [hm_eq2] at hm2 ⊢
  -- Construct the unique BT path pT and TB path pB in DFS_{m+1}(m - 1)
  let pT : Fin (m + 1) → ℕ := fun i => if (i : ℕ) < m then (i : ℕ) + 1 else m - 1
  let pB : Fin (m + 1) → ℕ := fun i =>
    if (i : ℕ) < m - 1 then (i : ℕ) + 1 else if (i : ℕ) = m - 1 then m - 2 else m - 1
  have hpT : IsPath pT := by
    refine ⟨fun _ => by simp [pT]; omega, fun k hk => ?_⟩
    dsimp [pT]
    by_cases h1 : (k : ℕ) + 1 < m
    · rw [if_pos h1, if_pos (by omega)]; left; rfl
    · rw [if_neg h1, if_pos (by omega)]; right; omega
  have hpB : IsPath pB := by
    refine ⟨fun _ => by simp [pB]; omega, fun k hk => ?_⟩
    dsimp [pB]
    by_cases h1 : (k : ℕ) + 1 < m - 1
    · rw [if_pos h1, if_pos (by omega)]; left; rfl
    · by_cases h0 : (k : ℕ) < m - 1
      · rw [if_neg h1, if_pos (by omega), if_pos h0]; right; omega
      · rw [if_neg h1, if_neg (by omega), if_neg h0, if_pos (by omega)]; left; omega
  have hT3 : pT ⟨m - 2, by omega⟩ = m - 1 := by dsimp [pT]; rw [if_pos (by omega)]; omega
  have hT2 : pT ⟨m - 1, by omega⟩ = m := by dsimp [pT]; rw [if_pos (by omega)]; omega
  have hT1 : pT ⟨m, by omega⟩ = m - 1 := by dsimp [pT]; rw [if_neg (by omega)]
  have hB2 : pB ⟨m - 1, by omega⟩ = m - 2 := by dsimp [pB]; rw [if_neg (by omega), if_pos rfl]
  have hB1 : pB ⟨m, by omega⟩ = m - 1 := by dsimp [pB]; rw [if_neg (by omega), if_neg (by omega)]
  have hpre : ∀ k : Fin (m + 1), (k : ℕ) < m - 1 → pT k = pB k := fun k hk => by
    dsimp [pT, pB]; rw [if_pos (by omega), if_pos hk]
  have hdim_pT : finrank ℂ (pathSpace pT m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pT hpT m2
      (by rw [show pT ⟨m + 1 - 1, by omega⟩ = m - 1 from hT1]; exact hm2)
  have hdim_pB : finrank ℂ (pathSpace pB m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pB hpB m2
      (by rw [show pB ⟨m + 1 - 1, by omega⟩ = m - 1 from hB1]; exact hm2)
  obtain ⟨vi, hvi, hnvi⟩ := ex_unit_1d hdim_pT
  obtain ⟨vj, hvj, hnvj⟩ := ex_unit_1d hdim_pB
  have hpTB_ne : pT ≠ pB := fun h => by have := congrFun h ⟨m - 1, by omega⟩; omega
  have horth : inner ℂ vi vj = 0 :=
    (isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pT pB hpT hpB hpTB_ne m2)) vi hvi vj hvj
  have hJn : LegalJ (m + 1) (m - 1) := ⟨by omega, by omega⟩
  have hD_split : (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m m) ⊔
      (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2)) = dfs (m + 1) (m - 1) m2 := by
    apply le_antisymm (sup_le inf_le_left inf_le_left)
    have hpb := (path_basis (m + 1) (by omega)).2.2 (m - 1) hJn m2 hm2
    conv_lhs => rw [← hpb]
    rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨hp, hp1⟩
    have hst := hp.2 ⟨m - 1, by omega⟩ (by dsimp; omega)
    have hlast : p ⟨(⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1, by dsimp; omega⟩ = m - 1 := by
      convert hp1 using 2; ext; dsimp; omega
    rw [hlast] at hst; intro v hv
    have hv_cas : v ∈ CE (m + 1) m (p ⟨m - 1, by omega⟩) := by
      have hk := (mem_pSp.mp hv).1 ⟨m - 1, by omega⟩
      have hm1 : (⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1 = m := by dsimp; omega
      rw [hm1] at hk; exact mem_CE.mpr hk
    rcases hst with hup | hdn
    · exact Submodule.mem_sup_right ⟨pSp_le_dfs_end (by omega) hp1 hv, by rwa [show p ⟨m - 1, by omega⟩ = m - 2 by omega] at hv_cas⟩
    · exact Submodule.mem_sup_left ⟨pSp_le_dfs_end (by omega) hp1 hv, by rwa [show p ⟨m - 1, by omega⟩ = m by omega] at hv_cas⟩
  -- Show D ⊓ (span {vi})ᗮ = D ⊓ CE (m + 1) m (m - 2)
  have hB_eq : dfs (m + 1) (m - 1) m2 ⊓ (Submodule.span ℂ {vi})ᗮ =
      dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2) := by
    have hT_span : dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m m = Submodule.span ℂ {vi} := by
      rw [dfs_inf_CE (by omega) hJn hm2]
      have huniq : ∀ p : Fin (m + 1) → ℕ, IsPath p → p ⟨m, by omega⟩ = m - 1 →
          p ⟨m - 1, by omega⟩ = m → p = pT := by
        intro p hp hp1 hp2
        have hup := path_up_to_top (k := m) (by omega) (isPath_init hp) (by simpa [Fin.init] using hp2)
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · have h1 : p (Fin.last m) = m - 1 := by convert hp1 using 2; ext; simp
          have h2 : pT (Fin.last m) = m - 1 := by convert hT1 using 2; ext; simp
          rw [h1, h2]
        · have hj := hup j; simp only [Fin.init] at hj
          dsimp [pT]; rw [if_pos j.isLt]; exact hj
      apply le_antisymm
      · rw [iSup_le_iff]; intro p; rw [iSup_le_iff]; rintro ⟨hp, hp1, hp2⟩
        rw [huniq p hp hp1 hp2]
        intro x hx
        have hvi_ne : vi ≠ 0 := by intro h; rw [h, norm_zero] at hnvi; norm_num at hnvi
        obtain ⟨c, rfl⟩ := eq_smul_1d hdim_pT hvi hvi_ne hx
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self vi)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hle : pathSpace pT m2 ≤ ⨆ (p : Fin (m + 1) → ℕ)
            (_ : IsPath p ∧ p ⟨m, by omega⟩ = m - 1 ∧ p ⟨m - 1, by omega⟩ = m), pathSpace p m2 :=
          le_iSup₂_of_le pT (⟨hpT, hT1, hT2⟩ : IsPath pT ∧ pT ⟨m, by omega⟩ = m - 1 ∧ pT ⟨m - 1, by omega⟩ = m) le_rfl
        exact hle hvi
    apply le_antisymm
    · rintro x ⟨hxD, hxorth⟩
      have hmem : x ∈ (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m m) ⊔
          (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2)) := by rw [hD_split]; exact hxD
      rw [mem_sup] at hmem; rcases hmem with ⟨t, ht, b, hb, rfl⟩
      have hb_orth : b ∈ (Submodule.span ℂ {vi})ᗮ := by
        rw [← hT_span, mem_orthogonal]; intro u hu
        exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) m m (m - 2) (by omega))) u hu.2 b hb.2
      have ht_orth : t ∈ (Submodule.span ℂ {vi})ᗮ := by
        have : t = (t + b) - b := by abel
        rw [this]; exact (Submodule.span ℂ {vi})ᗮ.sub_mem hxorth hb_orth
      rw [mem_orthogonal] at ht_orth
      have ht0 : t = 0 := inner_self_eq_zero.mp (ht_orth t (by rwa [← hT_span]))
      simpa [ht0] using hb
    · rintro x ⟨hxD, hxB⟩
      refine ⟨hxD, ?_⟩
      change x ∈ (Submodule.span ℂ {vi})ᗮ
      rw [← hT_span, mem_orthogonal]; intro u hu
      exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) m m (m - 2) (by omega))) u hu.2 x hxB
  refine reaches_su_via_enlarging hm4 (hdim m2 hm2)
    (pSp_le_dfs_end (by omega) hT1 hvi)
    (pSp_le_dfs_end (by omega) hB1 hvj)
    hnvi hnvj horth ?_
    (top_sector_su2_on_pair hm4 hind hbelow hm2 hpT hpB hpre hT3 hT2 hT1 hB2 hB1 hvi hvj hnvi hnvj)
  intro H0 hH0
  rw [hB_eq] at hH0
  obtain ⟨X, hX_mem, hX_B, hX_T⟩ := reaches_su_B_independent hm4 hind hbelow hm2 hH0
  refine ⟨X, hX_mem, fun ψ hψ => ?_⟩
  have hmem : ψ ∈ (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m m) ⊔
      (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2)) := by rw [hD_split]; exact hψ
  rw [mem_sup] at hmem; rcases hmem with ⟨t, ht, b, hb, rfl⟩
  have ht_orth : t ∈ (dfs (m + 1) (m - 1) m2 ⊓ CE (m + 1) m (m - 2))ᗮ := by
    rw [mem_orthogonal]; intro u hu
    exact (isOrtho_iff_inner_eq.mp (casimir_ortho (m + 1) m (m - 2) m (by omega))) u hu.2 t ht.2
  rw [map_add, map_add, hX_T t ht, hX_B b hb, hH0.2.2.1 t ht_orth]
