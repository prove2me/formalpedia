-- Prove2me | solution 1 for CollectiveDFS.mix_partner_su2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T03:37:23.354118+00:00
-- url     : https://prove2.me/submissions/0ce81f29-272b-4811-8ca0-ebec78bc2067

import Mathlib
import Definitions.hex_68.hex_6d.Def_CollectiveDFS_SectorUniversal
import Definitions.hex_1e.hex_2e.Def_CollectiveDFS_IsPath
import Definitions.hex_55.hex_83.Def_CollectiveDFS_pathSpace
import Theorems.hex_9b.hex_29.Thm_CollectiveDFS_exchange_commute_collective
import Theorems.hex_ca.hex_08.Thm_CollectiveDFS_dfs_finrank
import Theorems.hex_a0.hex_fc.Thm_CollectiveDFS_path_basis
import Theorems.hex_c2.hex_f8.Thm_CollectiveDFS_exchange_last_two

attribute [local instance 100] LieRing.ofAssociativeRing

open QAlgorithms CollectiveDFS
open scoped Matrix

namespace MixPartnerSu2Aux

/-! ### Part 1: Basic matrix, Hermitian, and `sectorSet` algebra -/

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (1 : Matrix ι ι ℂ) v = v := by
  ext x; simp

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (A * B) ψ = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B ψ) := by
  ext x; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin Aᴴ v) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    dotProduct, Pi.star_apply, Matrix.mulVec, Matrix.conjTranspose_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma toEuclideanLin_hermitian_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (u v : EuclideanSpace ℂ ι) :
    inner ℂ (Matrix.toEuclideanLin A u) v = inner ℂ u (Matrix.toEuclideanLin A v) := by
  rw [inner_toEuclideanLin_left, hA.eq]

private lemma exchange_isHermitian {n : ℕ} (a b : Fin n) : (exchange a b).IsHermitian := by
  change (exchange a b)ᴴ = exchange a b
  ext x y
  simp only [Matrix.conjTranspose_apply, exchange, Matrix.of_apply]
  have hiff : (y = x ∘ Equiv.swap a b) ↔ (x = y ∘ Equiv.swap a b) := by
    constructor <;> intro h <;> subst h <;> ext i <;> simp
  by_cases h : x = y ∘ Equiv.swap a b
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, star_zero]

private lemma exchange_mem_exchangeLie {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    Complex.I • exchange a b ∈ exchangeLie n :=
  LieSubalgebra.subset_lieSpan ⟨a, b, hab, rfl⟩

private lemma i_comm_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I • (A * B - B * A)).IsHermitian := by
  change (Complex.I • (A * B - B * A))ᴴ = Complex.I • (A * B - B * A)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq]
  have hI : star Complex.I = -Complex.I := by simp
  rw [hI, neg_smul, ← smul_neg, neg_sub]

private lemma i_comm_mem_exchangeLie {n : ℕ} {A B : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : Complex.I • A ∈ exchangeLie n) (hB : Complex.I • B ∈ exchangeLie n) :
    Complex.I • (Complex.I • (A * B - B * A)) ∈ exchangeLie n := by
  have hbr : ⁅Complex.I • A, Complex.I • B⁆ ∈ exchangeLie n :=
    (exchangeLie n).lie_mem hA hB
  have heq : ⁅Complex.I • A, Complex.I • B⁆ = Complex.I • (Complex.I • (A * B - B * A)) := by
    change (Complex.I • A) * (Complex.I • B) - (Complex.I • B) * (Complex.I • A) = _
    rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
  rwa [← heq]

private lemma i_comm_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) :
    (Complex.I • (A * B - B * A)).trace = 0 := by
  rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]

private lemma sectorSet_add {n j2 : ℕ} {A B : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : A ∈ sectorSet n j2) (hB : B ∈ sectorSet n j2) :
    A + B ∈ sectorSet n j2 := by
  refine ⟨hA.1.add hB.1, ?_, ?_, ?_⟩
  · rw [smul_add]; exact (exchangeLie n).add_mem hA.2.1 hB.2.1
  · intro ψ hψ; simp [hA.2.2.1 ψ hψ, hB.2.2.1 ψ hψ]
  · rw [Matrix.trace_add, hA.2.2.2, hB.2.2.2, add_zero]

private lemma sectorSet_real_smul {n j2 : ℕ} (r : ℝ) {A : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : A ∈ sectorSet n j2) :
    ((r : ℂ) • A) ∈ sectorSet n j2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.1.eq]
  · have heq : Complex.I • ((r : ℂ) • A) = r • (Complex.I • A) := by
      rw [smul_smul, mul_comm, ← smul_smul, Complex.coe_smul]
    rw [heq]
    exact (exchangeLie n).smul_mem r hA.2.1
  · intro ψ hψ
    rw [map_smul, LinearMap.smul_apply, hA.2.2.1 ψ hψ, smul_zero]
  · rw [Matrix.trace_smul, hA.2.2.2, smul_zero]

private lemma sectorSet_sub {n j2 : ℕ} {A B : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : A ∈ sectorSet n j2) (hB : B ∈ sectorSet n j2) :
    A - B ∈ sectorSet n j2 := by
  rw [sub_eq_add_neg]
  have hneg : -B = ((-1 : ℝ) : ℂ) • B := by simp
  rw [hneg]
  exact sectorSet_add hA (sectorSet_real_smul (-1 : ℝ) hB)

private lemma commute_partialCasimir_of_mem_exchangeLie {n : ℕ}
    {A : Matrix (Qubits n) (Qubits n) ℂ} (hA : Complex.I • A ∈ exchangeLie n) :
    Commute A (partialCasimir n n) := by
  have hS : ∀ α : Fin 3, Commute A (partialS n n α) := by
    intro α
    have hc := (exchange_commute_collective n).2.2.2 (Complex.I • A) hA α
    change (Complex.I • A) * partialS n n α = partialS n n α * (Complex.I • A) at hc
    rw [smul_mul_assoc, mul_smul_comm] at hc
    exact smul_right_injective _ Complex.I_ne_zero hc
  unfold partialCasimir
  refine Commute.sum_right _ _ _ fun α _ => ?_
  exact ((hS α).smul_right (1 / 2 : ℂ)).pow_right 2

private lemma mapsTo_spinSector_of_commute {n j2 : ℕ} {A : Matrix (Qubits n) (Qubits n) ℂ}
    (hc : Commute A (partialCasimir n n)) {ψ : EuclideanSpace ℂ (Qubits n)}
    (hψ : ψ ∈ spinSector n j2) :
    Matrix.toEuclideanLin A ψ ∈ spinSector n j2 := by
  simp only [spinSector, casimirEigenspace, LinearMap.mem_ker, map_sub, map_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero] at hψ ⊢
  rw [← toEuclideanLin_mul_apply, ← hc.eq, toEuclideanLin_mul_apply, hψ, map_smul]

private lemma mapsTo_orth_of_hermitian_mapsTo {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {U : Submodule ℂ (EuclideanSpace ℂ ι)}
    (hU : ∀ ψ ∈ U, Matrix.toEuclideanLin A ψ ∈ U) {φ : EuclideanSpace ℂ ι} (hφ : φ ∈ Uᗮ) :
    Matrix.toEuclideanLin A φ ∈ Uᗮ := by
  rw [Submodule.mem_orthogonal] at hφ ⊢
  intro u hu
  rw [← toEuclideanLin_hermitian_inner hA]
  exact hφ (Matrix.toEuclideanLin A u) (hU u hu)

private lemma sectorSet_i_comm_right {n j2 : ℕ} {A B : Matrix (Qubits n) (Qubits n) ℂ}
    (hA : A ∈ sectorSet n j2) (hBherm : B.IsHermitian)
    (hBlie : Complex.I • B ∈ exchangeLie n) :
    Complex.I • (A * B - B * A) ∈ sectorSet n j2 := by
  refine ⟨i_comm_isHermitian hA.1 hBherm, i_comm_mem_exchangeLie hA.2.1 hBlie, ?_,
    i_comm_trace A B⟩
  intro ψ hψ
  have hBorth : Matrix.toEuclideanLin B ψ ∈ (spinSector n j2)ᗮ :=
    mapsTo_orth_of_hermitian_mapsTo hBherm
      (fun u hu => mapsTo_spinSector_of_commute (commute_partialCasimir_of_mem_exchangeLie hBlie) hu)
      hψ
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    toEuclideanLin_mul_apply, hA.2.2.1 ψ hψ, hA.2.2.1 _ hBorth, map_zero, sub_self, smul_zero]

/-! ### Part 2: `rankOne` operators and `IsSuOn` -/

private noncomputable def rankOne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun x y => u x * star (v y)

private lemma rankOne_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v ψ : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanLin (rankOne u v) ψ = inner ℂ v ψ • u := by
  ext x
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOne, Matrix.of_apply,
    PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma rankOne_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℂ ι) : (rankOne u u).IsHermitian := by
  change (rankOne u u)ᴴ = rankOne u u
  ext x y
  simp [rankOne, Matrix.conjTranspose_apply, mul_comm]

private lemma rankOne_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : EuclideanSpace ℂ ι) : (rankOne u u).trace = inner ℂ u u := by
  simp only [Matrix.trace, Matrix.diag, rankOne, Matrix.of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]

private lemma isSuOn_rankOne_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (EuclideanSpace ℂ ι)} {u v : EuclideanSpace ℂ ι}
    (hu : u ∈ U) (hv : v ∈ U) (hnu : ‖u‖ = 1) (hnv : ‖v‖ = 1) :
    IsSuOn U (rankOne u u - rankOne v v) := by
  refine ⟨(rankOne_isHermitian u).sub (rankOne_isHermitian v), ?_, ?_, ?_⟩
  · intro ψ _
    simp only [map_sub, LinearMap.sub_apply, rankOne_apply]
    exact U.sub_mem (U.smul_mem _ hu) (U.smul_mem _ hv)
  · intro ψ hψ
    rw [Submodule.mem_orthogonal] at hψ
    simp only [map_sub, LinearMap.sub_apply, rankOne_apply, hψ u hu, hψ v hv, zero_smul, sub_self]
  · rw [Matrix.trace_sub, rankOne_trace, rankOne_trace,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnu, hnv, sub_self]

/-! ### Part 3: `sMinus` / `sPlus` ladder operators and `SU(2)` equivariance -/

private lemma pauli_isHermitian (α : Fin 3) : (pauli α).IsHermitian := by
  fin_cases α <;>
  · ext a b; cases a <;> cases b <;>
      simp [Matrix.conjTranspose_apply, pauli, pauliX, pauliY, pauliZ]

private lemma onWire_isHermitian {n : ℕ} (i : Fin n) {A : Matrix Bool Bool ℂ}
    (hA : A.IsHermitian) : (onWire i A).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onWire, Matrix.of_apply]
  have hiff : (∀ k, k ≠ i → y k = x k) ↔ (∀ k, k ≠ i → x k = y k) :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  by_cases h : ∀ k, k ≠ i → x k = y k
  · rw [if_pos (hiff.mpr h), if_pos h]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA (x i)) (y i)
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

private lemma partialS_isHermitian (n k : ℕ) (α : Fin 3) :
    (partialS n k α).IsHermitian := by
  unfold partialS
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => onWire_isHermitian i (pauli_isHermitian α)

private lemma partialCasimir_isHermitian (n k : ℕ) : (partialCasimir n k).IsHermitian := by
  unfold partialCasimir
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  rw [hhalf, partialS_isHermitian n k α]

private lemma onWire_mul_same {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i A * onWire i B = onWire i (A * B) := by
  ext x y
  simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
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

private lemma onWire_commute_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (A B : Matrix Bool Bool ℂ) :
    Commute (onWire i A) (onWire j B) := by
  unfold Commute SemiconjBy
  ext x y
  simp only [Matrix.mul_apply, onWire, Matrix.of_apply]
  have h1 : ∑ z : Qubits n,
      (if ∀ k, k ≠ i → x k = z k then A (x i) (z i) else 0) *
      (if ∀ k, k ≠ j → z k = y k then B (z j) (y j) else 0) =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then A (x i) (y i) * B (x j) (y j) else 0 := by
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
  have h2 : ∑ z : Qubits n,
      (if ∀ k, k ≠ j → x k = z k then B (x j) (z j) else 0) *
      (if ∀ k, k ≠ i → z k = y k then A (z i) (y i) else 0) =
      if ∀ k, k ≠ j → k ≠ i → x k = y k then B (x j) (y j) * A (x i) (y i) else 0 := by
    by_cases hxy : ∀ k, k ≠ j → k ≠ i → x k = y k
    · rw [if_pos hxy]
      let z0 : Qubits n := Function.update x j (y j)
      rw [Finset.sum_eq_single z0]
      · have hx : ∀ k, k ≠ j → x k = z0 k := fun k hk => by simp [z0, Function.update_of_ne hk]
        have hy : ∀ k, k ≠ i → z0 k = y k := fun k hk => by
          by_cases hkj : k = j
          · subst hkj; simp [z0]
          · simp [z0, Function.update_of_ne hkj, hxy k hkj hk]
        rw [if_pos hx, if_pos hy]; simp [z0, Function.update_of_ne hij]
      · intro z _ hz
        by_cases hxz : ∀ k, k ≠ j → x k = z k
        · by_cases hzy : ∀ k, k ≠ i → z k = y k
          · exfalso; apply hz; ext k
            by_cases hkj : k = j
            · rw [hkj]; simp [z0, hzy j hij.symm]
            · simp [z0, Function.update_of_ne hkj, (hxz k hkj).symm]
          · simp [hzy]
        · simp [hxz]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hxz : ∀ k, k ≠ j → x k = z k
      · have hzy : ¬ ∀ k, k ≠ i → z k = y k := fun h =>
          hxy (fun k hkj hki => (hxz k hkj).trans (h k hki))
        simp [hzy]
      · simp [hxz]
  rw [h1, h2]
  have hiff : (∀ k, k ≠ i → k ≠ j → x k = y k) ↔ (∀ k, k ≠ j → k ≠ i → x k = y k) :=
    ⟨fun h k h1 h2 => h k h2 h1, fun h k h1 h2 => h k h2 h1⟩
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma onWire_smul {n : ℕ} (i : Fin n) (c : ℂ) (A : Matrix Bool Bool ℂ) :
    onWire i (c • A) = c • onWire i A := by
  ext x y; simp only [onWire, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma onWire_sub {n : ℕ} (i : Fin n) (A B : Matrix Bool Bool ℂ) :
    onWire i (A - B) = onWire i A - onWire i B := by
  ext x y; simp only [onWire, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

private lemma pauli_comm_01 : pauli 0 * pauli 1 - pauli 1 * pauli 0 = (2 * Complex.I) • pauli 2 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

private lemma pauli_comm_12 : pauli 1 * pauli 2 - pauli 2 * pauli 1 = (2 * Complex.I) • pauli 0 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;> ring

private lemma pauli_comm_20 : pauli 2 * pauli 0 - pauli 0 * pauli 2 = (2 * Complex.I) • pauli 1 := by
  ext a b; cases a <;> cases b <;>
    simp [pauli, pauliX, pauliY, pauliZ, Matrix.mul_apply] <;>
    (rw [mul_assoc, Complex.I_mul_I]; ring)

private lemma partialS_comm_gen (n k : ℕ) (α β γ : Fin 3)
    (hcomm : pauli α * pauli β - pauli β * pauli α = (2 * Complex.I) • pauli γ) :
    partialS n k α * partialS n k β - partialS n k β * partialS n k α =
      (2 * Complex.I) • partialS n k γ := by
  unfold partialS
  set S := Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := S) (t := S) (f := fun i j => onWire i (pauli β) * onWire j (pauli α))]
  rw [← Finset.sum_sub_distrib]
  have hinner : ∀ i ∈ S,
      (∑ j ∈ S, onWire i (pauli α) * onWire j (pauli β)) -
      (∑ j ∈ S, onWire j (pauli β) * onWire i (pauli α)) =
      (2 * Complex.I) • onWire i (pauli γ) := by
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
    Commute (partialCasimir n k) (partialS n k α) := by
  have hC : partialCasimir n k =
      (1 / 4 : ℂ) • (partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2) := by
    unfold partialCasimir; rw [Fin.sum_univ_three]
    simp only [sq, smul_mul_smul_comm, ← smul_add]; congr 1; norm_num
  rw [hC]; refine Commute.smul_left ?_ (1 / 4 : ℂ)
  fin_cases α
  · exact casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 0 1 2 pauli_comm_01)
      (partialS_comm_gen n k 2 0 1 pauli_comm_20)
  · have h := casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 1 2 0 pauli_comm_12)
      (partialS_comm_gen n k 0 1 2 pauli_comm_01)
    have heq : partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2 =
        partialS n k 1 ^ 2 + partialS n k 2 ^ 2 + partialS n k 0 ^ 2 := by abel
    rwa [heq]
  · have h := casimir_comm_helper _ _ _ _ (partialS_comm_gen n k 2 0 1 pauli_comm_20)
      (partialS_comm_gen n k 1 2 0 pauli_comm_12)
    have heq : partialS n k 0 ^ 2 + partialS n k 1 ^ 2 + partialS n k 2 ^ 2 =
        partialS n k 2 ^ 2 + partialS n k 0 ^ 2 + partialS n k 1 ^ 2 := by abel
    rwa [heq]

private lemma partialCasimir_commute_partialS_total (n k : ℕ) (α : Fin 3) :
    Commute (partialCasimir n k) (partialS n n α) := by
  have hsplit : partialS n n α = partialS n k α +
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

private noncomputable def sz (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • partialS n n 2

private noncomputable def sPlus (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • (partialS n n 0 + Complex.I • partialS n n 1)

private noncomputable def sMinus (n : ℕ) : Matrix (Qubits n) (Qubits n) ℂ :=
  (1 / 2 : ℂ) • (partialS n n 0 - Complex.I • partialS n n 1)

private lemma sPlus_conjTranspose (n : ℕ) : (sPlus n)ᴴ = sMinus n := by
  unfold sPlus sMinus
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    partialS_isHermitian n n 0, partialS_isHermitian n n 1]
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
  have hI : star Complex.I = -Complex.I := by simp
  rw [hhalf, hI, neg_smul, ← sub_eq_add_neg]

private lemma partialCasimir_commute_sMinus (n k : ℕ) :
    Commute (partialCasimir n k) (sMinus n) := by
  unfold sMinus
  exact ((partialCasimir_commute_partialS_total n k 0).sub_right
    ((partialCasimir_commute_partialS_total n k 1).smul_right Complex.I)).smul_right (1 / 2 : ℂ)

private lemma commute_sMinus_of_mem_exchangeLie {n : ℕ}
    {M : Matrix (Qubits n) (Qubits n) ℂ} (hM : Complex.I • M ∈ exchangeLie n) :
    Commute M (sMinus n) := by
  have hS : ∀ α : Fin 3, Commute M (partialS n n α) := by
    intro α
    have hc := (exchange_commute_collective n).2.2.2 (Complex.I • M) hM α
    change (Complex.I • M) * partialS n n α = partialS n n α * (Complex.I • M) at hc
    rw [smul_mul_assoc, mul_smul_comm] at hc
    exact smul_right_injective _ Complex.I_ne_zero hc
  unfold sMinus
  exact ((hS 0).sub_right ((hS 1).smul_right Complex.I)).smul_right (1 / 2 : ℂ)

private lemma sz_mul_sMinus (n : ℕ) : sz n * sMinus n = sMinus n * (sz n - 1) := by
  unfold sz sMinus
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hZX : Z * X - X * Z = (2 * Complex.I) • Y := partialS_comm_gen n n 2 0 1 pauli_comm_20
  have hZY : Z * Y - Y * Z = -(2 * Complex.I) • X := by
    have := congrArg Neg.neg (partialS_comm_gen n n 1 2 0 pauli_comm_12)
    simpa [sub_eq_add_neg, add_comm, neg_smul] using this
  have hcomm : Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z = (-2 : ℂ) • (X - Complex.I • Y) := by
    have hstep1 : Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z =
        (Z * X - X * Z) - Complex.I • (Z * Y - Y * Z) := by
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel
    rw [hstep1, hZX, hZY, smul_smul, smul_sub, smul_smul]
    have h1 : Complex.I * -(2 * Complex.I) = 2 := by
      calc Complex.I * -(2 * Complex.I) = -2 * (Complex.I * Complex.I) := by ring
        _ = -2 * (-1) := by rw [Complex.I_mul_I]
        _ = 2 := by ring
    have h2 : (-2 : ℂ) * Complex.I = -(2 * Complex.I) := by ring
    rw [h1, h2, neg_smul, neg_smul]; abel
  have hscaled := congrArg ((1 / 4 : ℂ) • ·) hcomm
  have hlhs : (1 / 4 : ℂ) • (Z * (X - Complex.I • Y) - (X - Complex.I • Y) * Z) =
      (1 / 2 : ℂ) • Z * ((1 / 2 : ℂ) • (X - Complex.I • Y)) -
      (1 / 2 : ℂ) • (X - Complex.I • Y) * ((1 / 2 : ℂ) • Z) := by
    rw [smul_sub, smul_mul_smul_comm, smul_mul_smul_comm]; norm_num
  have hrhs : (1 / 4 : ℂ) • ((-2 : ℂ) • (X - Complex.I • Y)) =
      -((1 / 2 : ℂ) • (X - Complex.I • Y)) := by
    rw [smul_smul, ← neg_smul]; congr 1; norm_num
  rw [hlhs, hrhs] at hscaled
  rw [mul_sub, mul_one, sub_eq_iff_eq_add.mp hscaled]; abel

private lemma sPlus_mul_sMinus_sub (n : ℕ) :
    sPlus n * sMinus n - sMinus n * sPlus n = (2 : ℂ) • sz n := by
  unfold sPlus sMinus sz
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hXY : X * Y - Y * X = (2 * Complex.I) • Z := partialS_comm_gen n n 0 1 2 pauli_comm_01
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
  have h1 : (X + Complex.I • Y) * (X - Complex.I • Y) -
      (X - Complex.I • Y) * (X + Complex.I • Y) = (-2 * Complex.I) • (X * Y - Y * X) := by
    simp only [add_mul, mul_sub, sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_add]
    have hc : (-2 * Complex.I : ℂ) = -(Complex.I + Complex.I) := by ring
    rw [hc, neg_smul, neg_smul, add_smul, add_smul]; abel
  rw [h1, hXY, smul_smul, smul_smul, smul_smul]
  congr 1
  calc (1 / 2 : ℂ) * (1 / 2) * (-2 * Complex.I) * (2 * Complex.I)
      = -(Complex.I * Complex.I) := by ring
    _ = -(-1) := by rw [Complex.I_mul_I]
    _ = 2 * (1 / 2) := by norm_num

private lemma sMinus_mul_sPlus (n : ℕ) :
    sMinus n * sPlus n = partialCasimir n n - sz n ^ 2 - sz n := by
  unfold sMinus sPlus sz partialCasimir
  rw [Fin.sum_univ_three]
  set X := partialS n n 0
  set Y := partialS n n 1
  set Z := partialS n n 2
  have hXY : X * Y - Y * X = (2 * Complex.I) • Z := partialS_comm_gen n n 0 1 2 pauli_comm_01
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hexp : (X - Complex.I • Y) * (X + Complex.I • Y) =
      X ^ 2 + Y ^ 2 + Complex.I • (X * Y - Y * X) := by
    simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, smul_smul, hI2, neg_smul, one_smul,
      sq, smul_sub]; abel
  rw [smul_mul_smul_comm, hexp, hXY, smul_smul]
  have hII : Complex.I * (2 * Complex.I) = -2 := by
    calc Complex.I * (2 * Complex.I) = 2 * (Complex.I * Complex.I) := by ring
      _ = 2 * (-1) := by rw [hI2]
      _ = -2 := by ring
  rw [hII]
  have hsq : ∀ A : Matrix (Qubits n) (Qubits n) ℂ, ((1 / 2 : ℂ) • A) ^ 2 = (1 / 4 : ℂ) • A ^ 2 := by
    intro A; rw [sq, sq, smul_mul_smul_comm]; norm_num
  rw [hsq X, hsq Y, hsq Z]
  have hq : (1 / 2 : ℂ) * (1 / 2) = 1 / 4 := by norm_num
  rw [hq, smul_add, smul_add, smul_smul]
  have h2 : (1 / 4 : ℂ) * (-2) = -(1 / 2) := by norm_num
  rw [h2, neg_smul]; abel

private lemma mem_casimirEigenspace_iff {n k j2 : ℕ} {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ casimirEigenspace n k j2 ↔
      Matrix.toEuclideanLin (partialCasimir n k) v =
        (((j2 : ℂ) / 2) * ((j2 : ℂ) / 2 + 1)) • v := by
  simp only [casimirEigenspace, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero]

private lemma mem_szEigenspace_iff {n : ℕ} {m2 : ℤ} {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ szEigenspace n m2 ↔
      Matrix.toEuclideanLin (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [szEigenspace, sz, LinearMap.mem_ker, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, toEuclideanLin_one_apply, sub_eq_zero]

private lemma mem_pathSpace_iff {n : ℕ} {p : Fin n → ℕ} {m2 : ℤ}
    {v : EuclideanSpace ℂ (Qubits n)} :
    v ∈ pathSpace p m2 ↔
      (∀ k : Fin n, Matrix.toEuclideanLin (partialCasimir n ((k : ℕ) + 1)) v =
        (((p k : ℂ) / 2) * ((p k : ℂ) / 2 + 1)) • v) ∧
      Matrix.toEuclideanLin (sz n) v = ((m2 : ℂ) / 2) • v := by
  simp only [pathSpace, Submodule.mem_inf, Submodule.mem_iInf, mem_casimirEigenspace_iff,
    mem_szEigenspace_iff]

private lemma casimirEigenspace_orthogonal (n k j2 j2' : ℕ) (hne : j2 ≠ j2') :
    casimirEigenspace n k j2 ⟂ casimirEigenspace n k j2' := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro u hu v hv
  have h1 : inner ℂ (Matrix.toEuclideanLin (partialCasimir n k) u) v =
      inner ℂ u (Matrix.toEuclideanLin (partialCasimir n k) v) :=
    toEuclideanLin_hermitian_inner (partialCasimir_isHermitian n k) u v
  rw [mem_casimirEigenspace_iff.mp hu, mem_casimirEigenspace_iff.mp hv,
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

private lemma sMinus_mem_pathSpace {n : ℕ} {p : Fin n → ℕ} {m2 : ℤ}
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ pathSpace p m2) :
    Matrix.toEuclideanLin (sMinus n) v ∈ pathSpace p (m2 - 2) := by
  rw [mem_pathSpace_iff] at hv ⊢
  refine ⟨fun k => ?_, ?_⟩
  · rw [← toEuclideanLin_mul_apply, (partialCasimir_commute_sMinus n ((k : ℕ) + 1)).eq,
      toEuclideanLin_mul_apply, hv.1 k, map_smul]
  · rw [← toEuclideanLin_mul_apply, sz_mul_sMinus, toEuclideanLin_mul_apply, map_sub,
      LinearMap.sub_apply, toEuclideanLin_one_apply, hv.2]
    have hsub : ((m2 : ℂ) / 2) • v - v = (((m2 - 2 : ℤ) : ℂ) / 2) • v := by
      have : (((m2 - 2 : ℤ) : ℂ) / 2) = (m2 : ℂ) / 2 - 1 := by push_cast; ring
      rw [this, sub_smul, one_smul]
    rw [hsub, map_smul]

private lemma sPlus_eq_zero_of_highest {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ pathSpace p (p ⟨n - 1, by omega⟩)) :
    Matrix.toEuclideanLin (sPlus n) v = 0 := by
  rw [mem_pathSpace_iff] at hv
  have hcas : Matrix.toEuclideanLin (partialCasimir n n) v =
      (((p ⟨n - 1, by omega⟩ : ℂ) / 2) * ((p ⟨n - 1, by omega⟩ : ℂ) / 2 + 1)) • v := by
    have hk := hv.1 ⟨n - 1, by omega⟩
    have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
    rwa [hn1] at hk
  have hsz : Matrix.toEuclideanLin (sz n) v = ((p ⟨n - 1, by omega⟩ : ℂ) / 2) • v := by
    simpa using hv.2
  have hinner : inner ℂ (Matrix.toEuclideanLin (sPlus n) v) (Matrix.toEuclideanLin (sPlus n) v) = 0 := by
    rw [inner_toEuclideanLin_left, sPlus_conjTranspose, ← toEuclideanLin_mul_apply, sMinus_mul_sPlus]
    have hsz2 : Matrix.toEuclideanLin (sz n ^ 2) v =
        (((p ⟨n - 1, by omega⟩ : ℂ) / 2) * ((p ⟨n - 1, by omega⟩ : ℂ) / 2)) • v := by
      rw [sq, toEuclideanLin_mul_apply, hsz, map_smul, hsz, smul_smul]
    simp only [map_sub, LinearMap.sub_apply, hcas, hsz2, hsz, ← sub_smul]
    have hzero : ((p ⟨n - 1, by omega⟩ : ℂ) / 2) * ((p ⟨n - 1, by omega⟩ : ℂ) / 2 + 1) -
        ((p ⟨n - 1, by omega⟩ : ℂ) / 2) * ((p ⟨n - 1, by omega⟩ : ℂ) / 2) -
        ((p ⟨n - 1, by omega⟩ : ℂ) / 2) = 0 := by ring
    rw [hzero, zero_smul, inner_zero_right]
  exact inner_self_eq_zero.mp hinner

private lemma ladder_mem {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    {v0 : EuclideanSpace ℂ (Qubits n)} (hv0 : v0 ∈ pathSpace p (p ⟨n - 1, by omega⟩)) :
    ∀ r : ℕ, (Matrix.toEuclideanLin (sMinus n))^[r] v0 ∈
      pathSpace p ((p ⟨n - 1, by omega⟩ : ℤ) - 2 * (r : ℤ)) := by
  intro r
  induction r with
  | zero => simpa using hv0
  | succ r ih =>
    have hstep := sMinus_mem_pathSpace ih
    have heq : (p ⟨n - 1, by omega⟩ : ℤ) - 2 * (r : ℤ) - 2 =
        (p ⟨n - 1, by omega⟩ : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq] at hstep
    simpa [Function.iterate_succ_apply'] using hstep

private lemma ladder_sPlus {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    {v0 : EuclideanSpace ℂ (Qubits n)} (hv0 : v0 ∈ pathSpace p (p ⟨n - 1, by omega⟩)) :
    ∀ r : ℕ, Matrix.toEuclideanLin (sPlus n) ((Matrix.toEuclideanLin (sMinus n))^[r + 1] v0) =
      (((r + 1 : ℕ) : ℂ) * ((p ⟨n - 1, by omega⟩ : ℂ) - (r : ℂ))) •
        (Matrix.toEuclideanLin (sMinus n))^[r] v0 := by
  set j2 : ℕ := p ⟨n - 1, by omega⟩
  have hcomm : sPlus n * sMinus n = sMinus n * sPlus n + (2 : ℂ) • sz n :=
    sub_eq_iff_eq_add'.mp (sPlus_mul_sMinus_sub n)
  intro r
  induction r with
  | zero =>
    have hsp := sPlus_eq_zero_of_highest hn hv0
    have hsz : Matrix.toEuclideanLin (sz n) v0 = ((j2 : ℂ) / 2) • v0 := by
      simpa [j2] using (mem_pathSpace_iff.mp hv0).2
    rw [Function.iterate_one, Function.iterate_zero_apply, ← toEuclideanLin_mul_apply, hcomm,
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_mul_apply,
      hsp, map_zero, zero_add, hsz, smul_smul]
    congr 1; push_cast; ring
  | succ r ih =>
    have hsz : Matrix.toEuclideanLin (sz n) ((Matrix.toEuclideanLin (sMinus n))^[r + 1] v0) =
        ((((j2 : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) : ℂ) / 2) •
          (Matrix.toEuclideanLin (sMinus n))^[r + 1] v0 := by
      simpa [j2] using (mem_pathSpace_iff.mp (ladder_mem hn hv0 (r + 1))).2
    rw [Function.iterate_succ_apply' (Matrix.toEuclideanLin (sMinus n)) (r + 1),
      ← toEuclideanLin_mul_apply, hcomm, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, toEuclideanLin_mul_apply, ih, map_smul, hsz, smul_smul]
    have hstep : Matrix.toEuclideanLin (sMinus n) ((Matrix.toEuclideanLin (sMinus n))^[r] v0) =
        (Matrix.toEuclideanLin (sMinus n))^[r + 1] v0 :=
      (Function.iterate_succ_apply' _ r v0).symm
    rw [hstep, ← add_smul]
    congr 1; push_cast; ring

private lemma ladder_ne_zero {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    {v0 : EuclideanSpace ℂ (Qubits n)} (hv0 : v0 ∈ pathSpace p (p ⟨n - 1, by omega⟩))
    (hne : v0 ≠ 0) :
    ∀ r : ℕ, r ≤ p ⟨n - 1, by omega⟩ →
      (Matrix.toEuclideanLin (sMinus n))^[r] v0 ≠ 0 := by
  intro r hr
  induction r with
  | zero => simpa using hne
  | succ r ih =>
    have hprev := ih (by omega)
    intro hzero
    have h1 := ladder_sPlus hn hv0 r
    rw [hzero, map_zero] at h1
    have hc : (((r + 1 : ℕ) : ℂ) * ((p ⟨n - 1, by omega⟩ : ℂ) - (r : ℂ))) ≠ 0 := by
      refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)) ?_
      intro hsub
      have heq : p ⟨n - 1, by omega⟩ = r := Nat.cast_injective (sub_eq_zero.mp hsub)
      omega
    exact hprev ((smul_eq_zero.mp h1.symm).resolve_left hc)

private lemma pathSpace_le_dfs {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ} {m2 : ℤ} :
    pathSpace p m2 ≤ dfs n (p ⟨n - 1, by omega⟩) m2 := by
  intro v hv
  refine ⟨?_, hv.2⟩
  have h1 := (mem_pathSpace_iff.mp hv).1 ⟨n - 1, by omega⟩
  have hn1 : (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n := by dsimp; omega
  rw [hn1] at h1
  exact mem_casimirEigenspace_iff.mpr h1

private lemma pathSpace_le_dfs_of_end {n j2 : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hend : p ⟨n - 1, by omega⟩ = j2) {m2 : ℤ} :
    pathSpace p m2 ≤ dfs n j2 m2 :=
  hend ▸ pathSpace_le_dfs hn

private lemma legalJ_of_isPath {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ} (hp : IsPath p) :
    LegalJ n (p ⟨n - 1, by omega⟩) := by
  have hstep : ∀ k : ℕ, (hk : k < n) → p ⟨k, hk⟩ ≤ k + 1 ∧ p ⟨k, hk⟩ % 2 = (k + 1) % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk; rw [hp.1 hk]; omega
    | succ k ih =>
      intro hk
      have ⟨h1, h2⟩ := ih (by omega)
      have hst := hp.2 ⟨k, by omega⟩ hk
      dsimp at hst
      rcases hst with hup | hdn <;> omega
  have ⟨h1, h2⟩ := hstep (n - 1) (by omega)
  refine ⟨by omega, by omega⟩

private lemma legalM_of_ne_zero_mem_dfs {n j2 : ℕ} (hJ : LegalJ n j2) {m2 : ℤ}
    {v : EuclideanSpace ℂ (Qubits n)} (hv : v ∈ dfs n j2 m2) (hne : v ≠ 0) :
    LegalM j2 m2 := by
  by_contra hnot
  have hspan := (dfs_finrank n).2.2.2.2 j2 hJ
  have hle : spinSector n j2 ≤ LinearMap.ker ((innerSL ℂ v).toLinearMap) := by
    rw [← hspan, iSup_le_iff]; intro m'; rw [iSup_le_iff]; intro hm'
    intro u hu
    have hne' : m' ≠ m2 := fun h => hnot (h ▸ hm')
    have ho := (dfs_finrank n).2.2.2.1 m2 m' hne'.symm
    exact (Submodule.isOrtho_iff_inner_eq.mp ho) v hv.2 u hu.2
  have h0 : inner ℂ v v = 0 := hle hv.1
  exact hne (inner_self_eq_zero.mp h0)

private lemma legalM_self (j2 : ℕ) : LegalM j2 (j2 : ℤ) := ⟨by simp, ⟨0, by ring⟩⟩

private lemma eq_smul_of_finrank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (EuclideanSpace ℂ ι)} (hdim : Module.finrank ℂ U = 1)
    {u : EuclideanSpace ℂ ι} (hu : u ∈ U) (hne : u ≠ 0)
    {v : EuclideanSpace ℂ ι} (hv : v ∈ U) :
    ∃ c : ℂ, v = c • u := by
  have hspan : Submodule.span ℂ {u} = U := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem]; exact hu
    · rw [finrank_span_singleton hne, hdim]
  rw [← hspan, Submodule.mem_span_singleton] at hv
  rcases hv with ⟨c, rfl⟩
  exact ⟨c, rfl⟩

private lemma exists_unit_of_finrank_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Submodule ℂ (EuclideanSpace ℂ ι)} (hdim : Module.finrank ℂ U = 1) :
    ∃ u ∈ U, ‖u‖ = 1 := by
  have hne : U ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(((‖v‖⁻¹ : ℝ) : ℂ)) • v, U.smul_mem _ hv, ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]

private lemma exchangeLie_scalar_all_m {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℕ} (hp : IsPath p)
    {M : Matrix (Qubits m) (Qubits m) ℂ} (hM : Complex.I • M ∈ exchangeLie m)
    {c : ℂ} (hhigh : ∀ v ∈ pathSpace p (p ⟨m - 1, by omega⟩), Matrix.toEuclideanLin M v = c • v)
    (m' : ℤ) (v : EuclideanSpace ℂ (Qubits m)) (hv : v ∈ pathSpace p m') :
    Matrix.toEuclideanLin M v = c • v := by
  set j := p ⟨m - 1, by omega⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hJ : LegalJ m j := legalJ_of_isPath hm hp
  have hm' : LegalM j m' := legalM_of_ne_zero_mem_dfs hJ (pathSpace_le_dfs hm hv) hv0
  have hdim_hi : Module.finrank ℂ (pathSpace p j) = 1 :=
    (path_basis m hm).1 p hp j (legalM_self j)
  have hdim_m' : Module.finrank ℂ (pathSpace p m') = 1 :=
    (path_basis m hm).1 p hp m' hm'
  obtain ⟨v0, hv0_mem, hv0_norm⟩ := exists_unit_of_finrank_eq_one hdim_hi
  have hv0_ne : v0 ≠ 0 := by intro h; rw [h, norm_zero] at hv0_norm; norm_num at hv0_norm
  obtain ⟨k, hk⟩ := hm'.2
  have ⟨hle1, hle2⟩ := abs_le.mp hm'.1
  have hk_nonneg : 0 ≤ k := by omega
  have hk_le : k ≤ (j : ℤ) := by omega
  set r : ℕ := k.toNat
  have hr_le : r ≤ j := by omega
  have hm'_eq : (j : ℤ) - 2 * (r : ℤ) = m' := by omega
  set w := (Matrix.toEuclideanLin (sMinus m))^[r] v0
  have hw_mem : w ∈ pathSpace p m' := by rw [← hm'_eq]; exact ladder_mem hm hv0_mem r
  have hw_ne : w ≠ 0 := ladder_ne_zero hm hv0_mem hv0_ne r hr_le
  obtain ⟨α, rfl⟩ := eq_smul_of_finrank_eq_one hdim_m' hw_mem hw_ne hv
  have hcomm_iter : ∀ t : ℕ, ∀ u : EuclideanSpace ℂ (Qubits m),
      Matrix.toEuclideanLin M ((Matrix.toEuclideanLin (sMinus m))^[t] u) =
        (Matrix.toEuclideanLin (sMinus m))^[t] (Matrix.toEuclideanLin M u) := by
    intro t
    induction t with
    | zero => intro u; rfl
    | succ t ih =>
      intro u
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← toEuclideanLin_mul_apply, (commute_sMinus_of_mem_exchangeLie hM).eq,
        toEuclideanLin_mul_apply, ih]
  have hsmul_iter : ∀ t : ℕ, ∀ u : EuclideanSpace ℂ (Qubits m),
      (Matrix.toEuclideanLin (sMinus m))^[t] (c • u) =
        c • (Matrix.toEuclideanLin (sMinus m))^[t] u := by
    intro t
    induction t with
    | zero => intro u; rfl
    | succ t ih => intro u; simp [Function.iterate_succ_apply', ih]
  rw [map_smul, hcomm_iter r v0, hhigh v0 hv0_mem, hsmul_iter r v0, smul_comm]

/-! ### Part 4: Lifting `m`-qubit operators to `(m + 1)`-qubit operators -/

private def snocBits {m : ℕ} (x : Qubits m) (b : Bool) : Qubits (m + 1) :=
  Fin.snoc (α := fun _ => Bool) x b

private def splitQubits (m : ℕ) : Qubits (m + 1) ≃ Qubits m × Bool where
  toFun x := (Fin.init x, x (Fin.last m))
  invFun p := snocBits p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := Prod.ext (by ext i; simp [Fin.init, snocBits]) (by simp [snocBits])

private noncomputable def slice {m : ℕ} (b : Bool) (ψ : EuclideanSpace ℂ (Qubits (m + 1))) :
    EuclideanSpace ℂ (Qubits m) :=
  WithLp.toLp 2 (fun x : Qubits m => ψ (snocBits x b))

private lemma eq_of_slice_eq {m : ℕ} {ψ φ : EuclideanSpace ℂ (Qubits (m + 1))}
    (hf : slice false ψ = slice false φ) (ht : slice true ψ = slice true φ) :
    ψ = φ := by
  ext x
  have hx : snocBits (Fin.init x) (x (Fin.last m)) = x := Fin.snoc_init_self x
  rw [← hx]
  cases hb : x (Fin.last m)
  · exact congrFun (congrArg WithLp.ofLp hf) (Fin.init x)
  · exact congrFun (congrArg WithLp.ofLp ht) (Fin.init x)

private def lift {m : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) :
    Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ :=
  Matrix.of fun x y => if x (Fin.last m) = y (Fin.last m) then M (Fin.init x) (Fin.init y) else 0

private lemma slice_lift {m : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ) (b : Bool)
    (ψ : EuclideanSpace ℂ (Qubits (m + 1))) :
    slice b (Matrix.toEuclideanLin (lift M) ψ) = Matrix.toEuclideanLin M (slice b ψ) := by
  ext x
  simp only [slice, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, lift, Matrix.of_apply]
  have heq :
      ∑ y : Qubits (m + 1),
        (if snocBits x b (Fin.last m) = y (Fin.last m)
          then M (Fin.init (snocBits x b)) (Fin.init y) else 0) * ψ y =
      ∑ p : Qubits m × Bool,
        (if b = p.2 then M x p.1 else 0) * ψ (snocBits p.1 p.2) := by
    refine Fintype.sum_equiv (splitQubits m) _ _ fun y => ?_
    have hlast : snocBits x b (Fin.last m) = b := by simp [snocBits]
    have hinit : Fin.init (snocBits x b) = x := by ext i; simp [Fin.init, snocBits]
    have hsnoc : snocBits (Fin.init y) (y (Fin.last m)) = y := Fin.snoc_init_self y
    change (if snocBits x b (Fin.last m) = y (Fin.last m)
        then M (Fin.init (snocBits x b)) (Fin.init y) else 0) * ψ y =
      (if b = y (Fin.last m) then M x (Fin.init y) else 0) * ψ (snocBits (Fin.init y) (y (Fin.last m)))
    rw [hlast, hinit, hsnoc]
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases b <;> simp

private lemma lift_add {m : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ) :
    lift (A + B) = lift A + lift B := by
  ext x y; simp only [lift, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma lift_smul {m : ℕ} (c : ℂ) (A : Matrix (Qubits m) (Qubits m) ℂ) :
    lift (c • A) = c • lift A := by
  ext x y; simp only [lift, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma lift_mul {m : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ) :
    lift (A * B) = lift A * lift B := by
  apply Matrix.toEuclideanLin.injective
  ext ψ : 1
  apply eq_of_slice_eq <;> simp only [toEuclideanLin_mul_apply, slice_lift]

private lemma lift_isHermitian {m : ℕ} {A : Matrix (Qubits m) (Qubits m) ℂ}
    (hA : A.IsHermitian) : (lift A).IsHermitian := by
  change (lift A)ᴴ = lift A
  ext x y
  simp only [Matrix.conjTranspose_apply, lift, Matrix.of_apply]
  by_cases h : x (Fin.last m) = y (Fin.last m)
  · rw [if_pos h.symm, if_pos h]
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA (Fin.init x)) (Fin.init y)
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private lemma lift_exchange {m : ℕ} (a b : Fin m) :
    lift (exchange a b) = exchange a.castSucc b.castSucc := by
  ext x y
  simp only [lift, exchange, Matrix.of_apply]
  have hiff : (x (Fin.last m) = y (Fin.last m) ∧ Fin.init x = Fin.init y ∘ Equiv.swap a b) ↔
      x = y ∘ Equiv.swap a.castSucc b.castSucc := by
    constructor
    · rintro ⟨hlast, hinit⟩
      ext i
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
    · intro h
      refine ⟨?_, ?_⟩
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

private lemma lift_mem_exchangeLie {m : ℕ} {A : Matrix (Qubits m) (Qubits m) ℂ}
    (hA : Complex.I • A ∈ exchangeLie m) :
    Complex.I • lift A ∈ exchangeLie (m + 1) := by
  let φ : LieHom ℝ (Matrix (Qubits m) (Qubits m) ℂ) (Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ) :=
    { toFun := lift
      map_add' := lift_add
      map_smul' := fun r M => by
        change lift ((r : ℂ) • M) = (r : ℂ) • lift M
        exact lift_smul (r : ℂ) M
      map_lie' := fun {X Y} => by
        change lift (X * Y - Y * X) = lift X * lift Y - lift Y * lift X
        rw [sub_eq_add_neg, lift_add, ← neg_one_smul ℂ, lift_smul, neg_one_smul, ← sub_eq_add_neg,
          lift_mul, lift_mul] }
  have hle : exchangeLie m ≤ (exchangeLie (m + 1)).comap φ := by
    rw [exchangeLie, LieSubalgebra.lieSpan_le]
    rintro _ ⟨a, b, hab, rfl⟩
    change lift (Complex.I • exchange a b) ∈ exchangeLie (m + 1)
    rw [lift_smul, lift_exchange]
    exact exchange_mem_exchangeLie (fun h => hab (Fin.castSucc_inj.mp h))
  rw [← lift_smul]
  exact hle hA

private lemma lift_onWire {m : ℕ} (i : Fin m) (A : Matrix Bool Bool ℂ) :
    lift (onWire i A) = onWire i.castSucc A := by
  ext x y
  simp only [lift, onWire, Matrix.of_apply]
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

private lemma lift_partialS {m k : ℕ} (hk : k ≤ m) (α : Fin 3) :
    lift (partialS m k α) = partialS (m + 1) k α := by
  unfold partialS
  have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → Matrix (Qubits m) (Qubits m) ℂ),
      lift (∑ i ∈ s, f i) = ∑ i ∈ s, lift (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => ext x y; simp [lift]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add, ih]
  rw [hsum]
  refine Finset.sum_nbij (fun i : Fin m => i.castSucc) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc] at hi ⊢
    exact hi
  · intro a _ b _ h; exact Fin.castSucc_inj.mp h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨j.1, by omega⟩, ?_, by ext; simp⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  · intro i _; exact lift_onWire i (pauli α)

private lemma lift_partialCasimir {m k : ℕ} (hk : k ≤ m) :
    lift (partialCasimir m k) = partialCasimir (m + 1) k := by
  unfold partialCasimir
  rw [Fin.sum_univ_three, Fin.sum_univ_three, lift_add, lift_add]
  simp only [sq, lift_mul, lift_smul, lift_partialS hk]

private lemma slice_mem_casimirEigenspace {m k j : ℕ} (hk : k ≤ m) (b : Bool)
    {ψ : EuclideanSpace ℂ (Qubits (m + 1))} (hψ : ψ ∈ casimirEigenspace (m + 1) k j) :
    slice b ψ ∈ casimirEigenspace m k j := by
  rw [mem_casimirEigenspace_iff] at hψ ⊢
  rw [← slice_lift, lift_partialCasimir hk, hψ]
  ext x; simp [slice]

private lemma slice_mem_szEigenspace {m : ℕ} {m2 : ℤ} (b : Bool)
    {ψ : EuclideanSpace ℂ (Qubits (m + 1))} (hψ : ψ ∈ szEigenspace (m + 1) m2) :
    slice b ψ ∈ szEigenspace m (if b then m2 + 1 else m2 - 1) := by
  rw [mem_szEigenspace_iff] at hψ ⊢
  have hsplit : sz (m + 1) = lift (sz m) + (1 / 2 : ℂ) • onWire (Fin.last m) (pauli 2) := by
    unfold sz
    rw [lift_smul, ← smul_add]
    congr 1
    rw [lift_partialS (le_refl m)]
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
  have hlast : ∀ x : Qubits m,
      Matrix.toEuclideanLin (onWire (Fin.last m) (pauli 2)) ψ (snocBits x b) =
        (if b then (-1 : ℂ) else 1) * ψ (snocBits x b) := by
    intro x
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, onWire, Matrix.of_apply]
    have huniq : ∀ y : Qubits (m + 1),
        (if ∀ k, k ≠ Fin.last m → snocBits x b k = y k
          then pauli 2 (snocBits x b (Fin.last m)) (y (Fin.last m)) else 0) * ψ y =
        if y = snocBits x b then (if b then (-1 : ℂ) else 1) * ψ y else 0 := by
      intro y
      by_cases hy : ∀ k, k ≠ Fin.last m → snocBits x b k = y k
      · rw [if_pos hy]
        have hsnoc_b : snocBits x b (Fin.last m) = b := by simp [snocBits]
        rw [hsnoc_b]
        by_cases hyl : y (Fin.last m) = b
        · have hy_eq : y = snocBits x b := by
            ext k
            refine Fin.lastCases ?_ (fun j => ?_) k
            · rw [hyl, hsnoc_b]
            · exact (hy j.castSucc (Fin.castSucc_lt_last j).ne).symm
          rw [if_pos hy_eq, hyl]
          cases b <;> simp [pauli, pauliZ]
        · have hy_ne : y ≠ snocBits x b := fun h => hyl (by rw [h, hsnoc_b])
          rw [if_neg hy_ne]
          cases b <;> cases hyl' : y (Fin.last m) <;> simp_all [pauli, pauliZ]
      · have hy_ne : y ≠ snocBits x b := fun h => hy (fun k _ => by rw [h])
        rw [if_neg hy, zero_mul, if_neg hy_ne]
    simp_rw [huniq]
    simp
  ext x
  have h1 := congrFun (congrArg WithLp.ofLp hψ) (snocBits x b)
  rw [hsplit, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply] at h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
  rw [hlast x] at h1
  have h2 : Matrix.toEuclideanLin (lift (sz m)) ψ (snocBits x b) =
      Matrix.toEuclideanLin (sz m) (slice b ψ) x := by
    have := congrFun (congrArg WithLp.ofLp (slice_lift (sz m) b ψ)) x
    simpa [slice] using this
  rw [h2] at h1
  change Matrix.toEuclideanLin (sz m) (slice b ψ) x =
    (((if b then m2 + 1 else m2 - 1 : ℤ) : ℂ) / 2) * ψ (snocBits x b)
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;> push_cast <;> linear_combination h1

private lemma slice_mem_pathSpace {m : ℕ} {p : Fin (m + 1) → ℕ} {m2 : ℤ} (b : Bool)
    {ψ : EuclideanSpace ℂ (Qubits (m + 1))} (hψ : ψ ∈ pathSpace p m2) :
    slice b ψ ∈ pathSpace (Fin.init p) (if b then m2 + 1 else m2 - 1) := by
  refine ⟨?_, slice_mem_szEigenspace b hψ.2⟩
  change slice b ψ ∈ ⨅ k : Fin m, casimirEigenspace m ((k : ℕ) + 1) (Fin.init p k)
  rw [Submodule.mem_iInf]
  intro k
  have hk := mem_casimirEigenspace_iff.mpr ((mem_pathSpace_iff.mp hψ).1 k.castSucc)
  exact slice_mem_casimirEigenspace (by omega) b hk

private lemma isPath_init {m : ℕ} {p : Fin (m + 1) → ℕ} (hp : IsPath p) :
    IsPath (Fin.init p) := by
  refine ⟨fun h => hp.1 (by omega), fun k hk => ?_⟩
  have h2 := hp.2 k.castSucc (by dsimp; omega)
  simpa [Fin.init] using h2

private lemma lift_apply_pathSpace_eq_zero {m j : ℕ} (hm : 1 ≤ m)
    {M : Matrix (Qubits m) (Qubits m) ℂ} (hM : M ∈ sectorSet m j)
    {p : Fin (m + 1) → ℕ} (hp : IsPath p) (hne : p ⟨m - 1, by omega⟩ ≠ j)
    {m2 : ℤ} {ψ : EuclideanSpace ℂ (Qubits (m + 1))} (hψ : ψ ∈ pathSpace p m2) :
    Matrix.toEuclideanLin (lift M) ψ = 0 := by
  have hbranch : ∀ b : Bool, slice b (Matrix.toEuclideanLin (lift M) ψ) = 0 := by
    intro b
    rw [slice_lift]
    have hslice : slice b ψ ∈ spinSector m (Fin.init p ⟨m - 1, by omega⟩) :=
      (pathSpace_le_dfs hm (slice_mem_pathSpace b hψ)).1
    have horth : slice b ψ ∈ (spinSector m j)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have ho := casimirEigenspace_orthogonal m m j (Fin.init p ⟨m - 1, by omega⟩)
        (by simpa [Fin.init] using hne.symm)
      exact (Submodule.isOrtho_iff_inner_eq.mp ho) u hu _ hslice
    exact hM.2.2.1 _ horth
  apply eq_of_slice_eq
  · rw [hbranch false]; ext x; simp [slice]
  · rw [hbranch true]; ext x; simp [slice]

private lemma lift_apply_pathSpace_eq_smul {m j : ℕ} (hm : 1 ≤ m)
    {M : Matrix (Qubits m) (Qubits m) ℂ} (hM : Complex.I • M ∈ exchangeLie m)
    {p : Fin (m + 1) → ℕ} (hp : IsPath p) (heq : p ⟨m - 1, by omega⟩ = j)
    {c : ℂ} (hhigh : ∀ w ∈ pathSpace (Fin.init p) j, Matrix.toEuclideanLin M w = c • w)
    {m2 : ℤ} {ψ : EuclideanSpace ℂ (Qubits (m + 1))} (hψ : ψ ∈ pathSpace p m2) :
    Matrix.toEuclideanLin (lift M) ψ = c • ψ := by
  have hpi : IsPath (Fin.init p) := isPath_init hp
  have hpi_end : Fin.init p ⟨m - 1, by omega⟩ = j := by simpa [Fin.init] using heq
  apply eq_of_slice_eq
  · rw [slice_lift]
    have h1 := exchangeLie_scalar_all_m hm hpi hM (by rwa [hpi_end]) (m2 - 1)
      (slice false ψ) (by simpa using slice_mem_pathSpace false hψ)
    rw [h1]; ext x; simp [slice]
  · rw [slice_lift]
    have h1 := exchangeLie_scalar_all_m hm hpi hM (by rwa [hpi_end]) (m2 + 1)
      (slice true ψ) (by simpa using slice_mem_pathSpace true hψ)
    rw [h1]; ext x; simp [slice]

/-! ### Part 5: Constructing paths and diagonal path operators -/

private lemma exists_path_of_legalJ {k s : ℕ} (hk : 1 ≤ k) (hJ : LegalJ k s) :
    ∃ p : Fin k → ℕ, IsPath p ∧ p ⟨k - 1, by omega⟩ = s := by
  have hdim := (dfs_finrank k).1 s hJ s (legalM_self s)
  have hpos : 0 < Module.finrank ℂ (dfs k s s) := by
    by_contra h0
    have hz : Module.finrank ℂ (dfs k s s) = 0 := by omega
    rw [hz, zero_mul] at hdim
    have hr : 0 < (s + 1) * k.factorial := Nat.mul_pos (Nat.succ_pos s) (Nat.factorial_pos k)
    omega
  have hne : dfs k s s ≠ ⊥ := by intro h; rw [h, finrank_bot] at hpos; omega
  have hspan := (path_basis k hk).2.2 s hJ s (legalM_self s)
  by_contra hall
  push Not at hall
  have hbot : (⨆ (p : Fin k → ℕ) (_ : IsPath p ∧ p ⟨k - 1, by omega⟩ = s), pathSpace p s) = ⊥ := by
    rw [iSup_eq_bot]; intro p; rw [iSup_eq_bot]; rintro ⟨hp, hend⟩
    exact absurd hend (hall p hp)
  rw [hbot] at hspan
  exact hne hspan.symm

private lemma exists_two_paths_of_bounds {k s : ℕ} (hs1 : 1 ≤ s) (hsk : s + 2 ≤ k)
    (hpar : s % 2 = k % 2) :
    ∃ p1 p2 : Fin k → ℕ, IsPath p1 ∧ IsPath p2 ∧
      p1 ⟨k - 1, by omega⟩ = s ∧ p2 ⟨k - 1, by omega⟩ = s ∧ p1 ≠ p2 := by
  set a : ℕ := (k - s) / 2
  have ha : 1 ≤ a := by omega
  let p1 : Fin k → ℕ := fun i =>
    if (i : ℕ) < 2 * a then (if (i : ℕ) % 2 = 0 then 1 else 0) else (i : ℕ) + 1 - 2 * a
  have hp1 : IsPath p1 := by
    refine ⟨fun _ => by simp [p1]; omega, fun i hi => ?_⟩
    dsimp [p1]
    by_cases h1 : (i : ℕ) + 1 < 2 * a
    · have h0 : (i : ℕ) < 2 * a := by omega
      rw [if_pos h1, if_pos h0]
      by_cases he : (i : ℕ) % 2 = 0
      · have he' : ((i : ℕ) + 1) % 2 ≠ 0 := by omega
        rw [if_pos he, if_neg he']; right; rfl
      · have he' : ((i : ℕ) + 1) % 2 = 0 := by omega
        rw [if_neg he, if_pos he']; left; rfl
    · by_cases h0 : (i : ℕ) < 2 * a
      · have hodd : (i : ℕ) % 2 ≠ 0 := by omega
        rw [if_neg h1, if_pos h0, if_neg hodd]; left; omega
      · rw [if_neg h1, if_neg h0]; left; omega
  have hp1_end : p1 ⟨k - 1, by omega⟩ = s := by
    dsimp [p1]; rw [if_neg (by omega)]; omega
  have hp1_one : p1 ⟨1, by omega⟩ = 0 := by
    dsimp [p1]; rw [if_pos (by omega)]
  by_cases hs2 : 2 ≤ s
  · let p2 : Fin k → ℕ := fun i =>
      if (i : ℕ) < s then (i : ℕ) + 1 else if ((i : ℕ) + 1 - s) % 2 = 0 then s else s - 1
    have hp2 : IsPath p2 := by
      refine ⟨fun _ => by simp [p2]; omega, fun i hi => ?_⟩
      dsimp [p2]
      by_cases h1 : (i : ℕ) + 1 < s
      · rw [if_pos h1, if_pos (by omega)]; left; rfl
      · by_cases h0 : (i : ℕ) < s
        · rw [if_neg h1, if_pos h0]
          have hmod : ((i : ℕ) + 1 + 1 - s) % 2 ≠ 0 := by omega
          rw [if_neg hmod]; right; omega
        · rw [if_neg h1, if_neg h0]
          by_cases he : ((i : ℕ) + 1 - s) % 2 = 0
          · have he' : ((i : ℕ) + 1 + 1 - s) % 2 ≠ 0 := by omega
            rw [if_pos he, if_neg he']; right; omega
          · have he' : ((i : ℕ) + 1 + 1 - s) % 2 = 0 := by omega
            rw [if_neg he, if_pos he']; left; omega
    have hp2_end : p2 ⟨k - 1, by omega⟩ = s := by
      dsimp [p2]; rw [if_neg (by omega), if_pos (by omega)]
    have hp2_one : p2 ⟨1, by omega⟩ = 2 := by
      dsimp [p2]; rw [if_pos (by omega)]
    refine ⟨p1, p2, hp1, hp2, hp1_end, hp2_end, fun h => ?_⟩
    have := congrFun h ⟨1, by omega⟩; omega
  · let p2 : Fin k → ℕ := fun i => if (i : ℕ) % 2 = 0 then 1 else 2
    have hp2 : IsPath p2 := by
      refine ⟨fun _ => by simp [p2], fun i hi => ?_⟩
      dsimp [p2]
      by_cases he : (i : ℕ) % 2 = 0
      · rw [if_pos he, if_neg (by omega)]; left; rfl
      · rw [if_neg he, if_pos (by omega)]; right; rfl
    have hp2_end : p2 ⟨k - 1, by omega⟩ = s := by
      dsimp [p2]; rw [if_pos (by omega)]; omega
    have hp2_one : p2 ⟨1, by omega⟩ = 2 := by dsimp [p2]
    refine ⟨p1, p2, hp1, hp2, hp1_end, hp2_end, fun h => ?_⟩
    have := congrFun h ⟨1, by omega⟩; omega

private def snocPath {m : ℕ} (p : Fin m → ℕ) (v : ℕ) : Fin (m + 1) → ℕ :=
  Fin.snoc (α := fun _ => ℕ) p v

private lemma snocPath_apply {m : ℕ} (p : Fin m → ℕ) (v : ℕ) (i : Fin (m + 1)) :
    snocPath p v i = if h : (i : ℕ) < m then p ⟨i.1, h⟩ else v := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snocPath]
  · simp [snocPath, j.isLt]

private lemma isPath_snocPath {m : ℕ} (hm : 1 ≤ m) {p : Fin m → ℕ} (hp : IsPath p) {v : ℕ}
    (hv : v = p ⟨m - 1, by omega⟩ + 1 ∨ v + 1 = p ⟨m - 1, by omega⟩) :
    IsPath (snocPath p v) := by
  refine ⟨fun _ => ?_, fun k hk => ?_⟩
  · rw [snocPath_apply, dif_pos (by dsimp; omega)]; exact hp.1 hm
  · rw [snocPath_apply, snocPath_apply]
    by_cases hkm : (k : ℕ) + 1 < m
    · rw [dif_pos hkm, dif_pos (by omega)]
      exact hp.2 ⟨k.1, by omega⟩ hkm
    · have hk_eq : (k : ℕ) = m - 1 := by omega
      rw [dif_neg hkm, dif_pos (by omega)]
      have hidx : (⟨k.1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := by ext; exact hk_eq
      rwa [hidx]

private lemma init_snocPath {m : ℕ} (p : Fin m → ℕ) (v : ℕ) :
    Fin.init (snocPath p v) = p := by
  ext i; simp [Fin.init, snocPath]

private lemma snocPath_last {m : ℕ} (p : Fin m → ℕ) (v : ℕ) :
    snocPath p v ⟨m, Nat.lt_succ_self m⟩ = v := by
  rw [snocPath_apply, dif_neg (lt_irrefl m)]

private lemma path_diag_operator {m j : ℕ} (hm : 1 ≤ m) (hJ : LegalJ m j)
    (hind : SectorUniversal m) {p1 p2 : Fin m → ℕ} (hp1 : IsPath p1) (hp2 : IsPath p2)
    (h1end : p1 ⟨m - 1, by omega⟩ = j) (h2end : p2 ⟨m - 1, by omega⟩ = j) (hne : p1 ≠ p2) :
    ∃ M ∈ sectorSet m j,
      (∀ w ∈ pathSpace p1 j, Matrix.toEuclideanLin M w = w) ∧
      (∀ w ∈ pathSpace p2 j, Matrix.toEuclideanLin M w = -w) ∧
      (∀ r : Fin m → ℕ, IsPath r → r ⟨m - 1, by omega⟩ = j → r ≠ p1 → r ≠ p2 →
        ∀ w ∈ pathSpace r j, Matrix.toEuclideanLin M w = 0) := by
  have hdim1 : Module.finrank ℂ (pathSpace p1 j) = 1 :=
    (path_basis m hm).1 p1 hp1 j (h1end ▸ legalM_self j)
  have hdim2 : Module.finrank ℂ (pathSpace p2 j) = 1 :=
    (path_basis m hm).1 p2 hp2 j (h2end ▸ legalM_self j)
  obtain ⟨u1, hu1, hnu1⟩ := exists_unit_of_finrank_eq_one hdim1
  obtain ⟨u2, hu2, hnu2⟩ := exists_unit_of_finrank_eq_one hdim2
  have hu1_dfs : u1 ∈ dfs m j j := pathSpace_le_dfs_of_end hm h1end hu1
  have hu2_dfs : u2 ∈ dfs m j j := pathSpace_le_dfs_of_end hm h2end hu2
  have hsu : IsSuOn (dfs m j j) (rankOne u1 u1 - rankOne u2 u2) :=
    isSuOn_rankOne_sub hu1_dfs hu2_dfs hnu1 hnu2
  obtain ⟨M, hM_mem, hM_eq⟩ := hind j hJ j (legalM_self j) _ hsu
  have horth12 : inner ℂ u1 u2 = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp ((path_basis m hm).2.1 p1 p2 hp1 hp2 hne j)) u1 hu1 u2 hu2
  have horth21 : inner ℂ u2 u1 = 0 := by rw [← inner_conj_symm, horth12, map_zero]
  have hu1_ne : u1 ≠ 0 := by intro h; rw [h, norm_zero] at hnu1; norm_num at hnu1
  have hu2_ne : u2 ≠ 0 := by intro h; rw [h, norm_zero] at hnu2; norm_num at hnu2
  refine ⟨M, hM_mem, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨c, rfl⟩ := eq_smul_of_finrank_eq_one hdim1 hu1 hu1_ne hw
    rw [hM_eq _ (Submodule.smul_mem _ _ hu1_dfs), map_sub, LinearMap.sub_apply,
      rankOne_apply, rankOne_apply, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hnu1, horth21]
    simp
  · intro w hw
    obtain ⟨c, rfl⟩ := eq_smul_of_finrank_eq_one hdim2 hu2 hu2_ne hw
    rw [hM_eq _ (Submodule.smul_mem _ _ hu2_dfs), map_sub, LinearMap.sub_apply,
      rankOne_apply, rankOne_apply, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hnu2, horth12]
    simp
  · intro r hr hrend hr1 hr2 w hw
    have hw_dfs : w ∈ dfs m j j := pathSpace_le_dfs_of_end hm hrend hw
    have ho1 : inner ℂ u1 w = 0 :=
      (Submodule.isOrtho_iff_inner_eq.mp ((path_basis m hm).2.1 p1 r hp1 hr hr1.symm j)) u1 hu1 w hw
    have ho2 : inner ℂ u2 w = 0 :=
      (Submodule.isOrtho_iff_inner_eq.mp ((path_basis m hm).2.1 p2 r hp2 hr hr2.symm j)) u2 hu2 w hw
    rw [hM_eq w hw_dfs, map_sub, LinearMap.sub_apply, rankOne_apply, rankOne_apply, ho1, ho2]
    simp

private lemma eq_zero_on_orth_spinSector_of_eq_zero_on_other_sectors {n j2 : ℕ}
    {A : Matrix (Qubits n) (Qubits n) ℂ}
    (hother : ∀ j2' : ℕ, LegalJ n j2' → j2' ≠ j2 →
      ∀ ψ ∈ spinSector n j2', Matrix.toEuclideanLin A ψ = 0)
    {ψ : EuclideanSpace ℂ (Qubits n)} (hψ : ψ ∈ (spinSector n j2)ᗮ) :
    Matrix.toEuclideanLin A ψ = 0 := by
  have htop := (dfs_finrank n).2.2.1
  set U : Submodule ℂ (EuclideanSpace ℂ (Qubits n)) :=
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
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨u, hu, w, hw, hψeq⟩
  have hU_orth : U ≤ (spinSector n j2)ᗮ := by
    rw [iSup_le_iff]; intro j2'; rw [iSup_le_iff]; rintro ⟨_, hne⟩
    intro x hx; rw [Submodule.mem_orthogonal]; intro y hy
    exact (Submodule.isOrtho_iff_inner_eq.mp (casimirEigenspace_orthogonal n n j2 j2' hne.symm)) y hy x hx
  have hw_orth : w ∈ (spinSector n j2)ᗮ := by
    have : w = (u + w) - u := by abel
    rw [this, hψeq]; exact (spinSector n j2)ᗮ.sub_mem hψ (hU_orth hu)
  rw [Submodule.mem_orthogonal] at hw_orth
  have hw0 : w = 0 := inner_self_eq_zero.mp (hw_orth w hw)
  have hker : U ≤ LinearMap.ker (Matrix.toEuclideanLin A) := by
    rw [iSup_le_iff]; intro j2'; rw [iSup_le_iff]; rintro ⟨hJ', hne⟩
    intro v hv; exact hother j2' hJ' hne v hv
  rw [← hψeq, hw0, add_zero]
  exact hker hu

/-! ### Part 6: Isolated helper lemmas for `K ∈ sectorSet` and vanishing on other paths -/

private lemma K_mem_sectorSet_aux {m jB : ℕ} (hm4 : 4 ≤ m)
    {pB' qB' : Fin m → ℕ} (hpB' : IsPath pB') (hqB' : IsPath qB')
    (hpB'_prev : pB' ⟨m - 2, by omega⟩ = jB + 1) (hpB'_end : pB' ⟨m - 1, by omega⟩ = jB)
    (hqB'_prev : qB' ⟨m - 2, by omega⟩ = jB + 1) (hqB'_end : qB' ⟨m - 1, by omega⟩ = jB)
    {M_C : Matrix (Qubits m) (Qubits m) ℂ} (hMC_mem : M_C ∈ sectorSet m jB)
    (hMC_p : ∀ w ∈ pathSpace pB' jB, Matrix.toEuclideanLin M_C w = w)
    (hMC_q : ∀ w ∈ pathSpace qB' jB, Matrix.toEuclideanLin M_C w = -w)
    (hMC_other : ∀ r : Fin m → ℕ, IsPath r → r ⟨m - 1, by omega⟩ = jB → r ≠ pB' → r ≠ qB' →
      ∀ w ∈ pathSpace r jB, Matrix.toEuclideanLin M_C w = 0) :
    Complex.I • (exchange (⟨m - 1, by omega⟩ : Fin (m + 1)) ⟨m, by omega⟩ * lift M_C -
      lift M_C * exchange (⟨m - 1, by omega⟩ : Fin (m + 1)) ⟨m, by omega⟩) ∈
      sectorSet (m + 1) (jB + 1) := by
  set C := lift M_C
  set E : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ := exchange ⟨m - 1, by omega⟩ ⟨m, by omega⟩
  set K := Complex.I • (E * C - C * E)
  have hC_herm : C.IsHermitian := lift_isHermitian hMC_mem.1
  have hC_lie : Complex.I • C ∈ exchangeLie (m + 1) := lift_mem_exchangeLie hMC_mem.2.1
  have hE_herm : E.IsHermitian := exchange_isHermitian _ _
  have hE_ne : (⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hE_lie : Complex.I • E ∈ exchangeLie (m + 1) := exchange_mem_exchangeLie hE_ne
  have hC_path : ∀ (r : Fin (m + 1) → ℕ) (hr : IsPath r) (m' : ℤ)
      (v : EuclideanSpace ℂ (Qubits (m + 1))) (hv : v ∈ pathSpace r m'),
      (Fin.init r = pB' → Matrix.toEuclideanLin C v = v) ∧
      (Fin.init r = qB' → Matrix.toEuclideanLin C v = -v) ∧
      (Fin.init r ≠ pB' → Fin.init r ≠ qB' → Matrix.toEuclideanLin C v = 0) := by
    intro r hr m' v hv
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h1 h2 => ?_⟩
    · have hend : r ⟨m - 1, by omega⟩ = jB := by
        have := congrFun h1 ⟨m - 1, by omega⟩; simpa [Fin.init, hpB'_end] using this
      simpa using lift_apply_pathSpace_eq_smul (by omega) hMC_mem.2.1 hr hend (c := 1)
        (fun w hw => by rw [one_smul]; exact hMC_p w (by rwa [← h1])) hv
    · have hend : r ⟨m - 1, by omega⟩ = jB := by
        have := congrFun h2 ⟨m - 1, by omega⟩; simpa [Fin.init, hqB'_end] using this
      simpa using lift_apply_pathSpace_eq_smul (by omega) hMC_mem.2.1 hr hend (c := -1)
        (fun w hw => by rw [neg_one_smul]; exact hMC_q w (by rwa [← h2])) hv
    · by_cases hend : r ⟨m - 1, by omega⟩ = jB
      · simpa using lift_apply_pathSpace_eq_smul (by omega) hMC_mem.2.1 hr hend (c := 0)
          (fun w hw => by
            rw [zero_smul]
            exact hMC_other (Fin.init r) (isPath_init hr) (by simpa [Fin.init] using hend) h1 h2 w hw) hv
      · exact lift_apply_pathSpace_eq_zero (by omega) hMC_mem hr hend hv
  refine ⟨i_comm_isHermitian hE_herm hC_herm, i_comm_mem_exchangeLie hE_lie hC_lie, ?_,
    i_comm_trace E C⟩
  intro ψ hψ
  refine eq_zero_on_orth_spinSector_of_eq_zero_on_other_sectors (j2 := jB + 1) ?_ hψ
  intro j2' hJ' hne' v hv
  have hker_spin : spinSector (m + 1) j2' ≤ LinearMap.ker (Matrix.toEuclideanLin K) := by
    rw [← (dfs_finrank (m + 1)).2.2.2.2 j2' hJ', iSup_le_iff]; intro m'
    rw [iSup_le_iff]; intro hm'
    rw [← (path_basis (m + 1) (by omega)).2.2 j2' hJ' m' hm', iSup_le_iff]; intro r
    rw [iSup_le_iff]; rintro ⟨hr, hrend⟩; intro w hw
    by_cases hj_below : j2' + 1 = jB
    · let rP := snocPath pB' j2'
      let rQ := snocPath qB' j2'
      have hrP : IsPath rP := isPath_snocPath (by omega) hpB' (by rw [hpB'_end]; right; omega)
      have hrQ : IsPath rQ := isPath_snocPath (by omega) hqB' (by rw [hqB'_end]; right; omega)
      have hE_fix : ∀ (s : Fin (m + 1) → ℕ), IsPath s →
          s ⟨m - 2, by omega⟩ = j2' + 2 → s ⟨m - 1, by omega⟩ = j2' + 1 →
          s ⟨m, by omega⟩ = j2' → ∀ u ∈ pathSpace s m', Matrix.toEuclideanLin E u = u := by
        intro s hs hs3 hs2 hs1 u hu
        have hlt := (exchange_last_two (m + 1) (by omega) j2' m' hm').1 s hs
          (by convert hs3 using 2; ext; dsimp; omega)
          (by convert hs2 using 2; ext; dsimp; omega)
          (by convert hs1 using 2; ext; simp) u hu
        simpa [E] using hlt
      have hrP_fix : ∀ u ∈ pathSpace rP m', Matrix.toEuclideanLin E u = u :=
        hE_fix rP hrP
          (by dsimp only [rP]; rw [snocPath_apply, dif_pos (by dsimp; omega), hpB'_prev]; omega)
          (by dsimp only [rP]; rw [snocPath_apply, dif_pos (by dsimp; omega), hpB'_end]; omega)
          (snocPath_last _ _)
      have hrQ_fix : ∀ u ∈ pathSpace rQ m', Matrix.toEuclideanLin E u = u :=
        hE_fix rQ hrQ
          (by dsimp only [rQ]; rw [snocPath_apply, dif_pos (by dsimp; omega), hqB'_prev]; omega)
          (by dsimp only [rQ]; rw [snocPath_apply, dif_pos (by dsimp; omega), hqB'_end]; omega)
          (snocPath_last _ _)
      have hrend_last : r (Fin.last m) = j2' := by convert hrend using 2; ext; simp
      by_cases h1 : Fin.init r = pB'
      · have hr_eq : r = rP := by
          ext i; refine Fin.lastCases (by simpa [rP, snocPath] using hrend_last) (fun j => ?_) i
          have := congrFun h1 j; simpa [rP, snocPath, Fin.init] using this
        rw [hr_eq] at hw
        have hCw := (hC_path rP hrP m' w hw).1 (init_snocPath _ _)
        have hEw := hrP_fix w hw
        simp [K, hCw, hEw]
      · by_cases h2 : Fin.init r = qB'
        · have hr_eq : r = rQ := by
            ext i; refine Fin.lastCases (by simpa [rQ, snocPath] using hrend_last) (fun j => ?_) i
            have := congrFun h2 j; simpa [rQ, snocPath, Fin.init] using this
          rw [hr_eq] at hw
          have hCw := (hC_path rQ hrQ m' w hw).2.1 (init_snocPath _ _)
          have hEw := hrQ_fix w hw
          simp [K, hCw, hEw]
        · have hCw := (hC_path r hr m' w hw).2.2 h1 h2
          have hw_dfs : w ∈ dfs (m + 1) j2' m' := pathSpace_le_dfs_of_end (by omega) hrend hw
          have hEw_dfs : Matrix.toEuclideanLin E w ∈ dfs (m + 1) j2' m' :=
            ⟨mapsTo_spinSector_of_commute (commute_partialCasimir_of_mem_exchangeLie hE_lie) hw_dfs.1,
              (exchange_commute_collective (m + 1)).2.2.1 _ _ hE_ne m' w hw_dfs.2⟩
          have hEw_orth : Matrix.toEuclideanLin E w ∈ (pathSpace rP m' ⊔ pathSpace rQ m')ᗮ := by
            rw [Submodule.mem_orthogonal]; intro u hu
            rw [Submodule.mem_sup] at hu; rcases hu with ⟨u1, hu1, u2, hu2, rfl⟩
            rw [inner_add_left, ← toEuclideanLin_hermitian_inner hE_herm,
              ← toEuclideanLin_hermitian_inner hE_herm, hrP_fix u1 hu1, hrQ_fix u2 hu2]
            have hr_ne_P : r ≠ rP := fun heq => h1 (by rw [heq, init_snocPath])
            have hr_ne_Q : r ≠ rQ := fun heq => h2 (by rw [heq, init_snocPath])
            rw [(Submodule.isOrtho_iff_inner_eq.mp
                  ((path_basis (m + 1) (by omega)).2.1 rP r hrP hr hr_ne_P.symm m')) u1 hu1 w hw,
                (Submodule.isOrtho_iff_inner_eq.mp
                  ((path_basis (m + 1) (by omega)).2.1 rQ r hrQ hr hr_ne_Q.symm m')) u2 hu2 w hw,
                add_zero]
          set S_oth : Submodule ℂ (EuclideanSpace ℂ (Qubits (m + 1))) :=
            ⨆ (s : Fin (m + 1) → ℕ)
              (_ : (IsPath s ∧ s ⟨m, by omega⟩ = j2') ∧ s ≠ rP ∧ s ≠ rQ), pathSpace s m'
          have hS_sup : S_oth ⊔ (pathSpace rP m' ⊔ pathSpace rQ m') = dfs (m + 1) j2' m' := by
            apply le_antisymm
            · refine sup_le ?_ (sup_le ?_ ?_)
              · rw [iSup_le_iff]; intro s; rw [iSup_le_iff]; rintro ⟨⟨_, hsend⟩, _, _⟩
                exact pathSpace_le_dfs_of_end (by omega) hsend
              · exact pathSpace_le_dfs_of_end (by omega) (snocPath_last pB' j2')
              · exact pathSpace_le_dfs_of_end (by omega) (snocPath_last qB' j2')
            · rw [← (path_basis (m + 1) (by omega)).2.2 j2' hJ' m' hm', iSup_le_iff]
              intro s; rw [iSup_le_iff]; rintro ⟨hs, hsend⟩
              by_cases hsp : s = rP
              · subst hsp; exact le_sup_left.trans le_sup_right
              · by_cases hsq : s = rQ
                · subst hsq; exact le_sup_right.trans le_sup_right
                · have hle : pathSpace s m' ≤ S_oth :=
                    le_iSup₂_of_le s (⟨⟨hs, hsend⟩, hsp, hsq⟩ :
                      (IsPath s ∧ s ⟨m, by omega⟩ = j2') ∧ s ≠ rP ∧ s ≠ rQ) le_rfl
                  exact hle.trans le_sup_left
          have hmem : Matrix.toEuclideanLin E w ∈ S_oth ⊔ (pathSpace rP m' ⊔ pathSpace rQ m') := by
            rw [hS_sup]; exact hEw_dfs
          rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨u, hu, z, hz, heq⟩
          have hS_orth : S_oth ≤ (pathSpace rP m' ⊔ pathSpace rQ m')ᗮ := by
            rw [iSup_le_iff]; intro s; rw [iSup_le_iff]; rintro ⟨⟨hs, _⟩, hsp, hsq⟩
            intro x hx; rw [Submodule.mem_orthogonal]; intro y hy
            rw [Submodule.mem_sup] at hy; rcases hy with ⟨y1, hy1, y2, hy2, rfl⟩
            rw [inner_add_left,
              (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 rP s hrP hs hsp.symm m')) y1 hy1 x hx,
              (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 rQ s hrQ hs hsq.symm m')) y2 hy2 x hx,
              add_zero]
          have hz_orth : z ∈ (pathSpace rP m' ⊔ pathSpace rQ m')ᗮ := by
            have : z = (u + z) - u := by abel
            rw [this, heq]; exact (pathSpace rP m' ⊔ pathSpace rQ m')ᗮ.sub_mem hEw_orth (hS_orth hu)
          rw [Submodule.mem_orthogonal] at hz_orth
          have hz0 : z = 0 := inner_self_eq_zero.mp (hz_orth z hz)
          have hkerC : S_oth ≤ LinearMap.ker (Matrix.toEuclideanLin C) := by
            rw [iSup_le_iff]; intro s; rw [iSup_le_iff]; rintro ⟨⟨hs, hsend⟩, hsp, hsq⟩
            intro x hx
            have hsend_last : s (Fin.last m) = j2' := by convert hsend using 2; ext; simp
            have hne1 : Fin.init s ≠ pB' := fun hi => hsp (by
              ext i; refine Fin.lastCases (by simpa [rP, snocPath] using hsend_last) (fun j => ?_) i
              have := congrFun hi j; simpa [rP, snocPath, Fin.init] using this)
            have hne2 : Fin.init s ≠ qB' := fun hi => hsq (by
              ext i; refine Fin.lastCases (by simpa [rQ, snocPath] using hsend_last) (fun j => ?_) i
              have := congrFun hi j; simpa [rQ, snocPath, Fin.init] using this)
            exact (hC_path s hs m' x hx).2.2 hne1 hne2
          have hCEw : Matrix.toEuclideanLin C (Matrix.toEuclideanLin E w) = 0 := by
            rw [← heq, hz0, add_zero]; exact hkerC hu
          simp [K, hCw, hCEw]
    · have hkerC : spinSector (m + 1) j2' ≤ LinearMap.ker (Matrix.toEuclideanLin C) := by
        rw [← (dfs_finrank (m + 1)).2.2.2.2 j2' hJ', iSup_le_iff]; intro m''
        rw [iSup_le_iff]; intro hm''
        rw [← (path_basis (m + 1) (by omega)).2.2 j2' hJ' m'' hm'', iSup_le_iff]; intro s
        rw [iSup_le_iff]; rintro ⟨hs, hsend⟩; intro x hx
        have hstep := hs.2 ⟨m - 1, by omega⟩ (by dsimp; omega)
        have hlast : s ⟨(⟨m - 1, by omega⟩ : Fin (m + 1)).1 + 1, by dsimp; omega⟩ = j2' := by
          convert hsend using 2; ext; dsimp; omega
        rw [hlast] at hstep
        have hs_ne : s ⟨m - 1, by omega⟩ ≠ jB := by omega
        exact lift_apply_pathSpace_eq_zero (by omega) hMC_mem hs hs_ne hx
      have hw_spin : w ∈ spinSector (m + 1) j2' := (pathSpace_le_dfs_of_end (by omega) hrend hw).1
      have hEw_spin : Matrix.toEuclideanLin E w ∈ spinSector (m + 1) j2' :=
        mapsTo_spinSector_of_commute (commute_partialCasimir_of_mem_exchangeLie hE_lie) hw_spin
      have hCw0 : Matrix.toEuclideanLin C w = 0 := hkerC hw_spin
      have hCEw0 : Matrix.toEuclideanLin C (Matrix.toEuclideanLin E w) = 0 := hkerC hEw_spin
      simp [K, hCw0, hCEw0]
  exact hker_spin hv

private lemma X1_Y1_zero_other_aux {m jB : ℕ} (hm4 : 4 ≤ m) (hJn : LegalJ (m + 1) (jB + 1))
    {m2 : ℤ} (hm2 : LegalM (jB + 1) m2)
    {pB pT qB qT : Fin (m + 1) → ℕ}
    (hpB : IsPath pB) (hpT : IsPath pT) (hqB : IsPath qB) (hqT : IsPath qT)
    (hpB_end : pB ⟨m, by omega⟩ = jB + 1) (hpT_end : pT ⟨m, by omega⟩ = jB + 1)
    (hqB_end : qB ⟨m, by omega⟩ = jB + 1) (hqT_end : qT ⟨m, by omega⟩ = jB + 1)
    {C D E : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ}
    (hE_herm : E.IsHermitian)
    (hE_dfs : ∀ v ∈ dfs (m + 1) (jB + 1) m2, Matrix.toEuclideanLin E v ∈ dfs (m + 1) (jB + 1) m2)
    (hE_pres_p : ∀ v ∈ pathSpace pT m2 ⊔ pathSpace pB m2,
      Matrix.toEuclideanLin E v ∈ pathSpace pT m2 ⊔ pathSpace pB m2)
    (hE_pres_q : ∀ v ∈ pathSpace qT m2 ⊔ pathSpace qB m2,
      Matrix.toEuclideanLin E v ∈ pathSpace qT m2 ⊔ pathSpace qB m2)
    (hC_pres_q : ∀ u ∈ pathSpace qT m2 ⊔ pathSpace qB m2,
      Matrix.toEuclideanLin C u ∈ pathSpace qT m2 ⊔ pathSpace qB m2)
    (hD_zero_q : ∀ u ∈ pathSpace qT m2 ⊔ pathSpace qB m2,
      Matrix.toEuclideanLin D u = 0)
    (hC_zero_oth : ∀ s : Fin (m + 1) → ℕ, IsPath s → s ⟨m, by omega⟩ = jB + 1 →
      s ≠ pB → s ≠ qB → ∀ x ∈ pathSpace s m2, Matrix.toEuclideanLin C x = 0)
    (hD_smul_oth : ∀ s : Fin (m + 1) → ℕ, IsPath s → s ⟨m, by omega⟩ = jB + 1 →
      s ≠ pT → ∀ x ∈ pathSpace s m2, Matrix.toEuclideanLin D x = 0 ∨ Matrix.toEuclideanLin D x = -x)
    {r : Fin (m + 1) → ℕ} (hr : IsPath r) (hrend : r ⟨m, by omega⟩ = jB + 1)
    (hrB : r ≠ pB) (hrT : r ≠ pT)
    {v : EuclideanSpace ℂ (Qubits (m + 1))} (hv : v ∈ pathSpace r m2) :
    let K := Complex.I • (E * C - C * E)
    let X1 := Complex.I • (K * D - D * K)
    let Y1 := Complex.I • (X1 * D - D * X1)
    Matrix.toEuclideanLin X1 v = 0 ∧ Matrix.toEuclideanLin Y1 v = 0 := by
  intro K X1 Y1
  by_cases hrq : r = qB ∨ r = qT
  · have hv_q : v ∈ pathSpace qT m2 ⊔ pathSpace qB m2 := by
      rcases hrq with rfl | rfl
      · exact Submodule.mem_sup_right hv
      · exact Submodule.mem_sup_left hv
    have hKv_q : Matrix.toEuclideanLin K v ∈ pathSpace qT m2 ⊔ pathSpace qB m2 := by
      simp only [K, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
        toEuclideanLin_mul_apply]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (hE_pres_q _ (hC_pres_q v hv_q)) (hC_pres_q _ (hE_pres_q v hv_q)))
    have hX1v : Matrix.toEuclideanLin X1 v = 0 := by
      simp [X1, toEuclideanLin_mul_apply, hD_zero_q v hv_q, hD_zero_q _ hKv_q]
    have hY1v : Matrix.toEuclideanLin Y1 v = 0 := by
      simp [Y1, toEuclideanLin_mul_apply, hD_zero_q v hv_q, hX1v]
    exact ⟨hX1v, hY1v⟩
  · push Not at hrq; rcases hrq with ⟨hrqB, hrqT⟩
    have hCv : Matrix.toEuclideanLin C v = 0 := hC_zero_oth r hr hrend hrB hrqB v hv
    set U4 := (pathSpace pT m2 ⊔ pathSpace pB m2) ⊔ (pathSpace qT m2 ⊔ pathSpace qB m2)
    have hE_pres_U4 : ∀ u ∈ U4, Matrix.toEuclideanLin E u ∈ U4 := by
      intro u hu; rw [Submodule.mem_sup] at hu; rcases hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (hE_pres_p u1 hu1))
        (Submodule.mem_sup_right (hE_pres_q u2 hu2))
    have hv_orth : v ∈ U4ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      rw [Submodule.mem_sup] at hu; rcases hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [Submodule.mem_sup] at hu1 hu2
      rcases hu1 with ⟨u1a, hu1a, u1b, hu1b, rfl⟩
      rcases hu2 with ⟨u2a, hu2a, u2b, hu2b, rfl⟩
      simp only [inner_add_left,
        (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pT r hpT hr hrT.symm m2)) u1a hu1a v hv,
        (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pB r hpB hr hrB.symm m2)) u1b hu1b v hv,
        (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 qT r hqT hr hrqT.symm m2)) u2a hu2a v hv,
        (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 qB r hqB hr hrqB.symm m2)) u2b hu2b v hv,
        add_zero]
    have hEv_orth : Matrix.toEuclideanLin E v ∈ U4ᗮ :=
      mapsTo_orth_of_hermitian_mapsTo hE_herm hE_pres_U4 hv_orth
    have hv_dfs : v ∈ dfs (m + 1) (jB + 1) m2 := by
      rw [← hrend]; exact pathSpace_le_dfs (by omega) hv
    have hEv_dfs : Matrix.toEuclideanLin E v ∈ dfs (m + 1) (jB + 1) m2 := hE_dfs v hv_dfs
    set S_oth : Submodule ℂ (EuclideanSpace ℂ (Qubits (m + 1))) :=
      ⨆ (s : Fin (m + 1) → ℕ)
        (_ : (IsPath s ∧ s ⟨m, by omega⟩ = jB + 1) ∧ s ≠ pB ∧ s ≠ pT ∧ s ≠ qB ∧ s ≠ qT),
        pathSpace s m2
    have hS_sup : S_oth ⊔ U4 = dfs (m + 1) (jB + 1) m2 := by
      apply le_antisymm
      · refine sup_le ?_ (sup_le (sup_le ?_ ?_) (sup_le ?_ ?_))
        · rw [iSup_le_iff]; intro s; rw [iSup_le_iff]; rintro ⟨⟨_, hsend⟩, _⟩
          rw [← hsend]; exact pathSpace_le_dfs (by omega)
        · rw [← hpT_end]; exact pathSpace_le_dfs (by omega)
        · rw [← hpB_end]; exact pathSpace_le_dfs (by omega)
        · rw [← hqT_end]; exact pathSpace_le_dfs (by omega)
        · rw [← hqB_end]; exact pathSpace_le_dfs (by omega)
      · rw [← (path_basis (m + 1) (by omega)).2.2 (jB + 1) hJn m2 hm2, iSup_le_iff]
        intro s; rw [iSup_le_iff]; rintro ⟨hs, hsend⟩
        by_cases h1 : s = pB
        · subst h1; exact (le_sup_right.trans le_sup_left).trans le_sup_right
        · by_cases h2 : s = pT
          · subst h2; exact (le_sup_left.trans le_sup_left).trans le_sup_right
          · by_cases h3 : s = qB
            · subst h3; exact (le_sup_right.trans le_sup_right).trans le_sup_right
            · by_cases h4 : s = qT
              · subst h4; exact (le_sup_left.trans le_sup_right).trans le_sup_right
              · have hle : pathSpace s m2 ≤ S_oth :=
                  le_iSup₂_of_le s (⟨⟨hs, hsend⟩, h1, h2, h3, h4⟩ :
                    (IsPath s ∧ s ⟨m, by omega⟩ = jB + 1) ∧ s ≠ pB ∧ s ≠ pT ∧ s ≠ qB ∧ s ≠ qT) le_rfl
                exact hle.trans le_sup_left
    have hmem : Matrix.toEuclideanLin E v ∈ S_oth ⊔ U4 := by rw [hS_sup]; exact hEv_dfs
    rw [Submodule.mem_sup] at hmem; rcases hmem with ⟨u, hu, z, hz, heq⟩
    have hS_orth : S_oth ≤ U4ᗮ := by
      rw [iSup_le_iff]; intro s; rw [iSup_le_iff]; rintro ⟨⟨hs, _⟩, h1, h2, h3, h4⟩
      intro x hx; rw [Submodule.mem_orthogonal]; intro y hy
      rw [Submodule.mem_sup] at hy; rcases hy with ⟨y1, hy1, y2, hy2, rfl⟩
      rw [Submodule.mem_sup] at hy1 hy2
      rcases hy1 with ⟨y1a, hy1a, y1b, hy1b, rfl⟩
      rcases hy2 with ⟨y2a, hy2a, y2b, hy2b, rfl⟩
      simp only [inner_add_left,
        (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pT s hpT hs h2.symm m2)) y1a hy1a x hx,
        (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 pB s hpB hs h1.symm m2)) y1b hy1b x hx,
        (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 qT s hqT hs h4.symm m2)) y2a hy2a x hx,
        (Submodule.isOrtho_iff_inner_eq.mp ((path_basis (m + 1) (by omega)).2.1 qB s hqB hs h3.symm m2)) y2b hy2b x hx,
        add_zero]
    have hz_orth : z ∈ U4ᗮ := by
      have : z = (u + z) - u := by abel
      rw [this, heq]; exact U4ᗮ.sub_mem hEv_orth (hS_orth hu)
    rw [Submodule.mem_orthogonal] at hz_orth
    have hz0 : z = 0 := inner_self_eq_zero.mp (hz_orth z hz)
    have hkerC : S_oth ≤ LinearMap.ker (Matrix.toEuclideanLin C) := by
      rw [iSup_le_iff]; intro s; rw [iSup_le_iff]; rintro ⟨⟨hs, hsend⟩, h1, _, h3, _⟩
      intro x hx; exact hC_zero_oth s hs hsend h1 h3 x hx
    have hCEv : Matrix.toEuclideanLin C (Matrix.toEuclideanLin E v) = 0 := by
      rw [← heq, hz0, add_zero]; exact hkerC hu
    have hKv : Matrix.toEuclideanLin K v = 0 := by
      simp [K, toEuclideanLin_mul_apply, hCv, hCEv]
    rcases hD_smul_oth r hr hrend hrT v hv with hDv | hDv
    · have hX1v : Matrix.toEuclideanLin X1 v = 0 := by
        simp [X1, toEuclideanLin_mul_apply, hDv, hKv]
      have hY1v : Matrix.toEuclideanLin Y1 v = 0 := by
        simp [Y1, toEuclideanLin_mul_apply, hDv, hX1v]
      exact ⟨hX1v, hY1v⟩
    · have hX1v : Matrix.toEuclideanLin X1 v = 0 := by
        simp [X1, toEuclideanLin_mul_apply, hDv, hKv]
      have hY1v : Matrix.toEuclideanLin Y1 v = 0 := by
        simp [Y1, toEuclideanLin_mul_apply, hDv, hX1v]
      exact ⟨hX1v, hY1v⟩

private lemma xyz_from_X1_Y1 {m jB : ℕ} (hJn : LegalJ (m + 1) (jB + 1)) {m2 : ℤ}
    (hm2 : LegalM (jB + 1) m2)
    {pB pT : Fin (m + 1) → ℕ} (hpB : IsPath pB) (hpT : IsPath pT)
    (hB1' : pB ⟨m, by omega⟩ = jB + 1) (hT1' : pT ⟨m, by omega⟩ = jB + 1)
    {a a' : EuclideanSpace ℂ (Qubits (m + 1))} (ha : a ∈ pathSpace pB m2) (ha' : a' ∈ pathSpace pT m2)
    (hna : ‖a‖ = 1) (hna' : ‖a'‖ = 1) (ha_a'_orth : inner ℂ a a' = 0)
    {X1 Y1 : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ}
    (hX1_mem : X1 ∈ sectorSet (m + 1) (jB + 1)) (hY1_mem : Y1 ∈ sectorSet (m + 1) (jB + 1))
    {α : ℂ} (hα_pos : 0 < ‖α‖)
    (hX1a : Matrix.toEuclideanLin X1 a = starRingEnd ℂ α • a')
    (hX1a' : Matrix.toEuclideanLin X1 a' = α • a)
    (hY1a : Matrix.toEuclideanLin Y1 a = (-(Complex.I * starRingEnd ℂ α)) • a')
    (hY1a' : Matrix.toEuclideanLin Y1 a' = (Complex.I * α) • a)
    (hX1_zero_other : ∀ r : Fin (m + 1) → ℕ, IsPath r → r ⟨m, by omega⟩ = jB + 1 →
      r ≠ pB → r ≠ pT → ∀ v ∈ pathSpace r m2,
        Matrix.toEuclideanLin X1 v = 0 ∧ Matrix.toEuclideanLin Y1 v = 0) :
    ∃ X ∈ sectorSet (m + 1) (jB + 1), ∃ Y ∈ sectorSet (m + 1) (jB + 1),
      ∃ Z ∈ sectorSet (m + 1) (jB + 1),
      ∀ ψ ∈ dfs (m + 1) (jB + 1) m2,
        Matrix.toEuclideanLin X ψ = inner ℂ a' ψ • a + inner ℂ a ψ • a' ∧
        Matrix.toEuclideanLin Y ψ = Complex.I • (inner ℂ a' ψ • a - inner ℂ a ψ • a') ∧
        Matrix.toEuclideanLin Z ψ = inner ℂ a ψ • a - inner ℂ a' ψ • a' := by
  have ha_ne : a ≠ 0 := by intro h; rw [h, norm_zero] at hna; norm_num at hna
  have ha'_ne : a' ≠ 0 := by intro h; rw [h, norm_zero] at hna'; norm_num at hna'
  have ha'_a_orth : inner ℂ a' a = 0 := by rw [← inner_conj_symm, ha_a'_orth, map_zero]
  have hdim_pB : Module.finrank ℂ (pathSpace pB m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pB hpB m2
      (by rw [show pB ⟨m + 1 - 1, by omega⟩ = jB + 1 from hB1']; exact hm2)
  have hdim_pT : Module.finrank ℂ (pathSpace pT m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pT hpT m2
      (by rw [show pT ⟨m + 1 - 1, by omega⟩ = jB + 1 from hT1']; exact hm2)
  let u : ℝ := α.re
  let v : ℝ := α.im
  let r2 : ℝ := u ^ 2 + v ^ 2
  have hr2_pos : 0 < r2 := by
    have hnorm_sq : ‖α‖ ^ 2 = r2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [← hnorm_sq]; positivity
  have hr2_ne : (r2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  have hα_eq : α = (u : ℂ) + (v : ℂ) * Complex.I := (Complex.re_add_im α).symm
  have hα_conj : starRingEnd ℂ α = (u : ℂ) - (v : ℂ) * Complex.I := by
    rw [hα_eq]; simp [sub_eq_add_neg]
  let X : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ :=
    ((u / r2 : ℝ) : ℂ) • X1 - ((v / r2 : ℝ) : ℂ) • Y1
  let Y : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ :=
    ((v / r2 : ℝ) : ℂ) • X1 + ((u / r2 : ℝ) : ℂ) • Y1
  let Z : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ :=
    ((1 / 2 : ℝ) : ℂ) • (Complex.I • (X * Y - Y * X))
  have hX_mem : X ∈ sectorSet (m + 1) (jB + 1) :=
    sectorSet_sub (sectorSet_real_smul _ hX1_mem) (sectorSet_real_smul _ hY1_mem)
  have hY_mem : Y ∈ sectorSet (m + 1) (jB + 1) :=
    sectorSet_add (sectorSet_real_smul _ hX1_mem) (sectorSet_real_smul _ hY1_mem)
  have hZ_mem : Z ∈ sectorSet (m + 1) (jB + 1) :=
    sectorSet_real_smul (1 / 2 : ℝ) (sectorSet_i_comm_right hX_mem hY_mem.1 hY_mem.2.1)
  have hXa : Matrix.toEuclideanLin X a = a' := by
    simp only [X, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hX1a, hY1a,
      smul_smul, ← sub_smul]
    have hc : (((u / r2 : ℝ) : ℂ) * starRingEnd ℂ α -
        ((v / r2 : ℝ) : ℂ) * -(Complex.I * starRingEnd ℂ α)) = 1 := by
      rw [hα_conj]; push_cast
      field_simp [hr2_ne]
      dsimp [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, one_smul]
  have hXa' : Matrix.toEuclideanLin X a' = a := by
    simp only [X, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hX1a', hY1a',
      smul_smul, ← sub_smul]
    have hc : (((u / r2 : ℝ) : ℂ) * α - ((v / r2 : ℝ) : ℂ) * (Complex.I * α)) = 1 := by
      rw [hα_eq]; push_cast
      field_simp [hr2_ne]
      dsimp [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, one_smul]
  have hYa : Matrix.toEuclideanLin Y a = (-Complex.I) • a' := by
    simp only [Y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hX1a, hY1a,
      smul_smul, ← add_smul]
    have hc : (((v / r2 : ℝ) : ℂ) * starRingEnd ℂ α +
        ((u / r2 : ℝ) : ℂ) * -(Complex.I * starRingEnd ℂ α)) = -Complex.I := by
      rw [hα_conj]; push_cast
      field_simp [hr2_ne]
      dsimp [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc]
  have hYa' : Matrix.toEuclideanLin Y a' = Complex.I • a := by
    simp only [Y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hX1a', hY1a',
      smul_smul, ← add_smul]
    have hc : (((v / r2 : ℝ) : ℂ) * α + ((u / r2 : ℝ) : ℂ) * (Complex.I * α)) = Complex.I := by
      rw [hα_eq]; push_cast
      field_simp [hr2_ne]
      dsimp [r2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc]
  have hZa : Matrix.toEuclideanLin Z a = a := by
    simp only [Z, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hYa, hXa, hXa', hYa', map_smul, smul_smul, ← sub_smul]
    have hc : ((1 / 2 : ℝ) : ℂ) * Complex.I * (-Complex.I - Complex.I) = 1 := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hc, one_smul]
  have hZa' : Matrix.toEuclideanLin Z a' = -a' := by
    simp only [Z, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, hYa', hXa', hXa, hYa, map_smul, smul_smul, ← sub_smul]
    have hc : ((1 / 2 : ℝ) : ℂ) * Complex.I * (Complex.I - -Complex.I) = -1 := by
      push_cast; ring_nf; rw [Complex.I_sq]
    rw [hc, neg_one_smul]
  refine ⟨X, hX_mem, Y, hY_mem, Z, hZ_mem, ?_⟩
  let P_prop : Submodule ℂ (EuclideanSpace ℂ (Qubits (m + 1))) :=
    { carrier := {ψ |
        Matrix.toEuclideanLin X ψ = inner ℂ a' ψ • a + inner ℂ a ψ • a' ∧
        Matrix.toEuclideanLin Y ψ = Complex.I • (inner ℂ a' ψ • a - inner ℂ a ψ • a') ∧
        Matrix.toEuclideanLin Z ψ = inner ℂ a ψ • a - inner ℂ a' ψ • a'}
      add_mem' := by
        rintro ψ1 ψ2 ⟨h1X, h1Y, h1Z⟩ ⟨h2X, h2Y, h2Z⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [map_add, h1X, h2X, inner_add_right, add_smul]; abel
        · simp only [map_add, h1Y, h2Y, inner_add_right, add_smul, smul_sub, smul_add]; abel
        · simp only [map_add, h1Z, h2Z, inner_add_right, add_smul]; abel
      zero_mem' := by simp
      smul_mem' := by
        rintro c ψ ⟨hX, hY, hZ⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [map_smul, hX, inner_smul_right, smul_add, smul_smul]
        · simp only [map_smul, hY, inner_smul_right, smul_sub, smul_smul]
          congr 1 <;> congr 1 <;> ring
        · simp only [map_smul, hZ, inner_smul_right, smul_sub, smul_smul] }
  have hle : dfs (m + 1) (jB + 1) m2 ≤ P_prop := by
    rw [← (path_basis (m + 1) (by omega)).2.2 (jB + 1) hJn m2 hm2, iSup_le_iff]
    intro r; rw [iSup_le_iff]; rintro ⟨hr, hrend⟩
    intro ψ hψ
    by_cases hrB : r = pB
    · subst hrB
      obtain ⟨c, rfl⟩ := eq_smul_of_finrank_eq_one hdim_pB ha ha_ne hψ
      refine P_prop.smul_mem c ?_
      simp only [P_prop, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_setOf_eq, hXa, hYa, hZa, inner_self_eq_norm_sq_to_K, hna, ha'_a_orth]
      simp [neg_smul]
    · by_cases hrT : r = pT
      · subst hrT
        obtain ⟨c, rfl⟩ := eq_smul_of_finrank_eq_one hdim_pT ha' ha'_ne hψ
        refine P_prop.smul_mem c ?_
        simp only [P_prop, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_setOf_eq, hXa', hYa', hZa', inner_self_eq_norm_sq_to_K, hna', ha_a'_orth]
        simp
      · obtain ⟨hX1ψ, hY1ψ⟩ := hX1_zero_other r hr hrend hrB hrT ψ hψ
        have hXψ : Matrix.toEuclideanLin X ψ = 0 := by simp [X, hX1ψ, hY1ψ]
        have hYψ : Matrix.toEuclideanLin Y ψ = 0 := by simp [Y, hX1ψ, hY1ψ]
        have hZψ : Matrix.toEuclideanLin Z ψ = 0 := by
          dsimp only [Z]
          rw [map_smul, map_smul, map_sub, LinearMap.smul_apply, LinearMap.smul_apply,
            LinearMap.sub_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
            hXψ, hYψ, map_zero, map_zero, sub_self, smul_zero, smul_zero]
        have ho1 : inner ℂ a ψ = 0 :=
          (Submodule.isOrtho_iff_inner_eq.mp
            ((path_basis (m + 1) (by omega)).2.1 pB r hpB hr (Ne.symm hrB) m2)) a ha ψ hψ
        have ho2 : inner ℂ a' ψ = 0 :=
          (Submodule.isOrtho_iff_inner_eq.mp
            ((path_basis (m + 1) (by omega)).2.1 pT r hpT hr (Ne.symm hrT) m2)) a' ha' ψ hψ
        simp [P_prop, hXψ, hYψ, hZψ, ho1, ho2]
  exact fun ψ hψ => hle hψ

private lemma bounds_of_top {m jB : ℕ} (hjtop : jB + 3 < m + 1)
    (hpar : (jB + 1) % 2 = (m + 1) % 2) :
    4 ≤ m ∧ jB + 3 ≤ m - 1 ∧ m - 1 < m ∧ m - 2 < m ∧ 1 ≤ m ∧ m - 1 < m + 1 ∧ m - 2 < m + 1 ∧
    m - 2 < m + 1 - 2 ∧ LegalJ m jB ∧ LegalJ m (jB + 2) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma ne_add_two (k : ℕ) : k + 1 ≠ k + 3 := by omega
private lemma ne_add_two_self (k : ℕ) : k + 2 ≠ k := by omega

private lemma fin_apply_eq {n : ℕ} {f : Fin n → ℕ} {i j v : ℕ} {hi : i < n} {hj : j < n}
    (hij : i = j) (h : f ⟨i, hi⟩ = v) : f ⟨j, hj⟩ = v := by
  subst hij; exact h

private lemma build_q_paths {m jB : ℕ} (hm4 : 4 ≤ m) (hjB_le : jB + 3 ≤ m - 1)
    (hpar_m : (jB + 1) % 2 = (m + 1) % 2)
    {pB pT : Fin (m + 1) → ℕ}
    (hpre : ∀ k : Fin (m + 1), (k : ℕ) < m + 1 - 2 → pB k = pT k) :
    ∃ qB' qT' : Fin m → ℕ,
      IsPath qB' ∧ IsPath qT' ∧
      qB' ⟨m - 1, by omega⟩ = jB ∧ qT' ⟨m - 1, by omega⟩ = jB + 2 ∧
      qB' ⟨m - 2, by omega⟩ = jB + 1 ∧ qT' ⟨m - 2, by omega⟩ = jB + 1 ∧
      (∀ k : Fin m, (k : ℕ) < m - 1 → qT' k = qB' k) ∧
      Fin.init pB ≠ qB' ∧ Fin.init pT ≠ qT' := by
  have hlt1 : ∀ k : Fin (m - 1), (k : ℕ) < m + 1 := fun k => by have := k.isLt; omega
  have hlt2 : ∀ k : Fin (m - 1), (k : ℕ) < m := fun k => by have := k.isLt; omega
  let pPre : Fin (m - 1) → ℕ := fun k => pB ⟨k.1, hlt1 k⟩
  have hpPre_eq_T : ∀ k : Fin (m - 1), pT ⟨k.1, hlt1 k⟩ = pPre k := fun k =>
    (hpre ⟨k.1, hlt1 k⟩ (by have := k.isLt; change k.1 < m + 1 - 2; omega)).symm
  obtain ⟨g1, g2, hg1, hg2, hg1_end, hg2_end, hg12⟩ :=
    exists_two_paths_of_bounds (k := m - 1) (s := jB + 1) (by omega) (by omega) (by omega)
  have ⟨qPre, hqPre, hqPre_end, hqPre_ne⟩ :
      ∃ qPre : Fin (m - 1) → ℕ, IsPath qPre ∧ qPre ⟨m - 1 - 1, by omega⟩ = jB + 1 ∧ qPre ≠ pPre := by
    by_cases h : g1 = pPre
    · exact ⟨g2, hg2, hg2_end, fun heq => hg12 (h.trans heq.symm)⟩
    · exact ⟨g1, hg1, hg1_end, h⟩
  let qB' : Fin m → ℕ := fun i => if h : (i : ℕ) < m - 1 then qPre ⟨i.1, h⟩ else jB
  let qT' : Fin m → ℕ := fun i => if h : (i : ℕ) < m - 1 then qPre ⟨i.1, h⟩ else jB + 2
  have hqB'_path : IsPath qB' := by
    refine ⟨fun _ => ?_, fun k hk => ?_⟩
    · simp only [qB', show (0 : ℕ) < m - 1 by omega, ↓reduceDIte]; exact hqPre.1 (by omega)
    · dsimp only [qB']
      by_cases h1 : (k : ℕ) + 1 < m - 1
      · rw [dif_pos h1, dif_pos (by omega)]; exact hqPre.2 ⟨k.1, by omega⟩ h1
      · rw [dif_neg h1, dif_pos (by omega)]
        rw [fin_apply_eq (by omega) hqPre_end]; right; rfl
  have hqT'_path : IsPath qT' := by
    refine ⟨fun _ => ?_, fun k hk => ?_⟩
    · simp only [qT', show (0 : ℕ) < m - 1 by omega, ↓reduceDIte]; exact hqPre.1 (by omega)
    · dsimp only [qT']
      by_cases h1 : (k : ℕ) + 1 < m - 1
      · rw [dif_pos h1, dif_pos (by omega)]; exact hqPre.2 ⟨k.1, by omega⟩ h1
      · rw [dif_neg h1, dif_pos (by omega)]
        rw [fin_apply_eq (by omega) hqPre_end]; left; rfl
  have hqB'_end : qB' ⟨m - 1, by omega⟩ = jB := by simp [qB']
  have hqT'_end : qT' ⟨m - 1, by omega⟩ = jB + 2 := by simp [qT']
  have hqB'_prev : qB' ⟨m - 2, by omega⟩ = jB + 1 := by
    simp only [qB', show m - 2 < m - 1 by omega, ↓reduceDIte]
    exact fin_apply_eq (by omega) hqPre_end
  have hqT'_prev : qT' ⟨m - 2, by omega⟩ = jB + 1 := by
    simp only [qT', show m - 2 < m - 1 by omega, ↓reduceDIte]
    exact fin_apply_eq (by omega) hqPre_end
  have hq_eq : ∀ k : Fin m, (k : ℕ) < m - 1 → qT' k = qB' k := fun k hk => by
    simp only [qT', qB', hk, ↓reduceDIte]
  have hpB'_ne_qB' : Fin.init pB ≠ qB' := by
    intro h; apply hqPre_ne; ext k
    have hk := congrFun h ⟨k.1, hlt2 k⟩
    simp only [Fin.init, Fin.castSucc, Fin.castAdd, Fin.castLE, qB', pPre, k.isLt, ↓reduceDIte] at hk ⊢
    exact hk.symm
  have hpT'_ne_qT' : Fin.init pT ≠ qT' := by
    intro h; apply hqPre_ne; ext k
    have hk := congrFun h ⟨k.1, hlt2 k⟩
    simp only [Fin.init, Fin.castSucc, Fin.castAdd, Fin.castLE, qT', k.isLt, ↓reduceDIte] at hk
    exact hk.symm.trans (hpPre_eq_T k)
  exact ⟨qB', qT', hqB'_path, hqT'_path, hqB'_end, hqT'_end, hqB'_prev, hqT'_prev,
    hq_eq, hpB'_ne_qB', hpT'_ne_qT'⟩

private lemma build_r_path {m jB : ℕ} (hm4 : 4 ≤ m) (hjB_le : jB + 3 ≤ m - 1)
    (hpar_m : (jB + 1) % 2 = (m + 1) % 2) :
    ∃ rT' : Fin m → ℕ,
      IsPath rT' ∧ rT' ⟨m - 1, by omega⟩ = jB + 2 ∧ rT' ⟨m - 2, by omega⟩ = jB + 3 := by
  obtain ⟨rPre, hrPre, hrPre_end⟩ :=
    exists_path_of_legalJ (k := m - 1) (s := jB + 3) (by omega) ⟨by omega, by omega⟩
  let rT' : Fin m → ℕ := fun i => if h : (i : ℕ) < m - 1 then rPre ⟨i.1, h⟩ else jB + 2
  have hrT'_path : IsPath rT' := by
    refine ⟨fun _ => ?_, fun k hk => ?_⟩
    · simp only [rT', show (0 : ℕ) < m - 1 by omega, ↓reduceDIte]; exact hrPre.1 (by omega)
    · dsimp only [rT']
      by_cases h1 : (k : ℕ) + 1 < m - 1
      · rw [dif_pos h1, dif_pos (by omega)]; exact hrPre.2 ⟨k.1, by omega⟩ h1
      · rw [dif_neg h1, dif_pos (by omega)]
        rw [fin_apply_eq (by omega) hrPre_end]; right; rfl
  have hrT'_end : rT' ⟨m - 1, by omega⟩ = jB + 2 := by simp [rT']
  have hrT'_prev : rT' ⟨m - 2, by omega⟩ = jB + 3 := by
    simp only [rT', show m - 2 < m - 1 by omega, ↓reduceDIte]
    exact fin_apply_eq (by omega) hrPre_end
  exact ⟨rT', hrT'_path, hrT'_end, hrT'_prev⟩

private lemma compute_X1_Y1_zero_other {m jB : ℕ} (hm4 : 4 ≤ m)
    (hJn : LegalJ (m + 1) (jB + 1)) {m2 : ℤ} (hm2 : LegalM (jB + 1) m2)
    {pB pT : Fin (m + 1) → ℕ} {qB' qT' rT' : Fin m → ℕ}
    (hpB : IsPath pB) (hpT : IsPath pT)
    (hqB'_path : IsPath qB') (hqT'_path : IsPath qT')
    (hB1' : pB ⟨m, by omega⟩ = jB + 1) (hT1' : pT ⟨m, by omega⟩ = jB + 1)
    (hpB'_end : Fin.init pB ⟨m - 1, by omega⟩ = jB)
    (hpT'_end : Fin.init pT ⟨m - 1, by omega⟩ = jB + 2)
    (hqB'_end : qB' ⟨m - 1, by omega⟩ = jB) (hqT'_end : qT' ⟨m - 1, by omega⟩ = jB + 2)
    (hqT'_prev : qT' ⟨m - 2, by omega⟩ = jB + 1)
    (hq_eq : ∀ k : Fin m, (k : ℕ) < m - 1 → qT' k = qB' k)
    (hrT'_end : rT' ⟨m - 1, by omega⟩ = jB + 2)
    (hpT'_ne_qT' : Fin.init pT ≠ qT') (hqT'_ne_rT' : qT' ≠ rT')
    {C D : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ}
    (hC_path : ∀ (r : Fin (m + 1) → ℕ) (hr : IsPath r)
      (v : EuclideanSpace ℂ (Qubits (m + 1))) (hv : v ∈ pathSpace r m2),
      (Fin.init r = Fin.init pB → Matrix.toEuclideanLin C v = v) ∧
      (Fin.init r = qB' → Matrix.toEuclideanLin C v = -v) ∧
      (Fin.init r ≠ Fin.init pB → Fin.init r ≠ qB' → Matrix.toEuclideanLin C v = 0))
    (hD_path : ∀ (r : Fin (m + 1) → ℕ) (hr : IsPath r)
      (v : EuclideanSpace ℂ (Qubits (m + 1))) (hv : v ∈ pathSpace r m2),
      (Fin.init r = Fin.init pT → Matrix.toEuclideanLin D v = v) ∧
      (Fin.init r = rT' → Matrix.toEuclideanLin D v = -v) ∧
      (Fin.init r ≠ Fin.init pT → Fin.init r ≠ rT' → Matrix.toEuclideanLin D v = 0))
    (hE_pres_p : ∀ v ∈ pathSpace pT m2 ⊔ pathSpace pB m2,
      Matrix.toEuclideanLin (exchange ⟨m - 1, by omega⟩ ⟨m, by omega⟩) v ∈ pathSpace pT m2 ⊔ pathSpace pB m2) :
    let E : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ := exchange ⟨m - 1, by omega⟩ ⟨m, by omega⟩
    let K := Complex.I • (E * C - C * E)
    let X1 := Complex.I • (K * D - D * K)
    let Y1 := Complex.I • (X1 * D - D * X1)
    ∀ r : Fin (m + 1) → ℕ, IsPath r → r ⟨m, by omega⟩ = jB + 1 →
      r ≠ pB → r ≠ pT → ∀ v ∈ pathSpace r m2,
        Matrix.toEuclideanLin X1 v = 0 ∧ Matrix.toEuclideanLin Y1 v = 0 := by
  intro E K X1 Y1 r hr hrend hrB hrT v hv
  have hE_herm : E.IsHermitian := exchange_isHermitian _ _
  have hE_ne : (⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hE_lie : Complex.I • E ∈ exchangeLie (m + 1) := exchange_mem_exchangeLie hE_ne
  let qB := snocPath qB' (jB + 1)
  let qT := snocPath qT' (jB + 1)
  have hqB : IsPath qB := isPath_snocPath (by omega) hqB'_path (by rw [hqB'_end]; left; rfl)
  have hqT : IsPath qT := isPath_snocPath (by omega) hqT'_path (by rw [hqT'_end]; right; rfl)
  have hE_pres_q : ∀ w ∈ pathSpace qT m2 ⊔ pathSpace qB m2,
      Matrix.toEuclideanLin E w ∈ pathSpace qT m2 ⊔ pathSpace qB m2 := by
    have hqT_prev : qT ⟨m - 2, by omega⟩ = jB + 1 := by
      dsimp only [qT]; rw [snocPath_apply, dif_pos (by dsimp; omega)]; exact hqT'_prev
    have hqT_mid : qT ⟨m - 1, by omega⟩ = jB + 2 := by
      dsimp only [qT]; rw [snocPath_apply, dif_pos (by dsimp; omega)]; exact hqT'_end
    have hqB_mid : qB ⟨m - 1, by omega⟩ = jB := by
      dsimp only [qB]; rw [snocPath_apply, dif_pos (by dsimp; omega)]; exact hqB'_end
    have hlast_q := (exchange_last_two (m + 1) (by omega) (jB + 1) m2 hm2).2.2.2 (by omega)
      qT qB hqT hqB
      (fun k hk => by
        dsimp only [qT, qB]; rw [snocPath_apply, snocPath_apply, dif_pos (by omega), dif_pos (by omega)]
        exact hq_eq ⟨k.1, by omega⟩ (by dsimp; omega))
      (fin_apply_eq (Nat.add_sub_add_right m 1 2).symm hqT_prev)
      (fin_apply_eq (Nat.add_sub_add_right m 1 1).symm hqT_mid)
      (snocPath_last qT' (jB + 1))
      (by rw [fin_apply_eq (Nat.add_sub_add_right m 1 1).symm hqB_mid])
      (snocPath_last qB' (jB + 1))
    intro w hw; simpa [E] using hlast_q.1 w hw
  exact X1_Y1_zero_other_aux hm4 hJn hm2 hpB hpT hqB hqT hB1' hT1'
    (snocPath_last _ _) (snocPath_last _ _) hE_herm
    (fun w hw => ⟨mapsTo_spinSector_of_commute (commute_partialCasimir_of_mem_exchangeLie hE_lie) hw.1,
      (exchange_commute_collective (m + 1)).2.2.1 _ _ hE_ne m2 w hw.2⟩)
    hE_pres_p hE_pres_q
    (fun u hu => by
      rw [Submodule.mem_sup] at hu; rcases hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [map_add]
      have h1 : Matrix.toEuclideanLin C u1 = 0 :=
        (hC_path qT hqT u1 hu1).2.2
          (fun h => by have := congrFun h ⟨m - 1, by omega⟩; rw [init_snocPath, hqT'_end, hpB'_end] at this; omega)
          (fun h => by have := congrFun h ⟨m - 1, by omega⟩; rw [init_snocPath, hqT'_end, hqB'_end] at this; omega)
      have h2 : Matrix.toEuclideanLin C u2 = -u2 := (hC_path qB hqB u2 hu2).2.1 (init_snocPath _ _)
      rw [h1, h2, zero_add]; exact Submodule.mem_sup_right ((pathSpace qB m2).neg_mem hu2))
    (fun u hu => by
      rw [Submodule.mem_sup] at hu; rcases hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [map_add]
      have h1 : Matrix.toEuclideanLin D u1 = 0 :=
        (hD_path qT hqT u1 hu1).2.2
          (by rw [init_snocPath]; exact hpT'_ne_qT'.symm)
          (by rw [init_snocPath]; exact hqT'_ne_rT')
      have h2 : Matrix.toEuclideanLin D u2 = 0 :=
        (hD_path qB hqB u2 hu2).2.2
          (fun h => by have := congrFun h ⟨m - 1, by omega⟩; rw [init_snocPath, hqB'_end, hpT'_end] at this; omega)
          (fun h => by have := congrFun h ⟨m - 1, by omega⟩; rw [init_snocPath, hqB'_end, hrT'_end] at this; omega)
      rw [h1, h2, add_zero])
    (fun s hs hsend hsB hsqB x hx =>
      (hC_path s hs x hx).2.2
        (fun hi => hsB (by
          have hlast : s (Fin.last m) = jB + 1 := by convert hsend using 2; ext; simp
          ext i; refine Fin.lastCases (by rw [hlast]; symm; convert hB1' using 2; ext; simp) (fun j => ?_) i
          have := congrFun hi j; simpa [Fin.init] using this))
        (fun hi => hsqB (by
          have hlast : s (Fin.last m) = jB + 1 := by convert hsend using 2; ext; simp
          ext i; refine Fin.lastCases (by simpa [qB, snocPath] using hlast) (fun j => ?_) i
          have := congrFun hi j; simpa [qB, snocPath, Fin.init] using this)))
    (fun s hs hsend hsT x hx => by
      have hneT : Fin.init s ≠ Fin.init pT := fun hi => hsT (by
        have hlast : s (Fin.last m) = jB + 1 := by convert hsend using 2; ext; simp
        ext i; refine Fin.lastCases (by rw [hlast]; symm; convert hT1' using 2; ext; simp) (fun j => ?_) i
        have := congrFun hi j; simpa [Fin.init] using this)
      by_cases hrt : Fin.init s = rT'
      · right; exact (hD_path s hs x hx).2.1 hrt
      · left; exact (hD_path s hs x hx).2.2 hneT hrt)
    hr hrend hrB hrT hv

private lemma construct_X1_Y1 {m jB : ℕ} (hm4 : 4 ≤ m)
    (hJn : LegalJ (m + 1) (jB + 1)) {m2 : ℤ} (hm2 : LegalM (jB + 1) m2)
    {pB pT : Fin (m + 1) → ℕ} {qB' qT' rT' : Fin m → ℕ}
    (hpB : IsPath pB) (hpT : IsPath pT)
    (hqB'_path : IsPath qB') (hqT'_path : IsPath qT')
    (hpre : ∀ k : Fin (m + 1), (k : ℕ) < m + 1 - 2 → pB k = pT k)
    (hB3' : pB ⟨m - 2, by omega⟩ = jB + 1) (hB2' : pB ⟨m - 1, by omega⟩ = jB)
    (hB1' : pB ⟨m, by omega⟩ = jB + 1)
    (hT2' : pT ⟨m - 1, by omega⟩ = jB + 2) (hT1' : pT ⟨m, by omega⟩ = jB + 1)
    (hqB'_end : qB' ⟨m - 1, by omega⟩ = jB) (hqT'_end : qT' ⟨m - 1, by omega⟩ = jB + 2)
    (hqB'_prev : qB' ⟨m - 2, by omega⟩ = jB + 1) (hqT'_prev : qT' ⟨m - 2, by omega⟩ = jB + 1)
    (hq_eq : ∀ k : Fin m, (k : ℕ) < m - 1 → qT' k = qB' k)
    (hrT'_end : rT' ⟨m - 1, by omega⟩ = jB + 2)
    (hpT'_ne_qT' : Fin.init pT ≠ qT') (hqT'_ne_rT' : qT' ≠ rT')
    {a a' : EuclideanSpace ℂ (Qubits (m + 1))} (ha : a ∈ pathSpace pB m2) (ha' : a' ∈ pathSpace pT m2)
    (hna : ‖a‖ = 1) (hna' : ‖a'‖ = 1)
    {M_C M_D : Matrix (Qubits m) (Qubits m) ℂ}
    (hMC_mem : M_C ∈ sectorSet m jB)
    (hMC_p : ∀ w ∈ pathSpace (Fin.init pB) jB, Matrix.toEuclideanLin M_C w = w)
    (hMC_q : ∀ w ∈ pathSpace qB' jB, Matrix.toEuclideanLin M_C w = -w)
    (hMC_other : ∀ r : Fin m → ℕ, IsPath r → r ⟨m - 1, by omega⟩ = jB →
      r ≠ Fin.init pB → r ≠ qB' → ∀ w ∈ pathSpace r jB, Matrix.toEuclideanLin M_C w = 0)
    (hMD_mem : M_D ∈ sectorSet m (jB + 2))
    (hMD_p : ∀ w ∈ pathSpace (Fin.init pT) (jB + 2), Matrix.toEuclideanLin M_D w = w)
    (hMD_r : ∀ w ∈ pathSpace rT' (jB + 2), Matrix.toEuclideanLin M_D w = -w)
    (hMD_other : ∀ r : Fin m → ℕ, IsPath r → r ⟨m - 1, by omega⟩ = jB + 2 →
      r ≠ Fin.init pT → r ≠ rT' → ∀ w ∈ pathSpace r (jB + 2), Matrix.toEuclideanLin M_D w = 0) :
    ∃ X ∈ sectorSet (m + 1) (jB + 1), ∃ Y ∈ sectorSet (m + 1) (jB + 1), ∃ Z ∈ sectorSet (m + 1) (jB + 1),
      ∀ ψ ∈ dfs (m + 1) (jB + 1) m2,
        Matrix.toEuclideanLin X ψ = inner ℂ a' ψ • a + inner ℂ a ψ • a' ∧
        Matrix.toEuclideanLin Y ψ = Complex.I • (inner ℂ a' ψ • a - inner ℂ a ψ • a') ∧
        Matrix.toEuclideanLin Z ψ = inner ℂ a ψ • a - inner ℂ a' ψ • a' := by
  have ha_ne : a ≠ 0 := by intro h; rw [h, norm_zero] at hna; norm_num at hna
  have ha'_ne : a' ≠ 0 := by intro h; rw [h, norm_zero] at hna'; norm_num at hna'
  have hpB'_prev : Fin.init pB ⟨m - 2, by omega⟩ = jB + 1 := by simpa [Fin.init] using hB3'
  have hpB'_end : Fin.init pB ⟨m - 1, by omega⟩ = jB := by simpa [Fin.init] using hB2'
  have hpT'_end : Fin.init pT ⟨m - 1, by omega⟩ = jB + 2 := by simpa [Fin.init] using hT2'
  set C := lift M_C
  set D := lift M_D
  set E : Matrix (Qubits (m + 1)) (Qubits (m + 1)) ℂ := exchange ⟨m - 1, by omega⟩ ⟨m, by omega⟩
  have hD_herm : D.IsHermitian := lift_isHermitian hMD_mem.1
  have hD_lie : Complex.I • D ∈ exchangeLie (m + 1) := lift_mem_exchangeLie hMD_mem.2.1
  have hE_herm : E.IsHermitian := exchange_isHermitian _ _
  have hE_ne : (⟨m - 1, by omega⟩ : Fin (m + 1)) ≠ ⟨m, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hE_lie : Complex.I • E ∈ exchangeLie (m + 1) := exchange_mem_exchangeLie hE_ne
  set K := Complex.I • (E * C - C * E)
  have hK_mem : K ∈ sectorSet (m + 1) (jB + 1) :=
    K_mem_sectorSet_aux hm4 (isPath_init hpB) hqB'_path hpB'_prev hpB'_end hqB'_prev hqB'_end
      hMC_mem hMC_p hMC_q hMC_other
  set X1 := Complex.I • (K * D - D * K)
  set Y1 := Complex.I • (X1 * D - D * X1)
  have hX1_mem : X1 ∈ sectorSet (m + 1) (jB + 1) := sectorSet_i_comm_right hK_mem hD_herm hD_lie
  have hY1_mem : Y1 ∈ sectorSet (m + 1) (jB + 1) := sectorSet_i_comm_right hX1_mem hD_herm hD_lie
  have hC_path : ∀ (r : Fin (m + 1) → ℕ) (hr : IsPath r)
      (v : EuclideanSpace ℂ (Qubits (m + 1))) (hv : v ∈ pathSpace r m2),
      (Fin.init r = Fin.init pB → Matrix.toEuclideanLin C v = v) ∧
      (Fin.init r = qB' → Matrix.toEuclideanLin C v = -v) ∧
      (Fin.init r ≠ Fin.init pB → Fin.init r ≠ qB' → Matrix.toEuclideanLin C v = 0) := by
    intro r hr v hv
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h1 h2 => ?_⟩
    · have hend : r ⟨m - 1, by omega⟩ = jB := by
        have := congrFun h1 ⟨m - 1, by omega⟩; simpa [Fin.init, hB2'] using this
      simpa [C] using lift_apply_pathSpace_eq_smul (by omega) hMC_mem.2.1 hr hend (c := 1)
        (fun w hw => by rw [one_smul]; exact hMC_p w (by rwa [← h1])) hv
    · have hend : r ⟨m - 1, by omega⟩ = jB := by
        have := congrFun h2 ⟨m - 1, by omega⟩; simpa [Fin.init, hqB'_end] using this
      simpa [C] using lift_apply_pathSpace_eq_smul (by omega) hMC_mem.2.1 hr hend (c := -1)
        (fun w hw => by rw [neg_one_smul]; exact hMC_q w (by rwa [← h2])) hv
    · by_cases hend : r ⟨m - 1, by omega⟩ = jB
      · simpa [C] using lift_apply_pathSpace_eq_smul (by omega) hMC_mem.2.1 hr hend (c := 0)
          (fun w hw => by
            rw [zero_smul]
            exact hMC_other (Fin.init r) (isPath_init hr) (by simpa [Fin.init] using hend) h1 h2 w hw) hv
      · exact lift_apply_pathSpace_eq_zero (by omega) hMC_mem hr hend hv
  have hD_path : ∀ (r : Fin (m + 1) → ℕ) (hr : IsPath r)
      (v : EuclideanSpace ℂ (Qubits (m + 1))) (hv : v ∈ pathSpace r m2),
      (Fin.init r = Fin.init pT → Matrix.toEuclideanLin D v = v) ∧
      (Fin.init r = rT' → Matrix.toEuclideanLin D v = -v) ∧
      (Fin.init r ≠ Fin.init pT → Fin.init r ≠ rT' → Matrix.toEuclideanLin D v = 0) := by
    intro r hr v hv
    refine ⟨fun h1 => ?_, fun h2 => ?_, fun h1 h2 => ?_⟩
    · have hend : r ⟨m - 1, by omega⟩ = jB + 2 := by
        have := congrFun h1 ⟨m - 1, by omega⟩; simpa [Fin.init, hT2'] using this
      simpa [D] using lift_apply_pathSpace_eq_smul (by omega) hMD_mem.2.1 hr hend (c := 1)
        (fun w hw => by rw [one_smul]; exact hMD_p w (by rwa [← h1])) hv
    · have hend : r ⟨m - 1, by omega⟩ = jB + 2 := by
        have := congrFun h2 ⟨m - 1, by omega⟩; simpa [Fin.init, hrT'_end] using this
      simpa [D] using lift_apply_pathSpace_eq_smul (by omega) hMD_mem.2.1 hr hend (c := -1)
        (fun w hw => by rw [neg_one_smul]; exact hMD_r w (by rwa [← h2])) hv
    · by_cases hend : r ⟨m - 1, by omega⟩ = jB + 2
      · simpa [D] using lift_apply_pathSpace_eq_smul (by omega) hMD_mem.2.1 hr hend (c := 0)
          (fun w hw => by
            rw [zero_smul]
            exact hMD_other (Fin.init r) (isPath_init hr) (by simpa [Fin.init] using hend) h1 h2 w hw) hv
      · exact lift_apply_pathSpace_eq_zero (by omega) hMD_mem hr hend hv
  have ha_a'_orth : inner ℂ a a' = 0 := by
    have hpBT_ne : pB ≠ pT := by intro h; have := congrFun h ⟨m - 1, by omega⟩; omega
    exact (Submodule.isOrtho_iff_inner_eq.mp
      ((path_basis (m + 1) (by omega)).2.1 pB pT hpB hpT hpBT_ne m2)) a ha a' ha'
  have ha'_a_orth : inner ℂ a' a = 0 := by rw [← inner_conj_symm, ha_a'_orth, map_zero]
  have hlast_p := (exchange_last_two (m + 1) (by omega) (jB + 1) m2 hm2).2.2.2 (by omega)
    pT pB hpT hpB (fun k hk => (hpre k (by omega)).symm)
    (by
      have h1 : pT ⟨m - 2, by omega⟩ = jB + 1 := by
        rw [← hpre ⟨m - 2, by omega⟩ (by dsimp; omega)]; exact hB3'
      exact fin_apply_eq (by omega) h1)
    (fin_apply_eq (by omega) hT2')
    hT1'
    (by rw [fin_apply_eq (Nat.add_sub_add_right m 1 1).symm hB2'])
    hB1'
  have hE_pres_p : ∀ v ∈ pathSpace pT m2 ⊔ pathSpace pB m2,
      Matrix.toEuclideanLin E v ∈ pathSpace pT m2 ⊔ pathSpace pB m2 := by
    intro v hv; simpa [E] using hlast_p.1 v hv
  set α : ℂ := inner ℂ a (Matrix.toEuclideanLin E a')
  have hα_norm : ‖α‖ = Real.sin (Real.arctan (2 * Real.sqrt (((jB + 1 : ℕ) : ℝ) / 2 *
      (((jB + 1 : ℕ) : ℝ) / 2 + 1)))) := by
    simpa [α, E] using (hlast_p.2 a' ha' a ha hna' hna).2.2
  have hα_pos : 0 < ‖α‖ := by
    rw [hα_norm]
    have hrad : 0 < ((jB + 1 : ℕ) : ℝ) / 2 * (((jB + 1 : ℕ) : ℝ) / 2 + 1) := by positivity
    have harg : 0 < 2 * Real.sqrt (((jB + 1 : ℕ) : ℝ) / 2 * (((jB + 1 : ℕ) : ℝ) / 2 + 1)) := by
      positivity
    exact Real.sin_pos_of_pos_of_lt_pi (Real.arctan_pos.mpr harg)
      ((Real.arctan_lt_pi_div_two _).trans (by linarith [Real.pi_pos]))
  have hdim_pB : Module.finrank ℂ (pathSpace pB m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pB hpB m2
      (by rw [show pB ⟨m + 1 - 1, by omega⟩ = jB + 1 from hB1']; exact hm2)
  have hdim_pT : Module.finrank ℂ (pathSpace pT m2) = 1 :=
    (path_basis (m + 1) (by omega)).1 pT hpT m2
      (by rw [show pT ⟨m + 1 - 1, by omega⟩ = jB + 1 from hT1']; exact hm2)
  have hexpand_p : ∀ v ∈ pathSpace pT m2 ⊔ pathSpace pB m2,
      v = inner ℂ a' v • a' + inner ℂ a v • a := by
    intro v hv; rw [Submodule.mem_sup] at hv; rcases hv with ⟨vT, hvT, vB, hvB, rfl⟩
    obtain ⟨cT, rfl⟩ := eq_smul_of_finrank_eq_one hdim_pT ha' ha'_ne hvT
    obtain ⟨cB, rfl⟩ := eq_smul_of_finrank_eq_one hdim_pB ha ha_ne hvB
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      hna, hna', ha_a'_orth, ha'_a_orth]; simp
  have hEa' : Matrix.toEuclideanLin E a' =
      inner ℂ a' (Matrix.toEuclideanLin E a') • a' + α • a :=
    hexpand_p _ (hE_pres_p a' (Submodule.mem_sup_left ha'))
  have hEa : Matrix.toEuclideanLin E a =
      starRingEnd ℂ α • a' + inner ℂ a (Matrix.toEuclideanLin E a) • a := by
    have h1 := hexpand_p _ (hE_pres_p a (Submodule.mem_sup_right ha))
    have hconj : inner ℂ a' (Matrix.toEuclideanLin E a) = starRingEnd ℂ α := by
      rw [← toEuclideanLin_hermitian_inner hE_herm, inner_conj_symm]
    rwa [hconj] at h1
  have hCa : Matrix.toEuclideanLin C a = a := (hC_path pB hpB a ha).1 rfl
  have hCa' : Matrix.toEuclideanLin C a' = 0 :=
    (hC_path pT hpT a' ha').2.2
      (fun h => by have := congrFun h ⟨m - 1, by omega⟩; rw [hpT'_end, hpB'_end] at this; omega)
      (fun h => by have := congrFun h ⟨m - 1, by omega⟩; rw [hpT'_end, hqB'_end] at this; omega)
  have hDa : Matrix.toEuclideanLin D a = 0 :=
    (hD_path pB hpB a ha).2.2
      (fun h => by have := congrFun h ⟨m - 1, by omega⟩; rw [hpB'_end, hpT'_end] at this; omega)
      (fun h => by have := congrFun h ⟨m - 1, by omega⟩; rw [hpB'_end, hrT'_end] at this; omega)
  have hDa' : Matrix.toEuclideanLin D a' = a' := (hD_path pT hpT a' ha').1 rfl
  have hKa : Matrix.toEuclideanLin K a = (Complex.I * starRingEnd ℂ α) • a' := by
    dsimp only [K]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hCa, hEa, map_add, map_smul, map_smul,
      hCa', hCa, smul_zero, zero_add, add_sub_cancel_right, smul_smul]
  have hKa' : Matrix.toEuclideanLin K a' = (-(Complex.I * α)) • a := by
    dsimp only [K]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hCa', map_zero, zero_sub, hEa',
      map_add, map_smul, map_smul, hCa', hCa, smul_zero, zero_add, smul_neg, smul_smul, neg_smul]
  have hX1a : Matrix.toEuclideanLin X1 a = starRingEnd ℂ α • a' := by
    dsimp only [X1]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hDa, map_zero, zero_sub,
      hKa, map_smul, hDa', smul_neg, smul_smul, ← neg_smul]
    congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hX1a' : Matrix.toEuclideanLin X1 a' = α • a := by
    dsimp only [X1]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hDa', hKa', map_smul, hDa,
      smul_zero, sub_zero, smul_smul]
    congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hY1a : Matrix.toEuclideanLin Y1 a = (-(Complex.I * starRingEnd ℂ α)) • a' := by
    dsimp only [Y1]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hDa, map_zero, zero_sub,
      hX1a, map_smul, hDa', smul_neg, smul_smul, neg_smul]
  have hY1a' : Matrix.toEuclideanLin Y1 a' = (Complex.I * α) • a := by
    dsimp only [Y1]
    rw [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hDa', hX1a', map_smul, hDa,
      smul_zero, sub_zero, smul_smul]
  have hX1_zero_other := compute_X1_Y1_zero_other hm4 hJn hm2 hpB hpT hqB'_path hqT'_path
    hB1' hT1' hpB'_end hpT'_end hqB'_end hqT'_end hqT'_prev hq_eq hrT'_end hpT'_ne_qT' hqT'_ne_rT'
    hC_path hD_path hE_pres_p
  exact xyz_from_X1_Y1 hJn hm2 hpB hpT hB1' hT1' ha ha' hna hna' ha_a'_orth
    hX1_mem hY1_mem hα_pos hX1a hX1a' hY1a hY1a' hX1_zero_other

end MixPartnerSu2Aux

open MixPartnerSu2Aux

theorem solution (n jB : ℕ) (hjtop : jB + 3 < n) (hind : SectorUniversal (n - 1))
    (m2 : ℤ) (pB pT : Fin n → ℕ) (hpB : IsPath pB) (hpT : IsPath pT)
    (hpre : ∀ k : Fin n, (k : ℕ) < n - 2 → pB k = pT k)
    (hB3 : pB ⟨n - 3, by omega⟩ = jB + 1) (hB2 : pB ⟨n - 2, by omega⟩ = jB)
    (hB1 : pB ⟨n - 1, by omega⟩ = jB + 1)
    (hT2 : pT ⟨n - 2, by omega⟩ = jB + 2) (hT1 : pT ⟨n - 1, by omega⟩ = jB + 1)
    (a a' : EuclideanSpace ℂ (Qubits n)) (ha : a ∈ pathSpace pB m2) (ha' : a' ∈ pathSpace pT m2)
    (hna : ‖a‖ = 1) (hna' : ‖a'‖ = 1) :
    ∃ X ∈ sectorSet n (jB + 1), ∃ Y ∈ sectorSet n (jB + 1), ∃ Z ∈ sectorSet n (jB + 1),
      ∀ ψ ∈ dfs n (jB + 1) m2,
        Matrix.toEuclideanLin X ψ = inner ℂ a' ψ • a + inner ℂ a ψ • a' ∧
        Matrix.toEuclideanLin Y ψ = Complex.I • (inner ℂ a' ψ • a - inner ℂ a ψ • a') ∧
        Matrix.toEuclideanLin Z ψ = inner ℂ a ψ • a - inner ℂ a' ψ • a' := by
  cases n with
  | zero => omega
  | succ m =>
  have hm_eq : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_eq] at hind
  have hB1' : pB ⟨m, Nat.lt_succ_self m⟩ = jB + 1 := hB1
  have hT1' : pT ⟨m, Nat.lt_succ_self m⟩ = jB + 1 := hT1
  have hJn : LegalJ (m + 1) (jB + 1) := by
    have h := legalJ_of_isPath (Nat.succ_pos m) hpB
    simpa [hB1'] using h
  have hpar_m : (jB + 1) % 2 = (m + 1) % 2 := hJn.2
  obtain ⟨hm4, hjB_le, hm1_lt, hm2_lt, hm1, hm1_lt', hm2_lt', hm2_lt2, hJ_B, hJ_T⟩ :=
    bounds_of_top hjtop hpar_m
  have hB2' : pB ⟨m - 1, hm1_lt'⟩ = jB := fin_apply_eq (Nat.add_sub_add_right m 1 1) hB2
  have hT2' : pT ⟨m - 1, hm1_lt'⟩ = jB + 2 := fin_apply_eq (Nat.add_sub_add_right m 1 1) hT2
  have hB3' : pB ⟨m - 2, hm2_lt'⟩ = jB + 1 := fin_apply_eq (Nat.add_sub_add_right m 1 2) hB3
  have ha_ne : a ≠ 0 := by intro h; rw [h, norm_zero] at hna; norm_num at hna
  have hm2 : LegalM (jB + 1) m2 :=
    legalM_of_ne_zero_mem_dfs hJn (pathSpace_le_dfs_of_end (Nat.succ_pos m) hB1' ha) ha_ne
  obtain ⟨qB', qT', hqB'_path, hqT'_path, hqB'_end, hqT'_end, hqB'_prev, hqT'_prev,
      hq_eq, hpB'_ne_qB', hpT'_ne_qT'⟩ := build_q_paths hm4 hjB_le hpar_m hpre
  obtain ⟨rT', hrT'_path, hrT'_end, hrT'_prev⟩ := build_r_path hm4 hjB_le hpar_m
  have hpB'_end : Fin.init pB ⟨m - 1, hm1_lt⟩ = jB := by simpa [Fin.init] using hB2'
  have hpT'_end : Fin.init pT ⟨m - 1, hm1_lt⟩ = jB + 2 := by simpa [Fin.init] using hT2'
  have hpT'_ne_rT' : Fin.init pT ≠ rT' := by
    intro h
    have hk := congrFun h ⟨m - 2, hm2_lt⟩
    have hpT_prev : Fin.init pT ⟨m - 2, hm2_lt⟩ = jB + 1 := by
      dsimp [Fin.init]; rw [← hpre ⟨m - 2, hm2_lt'⟩ hm2_lt2]; exact hB3'
    rw [hpT_prev, hrT'_prev] at hk
    exact absurd hk (ne_add_two jB)
  have hqT'_ne_rT' : qT' ≠ rT' := by
    intro h
    have hk := congrFun h ⟨m - 2, hm2_lt⟩
    rw [hqT'_prev, hrT'_prev] at hk
    exact absurd hk (ne_add_two jB)
  obtain ⟨M_C, hMC_mem, hMC_p, hMC_q, hMC_other⟩ :=
    path_diag_operator hm1 hJ_B hind (isPath_init hpB) hqB'_path hpB'_end hqB'_end hpB'_ne_qB'
  obtain ⟨M_D, hMD_mem, hMD_p, hMD_r, hMD_other⟩ :=
    path_diag_operator hm1 hJ_T hind (isPath_init hpT) hrT'_path hpT'_end hrT'_end hpT'_ne_rT'
  exact construct_X1_Y1 hm4 hJn hm2 hpB hpT hqB'_path hqT'_path hpre
    hB3' hB2' hB1' hT2' hT1' hqB'_end hqT'_end hqB'_prev hqT'_prev hq_eq hrT'_end
    hpT'_ne_qT' hqT'_ne_rT' ha ha' hna hna'
    hMC_mem hMC_p hMC_q hMC_other hMD_mem hMD_p hMD_r hMD_other
