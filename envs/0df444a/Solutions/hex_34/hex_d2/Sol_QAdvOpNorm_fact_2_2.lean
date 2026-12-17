-- Prove2me | solution 1 for QAdvOpNorm.fact_2_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:12:11.071125+00:00
-- url     : https://prove2.me/submissions/ef414a22-c270-4372-be31-b7c593969f58

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic
import Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
import Definitions.hex_24.hex_87.Def_QAdvOpNorm_Game

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

open QAdvOpNorm

namespace Fact22Aux

/-- `ω_M^a ω_M^b = ω_M^{a+b}`. -/
lemma omega_add (M a b : ℕ) : omega M a * omega M b = omega M (a + b) := by
  unfold omega
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `ω_M^k` only depends on `k mod M`. -/
lemma omega_mod (M k : ℕ) (hM : 0 < M) : omega M k = omega M (k % M) := by
  have hk : k = k % M + M * (k / M) := (Nat.mod_add_div k M).symm
  conv_lhs => rw [hk]
  rw [← omega_add]
  have h1 : omega M (M * (k / M)) = 1 := by
    unfold omega
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have : 2 * (Real.pi : ℂ) * Complex.I * ((M * (k / M) : ℕ) : ℂ) / (M : ℂ) =
        ((k / M : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  rw [h1, mul_one]

lemma omega_congr (M a b : ℕ) (hM : 0 < M) (h : a % M = b % M) : omega M a = omega M b := by
  rw [omega_mod M a hM, omega_mod M b hM, h]

/-- Multiplying `|φ_D⟩` by the phase `ω_M^{u H(x)}` gives `|φ_{D + u e_x}⟩`. -/
lemma phase_fourier (N M : ℕ) (hM : 0 < M) (D : Fin N → Fin M) (x : Fin N) (u : Fin M)
    (H : Fin N → Fin M) :
    omega M ((u : ℕ) * (H x : ℕ)) * (fourierState N M D) H =
      (fourierState N M (Function.update D x (D x + u))) H := by
  simp only [fourierState, PiLp.toLp_apply]
  rw [mul_left_comm, omega_add]
  congr 1
  apply omega_congr M _ _ hM
  -- compare the exponents modulo `M`
  have hsplit : ∀ E : Fin N → Fin M,
      ∑ y, (E y : ℕ) * (H y : ℕ) = (E x : ℕ) * (H x : ℕ) +
        ∑ y ∈ Finset.univ.erase x, (E y : ℕ) * (H y : ℕ) := by
    intro E
    exact (Finset.add_sum_erase Finset.univ (fun y => (E y : ℕ) * (H y : ℕ))
      (Finset.mem_univ x)).symm
  rw [hsplit D, hsplit (Function.update D x (D x + u))]
  have hrest : ∑ y ∈ Finset.univ.erase x, ((Function.update D x (D x + u)) y : ℕ) * (H y : ℕ) =
      ∑ y ∈ Finset.univ.erase x, (D y : ℕ) * (H y : ℕ) := by
    refine Finset.sum_congr rfl (fun y hy => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  rw [hrest, Function.update_self, Fin.val_add]
  -- `((a + b) % M) * h ≡ (a + b) * h`
  have : ((D x : ℕ) + (u : ℕ)) % M * (H x : ℕ) ≡ ((D x : ℕ) + (u : ℕ)) * (H x : ℕ) [MOD M] :=
    Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
  have h2 := Nat.ModEq.add_right (∑ y ∈ Finset.univ.erase x, (D y : ℕ) * (H y : ℕ)) this
  unfold Nat.ModEq at h2
  rw [h2]
  congr 1
  ring

lemma dbSize_update (N M : ℕ) (D : Fin N → Fin M) (x : Fin N) (u : Fin M) :
    dbSize (Function.update D x (D x + u)) ≤ dbSize D + 1 := by
  unfold dbSize
  calc (Finset.univ.filter fun y => ((Function.update D x (D x + u)) y : ℕ) ≠ 0).card
      ≤ (insert x (Finset.univ.filter fun y => (D y : ℕ) ≠ 0)).card := by
        apply Finset.card_le_card
        intro y hy
        rw [Finset.mem_filter] at hy
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases hyx : y = x
        · exact Or.inl hyx
        · right
          rw [Function.update_of_ne hyx] at hy
          exact ⟨Finset.mem_univ _, hy.2⟩
    _ ≤ (Finset.univ.filter fun y => (D y : ℕ) ≠ 0).card + 1 := Finset.card_insert_le _ _

/-- Multiplication by the phase `ω_M^{u H(x)}` as a linear map. -/
noncomputable def phaseMul (N M : ℕ) (x : Fin N) (u : Fin M) :
    EuclideanSpace ℂ (Fin N → Fin M) →ₗ[ℂ] EuclideanSpace ℂ (Fin N → Fin M) where
  toFun w := WithLp.toLp 2 (fun H => omega M ((u : ℕ) * (H x : ℕ)) * w H)
  map_add' w w' := by
    ext H; simp only [PiLp.toLp_apply, PiLp.add_apply]; ring
  map_smul' c w := by
    ext H; simp only [PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- One query maps `L_P` into `L_{P+1}`. -/
lemma phaseMul_mem (N M : ℕ) (hM : 0 < M) (x : Fin N) (u : Fin M) (P : ℕ)
    (w : EuclideanSpace ℂ (Fin N → Fin M)) (hw : w ∈ funL N M P) :
    phaseMul N M x u w ∈ funL N M (P + 1) := by
  have hle : funL N M P ≤ (funL N M (P + 1)).comap (phaseMul N M x u) := by
    unfold funL
    rw [Submodule.span_le]
    rintro _ ⟨⟨D, hD⟩, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    have heq : phaseMul N M x u (fourierState N M D) =
        fourierState N M (Function.update D x (D x + u)) := by
      ext H
      exact phase_fourier N M hM D x u H
    rw [heq]
    apply Submodule.subset_span
    exact ⟨⟨Function.update D x (D x + u), (dbSize_update N M D x u).trans (by omega)⟩, rfl⟩
  exact hle hw

/-- The matrix of the orthogonal projection acts as the projection. -/
lemma projMat_mulVec {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    projMat K *ᵥ w = WithLp.ofLp (K.starProjection (WithLp.toLp 2 w)) := by
  have h := Matrix.ofLp_toEuclideanCLM (n := ι) (𝕜 := ℂ) (projMat K) (WithLp.toLp 2 w)
  rw [WithLp.ofLp_toLp] at h
  rw [← h]
  unfold projMat
  rw [StarAlgEquiv.apply_symm_apply]

lemma projMat_fixed_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (w : ι → ℂ) :
    projMat K *ᵥ w = w ↔ WithLp.toLp 2 w ∈ K := by
  rw [projMat_mulVec, ← Submodule.starProjection_eq_self_iff]
  constructor
  · intro h
    have := congrArg (WithLp.toLp 2) h
    rwa [WithLp.toLp_ofLp] at this
  · intro h
    rw [h, WithLp.ofLp_toLp]

lemma tensorId_mulVec {ι R : Type} [Fintype ι] [Fintype R] [DecidableEq R]
    (X : Matrix ι ι ℂ) (v : ι × R → ℂ) (H : ι) (r : R) :
    (tensorId R X *ᵥ v) (H, r) = (X *ᵥ (fun H' => v (H', r))) H := by
  simp only [tensorId, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun H' _ => ?_)
  rw [Finset.sum_eq_single r]
  · simp
  · intro r' _ hr'
    have : r ≠ r' := fun h => hr' h.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ r) h

lemma tensor_fixed_iff {ι R : Type} [Fintype ι] [DecidableEq ι] [Fintype R] [DecidableEq R]
    (K : Submodule ℂ (EuclideanSpace ℂ ι)) (v : ι × R → ℂ) :
    tensorId R (projMat K) *ᵥ v = v ↔ ∀ r, WithLp.toLp 2 (fun H => v (H, r)) ∈ K := by
  constructor
  · intro h r
    rw [← projMat_fixed_iff]
    funext H
    have := congrFun h (H, r)
    rw [tensorId_mulVec] at this
    exact this
  · intro h
    funext ⟨H, r⟩
    rw [tensorId_mulVec]
    have := (projMat_fixed_iff K (fun H' => v (H', r))).mpr (h r)
    exact congrFun this H

end Fact22Aux

open Fact22Aux in
/-- Fact 2.2 (Database size increase for random functions [Zha19]; arXiv:2609.37467v1, p. 10).
Let `R` contain the query registers and any auxiliary registers. For every integer `P ≥ 0`, a
phase-oracle query `O` on `OR` satisfies `O(L_P ⊗ H_R) ⊆ L_{P+1} ⊗ H_R` (QROM, `F = [N] → Z_M`).
The query registers of `R` are read off by the label map `q : R → [N] × Z_M`; membership in
`L_P ⊗ H_R` is `(Π_{≤P} ⊗ I_R) v = v`. -/
theorem solution (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (R : Type) [Fintype R] [DecidableEq R]
    (q : R → Fin N × Fin M) (P : ℕ) (v : (Fin N → Fin M) × R → ℂ)
    (hv : tensorId R (projMat (funL N M P)) *ᵥ v = v) :
    tensorId R (projMat (funL N M (P + 1))) *ᵥ ((qromSpace N M hN hM).purPhaseOp q *ᵥ v) =
      (qromSpace N M hN hM).purPhaseOp q *ᵥ v := by
  rw [tensor_fixed_iff] at hv
  refine (tensor_fixed_iff (funL N M (P + 1)) _).mpr ?_
  intro r
  have hmem := phaseMul_mem N M hM (q r).1 (q r).2 P _ (hv r)
  convert hmem using 1
  ext H
  simp only [phaseMul, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
  simp only [OracleSpace.purPhaseOp]
  erw [Matrix.mulVec_diagonal]
  rfl
