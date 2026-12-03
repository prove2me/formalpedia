-- Prove2me | solution 1 for GlobalTheory.exists_eq_mul_canonical_theta_of_sign_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T05:29:13.077817+00:00
-- url     : https://prove2.me/submissions/36f0d473-9667-4d03-9d71-b29489d20732

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEqMulCanonicalThetaOfSignMultiplier
import Theorems.hex_dc.hex_06.Thm_GlobalTheory_eC_half_char_emod_two
import Theorems.hex_f3.hex_1a.Thm_GlobalTheory_classical_law_of_canonical
import Theorems.hex_e5.hex_ae.Thm_GlobalTheory_CanTh_thetaChar_eq_theta
import Theorems.hex_7b.hex_e2.Thm_GlobalTheory_exists_half_char_of_sign
import Theorems.hex_3e.hex_d9.Thm_GlobalTheory_multiplier_add_of_ne_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_a2.hex_85.Thm_GlobalTheory_thetaLevelChar_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory
theorem _root_.solution :
    ∀ (g : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (α : (Fin g → ℤ) → (Fin g → ℤ) → ℂ) (f : (Fin g → ℂ) → ℂ),
    τ.IsSymm → (τ.map Complex.im).PosDef → (∀ m n, α m n ^ 2 = 1) → Differentiable ℂ f → f ≠ 0 →
    (∀ (m n : Fin g → ℤ) (l z : Fin g → ℂ), l = (fun i => (m i : ℂ)) + τ.mulVec (fun i => (n i : ℂ)) →
      f (z + l) = α m n * Complex.exp (Real.pi * hermForm ((τ.map Complex.im)⁻¹.map fun x : ℝ => (x : ℂ)) z l +
        Real.pi / 2 * hermForm ((τ.map Complex.im)⁻¹.map fun x : ℝ => (x : ℂ)) l l) * f z) →
    ∃ (a b : Fin g → ℝ) (c : ℂ), (∀ i, a i = 0 ∨ a i = 1 / 2) ∧ (∀ i, b i = 0 ∨ b i = 1 / 2) ∧ c ≠ 0 ∧
      ∀ z, f z = c * (Complex.exp (Real.pi / 2 * (z ⬝ᵥ ((τ.map Complex.im)⁻¹.map fun x : ℝ => (x : ℂ)).mulVec z)) *
        thetaChar τ (fun i => (a i : ℂ)) (fun i => (b i : ℂ)) z) := by
  intro g τ α f hs hp hα2 hf hf0 hlaw
  classical
  let M : Matrix (Fin g) (Fin g) ℂ := CanTh.imInv τ
  let F : (Fin g → ℂ) → ℂ := fun z => Complex.exp (-(Real.pi / 2 * (z ⬝ᵥ M.mulVec z))) * f z
  let χ : (Fin g → ℤ) → (Fin g → ℤ) → ℂ := fun n n' =>
    α n' n * Complex.exp (-(Real.pi * Complex.I * ((n' ⬝ᵥ n : ℤ) : ℂ)))
  have hlawF : ∀ (n n' : Fin g → ℤ) (z : Fin g → ℂ),
      F (z + τ.mulVec (ReciprocityTheory.PTheta.ofIntVec n) + ReciprocityTheory.PTheta.ofIntVec n') = χ n n' *
        ReciprocityTheory.PTheta.eC (-((1 : ℕ) : ℂ) * (ReciprocityTheory.PTheta.ofIntVec n ⬝ᵥ
          (τ.mulVec (ReciprocityTheory.PTheta.ofIntVec n)) / 2 + ReciprocityTheory.PTheta.ofIntVec n ⬝ᵥ z)) * F z := by
    intro n n' z
    have hw : z + τ.mulVec (ReciprocityTheory.PTheta.ofIntVec n) + ReciprocityTheory.PTheta.ofIntVec n' =
        z + ((fun i => (n' i : ℂ)) + τ.mulVec (fun i => (n i : ℂ))) := by
      rw [add_assoc, add_comm (τ.mulVec _)]
      rfl
    have key := classical_law_of_canonical hs hp n' n z rfl (hlaw n' n _ z rfl)
    simp only [F, χ]
    rw [hw, key]
  have hF0 : F ≠ 0 := by
    intro h0
    apply hf0
    funext z
    have hz := congrFun h0 z
    simp only [F, Pi.zero_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
  have hquad : Differentiable ℂ (fun z : Fin g → ℂ => z ⬝ᵥ M.mulVec z) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hFd : Differentiable ℂ F := ((hquad.const_mul _).neg.cexp).mul hf
  have hone : ∀ x : ℂ, x ^ 2 = 1 → x = 1 ∨ x = -1 := by
    intro x hx
    have h' : (x - 1) * (x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.mp h' with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  have hsign : ∀ n n', χ n n' = 1 ∨ χ n n' = -1 := by
    intro n n'
    apply hone
    simp only [χ]
    rw [mul_pow, hα2, _root_.one_mul, sq, ← Complex.exp_add]
    rw [show -(Real.pi * Complex.I * ((n' ⬝ᵥ n : ℤ) : ℂ)) + -(Real.pi * Complex.I * ((n' ⬝ᵥ n : ℤ) : ℂ)) =
      ((-(n' ⬝ᵥ n) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have hchar := multiplier_add_of_ne_zero (N := 1) hs hF0 hlawF
  obtain ⟨p, q, hpq⟩ := exists_half_char_of_sign hchar hsign
  have hmem : F ∈ thetaLevelChar (fun i => ((p i % 2 : ℤ) : ℝ) / 2)
      (fun i => ((q i % 2 : ℤ) : ℝ) / 2) 1 τ := by
    rw [mem_thetaLevelChar]
    refine ⟨hFd, fun n n' z => ?_⟩
    rw [hlawF, hpq, eC_half_char_emod_two p q n n', Nat.cast_one, _root_.one_mul]
  rw [thetaLevelChar_one ⟨hs, hp⟩, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hF0
    rw [← hc, zero_smul]
  have hhalf : ∀ r : ℤ, ((r % 2 : ℤ) : ℝ) / 2 = 0 ∨ ((r % 2 : ℤ) : ℝ) / 2 = 1 / 2 := by
    intro r
    rcases Int.emod_two_eq_zero_or_one r with h | h <;> simp [h]
  refine ⟨fun i => ((p i % 2 : ℤ) : ℝ) / 2, fun i => ((q i % 2 : ℤ) : ℝ) / 2, c,
    fun i => hhalf (p i), fun i => hhalf (q i), hc0, fun z => ?_⟩
  show f z = c * (Complex.exp (Real.pi / 2 * (z ⬝ᵥ M.mulVec z)) * _)
  rw [CanTh.thetaChar_eq_theta]
  have hz := congrFun hc z
  simp only [Pi.smul_apply, smul_eq_mul, F] at hz
  rw [mul_left_comm, hz, ← _root_.mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    _root_.one_mul]
end GlobalTheory
