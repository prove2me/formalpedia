-- Prove2me | solution 1 for SeveralComplexVariables.polydiscCauchyCoeffWithRadii_eq_multiIndexDeriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:24:32.835388+00:00
-- url     : https://prove2.me/submissions/6a95b4b3-b65b-412b-9b27-4f453348b97e

module
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Definitions.hex_c2.hex_0d.Def_SeveralComplexVariables_CauchyCoefficients
public import Theorems.hex_0d.hex_51.Thm_SeveralComplexVariables_multiIndexDeriv_eq_factorial_smul_cauchyCoeff

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical Real Topology
open SeveralComplexVariables
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {f : (Fin d → ℂ) → E}
    {c : Fin d → ℂ} {R : Fin d → ℝ} (hR : ∀ i, 0 < R i)
    (hfc : ContinuousOn f (closedPolydiscWithRadii c R))
    (hfa : ∀ z ∈ closedPolydiscWithRadii c R, ∀ i,
      AnalyticAt ℂ (fun v => f (update z i v)) (z i)) (m : Fin d → ℕ) :
    polydiscCauchyCoeffWithRadii f c R m =
      (∏ i, (m i).factorial : ℂ)⁻¹ • multiIndexDeriv m f c := by
  rw [multiIndexDeriv_eq_factorial_smul_cauchyCoeff hR hfc hfa m, smul_smul,
    inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ =>
      Nat.cast_ne_zero.mpr (m i).factorial_ne_zero)), one_smul]
end SeveralComplexVariables
