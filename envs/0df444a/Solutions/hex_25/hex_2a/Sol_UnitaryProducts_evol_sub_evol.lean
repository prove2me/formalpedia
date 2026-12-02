-- Prove2me | solution 1 for UnitaryProducts.evol_sub_evol
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:17:54.304783+00:00
-- url     : https://prove2.me/submissions/1a7dbd28-f5dd-4446-93bc-db71dc1d1c6c

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Theorems.hex_99.hex_a6.Thm_UnitaryProducts_commute_evol
public import Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (A B : 𝕄) :
    evol A 1 - evol B 1 = -I • ∫ u in (0:ℝ)..1, evol A (1 - u) * (A - B) * evol B u := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ evol A (1 - u) * evol B u)
      (evol A (1 - u) * (I • (A - B)) * evol B u) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ ↦ evol A (1 - u)) (-((-I • A) * evol A (1 - u))) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_evol A (1 - u)).scomp u ((hasDerivAt_id u).const_sub 1)
    refine (h1.mul (hasDerivAt_evol B u)).congr_deriv ?_
    rw [(commute_evol A (1 - u)).eq]
    simp only [smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul,
      mul_neg, neg_neg, mul_assoc]
    abel
  have hcont : Continuous (fun u : ℝ ↦ evol A (1 - u) * (I • (A - B)) * evol B u) := by
    exact (((continuous_evol A).comp (continuous_const.sub continuous_id)).mul
      continuous_const).mul (continuous_evol B)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦
      evol A (1 - u) * evol B u) (fun u _ ↦ hderiv u) (hcont.intervalIntegrable 0 1)
  have hsmul : (∫ u in (0:ℝ)..1, evol A (1 - u) * (I • (A - B)) * evol B u)
      = I • ∫ u in (0:ℝ)..1, evol A (1 - u) * (A - B) * evol B u := by
    rw [← intervalIntegral.integral_smul]
    exact intervalIntegral.integral_congr fun u _ ↦ by simp
  rw [hsmul] at hFTC
  simp only [sub_self, sub_zero, evol_zero, one_mul, mul_one] at hFTC
  rw [neg_smul, hFTC, neg_sub]
end UnitaryProducts
