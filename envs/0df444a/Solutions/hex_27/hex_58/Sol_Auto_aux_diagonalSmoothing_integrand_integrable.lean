-- Prove2me | solution 1 for Auto.aux_diagonalSmoothing_integrand_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:05:34.270632+00:00
-- url     : https://prove2.me/submissions/d52fc33b-41c2-480d-a4f2-8115b25c91b0

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_04.hex_56.Thm_Auto_aux_diagonalTranslate_integrable
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_2c.hex_ee.Thm_Auto_aux_standardBump_abs_le_threeHalves


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (M : RealPlane → ℝ) (hM : MemW0 M) (v : RealPlane)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℝ => M (v.1 - p, v.2 - p) * standardBumpRescale t p) := by
  have hbase := aux_diagonalTranslate_integrable M hM v
  have hphi : MemW0 (standardBumpRescale t) := aux_standardBumpRescale_memW0 ht
  have hmeas : AEStronglyMeasurable (standardBumpRescale t) volume :=
    hphi.1.aestronglyMeasurable
  have hbound : ∀ p : ℝ, ‖standardBumpRescale t p‖ ≤ t⁻¹ * (3 / 2) := by
    intro p
    rw [standardBumpRescale, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul_of_nonneg_left (aux_standardBump_abs_le_threeHalves _)
      (inv_nonneg.mpr ht.le)
  exact hbase.mul_bdd hmeas (Filter.Eventually.of_forall hbound)
end Auto
