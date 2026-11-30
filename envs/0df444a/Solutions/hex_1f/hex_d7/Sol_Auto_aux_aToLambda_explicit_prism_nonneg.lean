-- Prove2me | solution 1 for Auto.aux_aToLambda_explicit_prism_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:06:51.298604+00:00
-- url     : https://prove2.me/submissions/c936f251-0ccc-48ed-8b57-5152b8614745

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_9c.hex_57.Thm_Auto_aux_aToLambda_rawTwistedAverage_sq_fubini
public import Theorems.hex_4f.hex_dc.Thm_Auto_aux_aToLambda_rawTwistedSquareIntegrand_integral_eq_prismForm

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open aux_aToLambda
namespace Auto
theorem _root_.solution {d : ℕ} (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ) :
    0 ≤ prismForm (d + 1) 1 (by omega) (by omega)
      (fun y ↦ phi (y.1 0) * phi (y.2 0))
      (fun i x ↦ transformedFunctions f i x) := by
  rw [← rawTwistedSquareIntegrand_integral_eq_prismForm phi f]
  rw [← (rawTwistedAverage_sq_fubini phi f).2]
  exact integral_nonneg fun _ ↦ sq_nonneg _
end Auto
