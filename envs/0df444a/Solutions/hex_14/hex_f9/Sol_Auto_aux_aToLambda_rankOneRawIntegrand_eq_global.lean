-- Prove2me | solution 1 for Auto.aux_aToLambda.rankOneRawIntegrand_eq_global
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:45:30.528752+00:00
-- url     : https://prove2.me/submissions/97d034cf-1fe9-4adc-aec3-143488211593

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Theorems.hex_df.hex_95.Thm_Auto_aux_aToLambda_rankOneFactor_transformedFunctions
public import Theorems.hex_e7.hex_6e.Thm_Auto_aux_baseReorderOne_apply


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution {d : ℕ}
    (phi : SchwartzMap ℝ ℝ)
    (f : Fin (d + 1) → SchwartzMap (EuclideanSpace ℝ (Fin (d + 1))) ℝ)
    (p : (RealVector 1 × RealVector 1) × RealVector (d + 1)) :
    aux_rankOneRawIntegrand (d + 1) (by omega) 1 phi
      (transformedFunctions f) p =
      rawTwistedSquareIntegrand phi f
        (globalChange d (aux_baseReorderOne (d + 1) p)) := by
  rw [aux_baseReorderOne_apply]
  unfold aux_rankOneRawIntegrand rawTwistedSquareIntegrand globalChange
  rw [rankOneFactor_transformedFunctions]
  rw [rankOneFactor_transformedFunctions]
  ring
end Auto.aux_aToLambda
