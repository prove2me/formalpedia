-- Prove2me | solution 1 for GlobalTheory.T.exists_mixedSpace_reIm_coords_totallyComplex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:52:43.923231+00:00
-- url     : https://prove2.me/submissions/d3e7186d-140c-4c15-97c8-46ca08ea867d

import Mathlib
import Definitions.hex_ff.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMixedSpaceReImCoordsTotallyComplex
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_9d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMixedSpaceReImCoordsTotallyComplexStatement
import Theorems.hex_77.hex_0f.Thm_GlobalTheory_SnMass_SkewVol_mixedSpace_reIm_coords


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E], IsTotallyComplex E → ∃ e : mixedEmbedding.mixedSpace E ≃L[ℝ] ((InfinitePlace E → ℝ) × (InfinitePlace E → ℝ)), MeasurePreserving e volume volume ∧ ∀ x : E, e (mixedEmbedding E x) = (reV x, imV x) := by
  first | exact @GlobalTheory.SnMass.SkewVol.mixedSpace_reIm_coords | exact GlobalTheory.SnMass.SkewVol.mixedSpace_reIm_coords | (intros; apply GlobalTheory.SnMass.SkewVol.mixedSpace_reIm_coords <;> assumption)
end _root_.GlobalTheory.T
