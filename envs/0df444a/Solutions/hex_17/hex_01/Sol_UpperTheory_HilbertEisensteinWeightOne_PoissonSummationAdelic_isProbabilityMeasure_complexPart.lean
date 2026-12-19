-- Prove2me | solution 1 for UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic.isProbabilityMeasure_complexPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T15:03:23.645737+00:00
-- url     : https://prove2.me/submissions/3c186289-d494-4952-b4ed-14fa1bd2925a

import Definitions.hex_56.hex_5e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_Imports
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_13.hex_39.Def_PositivityTheory_AutomorphicForms_PublishedInputs_HilbertEisenstein_IsProbabilityMeasureComplexPart
import Theorems.hex_0d.hex_bd.Thm_UpperTheory_HilbertEisensteinWeightOne_PoissonSummationAdelic_isEmpty_complexPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory GroundTheory.Global Complex
open scoped Classical FourierTransform
open UpperTheory UpperTheory.HilbertEisensteinWeightOne UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic
variable (F : Type) [Field F] [NumberField F]
namespace UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic
theorem _root_.solution [IsTotallyReal F] :
    IsProbabilityMeasure (volume : Measure ({w : InfinitePlace F // IsComplex w} → ℂ)) := by
  haveI := isEmpty_complexPlaces F
  have h : (volume : Measure ({w : InfinitePlace F // IsComplex w} → ℂ)) =
      Measure.dirac isEmptyElim := by
    rw [volume_pi, Measure.pi_of_empty]
  rw [h]
  infer_instance
end UpperTheory.HilbertEisensteinWeightOne.PoissonSummationAdelic
