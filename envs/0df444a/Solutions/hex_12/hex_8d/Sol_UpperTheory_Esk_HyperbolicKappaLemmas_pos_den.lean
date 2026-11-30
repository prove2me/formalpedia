-- Prove2me | solution 1 for UpperTheory.Esk.HyperbolicKappaLemmas.pos_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:20:05.219146+00:00
-- url     : https://prove2.me/submissions/c854a2d8-39bc-49c7-9cd1-85be27e7daf7

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_75.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicKappaPropertiesProof
import Theorems.hex_9f.hex_eb.Thm_UpperTheory_Esk_HyperbolicKappaLemmas_nsq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicKappaLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.HyperbolicKappaLemmas
theorem _root_.solution {z w : ℂ} (h : 0 < z.im * w.im) : 0 < ‖z - conj w‖ ^ 2 := by
  rw [nsq]
  nlinarith [sq_nonneg (z.re - w.re), sq_nonneg z.im, sq_nonneg w.im]
end UpperTheory.Esk.HyperbolicKappaLemmas
