-- Prove2me | solution 1 for UpperTheory.Esk.HyperbolicKappaLemmas.kap_of_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:12:11.303041+00:00
-- url     : https://prove2.me/submissions/3ff92390-1423-4553-8a14-3fddb3fed3c8

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_75.hex_4b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicKappaPropertiesProof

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
theorem _root_.solution {z w : P} (h : ¬ 0 < z.1.im * w.1.im) : kap z w = 0 := by
  unfold kap
  rw [if_neg h]
end UpperTheory.Esk.HyperbolicKappaLemmas
