-- Prove2me | solution 1 for UpperTheory.Esk.ExponentialSlopeDerivatives.Ht01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:30:24.858808+00:00
-- url     : https://prove2.me/submissions/ea1fa08b-d329-4e59-9238-24faaf775897

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_45.hex_27.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfMult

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ExponentialSlopeDerivatives
variable {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf)
namespace UpperTheory.Esk.ExponentialSlopeDerivatives
theorem _root_.solution [Fintype I] (z : X I) (x : Gf) : D.Ht ![0, 1] z x = (∏ v, |(z v).1.im|) * D.hf ![0, 1] x := by
  simp [Dat.Ht]
end UpperTheory.Esk.ExponentialSlopeDerivatives
