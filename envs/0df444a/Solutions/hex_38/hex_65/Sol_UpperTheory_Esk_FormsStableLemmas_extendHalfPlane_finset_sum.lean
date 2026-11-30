-- Prove2me | solution 1 for UpperTheory.Esk.FormsStableLemmas.extendHalfPlane_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:10:32.175539+00:00
-- url     : https://prove2.me/submissions/ecf84c96-489e-4cf3-a404-ee45375b589a

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_00.hex_ec.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HolomorphicOnHalfPlaneFinsetSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FormsStableLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.FormsStableLemmas
theorem _root_.solution {ι : Type} (s : Finset ι) (g : ι → P → ℂ) :
    ext1 (fun t => ∑ i ∈ s, g i t) = fun t => ∑ i ∈ s, ext1 (g i) t := by
  funext t
  unfold ext1
  split_ifs <;> simp
end UpperTheory.Esk.FormsStableLemmas
