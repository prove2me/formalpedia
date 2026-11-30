-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.Ev.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:20:21.16321+00:00
-- url     : https://prove2.me/submissions/f73605e9-a591-416a-918c-5f72db19ef6f

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
namespace GlobalTheory.HWL.Disc
namespace Ev
theorem _root_.solution {y a e f : K⟦X⟧} (he : Ev y a e) (hf : Ev y a f) : e = f :=
  PowerSeries.ext fun k => (he k).unique (hf k)
end Ev
end GlobalTheory.HWL.Disc
