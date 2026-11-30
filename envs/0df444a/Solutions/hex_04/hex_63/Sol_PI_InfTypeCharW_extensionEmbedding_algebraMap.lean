-- Prove2me | solution 1 for PI.InfTypeCharW.extensionEmbedding_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:01:51.855795+00:00
-- url     : https://prove2.me/submissions/aa6245a6-6e4c-4add-a67f-4545cb7f6622

import Mathlib
import Definitions.hex_c5.hex_ac.Def_Formalism_PeriodIntegrals_InfTypeChar
import Definitions.hex_e0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfinityTypeCharacter_ExtensionEmbeddingAlgebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.InfTypeCharW
variable {L : Type} [Field L] [NumberField L]
namespace PI.InfTypeCharW
theorem _root_.solution (w : InfinitePlace L) (k : L) :
    InfinitePlace.Completion.extensionEmbedding w (algebraMap L w.Completion k) = w.embedding k := by
  rw [InfinitePlace.Completion.algebraMap_apply]
  exact InfinitePlace.Completion.extensionEmbedding_coe w _
end PI.InfTypeCharW
