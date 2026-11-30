-- Prove2me | solution 1 for GlobalTheory.SwapStd.X_le_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:14:36.58193+00:00
-- url     : https://prove2.me/submissions/8b975a6d-3ee0-4cc3-a136-b51696776863

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardLatticeDualVectorsChangeUnipotent
import Theorems.hex_9f.hex_38.Thm_GlobalTheory_SwapStd_h_X_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
noncomputable section
open GlobalTheory GlobalTheory.SwapStd
open Formalism.MainNotions.S.LocNG Formalism.MainNotions.KappaEndpoints
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
variable (A B : FrameD H r)
namespace GlobalTheory.SwapStd
theorem _root_.solution {ξ : V} (hξ : ξ ∈ H.X A.f) : ξ ∈ H.perp (H.X A.f) := perp_of A (h_X_e A hξ)
end GlobalTheory.SwapStd
