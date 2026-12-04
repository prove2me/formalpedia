-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect.isUnip_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:54:10.381133+00:00
-- url     : https://prove2.me/submissions/61566d46-b58a-46c2-8c8f-d96f84c2f912

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] {c : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect
theorem _root_.solution (X : Submodule F Y) (a : Fin c → Y) : IsUnip X a 1 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun i => by
    show a i - a i ∈ _
    rw [sub_self]
    exact zero_mem _⟩
end GlobalTheory.IndefiniteRowSideFullHecke.FlagUnipotentSemidirect
