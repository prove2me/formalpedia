-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_uS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:59:36.750872+00:00
-- url     : https://prove2.me/submissions/bd5f9361-a2f8-449e-bb8d-41000917e220

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_4c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_StandardHypothesesOfScaleHyp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Bridge Formalism.QuantumDeterminants
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (w : D.what₂.Word) (τ : D.what₂.Tau) (i : Fin D.R.k) :
    uS D w τ i = uOne D w τ (i.val + 1) := by
  have h2 : 1 ≤ i.val + 1 ∧ i.val + 1 ≤ D.R.k := ⟨by omega, by have := i.isLt; omega⟩
  unfold uOne
  rw [dif_pos h2]
  rfl
end Formalism.MainNotions.BridgeLemma
