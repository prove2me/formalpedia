-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.std_isCloud
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:13:35.396204+00:00
-- url     : https://prove2.me/submissions/e409ee5b-78a3-4f8b-b330-5afe86728d99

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
variable {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {k n : ℕ} {hkn : k ≤ n} {u : Fin k → ℝ} {lam : Fin n → ℝ} (hI : InterlaceS hkn u lam)
    (s : Fin n) (h : s.val + 1 < k) : IsCloud u lam s :=
  ⟨⟨⟨s.val, by omega⟩, (hI.1 s.val h).1⟩, ⟨⟨s.val + 1, h⟩, (hI.1 s.val h).2⟩⟩
end Formalism.MainNotions.BridgeLemma
