-- Prove2me | Definitions.hex_2e.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCountP
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:43:28.858129+00:00
-- url     : https://prove2.me/theorems/2edd18f5-4ee7-48ca-bcd8-e7c3a0d584c7
-- title:
--   JCount P
-- statement:
--   Definitions and structural lemmas for JCount P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/JCountP.lean

import Definitions.hex_e3.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JCount
import Definitions.hex_82.hex_9f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCountE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas
variable (D : D7) {Dall Dgood : ℕ}
def PCountTie (A : AllRowsAt D Dall Dgood) : Prop :=
  ∀ (k : Fin 2) (S : Set (Tup D k)),
    Formalism.MainNotions.S.CountE.PCount A.B.I A.B.μf (D.host.g (1 - k)) (A.eT (cyl D k S))
end Formalism.MainNotions.N.CylinderCountFamily


