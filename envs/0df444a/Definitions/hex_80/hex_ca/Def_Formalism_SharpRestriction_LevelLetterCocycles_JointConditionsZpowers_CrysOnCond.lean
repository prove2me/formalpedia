-- Prove2me | Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T18:58:02.877127+00:00
-- url     : https://prove2.me/theorems/80ca2abf-42eb-47ee-93fd-c8739c62b913
-- title:
--   Crys On Cond
-- statement:
--   Definitions and structural lemmas for Crys On Cond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/CrysOnCond.lean

import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module
def CrysOnCond (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL)
    (Y : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)), IsCrys ((D.loc l).PD K) Y.ρ →
    Formalism.MainNotions.LocalSituation.IsCrysOn (Formalism.MainNotions.LocalSituation.sit D.loc HW l (D.locA l) K s LL h)
      (Formalism.MainNotions.LocalSituation.sit D.loc HW l (D.locA l) K s LL h).W.GKs Y
end Formalism.MainNotions.N


