-- Prove2me | Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_MembershipCriterionOfLevelZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T12:17:58.126498+00:00
-- url     : https://prove2.me/theorems/aacc95ef-d33d-5cd5-beec-032095415ed9
-- title:
--   Membership Criterion Of Level Zero
-- statement:
--   Definitions and structural lemmas for Membership Criterion Of Level Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/MembershipCriterionOfLevelZero.lean

import Definitions.hex_7d.hex_9e.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecCritAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
namespace Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
def SecCrit0L (D : D7) (HW : HWOf D.loc) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL), CaseA K LL → 5 ≤ l →
    ∀ (A : Formalism.MainNotions.ArcLiftingSetup.ArcP (Module.finrank ℚ_[l] ↥(K0 K))), A.OK → ∀ c' ∈ A.cuts,
      ∀ T, Formalism.MainNotions.ArcLiftingSetup.Win ((HW l).W K 1 LL hG) A T → ∀ (d : ℕ) (b : Fin d → ((HW l).W K 1 LL hG).DD T)
        (sol : Fin d → ℕ → Fin d → ↥LL.1), Formalism.MainNotions.ArcLiftingSetup.IsHor ((HW l).W K 1 LL hG) T c' b sol →
          ∀ e : ℕ, LevC.SecCrit0 (W := (HW l).W K 1 LL hG) A c' e T b sol
end Formalism.MainNotions.UnusedSlot80


