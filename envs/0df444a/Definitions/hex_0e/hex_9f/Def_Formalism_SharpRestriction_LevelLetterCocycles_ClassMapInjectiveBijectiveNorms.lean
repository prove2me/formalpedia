-- Prove2me | Definitions.hex_0e.hex_9f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_ClassMapInjectiveBijectiveNorms
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:59:00.781594+00:00
-- url     : https://prove2.me/theorems/0e9f351b-0c34-50c4-9b1d-16d0cdf0cd3c
-- title:
--   Class Map Injective Bijective Norms
-- statement:
--   Definitions and structural lemmas for Class Map Injective Bijective Norms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ClassMapInjectiveBijectiveNorms.lean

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
namespace Formalism.MainNotions.LocalSituation
open Formalism.BasicNotions Formalism.BasicNotions.Loc
def ClassMapInjectiveBijectiveNorms (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL),
    HerrAat (sit D.loc HW l (D.locA l) K s LL h) ∧ HerrAsat (sit D.loc HW l (D.locA l) K s LL h) ∧
      ((HW l).W K s LL h).ClNat
end Formalism.MainNotions.LocalSituation


