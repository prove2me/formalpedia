-- Prove2me | Definitions.hex_f2.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocRes
-- name    : Development_AutomorphicArithmetic_ResidueCharacters_LocRes
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:48:15.133017+00:00
-- url     : https://prove2.me/theorems/f252202c-02c3-5a98-83b8-6cc542ef2d22
-- title:
--   Loc Res
-- statement:
--   Definitions and structural lemmas for Loc Res, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/LocRes.lean

import Mathlib
import Definitions.hex_87.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_ElementDenominator
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_1b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineCyclotomicLevelOfFinrankInvariants
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
namespace UpperTheory.N.LocRes
variable {l : ℕ} [Fact l.Prime]
abbrev res {K K' LL : FinExt l} (hle : GK K' ≤ GK K) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) :
    LocLat ↥(GK K') ℚ_[l] ↥LL.1 ↥(OL LL) :=
  LiftingTheory.resLoc (Subgroup.inclusion hle) (continuous_subtype_val.subtype_mk _) T
end UpperTheory.N.LocRes
end


