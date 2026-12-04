-- Prove2me | Definitions.hex_0b.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Rank1
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_Rank1
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T16:19:53.741753+00:00
-- url     : https://prove2.me/theorems/0b286e2f-b004-5dbd-b164-c28e74201b57
-- title:
--   Rank1
-- statement:
--   Definitions and structural lemmas for Rank1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/Rank1.lean

import Mathlib
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfIsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
namespace GlobalTheory.ResW
def Rank1 : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (N : ℕ) (V : Submodule ℂ (Sm E N)) (B : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ) (u : List (Letter E)) (x : Letter E) (t : ℝ), IsSquareIntegrableAutomorphicSpace V → SatFam V B → HasWord V u → rexp x = 0 → u.Perm [tw x (-t), tw x t] → t < 1
end GlobalTheory.ResW
end


