-- Prove2me | solution 1 for GlobalTheory.T.exists_injective_intertwiner_of_lowest_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:16:35.418131+00:00
-- url     : https://prove2.me/submissions/e853cb15-40c6-454b-a039-61ec7d7542c4

import Mathlib
import Definitions.hex_8e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestType
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Theorems.hex_c3.hex_9f.Thm_GlobalTheory_LowestType_embeds_of_lowest_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : admQ7 → admQ8 → ∀ (p q : ℕ) (lam : Ix p q → ℚ), IsParam lam → GapGt lam (((p + q : ℕ) : ℝ) ^ 3) → ∀ (A B : UGKMod p q) (u : A.M.V) (v : B.M.V), IsHW A.M.act (blattner lam) u → IsHW B.M.act (blattner lam) v → casimir A.M.act u = (((normSq lam - rhoSq (p + q) : ℚ)) : ℂ) • u → casimir B.M.act v = (((normSq lam - rhoSq (p + q) : ℚ)) : ℂ) • v → IrrGK B.M → ∃ e : B.M.V →ₗ[ℂ] A.M.V, Function.Injective e ∧ e v = u ∧ ∀ Z x, e (B.M.act Z x) = A.M.act Z (e x) := by
  first | exact @GlobalTheory.LowestType.embeds_of_lowest_type | exact GlobalTheory.LowestType.embeds_of_lowest_type | (intros; apply GlobalTheory.LowestType.embeds_of_lowest_type <;> assumption)
end _root_.GlobalTheory.T
