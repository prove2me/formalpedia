-- Prove2me | solution 1 for GlobalTheory.T.padicEmbedding_liesOver_or_complexConj_liesOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:57:49.601699+00:00
-- url     : https://prove2.me/submissions/ed0c2412-fc86-449a-bfcd-c10f972a5485

import Mathlib
import Definitions.hex_6c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOver
import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_93.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicEmbeddingLiesOverOrComplexConjLiesOverStatement
import Theorems.hex_36.hex_84.Thm_GlobalTheory_HTGroupOver_liesOver_or_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (τ : G.F →+* PadicAlgCl p), LiesOver G.Kq G.u τ ∨ LiesOver G.Kq G.u (τ.comp (conjQ G.F).toRingHom) := by
  first | exact @GlobalTheory.HTGroupOver.liesOver_or_conj | exact GlobalTheory.HTGroupOver.liesOver_or_conj | (intros; apply GlobalTheory.HTGroupOver.liesOver_or_conj <;> assumption)
end _root_.GlobalTheory.T
