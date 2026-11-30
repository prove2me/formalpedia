-- Prove2me | solution 1 for GlobalTheory.T.isKummerCharacterAtLevel_succ_reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:20:53.464281+00:00
-- url     : https://prove2.me/submissions/986aa719-e82c-4f29-95ee-83a8a232952b

import Mathlib
import Definitions.hex_4c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelSuccReduce
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_b9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelSuccReduceStatement
import Theorems.hex_9c.hex_85.Thm_GlobalTheory_KZ_H3_kum_succ_reduce


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime], ∀ n : ℕ, ∀ (x : X.Khat l) (χ : SL(2, ℤ) → ZMod (l ^ (n + 1))), Kum X l (n + 1) x χ → Kum X l n x (fun δ => ZMod.castHom (pow_dvd_pow l (Nat.le_succ n)) (ZMod (l ^ n)) (χ δ)) := by
  first | exact @GlobalTheory.KZ.H3.kum_succ_reduce | exact GlobalTheory.KZ.H3.kum_succ_reduce | (intros; apply GlobalTheory.KZ.H3.kum_succ_reduce <;> assumption)
end _root_.GlobalTheory.T
