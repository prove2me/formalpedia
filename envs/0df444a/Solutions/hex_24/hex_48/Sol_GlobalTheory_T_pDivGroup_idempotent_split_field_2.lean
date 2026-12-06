-- Prove2me | solution 2 for GlobalTheory.T.pDivGroup_idempotent_split_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:36:59.798514+00:00
-- url     : https://prove2.me/submissions/7026c305-f1d1-4892-8eb8-d76fab88bd7d

import Mathlib
import Definitions.hex_9a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIdempotentSplitField
import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_74.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIdempotentSplitFieldStatement
import Theorems.hex_0b.hex_b7.Thm_GlobalTheory_PDivGroup_idempotent_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] (G : PDivGroup p k) (u v : G ⟶ G), u + v = 𝟙 G → u ≫ v = 0 → v ≫ u = 0 → ∃ (K : PDivGroup p k) (i : K ⟶ G) (q : G ⟶ K), i ≫ q = 𝟙 K ∧ q ≫ i = v ∧ ∀ n : ℕ, Function.Surjective (i.app n) ∧ RingHom.ker (i.app n) = kerIdeal (u.app n) := by
  first | exact @GlobalTheory.PDivGroup.idempotent_split | exact GlobalTheory.PDivGroup.idempotent_split | (intros; apply GlobalTheory.PDivGroup.idempotent_split <;> assumption)
end _root_.GlobalTheory.T
