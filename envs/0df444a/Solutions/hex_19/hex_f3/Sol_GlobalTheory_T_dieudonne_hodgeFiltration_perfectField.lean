-- Prove2me | solution 1 for GlobalTheory.T.dieudonne_hodgeFiltration_perfectField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:56:25.522707+00:00
-- url     : https://prove2.me/submissions/5013f014-b9df-4e4c-b3f6-f466c656b19f

import Mathlib
import Definitions.hex_a5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneHodgeFiltrationPerfectField
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_a0.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneHodgeFiltrationPerfectFieldStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_74.hex_76.Thm_GlobalTheory_Dieu_Theory_hodge_filtration


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (T : Theory p) (k : Type) [Field k] [CharP k p] [PerfectRing k p] (G : PDivGroup p k), (∀ x : G.RigExt, (∃ m, T.red G (T.V G m) = x) ↔ x ∈ LinearMap.range G.rigOfOmega) ∧ (∀ m, T.red G (T.V G m) = 0 ↔ ∃ n, m = T.F G n) ∧ (∀ m, G.rigToLie (p_eq_zero p k) (T.red G m) = 0 ↔ ∃ n, m = T.V G n) ∧ Function.Injective G.rigOfOmega := by
  first | exact @GlobalTheory.Dieu.Theory.hodge_filtration | exact GlobalTheory.Dieu.Theory.hodge_filtration | (intros; apply GlobalTheory.Dieu.Theory.hodge_filtration <;> assumption)
end _root_.GlobalTheory.T
