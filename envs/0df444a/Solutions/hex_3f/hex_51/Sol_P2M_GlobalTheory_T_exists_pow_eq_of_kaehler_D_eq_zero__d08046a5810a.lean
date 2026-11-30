-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_pow_eq_of_kaehler_D_eq_zero__d08046a5810a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:53:25.659984+00:00
-- url     : https://prove2.me/submissions/ece76b55-84cb-4acd-a19e-588350746593

import Mathlib
import Definitions.hex_b9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZero
import Definitions.hex_3e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOfKaehlerDEqZeroStatement
import Theorems.hex_1c.hex_67.Thm_GlobalTheory_exists_pow_eq_of_kaehler_D_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (hk : (p : k) = 0) (K : Type) [Field K] [Algebra k K] (f : K), KaehlerDifferential.D k K f = 0 → ∃ h : K, h ^ p = f := by
  first | exact @GlobalTheory.exists_pow_eq_of_kaehler_D_eq_zero | exact GlobalTheory.exists_pow_eq_of_kaehler_D_eq_zero | (intros; apply GlobalTheory.exists_pow_eq_of_kaehler_D_eq_zero <;> assumption)
end _root_.GlobalTheory.T
