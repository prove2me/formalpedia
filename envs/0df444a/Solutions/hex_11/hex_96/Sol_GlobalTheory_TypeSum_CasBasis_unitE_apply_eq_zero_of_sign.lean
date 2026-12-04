-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.unitE_apply_eq_zero_of_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:32:49.756357+00:00
-- url     : https://prove2.me/submissions/3c16658a-26cc-42e4-aad1-3ee98c0a782b

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
namespace GlobalTheory.TypeSum.CasBasis
theorem _root_.solution {n : ℕ} {ε : Fin n → Bool} {i j a b : Fin n}
    (h : (ε i = ε j) ≠ (ε a = ε b)) : unitE i j a b = 0 := by
  rw [unitE, Matrix.single_apply, if_neg]
  rintro ⟨rfl, rfl⟩
  exact h rfl
end GlobalTheory.TypeSum.CasBasis
