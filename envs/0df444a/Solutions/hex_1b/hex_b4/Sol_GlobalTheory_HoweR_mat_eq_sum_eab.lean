-- Prove2me | solution 1 for GlobalTheory.HoweR.mat_eq_sum_eab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:18:13.313417+00:00
-- url     : https://prove2.me/submissions/3d44d2af-d139-4456-8a3d-d92af4ee19e4

import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_53.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameBlockIffIsLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
open GlobalTheory GlobalTheory.HoweR
namespace GlobalTheory.HoweR
theorem _root_.solution {p q : ℕ} (X : Mat p q) : X = ∑ a, ∑ b, X a b • Eab a b := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  unfold Eab; rw [Matrix.smul_single, smul_eq_mul, mul_one]
end GlobalTheory.HoweR
