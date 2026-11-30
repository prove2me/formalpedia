-- Prove2me | solution 1 for P2M_LateralTheory_DivDb_DenseAlg__aeval_intertwine_a1bba37ebafd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:54:22.19067+00:00
-- url     : https://prove2.me/submissions/dab910ea-8881-4195-9e32-6767b5f97d85

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_ba.hex_6c.Def_Development_EtaleCohomology_DivisorCycles_DenseAlg2
import Theorems.hex_d2.hex_61.Thm_P2M_LateralTheory_DivDb_DenseAlg__pow_intertwine_b363930e5ab3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DenseAlg₂
open LateralTheory.DivDb
variable {C : Type} [Field C]
namespace LateralTheory.DivDb.DenseAlg₂
theorem _root_.solution {N n : ℕ} (y : Mat C N) (z : Mat C n) (T : Matrix (Fin N) (Fin n) C)
    (h : y * T = T * z) (q : C[X]) : aeval y q * T = T * aeval z q := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, pow_intertwine y z T h k]
end LateralTheory.DivDb.DenseAlg₂
