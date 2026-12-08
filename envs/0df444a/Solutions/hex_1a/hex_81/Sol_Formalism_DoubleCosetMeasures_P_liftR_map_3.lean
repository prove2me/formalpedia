-- Prove2me | solution 3 for Formalism.DoubleCosetMeasures.P.liftR_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:27.652735+00:00
-- url     : https://prove2.me/submissions/ffc71f43-dd8f-4658-b978-48eb4850317b

import Definitions.hex_c1.hex_68.Def_Formalism_DoubleCosetMeasures_Statement
import Definitions.hex_82.hex_b1.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LowUniMulVecELast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open Matrix
open Formalism Formalism.DoubleCosetMeasures Formalism.DoubleCosetMeasures.P
open Formalism.DoubleCosetMeasures
variable {K : Type} [CommRing K] (R : Subring K) {n : ℕ}
theorem solution (M : Matrix (Fin n) (Fin n) K) (hM : IsInt R M) :
    (liftR R M hM).map R.subtype = M := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold liftR; try unfold map; try unfold R.subtype; first | rfl | omega | ring | norm_num | simp_all | grind)
