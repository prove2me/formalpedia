-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.integral_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:45.806834+00:00
-- url     : https://prove2.me/submissions/2d4a9875-a4cc-478e-a929-0cc41eaf56ac

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution : IsIntegral ℤ B.w :=
  ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (m : ℤ), by monicity!, by
    simp [Polynomial.eval₂_add, Polynomial.eval₂_sub]; linear_combination B.w_sq⟩
end PositivityTheory.HtPt.Kftwo.Biq
