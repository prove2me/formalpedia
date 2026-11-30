-- Prove2me | solution 1 for PositivityTheory.HtPt.Ra.val_prim_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:16:56.289055+00:00
-- url     : https://prove2.me/submissions/c74d68e9-5065-4fd9-8418-fe6120348119

import Mathlib
import Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
import Theorems.hex_5e.hex_c9.Thm_PositivityTheory_HtPt_Ra_val_prim
import Theorems.hex_d8.hex_4e.Thm_PositivityTheory_HtPt_Ra_val_prim_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra
open Polynomial
variable {K : Type} [Field K] (v : Valuation K NNReal)
namespace PositivityTheory.HtPt.Ra
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp : v (p : K) < 1) {ζ : K}
    (hζ : IsPrimitiveRoot ζ p) : v (ζ - 1) ^ p ≤ v (p : K) := by
  rw [← val_prim v p hζ]
  exact pow_le_pow_of_le_one zero_le (val_prim_lt v p hp hζ).le (Nat.sub_le _ _)
end PositivityTheory.HtPt.Ra
