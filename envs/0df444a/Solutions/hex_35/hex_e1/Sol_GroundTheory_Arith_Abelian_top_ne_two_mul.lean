-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.top_ne_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:15:29.201046+00:00
-- url     : https://prove2.me/submissions/02c6c339-6d2f-45a6-a23b-9dc8c86e174a

import Mathlib
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Definitions.hex_0f.hex_ce.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplitVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsDiscreteValuationRing
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (τ : ℕ) : (⊤ : ℕ∞) ≠ 2 * (τ : ℕ∞) := by
  have : (2 : ℕ∞) * (τ : ℕ∞) = ((2 * τ : ℕ) : ℕ∞) := by push_cast; rfl
  rw [this]; exact (ENat.natCast_ne_top _).symm
end GroundTheory.Arith.Abelian
