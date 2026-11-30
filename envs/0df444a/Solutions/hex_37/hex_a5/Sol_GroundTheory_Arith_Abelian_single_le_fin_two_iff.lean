-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.single_le_fin_two_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:20:30.59205+00:00
-- url     : https://prove2.me/submissions/bb3d37a0-7ba3-4439-9a9c-084e5a504d97

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_a5.hex_57.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (i : Fin 2) (d : Fin 2 →₀ ℕ) : Finsupp.single i 1 ≤ d ↔ 1 ≤ d i := by
  rw [Finsupp.single_le_iff]
end GroundTheory.Arith.Abelian
