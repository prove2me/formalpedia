-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.quotSum_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:52:33.776082+00:00
-- url     : https://prove2.me/submissions/1a782263-b80f-472a-b3f1-f50845604bcf

import Mathlib
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_5b.hex_7b.Def_GroundTheory_AutomorphicForms_CuspidalSplittingSums
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function
open scoped Pointwise
variable {G : Type*} [Group G] (H : Subgroup G) {M : Type*} [AddCommMonoid M]
variable {H}
theorem solution (Φ : G → M) : quotSum H Φ = ∑ᶠ q : G ⧸ H, Φ q.out := by 
  rfl
