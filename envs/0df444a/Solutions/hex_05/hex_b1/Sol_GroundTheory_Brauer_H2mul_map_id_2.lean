-- Prove2me | solution 2 for GroundTheory.Brauer.H2mul.map_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:38.227273+00:00
-- url     : https://prove2.me/submissions/4ee87454-7dde-408f-9bb5-ab43c09c4b77

import Mathlib
import Definitions.hex_cd.hex_32.Def_GroundTheory_Brauer_MulDistribMulActionQuotientFixedPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open groupCohomology
universe u v u' v'
variable (G : Type u) (M : Type v) [Group G] [CommGroup M] [MulDistribMulAction G M]
open GroundTheory.Brauer.H2mul
variable {G M}
variable {G' : Type u'} {M' : Type v'} [Group G'] [CommGroup M'] [MulDistribMulAction G' M']
variable {N : Type v'} [CommGroup N] [MulDistribMulAction G N]
theorem solution : map (MulDistribMulActionHom.id G : M →*[G] M) = MonoidHom.id (H2mul G M) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
