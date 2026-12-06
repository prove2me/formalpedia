-- Prove2me | solution 2 for GlobalTheory.FormalPic.level_fpull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:29.897478+00:00
-- url     : https://prove2.me/submissions/4a476105-395a-4b4a-9843-ffec7db89a2a

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
import Theorems.hex_6f.hex_ca.Thm_GlobalTheory_FormalPic_level_fcls
import Theorems.hex_77.hex_35.Thm_GlobalTheory_FormalPic_fpull_smallCls
import Theorems.hex_28.hex_57.Thm_GlobalTheory_Vert_smallCls_surj
import Theorems.hex_aa.hex_e3.Thm_GlobalTheory_Vert_smallPull_smallCls
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
namespace GlobalTheory.FormalPic
theorem _root_.solution (e : ℕ) (c : SmallPic Y) : level e (fpull q hq c) = smallPull (q e) c := by
  obtain ⟨L, hL, rfl⟩ := smallCls_surj c
  rw [fpull_smallCls, level_fcls, smallPull_smallCls _ _ (pull_isLB hL _)]
  rfl
end GlobalTheory.FormalPic
