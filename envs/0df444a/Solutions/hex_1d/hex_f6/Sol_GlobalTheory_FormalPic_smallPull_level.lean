-- Prove2me | solution 1 for GlobalTheory.FormalPic.smallPull_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:36:36.997487+00:00
-- url     : https://prove2.me/submissions/c2e648e5-b843-47d9-8611-04819a46905d

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
import Theorems.hex_af.hex_14.Thm_GlobalTheory_FormalPic_FLB_lb_iso_pull
import Theorems.hex_ad.hex_9a.Thm_GlobalTheory_FormalPic_fcls_surj
import Theorems.hex_6f.hex_ca.Thm_GlobalTheory_FormalPic_level_fcls
import Theorems.hex_f8.hex_67.Thm_GlobalTheory_Vert_smallCls_eq_iff
import Theorems.hex_aa.hex_e3.Thm_GlobalTheory_Vert_smallPull_smallCls
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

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
theorem solution (e : ℕ) (c : FPic i) : smallPull (i e) (level (e + 1) c) = level e c := by
  obtain ⟨L, rfl⟩ := fcls_surj c
  rw [level_fcls, level_fcls, smallPull_smallCls _ _ (pull_isLB (L.isLB _) _)]
  exact (smallCls_eq_iff _ _).2 (L.lb_iso_pull e).symm
