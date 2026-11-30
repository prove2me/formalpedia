-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_normSqSum_one_36fc5092a34b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:44.480863+00:00
-- url     : https://prove2.me/submissions/aa34eccf-319d-4d38-824c-dcf0b4b431a1

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
namespace GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
theorem _root_.solution (u : Fin 1 → ℂ) : normSqSum u = ‖u 0‖ ^ 2 := by
  simp [normSqSum]
end GroundTheory.Heights₂.Heights.FlagBundles.BarCurve
