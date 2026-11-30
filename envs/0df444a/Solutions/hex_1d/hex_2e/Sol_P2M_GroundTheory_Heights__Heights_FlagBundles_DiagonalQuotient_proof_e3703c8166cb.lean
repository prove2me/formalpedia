-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_DiagonalQuotient_proof_e3703c8166cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:03.72682+00:00
-- url     : https://prove2.me/submissions/0a4eff7c-7a21-434e-b83a-2dae7fabbd5c

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_7c.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PDiagonalQuotient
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
open MvPolynomial LaurentPolynomial
open DiagonalQuotient
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace DiagonalQuotient
theorem _root_.solution : DiagonalQuotient.Statement := by
  intro R _
  refine ⟨⟨diagEquiv R, ?_, ?_⟩, ?_, ?_, ⟨mixedEquiv R, ?_, ?_⟩, ?_, ?_⟩
  · simp [diagEquiv]
  · simp [diagEquiv]
  · exact Module.Flat.of_linearEquiv (diagEquiv R).toLinearEquiv
  · intro _
    exact Function.Injective.isDomain (diagEquiv R) (diagEquiv R).injective
  · simp [mixedEquiv]
  · simp [mixedEquiv]
  · exact Module.Flat.of_linearEquiv (mixedEquiv R).toLinearEquiv
  · intro _
    exact Function.Injective.isDomain (mixedEquiv R) (mixedEquiv R).injective
end DiagonalQuotient
end GroundTheory.Heights₂.Heights.FlagBundles
