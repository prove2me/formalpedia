-- Prove2me | Definitions.hex_47.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSpherePowerMean
-- name    : GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSpherePowerMean
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:53:58.441574+00:00
-- url     : https://prove2.me/theorems/4748ca2c-686d-4eb8-81ec-d14b619bd088
-- title:
--   Statements Sphere Power Mean
-- statement:
--   Definitions and structural lemmas for Statements Sphere Power Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/StatementsSpherePowerMean.lean

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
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
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
def SpherePowerMean.Statement : Prop :=
  ∀ u : E3, ‖u‖ = 1 → ∀ k : ℕ,
    ∫ n, ⟪u, (n : E3)⟫_ℝ ^ k ∂sphereMeasure = 2⁻¹ * ∫ x in (-1 : ℝ)..1, x ^ k
example : ‖(EuclideanSpace.single 2 1 : E3)‖ = 1 := by simp
end
end GroundTheory.Heights₂.Heights.FlagBundles


