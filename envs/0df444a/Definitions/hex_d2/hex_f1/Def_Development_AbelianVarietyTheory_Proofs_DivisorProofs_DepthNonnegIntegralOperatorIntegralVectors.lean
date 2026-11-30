-- Prove2me | Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T19:20:22.872803+00:00
-- url     : https://prove2.me/theorems/d2f14a12-5160-48f3-bee2-733ec2b707eb
-- title:
--   Depth Nonneg Integral Operator Integral Vectors
-- statement:
--   Definitions and structural lemmas for Depth Nonneg Integral Operator Integral Vectors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DepthNonnegIntegralOperatorIntegralVectors.lean

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply


set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
namespace GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
def intSub (v : AddValuation C (WithTop ℝ)) : Subring C where
  carrier := {x | 0 ≤ v x}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, v.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, v.map_neg]
    exact ha
def HurInt (v : AddValuation C (WithTop ℝ)) {σ : Type} (g : MvPowerSeries σ C) : Prop :=
  ∀ α, mfact α * coeff α g ∈ intSub v
section CharZero
variable [CharZero C]
def dpow {σ : Type} (n : ℕ) (x : MvPowerSeries σ C) : MvPowerSeries σ C :=
  MvPowerSeries.C ((n.factorial : C)⁻¹) * x ^ n
end CharZero
end
end GlobalTheory.DepthNonneg


