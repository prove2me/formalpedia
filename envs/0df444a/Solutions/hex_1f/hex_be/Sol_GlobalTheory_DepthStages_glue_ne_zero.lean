-- Prove2me | solution 1 for GlobalTheory.DepthStages.glue_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:00:48.582817+00:00
-- url     : https://prove2.me/submissions/944765aa-c2a2-4570-a7fb-ac0e9c20c79e

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthStages
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.DepthStages
theorem _root_.solution {ι : Type} {lab : Fin d → ι} {S : ι → Finset (Fin d)}
    {x : ι → Matrix (Fin d) (Fin d) C} (hx : ∀ i a b, x i a b ≠ 0 → a ∈ S i ∧ b ∈ S i)
    {a b : Fin d} (h : glue lab S x a b ≠ 0) : b = a ∨ (a ∈ S (lab a) ∧ b ∈ S (lab a)) := by
  simp only [glue, Matrix.of_apply] at h
  by_cases ha : a ∈ S (lab a)
  · rw [if_pos ha] at h
    exact Or.inr (hx _ _ _ h)
  · rw [if_neg ha] at h
    by_cases hab : a = b
    · exact Or.inl hab.symm
    · rw [if_neg hab] at h; exact absurd rfl h
end GlobalTheory.DepthStages
