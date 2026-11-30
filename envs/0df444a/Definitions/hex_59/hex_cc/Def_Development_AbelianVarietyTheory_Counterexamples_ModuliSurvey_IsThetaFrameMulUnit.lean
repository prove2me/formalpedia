-- Prove2me | Definitions.hex_59.hex_cc.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsThetaFrameMulUnit
-- name    : Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_IsThetaFrameMulUnit
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:44:16.756732+00:00
-- url     : https://prove2.me/theorems/59cc03db-25c6-478c-ac6d-7c6e311bcfaa
-- title:
--   Is Theta Frame Mul Unit
-- statement:
--   Definitions and structural lemmas for Is Theta Frame Mul Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/IsThetaFrameMulUnit.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.PeriodTests
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
def imForm {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun z w => (hermForm Hm z w).im)
    (fun a b c => by simp [hermForm, add_dotProduct])
    (fun r a b => by simp [hermForm, smul_dotProduct])
    (fun a b c => by simp [hermForm, Matrix.mulVec_add, dotProduct_add])
    (fun r a b => by
      simp only [hermForm, star_smul, star_trivial, Matrix.mulVec_smul, dotProduct_smul]
      simp)
def conjVec (g : ℕ) : (Fin g → ℂ) →ₗ[ℝ] (Fin g → ℂ) where
  toFun := star
  map_add' := star_add
  map_smul' := fun r z => by simp [star_smul]
end GlobalTheory.PeriodTests


