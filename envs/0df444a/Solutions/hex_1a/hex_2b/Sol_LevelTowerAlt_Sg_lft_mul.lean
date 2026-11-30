-- Prove2me | solution 1 for LevelTowerAlt.Sg.lft_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:16:10.140517+00:00
-- url     : https://prove2.me/submissions/c115a4ff-76aa-43d9-a7fb-3cebb95905ed

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}
variable {g : ℕ}
namespace LevelTowerAlt.Sg
theorem _root_.solution {P : Matrix (Fin g ⊕ Fin g) (Fin g) ℂ} (h : (fromCols P Pᴴᵀ).det ≠ 0) :
    lft P * P = 1 ∧ lft P * Pᴴᵀ = 0 := by
  rw [← fromCols_ext_iff, ← mul_fromCols, lft, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h),
    Matrix.mul_one]
end LevelTowerAlt.Sg
