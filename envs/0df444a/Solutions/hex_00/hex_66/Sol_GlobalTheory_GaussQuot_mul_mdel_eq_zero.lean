-- Prove2me | solution 1 for GlobalTheory.GaussQuot.mul_mdel_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:58:27.530482+00:00
-- url     : https://prove2.me/submissions/141d24f9-1538-42df-afdb-e7e465d0624a

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_50.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleCurvatureFormula
import Theorems.hex_5a.hex_f7.Thm_GlobalTheory_HermFrame_mdel_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.GaussQuot
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
namespace GlobalTheory.GaussQuot
theorem _root_.solution {p : Type} [Fintype p] {P : Matrix l p ℂ} {L : V → Matrix p l ℂ} {x : V}
    (hL : MContDiffAt 1 L x) (h1 : ∀ y, P * L y = 1) (ξ : V) : P * mdel L x ξ = 0 := by
  have h := mdel_mul (mContDiffAt_const P) hL ξ (z := x)
  rw [show (fun y => P * L y) = fun _ => (1 : Matrix l l ℂ) from funext h1, mdel_const,
    mdel_const, Matrix.zero_mul, add_zero] at h
  exact h.symm
end GlobalTheory.GaussQuot
