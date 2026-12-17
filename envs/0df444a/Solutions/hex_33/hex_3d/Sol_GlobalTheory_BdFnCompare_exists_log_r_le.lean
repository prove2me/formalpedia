-- Prove2me | solution 1 for GlobalTheory.BdFnCompare.exists_log_r_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:32:49.79291+00:00
-- url     : https://prove2.me/submissions/979e9f03-a1db-4f10-a6a8-8b2d0b407cc8

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeOfCompList
import Theorems.hex_f6.hex_0d.Thm_GlobalTheory_BdFnCompare_exists_r_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_0e.hex_d4.Thm_GlobalTheory_IsAnalyticGroupChart_log_exp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_6e.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_log_exp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam
open scoped Topology
open GlobalTheory GlobalTheory.BdFnCompare
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.BdFnCompare
theorem _root_.solution (x x' : ToroidalCompactificationData s) : ∃ L : ℝ, 1 ≤ L ∧ ∀ (σ : κ.c.F →+* ℂ) (y : CxPts (genStr s.T.Z) σ),
    ¬ LiesIn y (genBd s.T.Z) → Real.log (x'.r σ y) ≤ L * Real.log (x.r σ y) := by
  obtain ⟨K, hK1, hK⟩ := exists_r_le x x'
  have hl := Real.log_nonneg hK1
  refine ⟨1 + Real.log K, by linarith, fun σ y hy => ?_⟩
  have hr0 : 0 < x.r σ y := (Real.exp_pos 1).trans_le (x.exp_le_r σ y)
  have h1 := Real.log_le_log ((Real.exp_pos 1).trans_le (x'.exp_le_r σ y)) (hK σ y hy)
  rw [Real.log_mul (by linarith) hr0.ne'] at h1
  have h2 : 1 ≤ Real.log (x.r σ y) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (x.exp_le_r σ y)
  have h3 : Real.log K ≤ Real.log K * Real.log (x.r σ y) := le_mul_of_one_le_right hl h2
  linarith
end GlobalTheory.BdFnCompare
