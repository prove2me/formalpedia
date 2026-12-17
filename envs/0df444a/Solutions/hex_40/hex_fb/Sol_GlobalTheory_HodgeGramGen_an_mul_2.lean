-- Prove2me | solution 2 for GlobalTheory.HodgeGramGen.an_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:18:50.997871+00:00
-- url     : https://prove2.me/submissions/fa51895f-c6cb-4734-995c-d1c39a6f252a

import Mathlib
import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_7f.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricUniformisationSmoothOnInterior
import Definitions.hex_84.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfConjEqOne
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameForm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.LieBase
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.HodgeSmooth
open ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.FramePairGram Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.PointChern
open GlobalTheory.FlagBundle
open GlobalTheory GlobalTheory.HodgeGramGen
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {x₀ : V}
theorem _root_.solution {m n p : Type} [Fintype n] {A : V → Matrix m n ℂ} {B : V → Matrix n p ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun x => A x i j) x₀) (hB : ∀ i j, AnalyticAt ℂ (fun x => B x i j) x₀)
    (i : m) (j : p) : AnalyticAt ℂ (fun x => (A x * B x) i j) x₀ := by
  simp only [Matrix.mul_apply]
  first
  | exact Finset.analyticAt_sum _ fun k _ => (hA i k).mul (hB k j)
  | exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).mul (hB k j)
