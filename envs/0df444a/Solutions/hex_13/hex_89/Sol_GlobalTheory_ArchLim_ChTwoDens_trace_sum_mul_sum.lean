-- Prove2me | solution 1 for GlobalTheory.ArchLim.ChTwoDens.trace_sum_mul_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:45:31.812863+00:00
-- url     : https://prove2.me/submissions/e74a8227-be0b-4e4d-a735-2b569d4fb41d

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsForm
import Definitions.hex_5e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensityChartFormula
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.ChTwoDens
variable {n r : ℕ} {H K : V n → Matrix (Fin r) (Fin r) ℂ} {z : V n}
namespace GlobalTheory.ArchLim.ChTwoDens
theorem _root_.solution (x y : Fin n → ℂ) (M N : Fin n → Matrix (Fin r) (Fin r) ℂ) :
    ((∑ a, x a • M a) * ∑ c, y c • N c).trace = ∑ a, ∑ c, x a * y c * (M a * N c).trace := by
  rw [Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
end GlobalTheory.ArchLim.ChTwoDens
