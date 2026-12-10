-- Prove2me | solution 1 for GlobalTheory.SecJet.scaleA_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:46:21.19616+00:00
-- url     : https://prove2.me/submissions/4d81940b-cebe-411d-b0c8-c6963f5966d8

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_07.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetValueTangentCombinationSmul
import Theorems.hex_08.hex_4e.Thm_GlobalTheory_SecJet_scaleA_mk
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.SecJet GlobalTheory.CovTop
open GlobalTheory GlobalTheory.SecJet
variable {R : Type} [CommRing R]
namespace GlobalTheory.SecJet
theorem _root_.solution (a : R) {k : ℕ} (j : Fin k) : scaleA a k (eps R j) = a • eps R j := by
  rw [eps, scaleA_mk, scalePoly, MvPolynomial.aeval_X, Algebra.smul_def, map_mul]
  rfl
end GlobalTheory.SecJet
