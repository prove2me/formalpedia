-- Prove2me | solution 1 for GlobalTheory.JetIntegral.kill_eps_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T04:47:41.642314+00:00
-- url     : https://prove2.me/submissions/bd3b6b01-6398-4b04-838b-385d1467aeb1

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_35.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidModelSectionJetEvaluation
import Theorems.hex_68.hex_54.Thm_GlobalTheory_JetIntegral_kill_mk
import Theorems.hex_75.hex_05.Thm_Formalism_DivisionValues_LocalCovolumeBasis_kill
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_AmpleLocal_kill
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.JetIntegral
open MvPolynomial
variable {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.JetIntegral
theorem _root_.solution {k i : ℕ} {σ : Fin k → Fin i} (hσ : Function.Injective σ) (b : Fin k) :
    kill R hσ (eps R (σ b)) = eps R b := by
  rw [eps, kill_mk, killCompl_X_self, eps]
end GlobalTheory.JetIntegral
