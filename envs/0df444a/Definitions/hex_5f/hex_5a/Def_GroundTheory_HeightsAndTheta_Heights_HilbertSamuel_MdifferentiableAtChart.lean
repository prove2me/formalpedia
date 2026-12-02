-- Prove2me | Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MdifferentiableAtChart
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MdifferentiableAtChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T12:05:26.17145+00:00
-- url     : https://prove2.me/theorems/5f5ae5bd-2d68-5fc6-b312-01517f7a1db9
-- title:
--   Mdifferentiable At Chart
-- statement:
--   Definitions and structural lemmas for Mdifferentiable At Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/MdifferentiableAtChart.lean

import Mathlib
import Definitions.hex_aa.hex_9c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_FirstPointNeSecondPoint
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_27.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Assembly
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial MeasureTheory Topology Set
open GroundTheory.Heights₂.Heights.CP
open scoped Manifold ContDiff
noncomputable section
namespace ComplexProjectiveLineResolution
def liftV : CP 1 → Fin 2 → ℂ := by
  classical
  exact (chartDomain 0).piecewise (fun q ↦ chartVec 0 (chartCoord 0 q)) (fun _ ↦ Pi.single 1 1)
def lift (q : CP 1) : P1.J2 → ℂ := fun p ↦ liftV q p.2
def reidx : (Fin 2 → ℂ) →L[ℂ] (P1.J2 → ℂ) :=
  ContinuousLinearMap.pi fun p ↦ ContinuousLinearMap.proj p.2
end ComplexProjectiveLineResolution
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HilbertSamuel


