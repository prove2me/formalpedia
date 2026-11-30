-- Prove2me | solution 1 for GlobalTheory.PoincSmooth.continuousOn_of_holoOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:24:13.771007+00:00
-- url     : https://prove2.me/submissions/a1704847-1daf-4cc6-b06b-501c0aba57e2

import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_3d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOnNhdOffBoundary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PoincSmooth
open scoped ContDiff
namespace GlobalTheory.PoincSmooth
theorem _root_.solution {d : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas d X)
    {U : Set X} {g : X → ℂ} (hg : A.HoloOn U g) : ContinuousOn g U := by
  intro y hy
  obtain ⟨j, hj⟩ := A.cover y
  have h1 : ContinuousAt (g ∘ (A.chart j).symm) (A.chart j y) := by
    refine (hg j (A.chart j y) ⟨(A.chart j).map_source hj, ?_⟩).continuousAt
    simp [(A.chart j).left_inv hj, hy]
  have h2 : ContinuousAt ((g ∘ (A.chart j).symm) ∘ (A.chart j)) y :=
    h1.comp ((A.chart j).continuousAt hj)
  refine (h2.congr ?_).continuousWithinAt
  filter_upwards [(A.chart j).eventually_left_inverse hj] with z hz
  simp [Function.comp, hz]
end GlobalTheory.PoincSmooth
