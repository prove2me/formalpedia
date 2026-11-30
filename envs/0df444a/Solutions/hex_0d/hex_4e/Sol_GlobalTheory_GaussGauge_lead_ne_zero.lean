-- Prove2me | solution 1 for GlobalTheory.GaussGauge.lead_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:08:35.809881+00:00
-- url     : https://prove2.me/submissions/40ee54d0-5446-48fa-9e79-aea48331142a

import Mathlib
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.GaussGauge
open GlobalTheory.Harm
variable {T κ : Type*} {p q : ℕ} [Fintype T] [Fintype κ]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
namespace GlobalTheory.GaussGauge
theorem _root_.solution {m : ℕ} (i : Fin m) {v : Fin m → ℂ} (hv0 : v ≠ 0)
    (hv : ∀ a, i < a → v a = 0) : (fun a : Fin (i.val + 1) => v (lead i a)) ≠ 0 := by
  intro h
  refine hv0 (funext fun a => ?_)
  by_cases ha : i < a
  · exact hv a ha
  · exact congrFun h ⟨a.val, Nat.lt_succ_iff.2 (Fin.le_def.1 (not_lt.1 ha))⟩
end GlobalTheory.GaussGauge
