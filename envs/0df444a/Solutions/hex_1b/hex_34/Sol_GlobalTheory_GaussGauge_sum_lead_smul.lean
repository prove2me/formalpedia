-- Prove2me | solution 1 for GlobalTheory.GaussGauge.sum_lead_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:50:10.272075+00:00
-- url     : https://prove2.me/submissions/4288323d-a0ca-4df7-ba65-86f6f9d33104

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
theorem _root_.solution {M : Type*} [AddCommMonoid M] [Module ℂ M] {m : ℕ} (i : Fin m)
    {v : Fin m → ℂ} (hv : ∀ a, i < a → v a = 0) (f : Fin m → M) :
    ∑ a : Fin (i.val + 1), v (lead i a) • f (lead i a) = ∑ a, v a • f a := by
  refine Fintype.sum_of_injective (lead i) (Fin.castLE_injective _) _ _ (fun a ha => ?_)
    fun _ => rfl
  rw [hv a, zero_smul]
  by_contra h
  exact ha ⟨⟨a.val, Nat.lt_succ_iff.2 (Fin.le_def.1 (not_lt.1 h))⟩, rfl⟩
end GlobalTheory.GaussGauge
