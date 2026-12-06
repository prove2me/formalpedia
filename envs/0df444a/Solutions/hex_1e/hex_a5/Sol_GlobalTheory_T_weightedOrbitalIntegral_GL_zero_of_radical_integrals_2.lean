-- Prove2me | solution 2 for GlobalTheory.T.weightedOrbitalIntegral_GL_zero_of_radical_integrals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:36.476586+00:00
-- url     : https://prove2.me/submissions/47eabfd7-ff0f-47b4-8732-ff87104b0706

import Mathlib
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralGLZeroOfRadicalIntegrals
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_01.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralGLZeroOfRadicalIntegralsStatement
import Theorems.hex_52.hex_c2.Thm_GlobalTheory_RadicalOrb_hasQuotInt_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.SplitWeil
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (r : ℕ) [MeasurableSpace (GL (Fin r) k)] [BorelSpace (GL (Fin r) k)] (μ : Measure (GL (Fin r) k)) [μ.IsHaarMeasure] (ε : Matrix (Fin r) (Fin r) k) (N : Subgroup (GL (Fin r) k)), ε * ε = ε → (∀ g, g ∈ N ↔ ε * (g.1 - 1) * (1 - ε) = g.1 - 1) → ∀ f : GL (Fin r) k → ℂ, Continuous f → HasCompactSupport f → (∀ (ν : Measure N) [ν.IsHaarMeasure] (x y : GL (Fin r) k), ∫ u : N, f (x * u * y) ∂ν = 0) → ∀ γ : GL (Fin r) k, IsRegSS γ.1 → γ.1 * ε = ε * γ.1 → ∀ b : GL (Fin r) k → ℂ, Continuous b → LeftInv (cent γ) b → LeftInv N b → ∀ (dt : Measure (cent γ)) [dt.IsHaarMeasure], HasQuotInt (cent γ) dt μ (fun x => b x * f (x⁻¹ * γ * x)) 0 := by
  first | exact @GlobalTheory.RadicalOrb.hasQuotInt_zero | exact GlobalTheory.RadicalOrb.hasQuotInt_zero | (intros; apply GlobalTheory.RadicalOrb.hasQuotInt_zero <;> assumption)
end _root_.GlobalTheory.T
