-- Prove2me | Definitions.hex_2e.hex_87.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
-- name    : ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedSt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:55:59.375358+00:00
-- url     : https://prove2.me/theorems/2e87f633-ce51-571f-bbeb-2d0b05587c0e
-- title:
--   Closed St
-- statement:
--   Definitions and structural lemmas for Closed St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/ClosedSt.lean

import Definitions.hex_57.hex_02.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_NeedBergmanClosed
import Definitions.hex_32.hex_8f.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_HoloClosedNeed
import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_cc.hex_e6.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloWeakStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
def ClosedCoreStatement (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] : Prop :=
  ∀ (z : M → V n), IsLocalHomeomorph z → ∀ (ψ : M → ℝ), Continuous ψ →
    ∀ (F : ℕ → M → ℂ) (f : M → ℂ), (∀ k, Holo n z (F k)) → AEStronglyMeasurable f (vol n z) →
    Tendsto (fun k => wint n z (fun x => F k x - f x) ψ) atTop (𝓝 0) →
    ∃ G : M → ℂ, Holo n z G ∧ f =ᵐ[vol n z] G
def EvalPtStatement (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] : Prop :=
  ∀ (z : M → V n), IsLocalHomeomorph z → ∀ (ψ : M → ℝ), Continuous ψ → ∀ x0 : M,
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : M → ℂ, Holo n z F →
      ENNReal.ofReal (‖F x0‖ ^ 2) ≤ ENNReal.ofReal C * wint n z F ψ
end
end ReciprocityTheory.L2DbarEstimates.F


