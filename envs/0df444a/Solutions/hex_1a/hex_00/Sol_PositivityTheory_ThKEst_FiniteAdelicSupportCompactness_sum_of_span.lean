-- Prove2me | solution 1 for PositivityTheory.ThKEst.FiniteAdelicSupportCompactness.sum_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:41:48.156659+00:00
-- url     : https://prove2.me/submissions/c2f054cc-9e75-46da-bda5-de339e513b2d

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_e3.hex_65.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IsCompactIntV
import Theorems.hex_3a.hex_27.Thm_PositivityTheory_ThKEst_FiniteAdelicSupportCompactness_smul_pureA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst PositivityTheory.ThKEst.FiniteAdelicSupportCompactness
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKEst.FiniteAdelicSupportCompactness
theorem _root_.solution {S : Set ((κ → AF F) → ℂ)} {T : Set ((κ → Af F) → ℂ)}
    (h : ∀ Φ ∈ S, ∃ (f : SInf F κ) (g : (κ → Af F) → ℂ), g ∈ T ∧ Φ = pureA F f g) {Φ : (κ → AF F) → ℂ}
    (hΦ : Φ ∈ Submodule.span ℂ S) :
    ∃ (m : ℕ) (f : Fin m → SInf F κ) (φ : Fin m → (κ → Af F) → ℂ), (∀ i, φ i ∈ T) ∧ Φ = ∑ i, pureA F (f i) (φ i) := by
  obtain ⟨m, c, g, rfl⟩ := Submodule.mem_span_set'.1 hΦ
  choose f φ h1 h2 using fun i => h (g i) (g i).2
  refine ⟨m, fun i => c i • f i, φ, h1, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [h2, smul_pureA]
end PositivityTheory.ThKEst.FiniteAdelicSupportCompactness
