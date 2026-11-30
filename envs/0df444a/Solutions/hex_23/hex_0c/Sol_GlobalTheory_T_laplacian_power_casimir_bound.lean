-- Prove2me | solution 1 for GlobalTheory.T.laplacian_power_casimir_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:36:16.059751+00:00
-- url     : https://prove2.me/submissions/5a239796-4f9f-406d-9c67-564e56e071ce

import Mathlib
import Definitions.hex_40.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianPowerCasimirBound
import Mathlib
import Definitions.hex_f0.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_CalcSteps
import Definitions.hex_f5.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Lap
import Definitions.hex_b6.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaplacianPowerCasimirBoundStatement
import Theorems.hex_f8.hex_f9.Thm_GlobalTheory_CompanionTheory_LapSec_sectionBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty ENNReal
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n)
    (Q : E.V →L[ℂ] E.V), LgFacts → Unimod → RCalc → ClsFacts →
    (∀ f ∈ CE E, ∀ g ∈ GLs n, GlobalTheory.CompanionTheory.FcSmooth.Lap f g = -Om f g + Q (f g)) →
    ∀ j : ℕ, ∃ C : ℝ, ∀ f : Mat n → E.V, Sob μ f → IsSec E f →
      ‖cls μ (GlobalTheory.CompanionTheory.FcSmooth.Lap^[j] f)‖ ≤ C * ∑ i ∈ range (j + 1), ‖cls μ (Om^[i] f)‖ := by
  first | exact @GlobalTheory.CompanionTheory.LapSec.sectionBound | exact GlobalTheory.CompanionTheory.LapSec.sectionBound | (intros; apply GlobalTheory.CompanionTheory.LapSec.sectionBound <;> assumption)
end _root_.GlobalTheory.T
