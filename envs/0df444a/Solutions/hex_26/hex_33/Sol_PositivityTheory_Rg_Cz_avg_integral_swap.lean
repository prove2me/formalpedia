-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.avg_integral_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:38:48.407836+00:00
-- url     : https://prove2.me/submissions/49092a13-591c-49b4-8fb5-d270d18a6edc

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_06.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodic
import Definitions.hex_b1.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgSubOfPer
import Definitions.hex_ea.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgIntervalIntegralSwap
import Definitions.hex_6f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_AvgIntegralSwap
import Theorems.hex_16.hex_79.Thm_GlobalTheory_CompanionTheory_AvgSwap_avg_intervalIntegral_swap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open GlobalTheory.CuspGeneric MeasureTheory
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G]
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (Γ : AddSubgroup G) (hΓ : IsCoLat Γ) (F : G × ℝ → ℂ) (hF : Continuous F)
    (hp : ∀ γ ∈ Γ, ∀ x s, F (γ + x, s) = F (x, s)) (t : ℝ) :
    avg Γ (fun x => ∫ s in (0 : ℝ)..t, F (x, s)) = ∫ s in (0 : ℝ)..t, avg Γ (fun x => F (x, s)) :=
  GlobalTheory.CompanionTheory.AvgSwap.avg_intervalIntegral_swap Γ hΓ F hF hp t
end PositivityTheory.Rg.Cz
