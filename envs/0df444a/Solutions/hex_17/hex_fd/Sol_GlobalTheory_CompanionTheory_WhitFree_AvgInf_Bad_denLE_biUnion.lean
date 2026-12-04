-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad.denLE_biUnion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:06:38.771484+00:00
-- url     : https://prove2.me/submissions/e565f47d-81de-4f8c-ac8d-04e6ea6e8bb2

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_a8.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DensityBoundFromBoxVolumeGrowth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
variable {V H : Type} [MeasurableSpace V] [MeasurableSpace H]
  {μ : Measure V} {ν : Measure H} {q : V → H}
namespace GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
theorem _root_.solution {ι : Type} (I : Finset ι) (S : ι → Set V) (C : ι → ℝ≥0∞)
    (h : ∀ i ∈ I, DenLE μ ν q (S i) (C i)) :
    DenLE μ ν q (⋃ i ∈ I, S i) (∑ i ∈ I, C i) := by
  intro Y hY
  calc μ ((⋃ i ∈ I, S i) ∩ q ⁻¹' Y) = μ (⋃ i ∈ I, S i ∩ q ⁻¹' Y) := by
        rw [Set.iUnion₂_inter]
    _ ≤ ∑ i ∈ I, μ (S i ∩ q ⁻¹' Y) := measure_biUnion_finset_le I _
    _ ≤ ∑ i ∈ I, C i * ν Y := Finset.sum_le_sum fun i hi => h i hi Y hY
    _ = (∑ i ∈ I, C i) * ν Y := (Finset.sum_mul _ _ _).symm
end GlobalTheory.CompanionTheory.WhitFree.AvgInf.Bad
