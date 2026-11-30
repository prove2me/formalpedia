-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.FactS.OpenFactor.lintegral_comap_of_carried
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:54:45.477027+00:00
-- url     : https://prove2.me/submissions/7da405e9-c3f2-4471-961e-807fab393b14

import Mathlib
import Definitions.hex_f3.hex_6b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilOrbitalMeasure
import Definitions.hex_f0.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHaarMeasure
import Theorems.hex_b6.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_FactS_OpenFactor_map_comap_of_carried
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.FactS GlobalTheory.CompanionTheory.SW.FactS.OpenFactor
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
namespace GlobalTheory.CompanionTheory.SW.FactS.OpenFactor
theorem _root_.solution {e : Y → X} (he : MeasurableEmbedding e) {μ : Measure X}
    (hμ : μ (Set.range e)ᶜ = 0) (G : X → ℝ≥0∞) :
    ∫⁻ y, G (e y) ∂(μ.comap e) = ∫⁻ x, G x ∂μ := by
  rw [← he.lintegral_map, map_comap_of_carried he hμ]
end GlobalTheory.CompanionTheory.SW.FactS.OpenFactor
