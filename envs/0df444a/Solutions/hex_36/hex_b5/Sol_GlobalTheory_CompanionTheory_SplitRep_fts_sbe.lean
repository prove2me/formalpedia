-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitRep.fts_sbe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:44:41.727527+00:00
-- url     : https://prove2.me/submissions/bf2f97e1-8861-4e12-b1b0-53dcd3a2e5af

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_d0.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableCharMul
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormUnitPair
import Definitions.hex_b4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitRepresentationHypothesis
import Theorems.hex_39.hex_8d.Thm_GlobalTheory_CompanionTheory_SplitRep_sbe_sum
import Theorems.hex_3c.hex_93.Thm_GlobalTheory_CompanionTheory_SplitRep_sbe_tensor
import Theorems.hex_86.hex_fe.Thm_GlobalTheory_CompanionTheory_PureTensor_exists_pure_sum
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_CompanionTheory_SplitGauss_fts_sum
import Theorems.hex_8b.hex_27.Thm_GlobalTheory_CompanionTheory_SplitGauss_trace_swap
import Theorems.hex_2f.hex_61.Thm_GlobalTheory_CompanionTheory_WeilSplit_norm_pair
import Theorems.hex_d2.hex_25.Thm_GlobalTheory_CompanionTheory_WeilSplit_nsg_pair
import Theorems.hex_aa.hex_65.Thm_GroundTheory_LocalField_localFourier_mem_schwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitRep
open GlobalTheory.CompanionTheory.WeilSplit (norm_pair nsg_pair)
open GlobalTheory.CompanionTheory.SplitGauss (trace_swap)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.SplitRep
theorem _root_.solution {χ : AddChar F Circle} (hχ : Continuous χ) (hχ1 : χ ≠ 1) {Φ : F × F → ℂ}
    (hΦ : Φ ∈ SBE (F × F)) : FTs χ swapE (muS χ) Φ ∈ SBE (F × F) := by
  obtain ⟨n, f, g, hf, hg, hfg⟩ := GlobalTheory.CompanionTheory.PureTensor.exists_pure_sum hΦ.1 hΦ.2
  have hf' : ∀ i, f i ∈ schwartzBruhat F := hf
  have hg' : ∀ i, g i ∈ schwartzBruhat F := hg
  obtain rfl : Φ = fun z => ∑ i, f i z.1 * g i z.2 := funext fun z => hfg z.1 z.2
  have e : FTs χ swapE (muS χ) (fun z => ∑ i, f i z.1 * g i z.2) = fun u => ∑ i,
      localFourier (selfDualMeasure χ) χ (f i) u.2 * localFourier (selfDualMeasure χ) χ (g i) u.1 :=
    funext fun u => GlobalTheory.CompanionTheory.SplitGauss.fts_sum hχ hf' hg' u
  rw [e]
  exact sbe_sum _ _ fun i _ => sbe_tensor
    (localFourier_mem_schwartzBruhat _ hχ hχ1 (hf' i)) (localFourier_mem_schwartzBruhat _ hχ hχ1 (hg' i))
end GlobalTheory.CompanionTheory.SplitRep
