-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.AfBox.continuous_compS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:51:41.568318+00:00
-- url     : https://prove2.me/submissions/60f1eb39-4857-4611-9f33-7effa1b4b38f

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_51.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.AfBox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.AfBox
theorem _root_.solution (ι : Type) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Continuous (compS (F := F) ι S) :=
  continuous_pi fun v => continuous_pi fun i =>
    (RestrictedProduct.continuous_eval v.1).comp (continuous_apply i)
end GlobalTheory.CompanionTheory.SW.AfBox
