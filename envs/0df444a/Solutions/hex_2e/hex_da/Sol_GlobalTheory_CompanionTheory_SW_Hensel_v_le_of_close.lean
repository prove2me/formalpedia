-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Hensel.v_le_of_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:53:00.324188+00:00
-- url     : https://prove2.me/submissions/5b6c272d-1f85-4788-be4b-d4eac0950686

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_2e.hex_d6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalHaarQuadraticSubstitutionInvariantStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_17.hex_20.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PrimitiveVectorQuadraticLevelMeasure
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Hensel
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.CompanionTheory.SW.Hensel
theorem _root_.solution {x y : Fv F v} (hy : Valued.v y ≤ 1) (h : Valued.v (x - y) < 1) :
    Valued.v x ≤ 1 := by
  have : x = (x - y) + y := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le h.le hy)
end GlobalTheory.CompanionTheory.SW.Hensel
