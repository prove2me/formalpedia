-- Prove2me | Definitions.hex_6a.hex_8b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:52:23.405723+00:00
-- url     : https://prove2.me/theorems/6a8b4b80-79eb-57c3-8eff-18f4785c3ed9
-- title:
--   Local Quadratic Density Near One
-- statement:
--   Definitions and structural lemmas for Local Quadratic Density Near One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/LocalQuadraticDensityNearOne.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_f0.hex_f4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteFieldQuadraticFormPointCountStatement
import Definitions.hex_aa.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PrimitiveVectorQuadraticLevelMeasureStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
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
namespace GlobalTheory.CompanionTheory.SW.LGPrim
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers F v
local notation "𝓴" => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers F v)
local notation "res" => IsLocalRing.residue (HeightOneSpectrum.adicCompletionIntegers F v)
def lift (y : 𝓴) : 𝒪 := Function.surjInv IsLocalRing.residue_surjective y
def lf {ι : Type} (y : ι → 𝓴) : ι → Fv F v := fun i => (lift (y i) : 𝒪)
abbrev phi : 𝒪 →+* Fv F v := ValuationSubring.subtype _
end GlobalTheory.CompanionTheory.SW.LGPrim


