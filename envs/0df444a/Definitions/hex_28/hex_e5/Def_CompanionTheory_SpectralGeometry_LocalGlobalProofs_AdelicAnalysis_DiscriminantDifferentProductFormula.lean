-- Prove2me | Definitions.hex_28.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DiscriminantDifferentProductFormula
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DiscriminantDifferentProductFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:53:11.638975+00:00
-- url     : https://prove2.me/theorems/28e57c29-34ee-5b10-8990-4c2112c828d0
-- title:
--   Discriminant Different Product Formula
-- statement:
--   Definitions and structural lemmas for Discriminant Different Product Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/DiscriminantDifferentProductFormula.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_84.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicCharacterFrequenciesAndConductorProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix nonZeroDivisors
namespace GlobalTheory.CompanionTheory.SW.SelfDual
theorem differentExp_finite (F : Type) [Field F] [NumberField F] :
    {v : HeightOneSpectrum (𝓞 F) | GroundTheory.Global.differentExp v ≠ 0}.Finite := by
  unfold GroundTheory.Global.differentExp
  exact Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors _)
end GlobalTheory.CompanionTheory.SW.SelfDual


