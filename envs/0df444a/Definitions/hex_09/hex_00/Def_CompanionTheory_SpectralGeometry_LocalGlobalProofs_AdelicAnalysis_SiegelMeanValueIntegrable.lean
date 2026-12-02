-- Prove2me | Definitions.hex_09.hex_00.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMeanValueIntegrable
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMeanValueIntegrable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T14:48:10.475954+00:00
-- url     : https://prove2.me/theorems/0900f20d-d185-5c4e-803f-62b600192e5a
-- title:
--   Siegel Mean Value Integrable
-- statement:
--   Definitions and structural lemmas for Siegel Mean Value Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SiegelMeanValueIntegrable.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_48.hex_a4.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_ThetaLint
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
namespace GlobalTheory.CompanionTheory.SW.ThetaMean
end GlobalTheory.CompanionTheory.SW.ThetaMean


