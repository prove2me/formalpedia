-- Prove2me | Definitions.hex_f6.hex_60.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMeanValueNonnegative
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelMeanValueNonnegative
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T14:48:10.932573+00:00
-- url     : https://prove2.me/theorems/f66008da-15f9-59ae-8de9-0ca8edc755b1
-- title:
--   Siegel Mean Value Nonnegative
-- statement:
--   Definitions and structural lemmas for Siegel Mean Value Nonnegative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/SiegelMeanValueNonnegative.lean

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
namespace GlobalTheory.CompanionTheory.SW.ThetaLint
end GlobalTheory.CompanionTheory.SW.ThetaLint


