-- Prove2me | Definitions.hex_c3.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasuresStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasuresStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:38:05.590512+00:00
-- url     : https://prove2.me/theorems/c3a56d26-8c66-5ab6-9633-5072bfaa8a2a
-- title:
--   Exists Unit Scaling Selfdual Herm Measures Statement
-- statement:
--   Definitions and structural lemmas for Exists Unit Scaling Selfdual Herm Measures Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/ExistsUnitScalingSelfdualHermMeasuresStatement.lean

import Mathlib
import Definitions.hex_3c.hex_8e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsUnitScalingSelfdualHermMeasures
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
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


