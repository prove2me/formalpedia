-- Prove2me | Definitions.hex_79.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicParabolicSiegelSetBoundStatement
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicParabolicSiegelSetBoundStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:01:05.275728+00:00
-- url     : https://prove2.me/theorems/791ff56d-8f33-5aa7-a531-6e648c7de6cd
-- title:
--   Hyperbolic Parabolic Siegel Set Bound Statement
-- statement:
--   Definitions and structural lemmas for Hyperbolic Parabolic Siegel Set Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/HyperbolicParabolicSiegelSetBoundStatement.lean

import Mathlib
import Definitions.hex_36.hex_fd.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HyperbolicParabolicSiegelSetBound
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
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


