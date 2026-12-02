-- Prove2me | Definitions.hex_0c.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfEx
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfEx
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T16:05:24.258712+00:00
-- url     : https://prove2.me/theorems/0cfd2e71-078f-5d1c-83dd-351ac18a4c90
-- title:
--   Htat Hopf Ex
-- statement:
--   Definitions and structural lemmas for Htat Hopf Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfEx.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_00.hex_d8.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfChar
import Definitions.hex_65.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfLin
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT


