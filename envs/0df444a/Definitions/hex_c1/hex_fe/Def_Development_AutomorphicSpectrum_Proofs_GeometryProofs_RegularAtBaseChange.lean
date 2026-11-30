-- Prove2me | Definitions.hex_c1.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularAtBaseChange
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularAtBaseChange
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:33:13.12896+00:00
-- url     : https://prove2.me/theorems/c1fe521f-0f56-522f-a894-d30490675f07
-- title:
--   Regular At Base Change
-- statement:
--   Definitions and structural lemmas for Regular At Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RegularAtBaseChange.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_77.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge


