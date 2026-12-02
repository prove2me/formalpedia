-- Prove2me | Definitions.hex_60.hex_51.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopf
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T16:03:00.899619+00:00
-- url     : https://prove2.me/theorems/6051fa01-0e6a-527c-a46e-a1cf4246d9a5
-- title:
--   Htat Hopf
-- statement:
--   Definitions and structural lemmas for Htat Hopf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopf.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_9e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBaseChangeGroupStatement
import Definitions.hex_0d.hex_f6.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfFin
import Definitions.hex_d8.hex_96.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfFlat
import Definitions.hex_02.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorBtOrderStatement
import Definitions.hex_a5.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsHenselianFlatOverPrimeStatement
import Definitions.hex_87.hex_24.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfDesc
import Definitions.hex_d4.hex_bd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfTop
import Definitions.hex_f9.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfSub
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
namespace PositivityTheory.HtPt.Htat.HopfOrderTop
end PositivityTheory.HtPt.Htat.HopfOrderTop


