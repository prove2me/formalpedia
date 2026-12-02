-- Prove2me | Definitions.hex_e2.hex_f3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HtExists
-- name    : Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HtExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T16:09:47.014181+00:00
-- url     : https://prove2.me/theorems/e2f33131-0599-5793-807c-f88557c5afa6
-- title:
--   Ht Exists
-- statement:
--   Definitions and structural lemmas for Ht Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/HtExists.lean

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_0c.hex_fd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfEx
import Definitions.hex_aa.hex_61.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHens
import Definitions.hex_77.hex_95.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatBcPull
import Definitions.hex_85.hex_9f.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_BtExistsBc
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
namespace PositivityTheory.UnitarySelfGeneration
end PositivityTheory.UnitarySelfGeneration


