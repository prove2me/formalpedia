-- Prove2me | Definitions.hex_1d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumUniqueOfSelfDualStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumUniqueOfSelfDualStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:50:47.224267+00:00
-- url     : https://prove2.me/theorems/1de16a3d-aced-5de7-bc90-34c7126d7365
-- title:
--   Heisenberg Vacuum Unique Of Self Dual Statement
-- statement:
--   Definitions and structural lemmas for Heisenberg Vacuum Unique Of Self Dual Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeisenbergVacuumUniqueOfSelfDualStatement.lean

import Mathlib
import Definitions.hex_34.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumUniqueOfSelfDual
import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct


