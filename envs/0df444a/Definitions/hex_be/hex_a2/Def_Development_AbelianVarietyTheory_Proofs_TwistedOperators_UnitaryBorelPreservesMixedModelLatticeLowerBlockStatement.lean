-- Prove2me | Definitions.hex_be.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryBorelPreservesMixedModelLatticeLowerBlockStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryBorelPreservesMixedModelLatticeLowerBlockStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:49:32.12287+00:00
-- url     : https://prove2.me/theorems/bea2927c-54a9-5d8c-8a52-a5bd74dc88de
-- title:
--   Unitary Borel Preserves Mixed Model Lattice Lower Block Statement
-- statement:
--   Definitions and structural lemmas for Unitary Borel Preserves Mixed Model Lattice Lower Block Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitaryBorelPreservesMixedModelLatticeLowerBlockStatement.lean

import Mathlib
import Definitions.hex_01.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryBorelPreservesMixedModelLatticeLowerBlock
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


