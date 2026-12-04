-- Prove2me | Definitions.hex_c2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeVecSatakeSumUnitaryBorelRepresentativesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeVecSatakeSumUnitaryBorelRepresentativesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:15:48.260484+00:00
-- url     : https://prove2.me/theorems/c2361110-362e-50e7-947a-403e2d79f420
-- title:
--   Hecke Vec Satake Sum Unitary Borel Representatives Statement
-- statement:
--   Definitions and structural lemmas for Hecke Vec Satake Sum Unitary Borel Representatives Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeVecSatakeSumUnitaryBorelRepresentativesStatement.lean

import Mathlib
import Definitions.hex_9d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeVecSatakeSumUnitaryBorelRepresentatives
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


