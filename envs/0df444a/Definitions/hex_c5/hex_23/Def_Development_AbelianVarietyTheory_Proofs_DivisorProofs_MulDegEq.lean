-- Prove2me | Definitions.hex_c5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDegEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulDegEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:25:07.851582+00:00
-- url     : https://prove2.me/theorems/c52352ca-29b4-55a4-b430-5b227019114c
-- title:
--   Mul Deg Eq
-- statement:
--   Definitions and structural lemmas for Mul Deg Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulDegEq.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_40.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroResidueFieldGenericPoint
import Definitions.hex_35.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagCh2Indep
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExceptional
import Definitions.hex_1a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyFlagModel
import Definitions.hex_c1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsometryPullIdComp
import Definitions.hex_d4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFlagCh2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
namespace GlobalTheory.VMetric
end GlobalTheory.VMetric


