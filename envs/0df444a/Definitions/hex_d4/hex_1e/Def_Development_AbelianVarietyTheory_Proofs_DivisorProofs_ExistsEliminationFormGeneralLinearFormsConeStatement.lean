-- Prove2me | Definitions.hex_d4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEliminationFormGeneralLinearFormsConeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEliminationFormGeneralLinearFormsConeStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T19:01:23.189864+00:00
-- url     : https://prove2.me/theorems/d41e0c81-7428-5865-946a-2c5a0335f155
-- title:
--   Exists Elimination Form General Linear Forms Cone Statement
-- statement:
--   Definitions and structural lemmas for Exists Elimination Form General Linear Forms Cone Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEliminationFormGeneralLinearFormsConeStatement.lean

import Mathlib
import Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEliminationFormGeneralLinearFormsCone
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort


