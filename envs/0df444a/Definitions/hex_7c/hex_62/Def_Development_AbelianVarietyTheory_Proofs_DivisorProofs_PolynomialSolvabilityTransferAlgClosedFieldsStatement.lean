-- Prove2me | Definitions.hex_7c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFieldsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFieldsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T18:52:31.32101+00:00
-- url     : https://prove2.me/theorems/7c6240b4-06c3-5d41-b5c4-dbd3b3184e65
-- title:
--   Polynomial Solvability Transfer Alg Closed Fields Statement
-- statement:
--   Definitions and structural lemmas for Polynomial Solvability Transfer Alg Closed Fields Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialSolvabilityTransferAlgClosedFieldsStatement.lean

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialSolvabilityTransferAlgClosedFields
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


