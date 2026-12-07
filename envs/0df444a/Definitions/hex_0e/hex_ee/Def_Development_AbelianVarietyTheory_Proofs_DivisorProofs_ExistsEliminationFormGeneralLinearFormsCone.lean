-- Prove2me | Definitions.hex_0e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEliminationFormGeneralLinearFormsCone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEliminationFormGeneralLinearFormsCone
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T18:58:18.289837+00:00
-- url     : https://prove2.me/theorems/0eee2a9a-d2f5-5eed-91b6-7deecc388af4
-- title:
--   Exists Elimination Form General Linear Forms Cone
-- statement:
--   Definitions and structural lemmas for Exists Elimination Form General Linear Forms Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEliminationFormGeneralLinearFormsCone.lean

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_a7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalEqZeroOfPoint
import Definitions.hex_80.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishTransferOfVanishOverAlgebraicClosureStatement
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
namespace GlobalTheory.HSShort
end GlobalTheory.HSShort


