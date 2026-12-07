-- Prove2me | Definitions.hex_b6.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormFiniteFibresBirationalLinearSystemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormFiniteFibresBirationalLinearSystemStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:00:10.812007+00:00
-- url     : https://prove2.me/theorems/b65afb09-d6e5-55e3-9438-96f22fa887dd
-- title:
--   Exists Form Finite Fibres Birational Linear System Statement
-- statement:
--   Definitions and structural lemmas for Exists Form Finite Fibres Birational Linear System Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormFiniteFibresBirationalLinearSystemStatement.lean

import Mathlib
import Definitions.hex_ce.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormFiniteFibresBirationalLinearSystem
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


