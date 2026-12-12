-- Prove2me | Definitions.hex_ef.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativePolynomialFunctionEqNormFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativePolynomialFunctionEqNormFormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:22.396592+00:00
-- url     : https://prove2.me/theorems/ef8d44cc-3ef8-583e-bd23-726a54fac304
-- title:
--   Multiplicative Polynomial Function Eq Norm Form Statement
-- statement:
--   Definitions and structural lemmas for Multiplicative Polynomial Function Eq Norm Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiplicativePolynomialFunctionEqNormFormStatement.lean

import Mathlib
import Definitions.hex_e4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicativePolynomialFunctionEqNormForm
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory


