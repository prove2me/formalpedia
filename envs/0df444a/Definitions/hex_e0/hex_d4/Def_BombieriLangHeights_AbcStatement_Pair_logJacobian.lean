-- Prove2me | Definitions.hex_e0.hex_d4.Def_BombieriLangHeights_AbcStatement_Pair_logJacobian
-- name    : BombieriLangHeights_AbcStatement_Pair_logJacobian
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:35.044244+00:00
-- url     : https://prove2.me/theorems/e0d40595-42db-5dec-a8ee-1c6eb0ef51db
-- title:
--   Logarithmic Jacobian determinant
-- statement:
--   The determinant of the matrix of logarithmic derivatives of a tuple of $n$ field elements along the derivation basis.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:100

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
namespace Pair
variable (P : Pair)

noncomputable def logJacobian (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.der j (u i) / u i).det


