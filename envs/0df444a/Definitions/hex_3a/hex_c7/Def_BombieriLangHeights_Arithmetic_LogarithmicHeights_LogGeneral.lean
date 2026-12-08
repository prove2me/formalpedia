-- Prove2me | Definitions.hex_3a.hex_c7.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_LogGeneral
-- name    : BombieriLangHeights_Arithmetic_LogarithmicHeights_LogGeneral
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:16.022392+00:00
-- url     : https://prove2.me/theorems/3ac7bf39-3ab3-50ff-b1d5-f0e1b2027050
-- title:
--   Log general type condition for a site
-- statement:
--   A predicate on a site $X$, a family of integer polynomials $B$ and an exponent $e$, saying that the data is of logarithmic general type, via the rational-coefficient version of the polynomials.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:349

import Mathlib
import Definitions.hex_0e.hex_dd.Def_BombieriLangHeights_Arithmetic_Hyperbolic_Log_IsLogGeneralType

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.LogarithmicHeights
open MvPolynomial NumberField Module Height HeightTransfer Hyperbolic

def LogGeneral {M r : ℕ} (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : ℕ) : Prop :=
  Log.IsLogGeneralType (fun j => map (algebraMap ℤ ℚ) (B j)) e X.x X.n


