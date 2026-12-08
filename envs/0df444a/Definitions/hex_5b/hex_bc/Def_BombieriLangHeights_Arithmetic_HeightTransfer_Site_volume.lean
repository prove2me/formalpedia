-- Prove2me | Definitions.hex_5b.hex_bc.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site_volume
-- name    : BombieriLangHeights_Arithmetic_HeightTransfer_Site_volume
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:48.223917+00:00
-- url     : https://prove2.me/theorems/5bbcc345-4e13-582c-b4c8-d8f785c48d15
-- title:
--   Volume of a tuple at a site
-- statement:
--   The determinant of the matrix of logarithmic derivatives of a tuple along the derivation basis.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:195

import Mathlib
import Definitions.hex_6b.hex_4e.Def_BombieriLangHeights_AbcStatement_Pair
import Definitions.hex_ac.hex_06.Def_BombieriLangHeights_Arithmetic_HeightTransfer_Site

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.HeightTransfer
open MvPolynomial NumberField Module Height IsDedekindDomain
variable {M r : ℕ}

def Site.volume (X : Site M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i) / u i).det


