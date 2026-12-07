-- Prove2me | Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
-- name    : Helfgott_BookConstants
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-07T14:26:34.312202+00:00
-- url     : https://prove2.me/theorems/21eb2c58-2469-53c2-8385-2e9d2f39371d
-- title:
--   Helfgott book normalisation constants
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/NumericsCore.lean (kappa, cE)

import Mathlib

namespace Helfgott

/-- κ = 49, the book normalisation constant (arXiv:1501.05438). -/
def κ : ℝ := 49

/-- cE = 1.33258, the Mertens-product constant (LargeSievePrimes.lean). -/
def cE : ℝ := 1.33258

end Helfgott


