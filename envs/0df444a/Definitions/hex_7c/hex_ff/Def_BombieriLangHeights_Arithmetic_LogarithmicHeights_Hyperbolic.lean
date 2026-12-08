-- Prove2me | Definitions.hex_7c.hex_ff.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_Hyperbolic
-- name    : BombieriLangHeights_Arithmetic_LogarithmicHeights_Hyperbolic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:34.830226+00:00
-- url     : https://prove2.me/theorems/7cff83f0-fabe-52e7-b42e-b33e91249f65
-- title:
--   Logarithmic hyperbolic statement with Ackermann bound
-- statement:
--   The logarithmic hyperbolic statement obtained from the parametrized version with the bound $g\mapsto \mathrm{ack}(21,g+5)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:376

import Mathlib
import Definitions.hex_e3.hex_08.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_HyperbolicWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.LogarithmicHeights
open MvPolynomial NumberField Module Height Hyperbolic Brody
variable (G : ℕ → ℕ)

def Hyperbolic : Prop := HyperbolicWith fun g => ack 21 (g + 5)


