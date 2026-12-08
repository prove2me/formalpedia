-- Prove2me | Definitions.hex_a1.hex_ec.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_Special
-- name    : BombieriLangHeights_Arithmetic_LogarithmicHeights_Special
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:33.779495+00:00
-- url     : https://prove2.me/theorems/a1eca9a4-7cd1-52e9-95e7-55e408f0ac07
-- title:
--   Logarithmic special statement with Ackermann bound
-- statement:
--   The logarithmic special statement obtained from the parametrized version with the bound $g\mapsto \mathrm{ack}(21,g+5)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:374

import Mathlib
import Definitions.hex_81.hex_cc.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_SpecialWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.LogarithmicHeights
open MvPolynomial NumberField Module Height VojtaInequality.EffectiveForm HeightTransfer Hyperbolic
variable (G : ℕ → ℕ)

def Special : Prop := SpecialWith fun g => ack 21 (g + 5)


