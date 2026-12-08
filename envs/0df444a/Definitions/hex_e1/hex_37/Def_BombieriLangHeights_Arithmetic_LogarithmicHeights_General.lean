-- Prove2me | Definitions.hex_e1.hex_37.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_General
-- name    : BombieriLangHeights_Arithmetic_LogarithmicHeights_General
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:21.896759+00:00
-- url     : https://prove2.me/theorems/e1370438-42fa-50d7-801f-99a4f1e6501c
-- title:
--   Logarithmic general statement with Ackermann bound
-- statement:
--   The logarithmic general-type statement obtained from the parametrized version with the bound $g\mapsto \mathrm{ack}(19,g+5)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:372

import Mathlib
import Definitions.hex_20.hex_cc.Def_BombieriLangHeights_Arithmetic_LogarithmicHeights_GeneralWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.LogarithmicHeights
open MvPolynomial NumberField Module Height VojtaInequality.EffectiveForm HeightTransfer Hyperbolic
variable (G : ℕ → ℕ)

def General : Prop := GeneralWith fun g => ack 19 (g + 5)


