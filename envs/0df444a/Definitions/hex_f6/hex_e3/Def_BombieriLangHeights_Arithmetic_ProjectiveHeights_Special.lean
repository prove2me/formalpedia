-- Prove2me | Definitions.hex_f6.hex_e3.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_Special
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_Special
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:20.036555+00:00
-- url     : https://prove2.me/theorems/f6e3355d-1ce5-5a9c-b394-b97fdb567794
-- title:
--   Special height statement with Ackermann bound
-- statement:
--   The special statement for projective heights, obtained from the parametrized version with the bound $g\mapsto \mathrm{ack}(21,g+5)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:335

import Mathlib
import Definitions.hex_3f.hex_e0.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_SpecialWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ProjectiveHeights
open MvPolynomial NumberField Module Height VojtaInequality.EffectiveForm HeightTransfer
variable (G : ℕ → ℕ)

def Special : Prop := SpecialWith fun g => ack 21 (g + 5)


