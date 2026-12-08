-- Prove2me | Definitions.hex_ab.hex_d9.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_Hyperbolic
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_Hyperbolic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:25.36591+00:00
-- url     : https://prove2.me/theorems/abd90ede-56d1-5f01-a5fd-1da5b2f2c7b4
-- title:
--   Hyperbolic height statement with Ackermann bound
-- statement:
--   The hyperbolic statement for projective heights, obtained from the parametrized version with the bound $g\mapsto \mathrm{ack}(21,g+6)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:337

import Mathlib
import Definitions.hex_c7.hex_2a.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_HyperbolicWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ProjectiveHeights
open MvPolynomial NumberField Module Height Hyperbolic Brody
variable (G : ℕ → ℕ)

def Hyperbolic : Prop := HyperbolicWith fun g => ack 21 (g + 6)


