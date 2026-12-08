-- Prove2me | Definitions.hex_92.hex_94.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_General
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_General
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:50.046574+00:00
-- url     : https://prove2.me/theorems/92949378-91c3-5433-8182-81fd1e2a75fc
-- title:
--   General height statement with Ackermann bound
-- statement:
--   The general-type statement for projective heights, obtained from the parametrized version with the bound $g\mapsto \mathrm{ack}(19,g+5)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:333

import Mathlib
import Definitions.hex_73.hex_e1.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_GeneralWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ProjectiveHeights
open MvPolynomial NumberField Module Height VojtaInequality.EffectiveForm HeightTransfer
variable (G : ℕ → ℕ)

def General : Prop := GeneralWith fun g => ack 19 (g + 5)


