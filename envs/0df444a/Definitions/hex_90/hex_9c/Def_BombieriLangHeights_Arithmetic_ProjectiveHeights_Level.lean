-- Prove2me | Definitions.hex_90.hex_9c.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_Level
-- name    : BombieriLangHeights_Arithmetic_ProjectiveHeights_Level
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:40.585697+00:00
-- url     : https://prove2.me/theorems/909c23e3-4daa-52c4-a372-f194e42f2190
-- title:
--   Level height statement with Ackermann bound
-- statement:
--   The level statement for projective heights, obtained by taking the parametrized version with the bound $g\mapsto \mathrm{ack}(19,g+5)$.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:331

import Mathlib
import Definitions.hex_32.hex_97.Def_BombieriLangHeights_Arithmetic_ProjectiveHeights_LevelWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
noncomputable section
namespace Arithmetic.ProjectiveHeights
open MvPolynomial NumberField Module Height VojtaInequality.EffectiveForm HeightTransfer
variable (G : ℕ → ℕ)

def Level : Prop := LevelWith fun g => ack 19 (g + 5)


