-- Prove2me | Definitions.hex_2a.hex_53.Def_BombieriLangHeights_LogFormsAreDivisorial
-- name    : BombieriLangHeights_LogFormsAreDivisorial
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:32.807488+00:00
-- url     : https://prove2.me/theorems/2a53d13b-ed04-5e40-8f91-84887ca02e61
-- title:
--   Log forms are divisorial
-- statement:
--   States that every logarithmic form on a pair is a divisorial form.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:412

import Mathlib
import Definitions.hex_7c.hex_62.Def_BombieriLangHeights_AbcStatement_Pair_IsLogForm
import Definitions.hex_bf.hex_6f.Def_BombieriLangHeights_Arithmetic_DivisorialModels_IsDivisorialForm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights

def LogFormsAreDivisorial : Prop := ∀ (P : AbcStatement.Pair) (m k : ℕ) (f : P.K),
  P.IsLogForm m k f → Arithmetic.DivisorialModels.IsDivisorialForm P m k f


