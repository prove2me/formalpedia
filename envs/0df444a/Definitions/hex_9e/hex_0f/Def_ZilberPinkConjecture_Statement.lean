-- Prove2me | Definitions.hex_9e.hex_0f.Def_ZilberPinkConjecture_Statement
-- name    : ZilberPinkConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:15:06.484317+00:00
-- url     : https://prove2.me/theorems/9e0f47bc-ebd3-5ad5-94ab-c3e369e5c64a
-- title:
--   Zilber-Pink conjecture, combined statement
-- statement:
--   The conjunction of the Zilber-Pink statements for pure and mixed Shimura data and their effective bounds.
-- source:
--   alpo.ge/statements_only, ZilberPinkConjecture.lean:310

import Mathlib
import Definitions.hex_a9.hex_ea.Def_ZilberPinkConjecture_MixedShimuraBounds_EffectiveBound
import Definitions.hex_10.hex_00.Def_ZilberPinkConjecture_MixedShimura_ZilberPink
import Definitions.hex_4d.hex_27.Def_ZilberPinkConjecture_PureShimuraBounds_EffectiveBound
import Definitions.hex_19.hex_64.Def_ZilberPinkConjecture_PureShimura_ZilberPink

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkConjecture

def Statement : Prop :=
  PureShimura.ZilberPink ∧ MixedShimura.ZilberPink ∧ PureShimuraBounds.EffectiveBound ∧ MixedShimuraBounds.EffectiveBound


