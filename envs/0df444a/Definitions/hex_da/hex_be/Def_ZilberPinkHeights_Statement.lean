-- Prove2me | Definitions.hex_da.hex_be.Def_ZilberPinkHeights_Statement
-- name    : ZilberPinkHeights_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:17:01.134499+00:00
-- url     : https://prove2.me/theorems/dabe1cb5-1a24-5948-950f-c1f1b818f09c
-- title:
--   Zilber-Pink heights statement
-- statement:
--   The conjunction of the pure model-heights statement, the any-model bounds statement, and the mixed heights statement.
-- source:
--   alpo.ge/statements_only, ZilberPinkHeights.lean:392

import Mathlib
import Definitions.hex_08.hex_dd.Def_ZilberPinkHeights_MixedShimuraBounds_Models_Heights
import Definitions.hex_57.hex_49.Def_ZilberPinkHeights_PureShimuraBounds_AnyModelBounds
import Definitions.hex_2e.hex_0c.Def_ZilberPinkHeights_PureShimuraBounds_ModelHeights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ZilberPinkHeights

def Statement : Prop :=
  PureShimuraBounds.ModelHeights ∧ PureShimuraBounds.AnyModelBounds ∧ MixedShimuraBounds.Models.Heights


