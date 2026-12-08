-- Prove2me | Definitions.hex_92.hex_f2.Def_SharpMordellConjecture_Statement
-- name    : SharpMordellConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:10:33.113994+00:00
-- url     : https://prove2.me/theorems/92f2fa41-3d45-5f92-a796-3536d3845d1f
-- title:
--   Sharp Mordell conjecture statement
-- statement:
--   A conjunction of all the explicit inequalities, comparisons, Ackermann bounds, and family and ring statements in this formalization.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:782

import Mathlib
import Definitions.hex_dd.hex_6a.Def_SharpMordellConjecture_AckermannBounds
import Definitions.hex_96.hex_7e.Def_SharpMordellConjecture_AuxiliaryInequalities
import Definitions.hex_d0.hex_8b.Def_SharpMordellConjecture_Comparisons
import Definitions.hex_9e.hex_0d.Def_SharpMordellConjecture_ExplicitConstantsForm
import Definitions.hex_47.hex_25.Def_SharpMordellConjecture_ExplicitInequalities
import Definitions.hex_f5.hex_8d.Def_SharpMordellConjecture_Families
import Definitions.hex_dd.hex_7e.Def_SharpMordellConjecture_Rings
import Definitions.hex_13.hex_fd.Def_SharpMordellConjecture_SharpInequality

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def Statement : Prop :=
  ExplicitInequalities ∧ SharpInequality ∧ Comparisons ∧ ExplicitConstantsForm ∧ AckermannBounds ∧ AuxiliaryInequalities ∧ Families ∧ Rings


