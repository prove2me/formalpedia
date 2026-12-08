-- Prove2me | Definitions.hex_32.hex_7f.Def_TorsionConjecture_Statement
-- name    : TorsionConjecture_Statement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:56:35.298208+00:00
-- url     : https://prove2.me/theorems/327f2934-e51e-53cd-a722-dfc010be7dd1
-- title:
--   Torsion conjecture statement
-- statement:
--   The conjunction of the uniform torsion bound and the CM field properties.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:85

import Mathlib
import Definitions.hex_5c.hex_a4.Def_TorsionConjecture_Torsion
import Definitions.hex_be.hex_9d.Def_TorsionConjecture_TorsionPoints_CMFieldProperties

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture

def Statement : Prop :=
  Torsion ∧ TorsionPoints.CMFieldProperties


