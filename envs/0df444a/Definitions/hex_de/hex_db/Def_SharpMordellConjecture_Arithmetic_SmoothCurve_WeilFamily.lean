-- Prove2me | Definitions.hex_de.hex_db.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_WeilFamily
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_WeilFamily
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:39.410579+00:00
-- url     : https://prove2.me/theorems/dedbf959-41a8-54a5-933a-0f35c29f38d6
-- title:
--   Family with a presentation
-- statement:
--   A structure extending a pointed family with two tuples of functions, a positive exponent, and ampleness and presentation conditions.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:686

import Mathlib
import Definitions.hex_fe.hex_ba.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsAmple
import Definitions.hex_cc.hex_de.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPresentation
import Definitions.hex_9a.hex_bd.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_log

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open Module NumberField

structure WeilFamily : Type 1 extends PointedFamily where
  ν : ℕ
  ν' : ℕ
  s : Fin ν → X.functionField
  r : Fin ν' → X.functionField
  k : ℕ
  ample : IsAmple π toPointedFamily.log
  pos : 0 < k
  presentation : IsPresentation toPointedFamily.log s r k


