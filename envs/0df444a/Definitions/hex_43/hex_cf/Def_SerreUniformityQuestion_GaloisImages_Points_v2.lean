-- Prove2me | Definitions.hex_43.hex_cf.Def_SerreUniformityQuestion_GaloisImages_Points_v2
-- name    : SerreUniformityQuestion_GaloisImages_Points_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:47.733507+00:00
-- url     : https://prove2.me/theorems/43cfae10-d091-50fb-a731-ed6512254258
-- title:
--   Points on a Weierstrass curve over the algebraic closure
-- statement:
--   The type of affine points of a Weierstrass curve after base change to the algebraic closure of its field.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:19

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SerreUniformityQuestion
section
open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups
namespace GaloisImages
variable {F : Type} [Field F]

abbrev Points (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point


