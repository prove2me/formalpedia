-- Prove2me | Definitions.hex_82.hex_0d.Def_TorsionConjecture_TorsionPoints_GeometricPoint_v2
-- name    : TorsionConjecture_TorsionPoints_GeometricPoint_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:13.909355+00:00
-- url     : https://prove2.me/theorems/820d1390-621d-5dd2-baea-e35facf15e15
-- title:
--   Geometric points of an abelian variety
-- statement:
--   The type of points of an abelian variety over $K$ with values in the algebraic closure.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:59

import Mathlib
import Definitions.hex_bf.hex_b6.Def_TorsionConjecture_AbelianSetting_AbelianVariety_Point_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
noncomputable section
namespace TorsionPoints
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Common.AbelianSetting.Ground} (X : ℕ) (A B : AbelianVariety K)

abbrev GeometricPoint : Type := A.Point (algebraMap K Common.AbelianSetting.Algebraic)


