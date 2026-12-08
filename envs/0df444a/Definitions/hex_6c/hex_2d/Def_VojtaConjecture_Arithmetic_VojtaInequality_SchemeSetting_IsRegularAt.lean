-- Prove2me | Definitions.hex_6c.hex_2d.Def_VojtaConjecture_Arithmetic_VojtaInequality_SchemeSetting_IsRegularAt
-- name    : VojtaConjecture_Arithmetic_VojtaInequality_SchemeSetting_IsRegularAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:14.248949+00:00
-- url     : https://prove2.me/theorems/6c2d683e-62c3-5492-8672-686f3ed6485c
-- title:
--   Regular function at a point
-- statement:
--   A predicate saying a rational function $y$ on an integral scheme lies in the image of the local ring at $x$.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:54

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
universe u
namespace Arithmetic.VojtaInequality.SchemeSetting
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Module MvPolynomial

def IsRegularAt {X : Scheme.{u}} [IsIntegral X] (x : X) (y : X.functionField) : Prop :=
  y ∈ Set.range (algebraMap (X.presheaf.stalk x) X.functionField)


