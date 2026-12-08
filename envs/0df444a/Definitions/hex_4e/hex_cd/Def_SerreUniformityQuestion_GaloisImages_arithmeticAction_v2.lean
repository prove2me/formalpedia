-- Prove2me | Definitions.hex_4e.hex_cd.Def_SerreUniformityQuestion_GaloisImages_arithmeticAction_v2
-- name    : SerreUniformityQuestion_GaloisImages_arithmeticAction_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:01.599489+00:00
-- url     : https://prove2.me/theorems/4ecd10d9-6c90-5d42-9dfb-01024a9ee0e2
-- title:
--   Galois action on curve points
-- statement:
--   The group homomorphism on points of a Weierstrass curve induced by a field automorphism of the algebraic closure.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:21

import Mathlib
import Definitions.hex_43.hex_cf.Def_SerreUniformityQuestion_GaloisImages_Points_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SerreUniformityQuestion
section
open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups
namespace GaloisImages
variable {F : Type} [Field F]

noncomputable def arithmeticAction (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    Points W →+ Points W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)


