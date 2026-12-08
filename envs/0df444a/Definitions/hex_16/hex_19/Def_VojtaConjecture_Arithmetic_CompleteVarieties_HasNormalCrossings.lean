-- Prove2me | Definitions.hex_16.hex_19.Def_VojtaConjecture_Arithmetic_CompleteVarieties_HasNormalCrossings
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_HasNormalCrossings
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:51.011365+00:00
-- url     : https://prove2.me/theorems/16192517-26b4-5e83-9dcc-30957a3fdf81
-- title:
--   Normal crossings element
-- statement:
--   A predicate saying an element of a local ring becomes, after a suitable flat formally smooth extension, a unit times a product of part of a system of parameters.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:93

import Mathlib
import Definitions.hex_b4.hex_85.Def_VojtaConjecture_Arithmetic_CompleteVarieties_IsPartOfParameters

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter

def HasNormalCrossings {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), IsPartOfParameters z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)


