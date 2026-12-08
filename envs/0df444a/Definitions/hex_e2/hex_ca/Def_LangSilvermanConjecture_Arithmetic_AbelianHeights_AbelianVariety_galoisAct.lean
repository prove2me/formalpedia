-- Prove2me | Definitions.hex_e2.hex_ca.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_galoisAct
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_galoisAct
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:20.894846+00:00
-- url     : https://prove2.me/theorems/e2caabd0-88cd-594f-8e6b-ce9509f5a1c9
-- title:
--   Galois action on geometric points
-- statement:
--   The additive group homomorphism on geometric points induced by a Galois automorphism of the algebraic closure of $\mathbb{Q}$ fixing $K$.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:165

import Mathlib
import Definitions.hex_77.hex_17.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_geometricPoints
import Definitions.hex_8e.hex_c3.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_pointsMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]
section NumberField
variable {K : IntermediateField ℚ (AlgebraicClosure ℚ)}

def galoisAct (A : AbelianVariety K) (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (hγ : ∀ x : K, γ x = x) : A.geometricPoints →+ A.geometricPoints :=
  A.pointsMap (γ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) (RingHom.ext hγ)


