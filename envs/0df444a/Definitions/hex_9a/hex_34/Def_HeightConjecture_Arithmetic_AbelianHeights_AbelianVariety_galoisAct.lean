-- Prove2me | Definitions.hex_9a.hex_34.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_galoisAct
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_galoisAct
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:25.843658+00:00
-- url     : https://prove2.me/theorems/9a345f1f-02a5-55d8-848d-898097561e18
-- title:
--   Galois action on geometric points
-- statement:
--   The additive group homomorphism on geometric points induced by a Galois automorphism of the algebraic closure of $\mathbb{Q}$ fixing $K$.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:112

import Mathlib
import Definitions.hex_8f.hex_8f.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_geometricPoints
import Definitions.hex_e0.hex_58.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_pointsMap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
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


