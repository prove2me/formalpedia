-- Prove2me | Definitions.hex_a6.hex_4e.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Semistable_IsSemistable
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_Semistable_IsSemistable
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:35.466104+00:00
-- url     : https://prove2.me/theorems/a64eca43-3517-585d-923c-4b534800a8f0
-- title:
--   Semistable smooth model
-- statement:
--   A predicate on a smooth model over a base ring that holds when its structure map is surjective and, for each positive $n$, there is a locally quasi-finite endomorphism compatible with multiplication by $n$ on the generic fibre.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:270

import Mathlib
import Definitions.hex_dd.hex_fd.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_Neron_SmoothModel

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights.Semistable
open CategoryTheory AlgebraicGeometry MonObj NumberField Neron

def IsSemistable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety L} (𝒩 : SmoothModel A R) :
    Prop := Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.generic ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.generic


