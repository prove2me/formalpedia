-- Prove2me | Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointPermutation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:56:23.504094+00:00
-- url     : https://prove2.me/theorems/16eb5a9b-4c25-5ebe-9861-19f7a4a666e7
-- title:
--   Permutation of $K$-points by a semilinear automorphism
-- statement:
--   For $g:Z\to\operatorname{Spec}K$ and automorphisms $f$ of $Z$, $\beta$ of $\operatorname{Spec}K$ with $f$ over $\beta$: `finitePointPermutation g f β hf` sends a $K$-point $t$ to $\beta^{-1}\circ t\circ f$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Permutation of $K$-points by a semilinear automorphism -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {Z : Scheme.{0}} (g : Z ⟶ Spec (.of K))
  (f : Z ≅ Z) (β : Spec (.of K) ≅ Spec (.of K)) (hf : f.hom ≫ g = g ≫ β.hom)

include hf in
theorem semilinear_inverse_base : f.inv ≫ g = g ≫ β.inv := by
  apply (cancel_epi f.hom).1
  simp only [← Category.assoc, f.hom_inv_id, Category.id_comp]
  rw [hf, Category.assoc, β.hom_inv_id, Category.comp_id]

/-- The permutation of `K`-points induced by a semilinear automorphism. -/
def finitePointPermutation : FibPt g (𝟙 (Spec (.of K))) ≃ FibPt g (𝟙 (Spec (.of K))) where
  toFun t := ⟨β.inv ≫ (t.val ≫ f.hom), by
    rw [Category.assoc, Category.assoc, hf, ← Category.assoc t.val, t.property,
      Category.id_comp, β.inv_hom_id]⟩
  invFun t := ⟨β.hom ≫ (t.val ≫ f.inv), by
    rw [Category.assoc, Category.assoc, semilinear_inverse_base g f β hf,
      ← Category.assoc t.val, t.property, Category.id_comp, β.hom_inv_id]⟩
  left_inv t := by
    apply Subtype.ext
    simp only [Category.assoc, f.hom_inv_id, Category.comp_id,
      ← Category.assoc β.hom β.inv, β.hom_inv_id, Category.id_comp]
  right_inv t := by
    apply Subtype.ext
    simp only [Category.assoc, f.inv_hom_id, Category.comp_id,
      ← Category.assoc β.inv β.hom, β.inv_hom_id, Category.id_comp]
end WeilConjectures.CurveTrace


