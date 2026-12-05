-- Prove2me | Definitions.hex_f9.hex_2f.Def_WeilConjectures_CurveTrace_PerfectFinitePointMixedPermutation
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointMixedPermutation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:23.069314+00:00
-- url     : https://prove2.me/theorems/f92ff71a-87a2-53a5-b358-584470729b6b
-- title:
--   Point permutations of composites
-- statement:
--   For semilinear automorphisms $f$, $d$ of $Z$ over $\beta$, $\gamma$: $d\circ f$ is semilinear over $\gamma\circ\beta$, and the point permutation of $d\circ f^r$ is that of $d$ after the $r$-th iterate of that of $f$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_17.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutationPowers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Point permutations of composites -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {Z : Scheme.{0}} (g : Z ⟶ Spec (.of K))
  (f d : Aut Z) (β γ : Aut (Spec (.of K)))
  (hf : f.hom ≫ g = g ≫ β.hom) (hd : d.hom ≫ g = g ≫ γ.hom)

include hf hd in
theorem semilinear_mul_base : (d * f).hom ≫ g = g ≫ (γ * β).hom := by
  change (f.hom ≫ d.hom) ≫ g = g ≫ (β.hom ≫ γ.hom)
  rw [Category.assoc, hd, ← Category.assoc f.hom, hf, Category.assoc]

theorem finitePointPermutation_mul_apply (t : FibPt g (𝟙 (Spec (.of K)))) :
    finitePointPermutation g (d * f) (γ * β) (semilinear_mul_base g f d β γ hf hd) t =
      finitePointPermutation g d γ hd (finitePointPermutation g f β hf t) := by
  apply Subtype.ext
  change (γ * β).inv ≫ (t.val ≫ (d * f).hom) =
    γ.inv ≫ ((β.inv ≫ (t.val ≫ f.hom)) ≫ d.hom)
  simp only [Aut.Aut_mul_def, Iso.trans_inv, Iso.trans_hom, Category.assoc]

theorem finitePointPermutation_mul_pow_apply (r : ℕ) (t : FibPt g (𝟙 (Spec (.of K)))) :
    finitePointPermutation g (d * f ^ r) (γ * β ^ r)
      (semilinear_mul_base g (f ^ r) d (β ^ r) γ (semilinear_power_base g f β hf r) hd) t =
    finitePointPermutation g d γ hd ((finitePointPermutation g f β hf : _ → _)^[r] t) := by
  exact (finitePointPermutation_mul_apply g (f ^ r) d (β ^ r) γ
    (semilinear_power_base g f β hf r) hd t).trans
      (congrArg (finitePointPermutation g d γ hd)
        (finitePointPermutation_pow_apply g f β hf r t))
end WeilConjectures.CurveTrace


