-- Prove2me | Definitions.hex_74.hex_17.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutationPowers
-- name    : WeilConjectures_CurveTrace_PerfectFinitePointPermutationPowers
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:05:57.49884+00:00
-- url     : https://prove2.me/theorems/74174a2c-a5a6-5936-be86-87faad57b503
-- title:
--   Point permutations of powers
-- statement:
--   Powers of a semilinear automorphism are semilinear, and the point permutation of $f^r$ is the $r$-th iterate of that of $f$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_16.hex_eb.Def_WeilConjectures_CurveTrace_PerfectFinitePointPermutation
import Definitions.hex_93.hex_f4.Def_WeilConjectures_CurveTrace_PerfectHomotopySquarePowers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Point permutations of powers -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {Z : Scheme.{0}} (g : Z ⟶ Spec (.of K))
  (f : Aut Z) (β : Aut (Spec (.of K))) (hf : f.hom ≫ g = g ≫ β.hom)

include hf in
theorem semilinear_power_base (r : ℕ) : (f ^ r).hom ≫ g = g ≫ (β ^ r).hom := by
  have hF : (f ^ r).hom = (End.of f.hom) ^ r := (Aut.toEnd Z).map_pow f r
  have hB : (β ^ r).hom = (End.of β.hom) ^ r := (Aut.toEnd (Spec (.of K))).map_pow β r
  rw [hF, hB]
  exact end_square_pow g (End.of f.hom) (End.of β.hom) hf r

theorem finitePointPermutation_pow_apply (r : ℕ) (t : FibPt g (𝟙 (Spec (.of K)))) :
    finitePointPermutation g (f ^ r) (β ^ r) (semilinear_power_base g f β hf r) t =
      ((finitePointPermutation g f β hf : FibPt g (𝟙 (Spec (.of K))) → _)^[r]) t := by
  induction r generalizing t with
  | zero =>
    apply Subtype.ext
    change (𝟙 _ : Spec (.of K) ⟶ _) ≫ (t.val ≫ 𝟙 Z) = t.val
    simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ← ih (finitePointPermutation g f β hf t)]
    apply Subtype.ext
    change (β ^ (r + 1)).inv ≫ (t.val ≫ (f ^ (r + 1)).hom) =
      (β ^ r).inv ≫ ((β.inv ≫ (t.val ≫ f.hom)) ≫ (f ^ r).hom)
    simp only [pow_succ, Aut.Aut_mul_def, Iso.trans_inv, Iso.trans_hom, Category.assoc]
end WeilConjectures.CurveTrace


