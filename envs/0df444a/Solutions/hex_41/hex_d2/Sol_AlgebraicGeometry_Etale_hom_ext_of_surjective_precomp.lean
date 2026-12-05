-- Prove2me | solution 1 for AlgebraicGeometry.Etale.hom_ext_of_surjective_precomp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:44.042322+00:00
-- url     : https://prove2.me/submissions/48e2198f-b43c-47ab-bd8a-a23865e544e3

import Mathlib
import Theorems.hex_c3.hex_9d.Thm_AlgebraicGeometry_Etale_sections_eq_of_surjective_precomp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Etale.hom_ext_of_surjective_precomp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

/-- Morphisms into an étale scheme agreeing after a surjection are equal -/
theorem _root_.solution
    {T0 T X S : AlgebraicGeometry.Scheme.{u}} (i : T0 ⟶ T)
    [AlgebraicGeometry.Surjective i]
    (f : X ⟶ S) [AlgebraicGeometry.Etale f] (g : T ⟶ S)
    (a b : T ⟶ X) (ha : a ≫ f = g) (hb : b ≫ f = g)
    (heq : i ≫ a = i ≫ b) : a = b := by
  let sigma : T ⟶ pullback f g := pullback.lift a (𝟙 T) (by
    rw [ha, CategoryTheory.Category.id_comp])
  let tau : T ⟶ pullback f g := pullback.lift b (𝟙 T) (by
    rw [hb, CategoryTheory.Category.id_comp])
  have hPre : i ≫ sigma = i ≫ tau := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, sigma, tau, pullback.lift_fst] using heq
    · simp only [Category.assoc, sigma, tau, pullback.lift_snd]
  have hSections : sigma = tau :=
    AlgebraicGeometry.Etale.sections_eq_of_surjective_precomp i (pullback.snd f g)
      sigma tau (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) hPre
  have hProjected := congrArg (fun k : T ⟶ pullback f g => k ≫ pullback.fst f g) hSections
  simpa only [sigma, tau, pullback.lift_fst] using hProjected
end

end
