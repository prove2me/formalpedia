-- Prove2me | solution 1 for WeilConjectures.Etale.completed_cover_cartesian
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:01.973605+00:00
-- url     : https://prove2.me/submissions/07785ffb-9f37-476f-a477-3f597e0b174d

import Mathlib
import Definitions.hex_4f.hex_f0.Def_WeilConjectures_Etale_PuncturedSectionAlgebra_FormalPuncturedSpectrumBaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.completed_cover_cartesian`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale.PuncturedSectionAlgebra
open scoped TensorProduct

namespace WeilConjectures.Etale

private lemma toSpec_sections_over_base
    {R : Type u} [ringR : CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) : X.toSpecΓ ≫ sectionCoverMap f = f := by
  change X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop) = f
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
    Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

private lemma cartesian_open_baseChange
    {C : Type u} [categoryC : Category.{v} C]
    {V U X Y Xh Uh Vh Yh : C}
    (a : V ⟶ Y) (π : V ⟶ U) (b : Y ⟶ X) (j : U ⟶ X)
    (g : Xh ⟶ X) (r : Uh ⟶ U) (ih : Uh ⟶ Xh)
    (v : Vh ⟶ V) (p : Vh ⟶ Xh) (ph : Vh ⟶ Uh)
    (ah : Vh ⟶ Yh) (y : Yh ⟶ Y) (bh : Yh ⟶ Xh)
    (H : IsPullback a π b j) (Hactual : IsPullback v p (π ≫ j) g)
    (Hopen : IsPullback r ih j g) (Haff : IsPullback y bh b g)
    (eV : ph ≫ r = v ≫ π) (eP : ph ≫ ih = p)
    (eA : ah ≫ y = v ≫ a) (eSquare : ah ≫ bh = ph ≫ ih) :
    IsPullback ah ph bh ih := by
  have Hactual' : IsPullback v (ph ≫ ih) (π ≫ j) g := by rw [eP]; exact Hactual
  have Hleft : IsPullback v ph π r := Hactual'.of_bot eV.symm Hopen
  have Houter := Hleft.paste_horiz H
  have Houter' : IsPullback (ah ≫ y) ph b (ih ≫ g) := by
    rw [eA, ← Hopen.w]
    exact Houter
  exact Houter'.of_right eSquare Haff

/-- The completed cover is a base change of its section scheme -/
theorem _root_.solution
    {R S : Type u} [ringR : CommRing R] [ringS : CommRing S] [algebraRS : Algebra R S]
    {U : (Spec (.of R)).Opens} {Vprime : Scheme.{u}} (π : Vprime ⟶ U.toScheme)
    (H : IsPullback Vprime.toSpecΓ π (sectionCoverMap (π ≫ U.ι)) U.ι)
    (Hsections : IsPushout (CommRingCat.ofHom (sectionRingMap (π ≫ U.ι)))
      (CommRingCat.ofHom (algebraMap R S))
      (pullback.fst (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S))).appTop
      (CommRingCat.ofHom (sectionRingMap
        (pullback.snd (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S)))))) :
    IsPullback (completedCover (S := S) π).toSpecΓ (completedCoverToOpen (S := S) π)
      (sectionCoverMap (pullback.snd (π ≫ U.ι) (formalBaseMorphism (R := R) (S := S))))
      (completedPuncturedOpen (S := S) U).ι := by
  let f := π ≫ U.ι
  let g := formalBaseMorphism (R := R) (S := S)
  have Haff := isPullback_SpecMap_of_isPushout
    (CommRingCat.ofHom (sectionRingMap f)) (CommRingCat.ofHom (algebraMap R S))
    (pullback.fst f g).appTop (CommRingCat.ofHom (sectionRingMap (pullback.snd f g))) Hsections
  exact cartesian_open_baseChange Vprime.toSpecΓ π (sectionCoverMap f) U.ι
    g (g ∣_ U) (completedPuncturedOpen (S := S) U).ι
    (pullback.fst f g) (pullback.snd f g) (completedCoverToOpen (S := S) π)
    (completedCover (S := S) π).toSpecΓ (Spec.map (pullback.fst f g).appTop)
    (sectionCoverMap (pullback.snd f g)) H (IsPullback.of_hasPullback f g)
    (isPullback_morphismRestrict g U) Haff
    (completedCoverToOpen_restrict (S := S) π) (completedCoverToOpen_inclusion (S := S) π)
    (Scheme.toSpecΓ_naturality (pullback.fst f g)).symm
    ((toSpec_sections_over_base (pullback.snd f g)).trans
      (completedCoverToOpen_inclusion (S := S) π).symm)

end WeilConjectures.Etale
end

end
