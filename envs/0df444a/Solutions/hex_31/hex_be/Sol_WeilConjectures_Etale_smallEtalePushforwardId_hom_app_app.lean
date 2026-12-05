-- Prove2me | solution 1 for WeilConjectures.Etale.smallEtalePushforwardId_hom_app_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:59:23.985999+00:00
-- url     : https://prove2.me/submissions/6f30de71-bfc0-44c9-9401-21de8901d3e3

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.smallEtalePushforwardId_hom_app_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale

open private smallEtaleBaseChangeIdIso in FiniteFields.Etale.smallEtalePushforwardId
open private smallEtaleBaseChangeCompIso in FiniteFields.Etale.smallEtalePushforwardComp

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

/-- Sections of the identification of the pushforward along the identity -/
theorem _root_.solution (X : Scheme.{u}) (G : SmallEtaleAbelianSheaf X)
    (V : X.Etale) :
    ((smallEtalePushforwardId X).hom.app G).hom.app (op V) =
      G.obj.map (MorphismProperty.Over.homMk (pullback.lift (𝟙 V.left) V.hom (by simp))
        (pullback.lift_snd _ _ _) trivial : V ⟶ (smallEtaleBaseChange (𝟙 X)).obj V).op := by
  let ψ : V ⟶ (smallEtaleBaseChange (𝟙 X)).obj V :=
    MorphismProperty.Over.homMk (pullback.lift (𝟙 V.left) V.hom (by simp))
      (pullback.lift_snd _ _ _) trivial
  have h : ψ ≫ (smallEtaleBaseChangeIdIso X).hom.app V = 𝟙 V := by
    let : (Scheme.Etale.forget X).Full := (Scheme.Etale.forgetFullyFaithful X).full
    let : (Scheme.Etale.forget X).Faithful := (Scheme.Etale.forgetFullyFaithful X).faithful
    apply (Scheme.Etale.forget X).map_injective
    ext
    simp [ψ, smallEtaleBaseChangeIdIso, Functor.fullyFaithfulCancelRight_hom_app, Over.pullbackId,
      conjugateEquiv_apply_app]
    refine Eq.trans (congrArg (Over.Hom.left ((Scheme.Etale.forget X).map ψ) ≫ ·) ?_)
      (pullback.lift_fst _ _ _)
    exact (Category.id_comp (𝟙 (pullback V.hom (𝟙 X)) ≫ pullback.fst V.hom (𝟙 X))).trans
      (Category.id_comp (pullback.fst V.hom (𝟙 X)))
  have hψ : ψ = (smallEtaleBaseChangeIdIso X).inv.app V := by
    rw [← Category.comp_id ψ, ← (smallEtaleBaseChangeIdIso X).hom_inv_id_app V, ← Category.assoc,
      h, Category.id_comp]
  change _ = G.obj.map ψ.op
  rw [hψ]
  simp [smallEtalePushforwardId]

end WeilConjectures.Etale
end

end
