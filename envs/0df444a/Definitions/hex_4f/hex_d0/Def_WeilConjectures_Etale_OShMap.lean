-- Prove2me | Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
-- name    : WeilConjectures_Etale_OShMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:46.12027+00:00
-- url     : https://prove2.me/theorems/4fd0f41e-eb59-5e37-b877-a731efa1478a
-- title:
--   Functoriality of the strict henselization along a morphism
-- statement:
--   - `sig s V`: for an affine étale neighbourhood $V$ of $s$, the map $\operatorname{Spec}\mathcal O^{sh}_s\to V$; compatible with maps of neighbourhoods.
--   - For $g:X'\to X$ and a geometric point $s'$ of $X'$: `bcN g s'` sends neighbourhoods of $g\circ s'$ to neighbourhoods of $s'$ by base change, with projections `bcFst`; `rho g s'`: the induced ring map $\mathcal O^{sh}_{g s'}\to\mathcal O^{sh}_{s'}$ and `psi g s'` $=\operatorname{Spec}$ of it, compatible with the maps to $X'$ and $X$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 33.1 (tag 04HX): the stalk of the structure sheaf at a geometric point is the strict henselization, a colimit over étale neighbourhoods, p. 45. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Functoriality of the strict henselization along a morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Sig

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- The map from the spectrum of the strict henselization to an affine étale neighbourhood. -/
def sig (V : Nbhd s) [IsAffine V.1.left] : Spec (OSh s) ⟶ V.1.left :=
  Spec.map (colimit.ι (shDiagram s) (op V)) ≫ V.1.left.isoSpec.inv

lemma cD_π_app (j : I₀ s) :
    (cD s).π.app j = @sig _ _ _ _ s ((J₀ s).obj j) ((incl s).obj j).2 := by
  change (shCone s).π.app ((incl s).obj j) ≫ 𝟙 _ = _
  rw [Category.comp_id, specCone_π_app]
  rfl

lemma spec_isoSpec_comp {R : CommRingCat.{u}} {T V : Scheme.{u}} [IsAffine T] [IsAffine V]
    (φ : Γ(T, ⊤) ⟶ R) (f : T ⟶ V) :
    (Spec.map φ ≫ T.isoSpec.inv) ≫ f = Spec.map (f.appTop ≫ φ) ≫ V.isoSpec.inv := by
  rw [Spec.map_comp, Category.assoc, Category.assoc, Scheme.isoSpec_inv_naturality]

lemma sig_comp (V W : Nbhd s) [IsAffine V.1.left] [IsAffine W.1.left] (a : W ⟶ V) :
    sig s W ≫ a.1.left = sig s V :=
  (spec_isoSpec_comp _ _).trans
    (congrArg (fun t ↦ Spec.map t ≫ V.1.left.isoSpec.inv) (colimit.w (shDiagram s) a.op))

end Sig

variable {X X' : Scheme.{u}} (g : X' ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

/-- Base change of étale neighbourhoods of `g ∘ s'` to neighbourhoods of `s'`. -/
def bcN : Nbhd (s' ≫ g) ⥤ Nbhd s' where
  obj V := ⟨(smallEtaleBaseChange g).obj V.1, fiberCompEquiv g s' V.1 V.2⟩
  map {V W} f := ⟨(smallEtaleBaseChange g).map f.1, by
    have h := NatTrans.naturality_apply (fiberCompIso g s').hom f.1 V.2
    change fiberCompEquiv g s' W.1 ((Scheme.pointSmallEtale (s' ≫ g)).fiber.map f.1 V.2) =
      (Scheme.pointSmallEtale s').fiber.map ((smallEtaleBaseChange g).map f.1)
        (fiberCompEquiv g s' V.1 V.2) at h
    rw [f.2] at h
    exact h.symm⟩
  map_id V := Subtype.ext ((smallEtaleBaseChange g).map_id V.1)
  map_comp f f' := Subtype.ext ((smallEtaleBaseChange g).map_comp f.1 f'.1)

/-- The projection from a base-changed neighbourhood. -/
abbrev bcFst (V : Nbhd (s' ≫ g)) : ((bcN g s').obj V).1.left ⟶ V.1.left :=
  pullback.fst V.1.hom g

lemma bcFst_naturality {V W : Nbhd (s' ≫ g)} (f : W ⟶ V) :
    ((bcN g s').map f).1.left ≫ bcFst g s' V = bcFst g s' W ≫ f.1.left :=
  ProLim.bc_map_fst _ _

/-- The ring map between strict henselizations induced by `g`. -/
def rho : OSh (s' ≫ g) ⟶ OSh s' :=
  colimit.desc (shDiagram (s' ≫ g))
    { pt := OSh s'
      ι :=
        { app V := (bcFst g s' V.unop).appTop ≫
            colimit.ι (shDiagram s') (op ((bcN g s').obj V.unop))
          naturality {V W} a := by
            change a.unop.1.left.appTop ≫ (bcFst g s' W.unop).appTop ≫ _ =
              ((bcFst g s' V.unop).appTop ≫ _) ≫ 𝟙 _
            rw [Category.comp_id, ← Category.assoc, ← Scheme.Hom.comp_appTop,
              ← bcFst_naturality, Scheme.Hom.comp_appTop, Category.assoc]
            congr 1
            exact colimit.w (shDiagram s') ((bcN g s').map a.unop).op } }

lemma ι_rho (V : Nbhd (s' ≫ g)) :
    colimit.ι (shDiagram (s' ≫ g)) (op V) ≫ rho g s' =
      (bcFst g s' V).appTop ≫ colimit.ι (shDiagram s') (op ((bcN g s').obj V)) :=
  colimit.ι_desc _ _

/-- The morphism of spectra of strict henselizations induced by `g`. -/
def psi : Spec (OSh s') ⟶ Spec (OSh (s' ≫ g)) := Spec.map (rho g s')

lemma psi_sig (V : Nbhd (s' ≫ g)) [IsAffine V.1.left] (k : Nbhd s') [IsAffine k.1.left]
    (b : k ⟶ (bcN g s').obj V) :
    psi g s' ≫ sig (s' ≫ g) V = sig s' k ≫ b.1.left ≫ bcFst g s' V := by
  rw [sig, sig, spec_isoSpec_comp, psi, ← Category.assoc, ← Spec.map_comp, ι_rho,
    Scheme.Hom.comp_appTop, Category.assoc]
  congr 3
  exact (colimit.w (shDiagram s') b.op).symm

lemma exists_I₀_hom (N : Nbhd s') : ∃ k : I₀ s', Nonempty ((J₀ s').obj k ⟶ N) := by
  obtain ⟨f⟩ : Nonempty (CostructuredArrow (J₀ s') N) := IsConnected.is_nonempty
  exact ⟨f.left, ⟨f.hom⟩⟩

lemma psi_tc : psi g s' ≫ tc (s' ≫ g) = tc s' ≫ g := by
  let j := i₀ (s' ≫ g)
  have : IsAffine ((J₀ (s' ≫ g)).obj j).1.left := ((incl (s' ≫ g)).obj j).2
  obtain ⟨k, ⟨b⟩⟩ := exists_I₀_hom s' ((bcN g s').obj ((J₀ (s' ≫ g)).obj j))
  have : IsAffine ((J₀ s').obj k).1.left := ((incl s').obj k).2
  have h1 : tc (s' ≫ g) = sig (s' ≫ g) ((J₀ (s' ≫ g)).obj j) ≫ ((D₀ (s' ≫ g)).obj j).hom := by
    rw [tc, cD_π_app]
  have h2 := htc s' k
  rw [cD_π_app] at h2
  rw [h1, ← Category.assoc, psi_sig g s' _ _ b, ← h2, Category.assoc, Category.assoc,
    Category.assoc]
  congr 1
  have hw : b.1.left ≫ ((bcN g s').obj ((J₀ (s' ≫ g)).obj j)).1.hom = ((D₀ s').obj k).hom :=
    MorphismProperty.Over.w b.1
  rw [← hw, Category.assoc]
  congr 1
  exact pullback.condition

end WeilConjectures.Etale.ShStalk


