-- Prove2me | Definitions.hex_d1.hex_f9.Def_WeilConjectures_P1Proper_OShLocal
-- name    : WeilConjectures_P1Proper_OShLocal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:20.891212+00:00
-- url     : https://prove2.me/theorems/d1f90794-b19a-5e2b-89f8-ccf5a444196a
-- title:
--   The strict henselization along an étale morphism
-- statement:
--   For $g:X'\to X$ étale and a geometric point $\bar s'$ of $X'$, the file introduces `compN` (étale neighbourhoods of $\bar s'$ composed with $g$), `rhoInv`, `backN`, `diagN`, proves that the comparison map $\rho:O^{sh}_{g\circ\bar s'}\to O^{sh}_{\bar s'}$ is an isomorphism (instance `isIso_rho`, `oshIsoOfEtale`), introduces `oshCongr` (equal points have isomorphic strict henselizations), and for an affine open $U$ through which $\bar s$ factors, `sOpen`, `sAffine`, `affineOpenι` and `oshIsoAffineOpen`: $O^{sh}_{\bar s}\cong O^{sh}$ of the point of $\operatorname{Spec}\Gamma(S,U)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS) and Lemma 33.1 (tag 04HX), p. 45. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1), p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4f.hex_d0.Def_WeilConjectures_Etale_OShMap
import Definitions.hex_e9.hex_b7.Def_WeilConjectures_P1Proper_StrictDescentProper

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The strict henselization along an étale morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.P1Proper.OShLocal

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section Etale

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [AlgebraicGeometry.Etale g] {Ω : Type u} [Field Ω]
  [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ X')

/-- Étale neighbourhoods of `s'` composed with `g`. -/
def compN : Nbhd s' ⥤ Nbhd (s' ≫ g) where
  obj N := ⟨Scheme.Etale.mk (N.1.hom ≫ g), Over.homMk N.2.left (by
    change N.2.left ≫ N.1.hom ≫ g = s' ≫ g
    rw [← Category.assoc]
    congr 1
    exact Over.w N.2)⟩
  map {N M} a := ⟨MorphismProperty.Over.homMk a.1.left (by
    change a.1.left ≫ M.1.hom ≫ g = N.1.hom ≫ g
    rw [← Category.assoc, MorphismProperty.Over.w a.1]), by
    refine Over.OverMorphism.ext ?_
    change N.2.left ≫ a.1.left = M.2.left
    exact congrArg (fun t ↦ CommaMorphism.left t) a.2⟩
  map_id N := rfl
  map_comp a b := rfl

/-- The inverse of the comparison map of strict henselizations. -/
def rhoInv : OSh s' ⟶ OSh (s' ≫ g) :=
  colimit.desc (shDiagram s')
    { pt := OSh (s' ≫ g)
      ι :=
        { app N := colimit.ι (shDiagram (s' ≫ g)) (op ((compN g s').obj N.unop))
          naturality {N M} a := by
            exact (colimit.w (shDiagram (s' ≫ g)) ((compN g s').map a.unop).op).trans
              (Category.comp_id _).symm } }

lemma ι_rhoInv (N : Nbhd s') :
    colimit.ι (shDiagram s') (op N) ≫ rhoInv g s' =
      colimit.ι (shDiagram (s' ≫ g)) (op ((compN g s').obj N)) :=
  colimit.ι_desc _ _

/-- The comparison morphism of neighbourhoods back to `V`. -/
def backN (V : Nbhd (s' ≫ g)) : (compN g s').obj ((bcN g s').obj V) ⟶ V :=
  ⟨MorphismProperty.Over.homMk (pullback.fst V.1.hom g) pullback.condition, by
    refine Over.OverMorphism.ext ?_
    change pullback.lift V.2.left s' _ ≫ pullback.fst V.1.hom g = V.2.left
    exact pullback.lift_fst _ _ _⟩

/-- The diagonal morphism of neighbourhoods. -/
def diagN (N : Nbhd s') : N ⟶ (bcN g s').obj ((compN g s').obj N) :=
  ⟨MorphismProperty.Over.homMk (pullback.lift (𝟙 N.1.left) N.1.hom (by rw [Category.id_comp]; rfl))
    (pullback.lift_snd _ _ _), by
    refine Over.OverMorphism.ext ?_
    change N.2.left ≫ pullback.lift (𝟙 N.1.left) N.1.hom _ = pullback.lift N.2.left s' _
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
      exact Category.comp_id _
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact Over.w N.2⟩

lemma diagN_left_bcFst (N : Nbhd s') :
    (diagN g s' N).1.left ≫ bcFst g s' ((compN g s').obj N) = 𝟙 N.1.left :=
  pullback.lift_fst _ _ _

lemma rho_rhoInv : rho g s' ≫ rhoInv g s' = 𝟙 _ := by
  refine colimit.hom_ext fun V ↦ ?_
  rw [← Category.assoc, ι_rho, Category.assoc, ι_rhoInv, Category.comp_id]
  exact colimit.w (shDiagram (s' ≫ g)) (backN g s' V.unop).op

lemma rhoInv_rho : rhoInv g s' ≫ rho g s' = 𝟙 _ := by
  refine colimit.hom_ext fun N ↦ ?_
  rw [← Category.assoc, ι_rhoInv, ι_rho, Category.comp_id]
  have hw := colimit.w (shDiagram s') (diagN g s' N.unop).op
  rw [← hw]
  change (bcFst g s' _).appTop ≫ (diagN g s' N.unop).1.left.appTop ≫ _ = _
  rw [← Category.assoc, ← Scheme.Hom.comp_appTop, diagN_left_bcFst, Scheme.Hom.id_appTop]
  exact Category.id_comp _

/-- The comparison map along an étale morphism is an isomorphism. Registered as an instance. -/
instance isIso_rho : IsIso (rho g s') := ⟨⟨rhoInv g s', rho_rhoInv g s', rhoInv_rho g s'⟩⟩

/-- `O^sh` at `s' ≫ g` is isomorphic to `O^sh` at `s'`. -/
def oshIsoOfEtale : OSh (s' ≫ g) ≅ OSh s' := asIso (rho g s')

end Etale

/-- Strict henselizations at equal points are isomorphic. -/
def oshCongr {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s₁ s₂ : Spec (.of Ω) ⟶ S}
    (h : s₁ = s₂) : OSh s₁ ≅ OSh s₂ :=
  eqToIso (congrArg (fun t ↦ OSh t) h)

section Open

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
  (U : S.Opens) (hs : Set.range s.base ⊆ U)

/-- The point factored through the open `U`. -/
def sOpen : Spec (.of Ω) ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι s (by rw [Scheme.Opens.range_ι]; exact hs)

lemma sOpen_ι : sOpen s U hs ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _

variable {U} (hU : IsAffineOpen U)

/-- The point of `Spec Γ(S, U)`. -/
def sAffine : Spec (.of Ω) ⟶ Spec Γ(S, U) := sOpen s U hs ≫ hU.isoSpec.hom

/-- The morphism `Spec Γ(S, U) → S`. -/
abbrev affineOpenι : Spec Γ(S, U) ⟶ S := hU.isoSpec.inv ≫ U.ι

lemma sAffine_ι : sAffine s hs hU ≫ affineOpenι hU = s := by
  rw [sAffine, affineOpenι, Category.assoc, Iso.hom_inv_id_assoc, sOpen_ι]

/-- `O^sh` at `s` is isomorphic to `O^sh` at its point of the affine open. -/
def oshIsoAffineOpen : OSh s ≅ OSh (sAffine s hs hU) :=
  oshCongr (sAffine_ι s hs hU).symm ≪≫ oshIsoOfEtale (affineOpenι hU) (sAffine s hs hU)

end Open

end WeilConjectures.P1Proper.OShLocal


