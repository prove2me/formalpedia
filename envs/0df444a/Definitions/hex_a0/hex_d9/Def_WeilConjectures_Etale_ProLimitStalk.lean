-- Prove2me | Definitions.hex_a0.hex_d9.Def_WeilConjectures_Etale_ProLimitStalk
-- name    : WeilConjectures_Etale_ProLimitStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:23:04.389819+00:00
-- url     : https://prove2.me/theorems/a0d99dd9-4f23-5267-9810-ad0e2df54dc6
-- title:
--   The strict henselization as a small cofiltered limit, and stalks of $R^qf_*$
-- statement:
--   Let $s:\operatorname{Spec}\Omega\to S$ be a geometric point with $\Omega$ separably closed, and $\mathcal O^{sh}_s$ (`OSh s`) the colimit of global sections over the affine étale neighbourhoods of $s$.
--   - The affine neighbourhoods are initially small (instances); `I₀ s`, `incl`, `J₀`, `D₀`: a small cofiltered index with an initial functor to affine neighbourhoods and the resulting diagram in $S_{ét}$ (affine, instances); `edIso`, `cD`, `isLimitCD`: $\operatorname{Spec}\mathcal O^{sh}_s$ is its limit; `i₀`, `tc`: the map $\operatorname{Spec}\mathcal O^{sh}_s\to S$.
--   - For $f:Y\to S$ quasi-compact quasi-separated: `Ysh` $=Y\times_S\operatorname{Spec}\mathcal O^{sh}_s$, `psh` its projection, `cY`, `hcY` the base-changed limit; `target`, `diag`, `muCocone`, `Phi`: the map from the colimit of $\operatorname{Ext}^q$ over neighbourhoods to $H^q(Y^{sh},G|)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal
import Definitions.hex_65.hex_8f.Def_WeilConjectures_Etale_StrictHenselizationLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The strict henselization as a small cofiltered limit, and stalks of $R^qf_*$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ShStalk

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

open ProLim

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

/-- Affine étale neighbourhoods of a geometric point are initially small. Registered as an instance. -/
instance initiallySmall_ANbhd : InitiallySmall.{u} (ANbhd s) := by
  obtain ⟨T, hT, hT'⟩ := InitiallySmall.exists_small_weakly_initial_set.{u} (Nbhd s)
  choose W hW using exists_affine_hom s
  refine initiallySmall_of_small_weakly_initial_set (W '' T) ?_
  intro V
  obtain ⟨j, hj, ⟨g⟩⟩ := hT' V.1
  exact ⟨W j, ⟨j, hj, rfl⟩, ⟨ObjectProperty.homMk ((hW j).some ≫ g)⟩⟩

/-- An initial model of the affine neighbourhoods exists. Registered as an instance. -/
instance instNonemptyInitialModelANbhd : Nonempty (InitialModel.{u} (ANbhd s)) := by
  obtain ⟨V⟩ : Nonempty (ANbhd s) := IsCofiltered.nonempty
  obtain ⟨g⟩ : Nonempty (CostructuredArrow (fromInitialModel.{u} (ANbhd s)) V) :=
    IsConnected.is_nonempty
  exact ⟨g.left⟩

/-- A small cofiltered index category for the affine neighbourhoods. -/
abbrev I₀ : Type u := IsCofiltered.SmallCofilteredIntermediate (fromInitialModel.{u} (ANbhd s))

/-- The inclusion of the small index into affine neighbourhoods. -/
abbrev incl : I₀ s ⥤ ANbhd s := IsCofiltered.SmallCofilteredIntermediate.inclusion _

/-- The inclusion of the small index is initial. Registered as an instance. -/
instance instInitialI0ANbhdIncl : (incl s).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ (fun V ↦ by
    obtain ⟨g⟩ : Nonempty (CostructuredArrow (fromInitialModel.{u} (ANbhd s)) V) :=
      IsConnected.is_nonempty
    exact ⟨(IsCofiltered.SmallCofilteredIntermediate.factoring _).obj g.left,
      ⟨((IsCofiltered.SmallCofilteredIntermediate.factoringCompInclusion _).app g.left).hom ≫ g.hom⟩⟩)

/-- The small index mapped to étale neighbourhoods. -/
abbrev J₀ : I₀ s ⥤ Nbhd s := incl s ⋙ (affineNbhd s).ι

/-- The small cofiltered diagram of affine étale neighbourhoods. -/
abbrev D₀ : I₀ s ⥤ S.Etale := J₀ s ⋙ CategoryOfElements.π _

/-- Transition maps of the neighbourhood diagram are affine. Registered as an instance. -/
instance isAffineHom_D₀ {i j : I₀ s} (a : i ⟶ j) : IsAffineHom ((D₀ s).map a).left :=
  inferInstanceAs (IsAffineHom ((nbhdDiagram s).map ((incl s).map a)))

/-- Members of the neighbourhood diagram are affine. Registered as an instance. -/
instance isAffine_D₀ (i : I₀ s) : IsAffine ((D₀ s).obj i).left := ((incl s).obj i).2

/-- The underlying schemes of the small neighbourhood diagram. -/
def edIso : incl s ⋙ nbhdDiagram s ≅ Ed (D₀ s) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The cone with vertex the spectrum of the strict henselization. -/
def cD : Cone (Ed (D₀ s)) := (Cones.postcompose (edIso s).hom).obj ((shCone s).whisker (incl s))

/-- The spectrum of the strict henselization is the limit of the neighbourhood diagram. -/
def isLimitCD : IsLimit (cD s) :=
  (IsLimit.postcomposeHomEquiv (edIso s) _).symm
    ((Functor.Initial.isLimitWhiskerEquiv (incl s) _).symm (isLimitShCone s))

/-- A chosen index of the neighbourhood diagram. -/
def i₀ : I₀ s := (IsCofiltered.nonempty (C := I₀ s)).some

/-- The map from the spectrum of the strict henselization to `S`. -/
def tc : Spec (OSh s) ⟶ S := (cD s).π.app (i₀ s) ≫ ((D₀ s).obj (i₀ s)).hom

lemma htc (i : I₀ s) : (cD s).π.app i ≫ ((D₀ s).obj i).hom = tc s := by
  have key : ∀ {i j : I₀ s} (a : i ⟶ j), (cD s).π.app i ≫ ((D₀ s).obj i).hom =
      (cD s).π.app j ≫ ((D₀ s).obj j).hom := by
    intro i j a
    rw [← (cD s).w a, Category.assoc, Dsch_w]
  exact (key (IsCofiltered.minToLeft i (i₀ s))).symm.trans (key (IsCofiltered.minToRight i (i₀ s)))

variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

/-- The base change of `Y` to the spectrum of the strict henselization. -/
abbrev Ysh : Scheme.{u} := pullback f (tc s)

/-- The projection from the base change to `Y`. -/
abbrev psh : Ysh s f ⟶ Y := pullback.fst f (tc s)

/-- The base-changed limit cone. -/
abbrev cY : Cone (Ed (bcSys f (D₀ s))) := bcCone (cD := cD s) f (D₀ s) (tc s) (htc s)

/-- The base-changed cone is a limit. -/
def hcY : IsLimit (cY s f) := isLimitBcCone (cD := cD s) f (D₀ s) (tc s) (htc s) (isLimitCD s)

lemma hpY (i : I₀ s) : (cY s f).π.app i ≫ ((bcSys f (D₀ s)).obj i).hom = psh s f :=
  bcCone_hp (cD := cD s) f (D₀ s) (tc s) (htc s) i

/-- Cohomology of the base change to the strict henselization. -/
abbrev target (q : ℕ) (G : SmallEtaleAbelianSheaf Y) : Ab.{u + 1} :=
  AddCommGrpCat.of (Ext (freeSheaf (Scheme.smallEtaleTopology (Ysh s f)) (topEt (Ysh s f)))
    ((pstar (psh s f)).obj G) q)

/-- The diagram of relative cohomology groups over neighbourhoods. -/
abbrev diag (q : ℕ) (G : SmallEtaleAbelianSheaf Y) : (I₀ s)ᵒᵖ ⥤ Ab.{u + 1} :=
  (J₀ s).op ⋙ (CategoryOfElements.π (Scheme.pointSmallEtale s).fiber).op ⋙ relHPre f q G

/-- The cocone of comparison maps to cohomology of the base change. -/
def muCocone (q : ℕ) (G : SmallEtaleAbelianSheaf Y) : Cocone (diag s f q G) where
  pt := target s f q G
  ι :=
    { app j := AddCommGrpCat.ofHom (ProLim.mu (c := cY s f) (psh s f) (hpY s f) q G j.unop)
      naturality j j' g := by
        ext x
        exact ProLim.mu_res (c := cY s f) (psh s f) (hpY s f) q G g.unop x }

/-- The map from the colimit over neighbourhoods to cohomology of the base change. -/
def Phi (q : ℕ) (G : SmallEtaleAbelianSheaf Y) : colimit (diag s f q G) ⟶ target s f q G :=
  colimit.desc _ (muCocone s f q G)

lemma Phi_ι (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I₀ s) x :
    Phi s f q G (colimit.ι (diag s f q G) (op j) x) =
      ProLim.mu (c := cY s f) (psh s f) (hpY s f) q G j x := by
  rw [Phi, ← ConcreteCategory.comp_apply, colimit.ι_desc]
  rfl

lemma colimit_ι_surj (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (z : ToType (colimit (diag s f q G))) :
    ∃ (j : I₀ s) (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y)
      ((bcSys f (D₀ s)).obj j)) G q), colimit.ι (diag s f q G) (op j) x = z := by
  obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget Ab.{u + 1}) (colimit.isColimit (diag s f q G))) z
  exact ⟨j.unop, x, hx⟩

lemma colimit_ι_res (q : ℕ) (G : SmallEtaleAbelianSheaf Y) {j' j : I₀ s} (b : j' ⟶ j) x :
    colimit.ι (diag s f q G) (op j') (ProLim.res (bcSys f (D₀ s)) q G b x) =
      colimit.ι (diag s f q G) (op j) x := by
  rw [← colimit.w (diag s f q G) b.op, ConcreteCategory.comp_apply]
  rfl

lemma presheafFiber_toSheafify_bijective (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective ((Scheme.pointSmallEtale s).presheafFiber.map
      (toHigherDirectImage f q G)) := by
  have : Presheaf.IsLocallyInjective (Scheme.smallEtaleTopology S) (toHigherDirectImage f q G) :=
    Presheaf.isLocallyInjective_toSheafify' (Scheme.smallEtaleTopology S) (relHPre f q G)
  have : Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology S) (toHigherDirectImage f q G) :=
    Presheaf.isLocallySurjective_toSheafify' (Scheme.smallEtaleTopology S) (relHPre f q G)
  exact (Scheme.pointSmallEtale s).toPresheafFiber_map_bijective _

end WeilConjectures.Etale.ShStalk


