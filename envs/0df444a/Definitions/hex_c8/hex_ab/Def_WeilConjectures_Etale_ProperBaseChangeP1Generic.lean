-- Prove2me | Definitions.hex_c8.hex_ab.Def_WeilConjectures_Etale_ProperBaseChangeP1Generic
-- name    : WeilConjectures_Etale_ProperBaseChangeP1Generic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:51.00982+00:00
-- url     : https://prove2.me/theorems/c8ab52e6-782f-58c9-8014-ae960ea22338
-- title:
--   Global sections along a closed subscheme: the general framework
-- statement:
--   Let $i:Z\to X$ be a morphism of schemes (universe $u$).
--   - `unitTopX i F`: the unit map $F(X)\to(i^{*}F)(Z)$ on global sections; `topZX i` the final étale object of $Z$ obtained by base change (instances: its comparison to $Z$ is an isomorphism, quasi-compact, quasi-separated); `secZX`, `secXX` the two section functors.
--   - `OpenNbhdTotal i`: every open containing the image of $i$ is all of $X$.
--   - Surjectivity of the unit passes to finite biproducts and, for $Z$ quasi-compact quasi-separated, to filtered colimits.
--   - `LCRestrictionBijective i`: for every finite $\pi:Y\to X$ and abelian group $M$, pullback of locally constant $M$-valued functions along $Y\times_XZ\to Y$ is bijective.
--   - `FinDatum X` (a finite $f:Y\to X$ with a group $M$, `FinDatum.sheaf` $=f_*\underline M$), `EmbedsFin F`, `IsColimitOfEmbeddableX F` (a filtered colimit of sheaves satisfying `EmbedsFin`), `FinitePushforwardEmbeddingX X` (every constructible torsion sheaf satisfies `EmbedsFin`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.1 (tag 0A0B): for $f:X\to\operatorname{Spec}A$ proper over a henselian pair, $\Gamma(X,F)=\Gamma(X\times_A A/I,F|)$, p. 181. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_20.hex_fa.Def_WeilConjectures_Etale_TorsionColimitGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections along a closed subscheme: the general framework -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ProperBaseChangeP1

open WeilConjectures.Etale.HenselPair WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- The unit map on global sections for a morphism `i : Z ⟶ X`. -/
abbrev unitTopX (F : SmallEtaleAbelianSheaf X) :=
  ((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app (op (topEtale X))

/-- The final étale object of `Z` obtained by base change of that of `X`. -/
abbrev topZX : Z.Etale := (smallEtaleBaseChange i).obj (topEtale X)

/-- Global sections of the restriction to `Z`, as a functor. -/
abbrev secZX : SmallEtaleAbelianSheaf X ⥤ AddCommGrpCat.{u + 1} :=
  smallEtalePullback i ⋙
    (sheafSections (Scheme.smallEtaleTopology _) AddCommGrpCat.{u + 1}).obj (op (topZX i))

variable (X) in

/-- Global sections over `X`, as a functor. -/
abbrev secXX : SmallEtaleAbelianSheaf X ⥤ AddCommGrpCat.{u + 1} :=
  (sheafSections (Scheme.smallEtaleTopology _) AddCommGrpCat.{u + 1}).obj (op (topEtale X))

/-- Every open subset containing the image of `i` is the whole space. -/
def OpenNbhdTotal : Prop :=
  ∀ U : Set X, IsOpen U → Set.range i ⊆ U → U = Set.univ

/-- The base-changed final object maps isomorphically to `Z`. Registered as an instance. -/
instance isIso_topZX_snd : IsIso (pullback.snd (topEtale X).hom i) := by
  have : IsIso (topEtale X).hom := show IsIso (𝟙 X) from inferInstance
  infer_instance

/-- The base-changed final object is quasi-compact. Registered as an instance. -/
instance compactSpace_topZX [CompactSpace Z] : CompactSpace (topZX i).left :=
  (pullback.snd (topEtale X).hom i).homeomorph.symm.compactSpace

/-- The base-changed final object is quasi-separated. Registered as an instance. -/
instance quasiSeparatedSpace_topZX [QuasiSeparatedSpace Z] :
    QuasiSeparatedSpace (topZX i).left :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.snd (topEtale X).hom i)

lemma unitTopX_naturality {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    (x : ToType (F.obj.obj (op (topEtale X)))) :
    unitTopX i G (φ.hom.app (op (topEtale X)) x) =
      ((smallEtalePullback i).map φ).hom.app (op (topZX i)) (unitTopX i F x) := by
  have h := (smallEtalePullbackPushforwardAdjunction i).unit.naturality φ
  exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.hom.app (op (topEtale X))) h) x

local instance hasFiniteBiproducts_sheafX (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

theorem surjective_unitTopX_biproduct {n : ℕ} (f : Fin n → SmallEtaleAbelianSheaf X)
    (hf : ∀ l, Function.Surjective (unitTopX i (f l))) :
    Function.Surjective (unitTopX i (⨁ f)) := by
  intro y
  choose x hx using fun l ↦ hf l ((secZX i).map (biproduct.π f l) y)
  refine ⟨∑ l, (secXX X).map (biproduct.ι f l) (x l), ?_⟩
  rw [map_sum]
  have hterm : ∀ l, unitTopX i (⨁ f) ((secXX X).map (biproduct.ι f l) (x l)) =
      (secZX i).map (biproduct.π f l ≫ biproduct.ι f l) y := by
    intro l
    rw [Functor.map_comp, ConcreteCategory.comp_apply, ← hx l]
    exact unitTopX_naturality i _ _
  rw [Finset.sum_congr rfl (fun l _ ↦ hterm l)]
  have htot := congrArg (secZX i).map (biproduct.total (f := f))
  rw [Functor.map_sum, CategoryTheory.Functor.map_id] at htot
  let ev : ((secZX i).obj (⨁ f) ⟶ (secZX i).obj (⨁ f)) →+ ToType ((secZX i).obj (⨁ f)) :=
    AddMonoidHom.mk' (fun g ↦ g y) (fun _ _ ↦ rfl)
  have := congrArg ev htot
  rw [map_sum] at this
  exact this

theorem surjective_unitTopX_of_isColimitL [CompactSpace Z] [QuasiSeparatedSpace Z]
    {K : Type (u + 1)} [SmallCategory K] [IsFiltered K]
    (D : K ⥤ SmallEtaleAbelianSheaf X) (c : Cocone D) (hc : IsColimit c)
    (hD : ∀ k, Function.Surjective (unitTopX i (D.obj k))) :
    Function.Surjective (unitTopX i c.pt) := by
  have := FilteredColimL.preservesColimit_pullback_sections_etale i D (topZX i)
  have hc' := isColimitOfPreserves (secZX i) hc
  intro t
  obtain ⟨k, y, rfl⟩ := Concrete.isColimit_exists_rep _ hc' t
  obtain ⟨x, rfl⟩ := hD k y
  exact ⟨(c.ι.app k).hom.app _ x, unitTopX_naturality i _ _⟩

/-- Locally constant functions on finite `X`-schemes are determined by their restriction over `Z`. -/
def LCRestrictionBijective : Prop :=
  ∀ (Y : Scheme.{u}) (π : Y ⟶ X), IsFinite π → ∀ M : Ab.{u + 1},
    Function.Bijective (lcComap M (pullback.fst π i))

variable (X) in

/-- A finite morphism to `X` together with an abelian group. -/
structure FinDatum where

  Y : Scheme.{u}

  f : Y ⟶ X
  [isFinite : IsFinite f]

  M : Ab.{u + 1}

attribute [instance] FinDatum.isFinite

/-- The pushforward of the constant sheaf along the finite morphism of a datum. -/
abbrev FinDatum.sheaf (d : FinDatum X) : SmallEtaleAbelianSheaf X :=
  (smallEtalePushforward d.f).obj (const d.Y d.M)

/-- The sheaf embeds into a finite direct sum of finite pushforwards of constant sheaves. -/
def EmbedsFin (F : SmallEtaleAbelianSheaf X) : Prop :=
  ∃ (n : ℕ) (d : Fin n → FinDatum X) (φ : F ⟶ ⨁ fun l ↦ (d l).sheaf), Mono φ

/-- The sheaf is a filtered colimit of sheaves embedding into finite pushforwards. -/
def IsColimitOfEmbeddableX (F : SmallEtaleAbelianSheaf X) : Prop :=
  ∃ (K : Type (u + 1)) (_ : SmallCategory K) (_ : IsFiltered K)
    (D : K ⥤ SmallEtaleAbelianSheaf X) (c : Cocone D),
      Nonempty (IsColimit c) ∧ Nonempty (c.pt ≅ F) ∧ ∀ k, EmbedsFin (D.obj k)

variable (X) in

/-- Every constructible torsion sheaf on `X` embeds into finite pushforwards. -/
def FinitePushforwardEmbeddingX : Prop :=
  ∀ G : SmallEtaleAbelianSheaf X, IsConstructibleTorsion G → EmbedsFin G

end WeilConjectures.Etale.ProperBaseChangeP1


