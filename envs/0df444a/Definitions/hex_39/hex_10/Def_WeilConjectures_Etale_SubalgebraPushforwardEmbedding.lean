-- Prove2me | Definitions.hex_39.hex_10.Def_WeilConjectures_Etale_SubalgebraPushforwardEmbedding
-- name    : WeilConjectures_Etale_SubalgebraPushforwardEmbedding
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:07.371175+00:00
-- url     : https://prove2.me/theorems/3910b4cd-f787-5cd4-a33a-cf56d1287f06
-- title:
--   Pushforwards of locally constant functions along spectra of subalgebras
-- statement:
--   Let $A$ be a ring (universe $u$).
--   - `iotaPB gK π h hh E`: for $g_K=\pi\circ h$, the map $\pi_*\mathcal{LC}_E\to g_{K*}\mathcal{LC}_E$ given by pulling back locally constant functions along the maps of fibre products induced by $h$.
--   - Injectivity and surjectivity on sections transfer along isomorphisms of étale objects; a morphism of abelian sheaves injective on affine étale objects is a monomorphism.
--   - `specObj C`: $\operatorname{Spec}C$ as an étale $\operatorname{Spec}A$-object for $C$ étale over $A$; `SpecPres V`: a presentation $V\cong\operatorname{Spec}C$ of an étale object.
--   - For $g:Y\to X$ such that every geometric point over $x$ lifts to $Y$, the unit $G\to g_*g^{*}G$ is injective on the stalks over $x$ (`injOver_unit_comp`).
--   - `iotaB E B`: for an $A$-algebra $K$ which is a field and an $A$-subalgebra $B\subseteq K$, the map $(\operatorname{Spec}B\to\operatorname{Spec}A)_*\mathcal{LC}_E\to(\operatorname{Spec}K\to\operatorname{Spec}A)_*\mathcal{LC}_E$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_03.Def_WeilConjectures_Etale_ConstructibleGenerators
import Definitions.hex_21.hex_de.Def_WeilConjectures_Etale_SubalgebraFibreProductMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforwards of locally constant functions along spectra of subalgebras -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.Embed

open HenselPair (specAlg bc_map_fstU)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

local instance hasFiniteBiproducts_sheaf''' (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

lemma bc_map_snd {Y Y' : Scheme.{u}} (g : Y' ⟶ Y) {U V : Y.Etale} (h : V ⟶ U) :
    ((smallEtaleBaseChange g).map h).left ≫ pullback.snd U.hom g = pullback.snd V.hom g := by
  unfold smallEtaleBaseChange
  exact pullback.lift_snd _ _ _

section Iota

variable {Z Y W : Scheme.{u}} (gK : Y ⟶ Z) (π : W ⟶ Z) (h : Y ⟶ W) (hh : h ≫ π = gK)
  (E : Ab.{u + 1})

lemma mapPB_natural {U V : Z.Etale} (k : V ⟶ U) :
    ((smallEtaleBaseChange gK).map k).left ≫ mapPB U.hom gK π h hh =
      mapPB V.hom gK π h hh ≫ ((smallEtaleBaseChange π).map k).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, bc_map_fstU, Category.assoc,
      bc_map_fstU, ← Category.assoc, pullback.lift_fst, Category.comp_id]
  · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, bc_map_snd, Category.assoc,
      bc_map_snd, pullback.lift_snd]

/-- Pullback of locally constant functions along `h`, as a map of pushforward sheaves. -/
def iotaPB : (smallEtalePushforward π).obj (LocConstU.LC (X := W) E) ⟶
    (smallEtalePushforward gK).obj (LocConstU.LC (X := Y) E) :=
  ObjectProperty.homMk
    { app V := AddCommGrpCat.ofHom
        (LocallyConstant.comapAddMonoidHom (mapPB V.unop.hom gK π h hh).base.hom)
      naturality V V' f := by
        ext s
        apply LocallyConstant.ext
        intro x
        have := congrArg (fun φ ↦ φ.base x) (mapPB_natural gK π h hh f.unop)
        let s' : LocallyConstant ((smallEtaleBaseChange π).obj V.unop).left E := s
        exact congrArg s' this.symm }

end Iota

section Transport

variable {Z : Scheme.{u}} {P Q : Z.Etaleᵒᵖ ⥤ Ab.{u + 1}} (α : P ⟶ Q) {V V' : Z.Etale}

lemma app_injective_of_iso (i : V ≅ V') (h : Function.Injective (α.app (op V'))) :
    Function.Injective (α.app (op V)) := by
  intro a b hab
  have e : ∀ c, P.map i.hom.op (P.map i.inv.op c) = c := fun c ↦ by
    rw [← ConcreteCategory.comp_apply, ← P.map_comp, ← op_comp, Iso.hom_inv_id, op_id,
      P.map_id]
    rfl
  rw [← e a, ← e b]
  congr 1
  apply h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, α.naturality,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hab]

lemma mem_range_of_iso (i : V ≅ V') (t : ToType (Q.obj (op V)))
    (h : ∃ u, α.app (op V') u = Q.map i.inv.op t) : ∃ u, α.app (op V) u = t := by
  obtain ⟨u, hu⟩ := h
  refine ⟨P.map i.hom.op u, ?_⟩
  rw [← ConcreteCategory.comp_apply, α.naturality, ConcreteCategory.comp_apply, hu,
    ← ConcreteCategory.comp_apply, ← Q.map_comp, ← op_comp, Iso.hom_inv_id, op_id, Q.map_id]
  rfl

end Transport

variable {A : Type u} [CommRing A]


lemma etale_specAlg (C : Type u) [CommRing C] [Algebra A C] [Algebra.Etale A C] :
    Etale (specAlg A C) :=
  (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)).mpr
    ((RingHom.etale_algebraMap).mpr inferInstance)

/-- The spectrum of an étale `A`-algebra as an étale object over `Spec A`. -/
abbrev specObj (C : Type u) [CommRing C] [Algebra A C] [Algebra.Etale A C] : (Spec (CommRingCat.of A)).Etale :=
  MorphismProperty.Over.mk ⊤ (specAlg A C) (etale_specAlg C)

/-- A presentation of an étale object over `Spec A` as the spectrum of an étale algebra. -/
structure SpecPres (V : (Spec (CommRingCat.of A)).Etale) where

  C : Type u
  [ring : CommRing C]
  [alg : Algebra A C]
  [etale : Algebra.Etale A C]

  iso : V ≅ specObj C

attribute [instance] SpecPres.ring SpecPres.alg SpecPres.etale

theorem mono_of_injective_affine {Z : Scheme.{u}} {F F' : SmallEtaleAbelianSheaf Z}
    (α : F ⟶ F') (h : ∀ V : Z.Etale, IsAffine V.left → Function.Injective (α.hom.app (op V))) :
    Mono α := by
  apply mono_of_injective
  intro V
  rw [injective_iff_map_eq_zero]
  intro σ hσ
  have hcov : ∀ v : V.left, ∃ O : V.left.Opens, IsAffineOpen O ∧ v ∈ O := by
    intro v
    obtain ⟨_, ⟨O, hO, rfl⟩, hvO, -⟩ :=
      V.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ v) isOpen_univ
    exact ⟨O, hO, hvO⟩
  choose O hO hvO using hcov
  refine isSeparated_ofArrows F (fun v ↦ LocConstU.openHom (O v)) ?_ (σ₁ := σ) (σ₂ := 0)
    (fun v ↦ ?_)
  · refine Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 ⟨v, ?_⟩
    change v ∈ Set.range (O v).ι
    rw [Scheme.Opens.range_ι]
    exact hvO v
  · rw [map_zero]
    have : IsAffine (O v).toScheme := hO v
    apply h (LocConstU.openObj (O v)) this
    rw [map_zero, ← ConcreteCategory.comp_apply, α.hom.naturality,
      ConcreteCategory.comp_apply, hσ, map_zero]

lemma gen_congr {X : Scheme.{u}} {G : SmallEtaleAbelianSheaf X} {V : X.Etale} {N : ℕ}
    {t t' : ToType (G.obj.obj (op V))} (e : t = t') (ht : N • t = 0) (ht' : N • t' = 0) :
    gen t ht = gen t' ht' := by
  subst e
  rfl

theorem injOver_unit_comp {X Y : Scheme.{u}} (g : Y ⟶ X) (G : SmallEtaleAbelianSheaf X)
    {L : SmallEtaleAbelianSheaf Y} (β : (smallEtalePullback g).obj G ≅ L) (x : X)
    (hlift : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X), s default = x →
      ∃ s' : Spec (.of Ω) ⟶ Y, s' ≫ g = s) :
    InjOver ((smallEtalePullbackPushforwardAdjunction g).unit.app G ≫
      (smallEtalePushforward g).map β.hom) x := by
  intro Ω _ _ s hs
  obtain ⟨s', rfl⟩ := hlift Ω s hs
  rw [Functor.map_comp]
  have h1 := mono_map_unit (smallEtalePullbackPushforwardAdjunction g)
    (sheafFiberPullbackIso g s').symm G
  exact mono_comp _ _

section Factor

variable {K : Type u} [Field K] [Algebra A K] (E : Ab.{u + 1})

/-- The map from the pushforward from `Spec B` to the pushforward from `Spec K`, for `B ⊆ K`. -/
abbrev iotaB (B : Subalgebra A K) :=
  iotaPB (specAlg A K) (specAlg A B) (specAlg B K) (specAlg_comp_specAlg (A := A) B) E

end Factor

end WeilConjectures.Etale.Embed


