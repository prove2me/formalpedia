-- Prove2me | Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections
-- name    : WeilConjectures_Etale_HenselianGlobalSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:32.893157+00:00
-- url     : https://prove2.me/theorems/2aae1dcf-2e78-56f3-9a1c-fd9c309ff594
-- title:
--   Sections over $\operatorname{Spec}A$ and $\operatorname{Spec}A/I$, and embeddings into finite pushforwards
-- statement:
--   Let $A$ be a ring and $I$ an ideal, $i:\operatorname{Spec}A/I\to\operatorname{Spec}A$.
--   - `topZ I`: the final étale object of $\operatorname{Spec}A/I$ obtained by base change (affine, instance); `secZ I`, `secX`: the functors $F\mapsto(i^{*}F)(\operatorname{Spec}A/I)$ and $F\mapsto F(\operatorname{Spec}A)$.
--   - The unit map on global sections is natural; section functors on $X_{ét}$ preserve finite limits and are additive (instances); monomorphisms are injective on sections, and sections killed in the cokernel lift.
--   - Surjectivity of the unit on global sections passes to finite biproducts.
--   - `FinitePushforwardDatum A`: a finite morphism $f:Y\to\operatorname{Spec}A$ with an abelian group $M$; its `sheaf` is $f_*\underline M$; `EmbedsInFinitePushforwards F`: $F$ embeds into a finite sum of such sheaves.
--   - `IsTorsionSheaf F`: every section is locally killed by a positive integer.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e0.hex_5d.Def_WeilConjectures_Etale_HenselianLocallyConstantSections
import Definitions.hex_f3.hex_11.Def_WeilConjectures_Etale_JacobsonUnitInjective
import Definitions.hex_47.hex_aa.Def_WeilConjectures_Etale_QcqsFilteredColimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections over $\operatorname{Spec}A$ and $\operatorname{Spec}A/I$, and embeddings into finite pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.HenselPair

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {A : Type u} [CommRing A] (I : Ideal A)

local notation "𝕏" => Spec (CommRingCat.of A)

/-- The final étale object of `Spec (A/I)`, obtained by base change. -/
abbrev topZ : (Spec (CommRingCat.of (A ⧸ I))).Etale :=
  (smallEtaleBaseChange (specMk I)).obj (topEtale _)

/-- Global sections of the restriction to `Spec (A/I)`, as a functor. -/
abbrev secZ : SmallEtaleAbelianSheaf 𝕏 ⥤ AddCommGrpCat.{u + 1} :=
  smallEtalePullback (specMk I) ⋙
    (sheafSections (Scheme.smallEtaleTopology _) AddCommGrpCat.{u + 1}).obj (op (topZ I))

/-- Global sections over `Spec A`, as a functor. -/
abbrev secX : SmallEtaleAbelianSheaf 𝕏 ⥤ AddCommGrpCat.{u + 1} :=
  (sheafSections (Scheme.smallEtaleTopology _) AddCommGrpCat.{u + 1}).obj (op (topEtale 𝕏))

lemma unitTop_naturality {F G : SmallEtaleAbelianSheaf 𝕏} (φ : F ⟶ G)
    (x : ToType (F.obj.obj (op (topEtale 𝕏)))) :
    unitTop I G (φ.hom.app (op (topEtale 𝕏)) x) =
      ((smallEtalePullback (specMk I)).map φ).hom.app (op (topZ I)) (unitTop I F x) := by
  have h := (smallEtalePullbackPushforwardAdjunction (specMk I)).unit.naturality φ
  exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.hom.app (op (topEtale 𝕏))) h) x

/-- Sections over an étale object preserve finite limits. Registered as an instance. -/
instance preservesFiniteLimits_sections {X : Scheme.{u}} (U : X.Etale) :
    PreservesFiniteLimits
      ((sheafSections (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj (op U)) := by
  have : PreservesFiniteLimits (sheafToPresheaf (Scheme.smallEtaleTopology X)
    AddCommGrpCat.{u + 1} ⋙ (evaluation _ _).obj (op U)) := inferInstance
  exact this

lemma injective_app_of_mono {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G) [Mono φ]
    (U : X.Etale) : Function.Injective (φ.hom.app (op U)) := by
  have : Mono (((sheafSections (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj
    (op U)).map φ) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 this

lemma exists_preimage_of_cokernel {X : Scheme.{u}} {F G : SmallEtaleAbelianSheaf X} (φ : F ⟶ G)
    [Mono φ] (U : X.Etale) (s : ToType (G.obj.obj (op U)))
    (hs : (cokernel.π φ).hom.app (op U) s = 0) :
    ∃ r, φ.hom.app (op U) r = s := by
  let S := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  have hS : S.Exact := S.exact_of_g_is_cokernel (cokernelIsCokernel φ)
  let Γ := (sheafSections (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj (op U)
  have hS' := hS.map_of_mono_of_preservesKernel Γ (inferInstance : Mono φ) inferInstance
  exact (ShortComplex.ab_exact_iff _).1 hS' s hs

local instance hasFiniteBiproducts_sheaf (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

/-- Sections over an étale object form an additive functor. Registered as an instance. -/
instance additive_sections {X : Scheme.{u}} (U : X.Etale) :
    ((sheafSections (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj (op U)).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem surjective_unitTop_biproduct {n : ℕ} (f : Fin n → SmallEtaleAbelianSheaf 𝕏)
    (hf : ∀ l, Function.Surjective (unitTop I (f l))) :
    Function.Surjective (unitTop I (⨁ f)) := by
  intro y
  choose x hx using fun l ↦ hf l ((secZ I).map (biproduct.π f l) y)
  refine ⟨∑ l, (secX (A := A)).map (biproduct.ι f l) (x l), ?_⟩
  rw [map_sum]
  have hterm : ∀ l, unitTop I (⨁ f) ((secX (A := A)).map (biproduct.ι f l) (x l)) =
      (secZ I).map (biproduct.π f l ≫ biproduct.ι f l) y := by
    intro l
    rw [Functor.map_comp, ConcreteCategory.comp_apply, ← hx l]
    exact unitTop_naturality I _ _
  rw [Finset.sum_congr rfl (fun l _ ↦ hterm l)]
  have htot := congrArg (secZ I).map (biproduct.total (f := f))
  rw [Functor.map_sum, CategoryTheory.Functor.map_id] at htot
  let ev : ((secZ I).obj (⨁ f) ⟶ (secZ I).obj (⨁ f)) →+ ToType ((secZ I).obj (⨁ f)) :=
    AddMonoidHom.mk' (fun g ↦ g y) (fun _ _ ↦ rfl)
  have := congrArg ev htot
  rw [map_sum] at this
  exact this

/-- The final étale object of `Spec (A/I)` is affine. Registered as an instance. -/
instance isAffine_topZ : IsAffine (topZ I).left := by
  have : IsIso (topEtale 𝕏).hom := show IsIso (𝟙 𝕏) from inferInstance
  exact IsAffine.of_isIso (pullback.snd (topEtale 𝕏).hom (specMk I))

/-- A finite morphism to `Spec A` together with an abelian group. -/
structure FinitePushforwardDatum (A : Type u) [CommRing A] where

  Y : Scheme.{u}

  f : Y ⟶ Spec (CommRingCat.of A)
  [isFinite : IsFinite f]

  M : Ab.{u + 1}

attribute [instance] FinitePushforwardDatum.isFinite

/-- The pushforward of the constant sheaf along the finite morphism of a datum. -/
abbrev FinitePushforwardDatum.sheaf (d : FinitePushforwardDatum A) : SmallEtaleAbelianSheaf 𝕏 :=
  (smallEtalePushforward d.f).obj (const d.Y d.M)

/-- The sheaf embeds into a finite direct sum of finite pushforwards of constant sheaves. -/
def EmbedsInFinitePushforwards (F : SmallEtaleAbelianSheaf 𝕏) : Prop :=
  ∃ (n : ℕ) (d : Fin n → FinitePushforwardDatum A)
    (φ : F ⟶ ⨁ fun l ↦ (d l).sheaf), Mono φ

/-- Every section is locally killed by a positive integer. -/
def IsTorsionSheaf {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X) : Prop :=
  ∀ (U : X.Etale) (s : ToType (F.obj.obj (op U))),
    ∃ R ∈ Scheme.smallEtaleTopology X U, ∀ (V : X.Etale) (f : V ⟶ U), R f →
      ∃ n : ℕ, 0 < n ∧ n • F.obj.map f.op s = 0

end WeilConjectures.Etale.HenselPair


