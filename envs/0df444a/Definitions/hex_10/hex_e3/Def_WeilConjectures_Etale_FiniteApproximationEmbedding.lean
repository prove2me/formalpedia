-- Prove2me | Definitions.hex_10.hex_e3.Def_WeilConjectures_Etale_FiniteApproximationEmbedding
-- name    : WeilConjectures_Etale_FiniteApproximationEmbedding
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:04.57942+00:00
-- url     : https://prove2.me/theorems/10e381b2-b789-531c-bcbb-affb6ca49f52
-- title:
--   Small étale objects and data of finite pushforwards
-- statement:
--   - `IsSmallEt V`: the étale $X$-scheme $V$ is affine and maps into an affine open of $X$; every point of an étale object has such a neighbourhood, and a morphism of abelian sheaves injective on sections over small objects is a monomorphism (`mono_of_injective_small`).
--   - `iotaT g T E`: for $g:X'\to X$ and a set $T$ of global functions, the map $\pi_{T*}\mathcal{LC}_E\to g_*\mathcal{LC}_E$ from the pushforward from the finite approximation $X'_T$ to the pushforward from $X'$, where $\mathcal{LC}_E$ is the sheaf of locally constant $E$-valued functions.
--   - `GDatum X`: a finite morphism $f:Y\to X$ with an abelian group $M$; `GDatum.sheaf` $=f_*\underline M$.
--   - For a field $K$ and $g:\operatorname{Spec}K\to X$: preimages of affine opens are affine, restriction to global sections is surjective, and $g$ is quasi-compact.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_60.hex_16.Def_WeilConjectures_Etale_FiniteApproximationChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Small étale objects and data of finite pushforwards -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.Etale.EmbedGlobal


open WeilConjectures.Etale.Embed (iotaPB)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

local instance hasFiniteBiproducts_sheafG (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

/-- An étale object that is affine and maps into an affine open of the base. -/
def IsSmallEt {X : Scheme.{u}} (V : X.Etale) : Prop :=
  IsAffine V.left ∧ ∃ W : X.Opens, IsAffineOpen W ∧ ⊤ ≤ V.hom ⁻¹ᵁ W

lemma isSmallEt_openObj {X : Scheme.{u}} {V : X.Etale} (O : V.left.Opens) (hO : IsAffineOpen O)
    {W : X.Opens} (hW : IsAffineOpen W) (hOW : O ≤ V.hom ⁻¹ᵁ W) :
    IsSmallEt (LocConstU.openObj O) :=
  ⟨hO, W, hW, fun p _ ↦ hOW p.2⟩

lemma exists_small_nbhd {X : Scheme.{u}} (V : X.Etale) (v : V.left) :
    ∃ O : V.left.Opens, IsAffineOpen O ∧ v ∈ O ∧ IsSmallEt (LocConstU.openObj O) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hvW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (V.hom v)) isOpen_univ
  obtain ⟨_, ⟨O, hO, rfl⟩, hvO, hOW⟩ :=
    V.left.isBasis_affineOpens.exists_subset_of_mem_open (show v ∈ V.hom ⁻¹ᵁ W from hvW)
      (V.hom ⁻¹ᵁ W).2
  exact ⟨O, hO, hvO, isSmallEt_openObj O hO hW hOW⟩

theorem mono_of_injective_small {Z : Scheme.{u}} {F F' : SmallEtaleAbelianSheaf Z}
    (α : F ⟶ F') (h : ∀ V : Z.Etale, IsSmallEt V → Function.Injective (α.hom.app (op V))) :
    Mono α := by
  apply mono_of_injective
  intro V
  rw [injective_iff_map_eq_zero]
  intro σ hσ
  choose O hO hvO hs using exists_small_nbhd V
  refine isSeparated_ofArrows F (fun v ↦ LocConstU.openHom (O v)) ?_ (σ₁ := σ) (σ₂ := 0)
    (fun v ↦ ?_)
  · refine Set.eq_univ_of_forall fun v ↦ Set.mem_iUnion.2 ⟨v, ?_⟩
    change v ∈ Set.range (O v).ι
    rw [Scheme.Opens.range_ι]
    exact hvO v
  · rw [map_zero]
    apply h (LocConstU.openObj (O v)) (hs v)
    rw [map_zero, ← ConcreteCategory.comp_apply, α.hom.naturality,
      ConcreteCategory.comp_apply, hσ, map_zero]

section Iota

variable {X X' : Scheme.{u}} (g : X' ⟶ X) [QuasiCompact g] [QuasiSeparated g] (T : Set Γ(X', ⊤))
  (E : Ab.{u + 1})

/-- The map from the pushforward from a finite approximation to the pushforward from `X'`. -/
abbrev iotaT := iotaPB g (fromFin g T) (toFin g T) (toFin_fromFin g T) E

variable (hAff : ∀ W : X.Opens, IsAffineOpen W → IsAffineOpen (g ⁻¹ᵁ W))

variable (hsurj : ∀ W : X.Opens, Function.Surjective (resTop g W).hom)

end Iota

/-- A finite morphism to `X` together with an abelian group. -/
structure GDatum (X : Scheme.{u}) where

  Y : Scheme.{u}

  f : Y ⟶ X
  [isFinite : IsFinite f]

  M : Ab.{u + 1}

attribute [instance] GDatum.isFinite

/-- The pushforward of the constant sheaf along the finite morphism of a datum. -/
abbrev GDatum.sheaf {X : Scheme.{u}} (d : GDatum X) : SmallEtaleAbelianSheaf X :=
  (smallEtalePushforward d.f).obj (const d.Y d.M)

section Field

variable (K : Type u) [Field K]

lemma opens_specField (U : (Spec (.of K)).Opens) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : (default : Spec (.of K)) ∈ U
  · refine Or.inr (eq_top_iff.2 fun p _ ↦ ?_)
    rwa [Subsingleton.elim p default]
  · refine Or.inl (eq_bot_iff.2 fun p hp ↦ absurd ?_ h)
    rwa [Subsingleton.elim p default] at hp

lemma surjective_res_top {Z : Scheme.{u}} {U : Z.Opens} (hU : U = ⊥ ∨ U = ⊤) :
    Function.Surjective (Z.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom := by
  rcases hU with rfl | rfl
  · exact fun b ↦ ⟨0, Subsingleton.elim _ _⟩
  · intro b
    refine ⟨b, ?_⟩
    rw [show homOfLE (le_top : (⊤ : Z.Opens) ≤ ⊤) = 𝟙 _ from rfl, op_id, Z.presheaf.map_id]
    rfl

variable {K} {X : Scheme.{u}} (g : Spec (.of K) ⟶ X)

lemma isAffineOpen_preimage_specField (W : X.Opens) : IsAffineOpen (g ⁻¹ᵁ W) := by
  rcases opens_specField K (g ⁻¹ᵁ W) with h | h <;> rw [h]
  · exact isAffineOpen_bot _
  · exact isAffineOpen_top _

lemma surjective_resTop_specField (W : X.Opens) : Function.Surjective (resTop g W).hom :=
  surjective_res_top (opens_specField K (g ⁻¹ᵁ W))

lemma quasiCompact_specField : QuasiCompact g :=
  ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩

end Field

end WeilConjectures.Etale.EmbedGlobal


