-- Prove2me | Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
-- name    : WeilConjectures_Etale_Cartan
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:41:08.519358+00:00
-- url     : https://prove2.me/theorems/884ee654-6bea-5b64-aec9-20618bf0ebcb
-- title:
--   Čech gluing in degree zero and the data of Cartan's lemma for Čech-acyclic sheaves
-- statement:
--   Let $(\mathcal C,J)$ be a site with abelian sheaves.
--   - A closed Čech $0$-cochain of a sheaf for a covering family glues to a section; sections of a sheaf on a covering are determined by their restrictions (exactness and injectivity of the sections sequence).
--   - `Decomp 𝔅 N`: the object $N$ is a "disjoint union" of members of a set of objects $\mathfrak B$, in the sense that the sections of every sheaf on $N$ are the product of its sections on the pieces.
--   - `CartanData`: a set $\mathfrak B$ of objects and, for each $U\in\mathfrak B$, a set of covering families of $U$ refining every covering sieve and whose Čech nerves decompose into members of $\mathfrak B$.
--   - `CechAcyclicFor D F`: $F$ is Čech acyclic for all these families; `HasCechAcyclicEmbedding D`: every sheaf embeds into an injective sheaf that is Čech acyclic for them. `embSeq ι` is the short exact sequence $F\to G\to G/F$ of such an embedding.
--
--   These are the inputs of Cartan's lemma (Čech-acyclic sheaves have vanishing higher cohomology on $\mathfrak B$), proved with them elsewhere.
-- source:
--   Auxiliary statement of this formalization (standard sheaf cohomology (Čech methods), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Čech gluing in degree zero and the data of Cartan's lemma for Čech-acyclic sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]

section Transport

variable {U : C} (𝒰 : Family.{u + 1} U)

lemma eqToHom_proj {n : ℕ} {ρ ρ' : Fin (n + 1) → 𝒰.ι} (h : ρ = ρ') (k : Fin (n + 1)) :
    eqToHom (congrArg (nerve 𝒰) h) ≫ proj 𝒰 ρ' k =
      proj 𝒰 ρ k ≫ eqToHom (congrArg 𝒰.V (congrFun h k)) := by
  subst h; simp

lemma eqToHom_base {n : ℕ} {ρ ρ' : Fin (n + 1) → 𝒰.ι} (h : ρ = ρ') :
    eqToHom (congrArg (nerve 𝒰) h) ≫ base 𝒰 ρ' = base 𝒰 ρ := by
  subst h; simp

lemma cochain_transport (F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) {n : ℕ} (x : Cochain 𝒰 F n)
    {ρ ρ' : Fin (n + 1) → 𝒰.ι} (h : ρ = ρ') :
    x ρ = F.map (eqToHom (congrArg (nerve 𝒰) h)).op (x ρ') := by
  subst h; simp

end Transport

variable (J : GrothendieckTopology C)

lemma ofArrows_base_mem {U : C} (𝒰 : Family.{u + 1} U) (h𝒰 : Sieve.ofArrows 𝒰.V 𝒰.π ∈ J U) :
    Sieve.ofArrows (fun τ : Fin 1 → 𝒰.ι ↦ nerve 𝒰 τ) (fun τ ↦ base 𝒰 τ) ∈ J U := by
  refine J.superset_covering ?_ h𝒰
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact ⟨_, WidePullback.lift (𝒰.π i) (fun _ ↦ 𝟙 _) (fun _ ↦ Category.id_comp _),
    base 𝒰 (fun _ ↦ i), ⟨fun _ ↦ i⟩, WidePullback.lift_base _ _ _ _⟩

variable {J}

lemma isSheaf_forget' (G : Sheaf J AddCommGrpCat.{u + 1}) :
    Presieve.IsSheaf J (G.obj ⋙ forget AddCommGrpCat) :=
  (isSheaf_iff_isSheaf_of_type _ _).mp
    ((Presheaf.isSheaf_iff_isSheaf_forget _ G.obj (forget AddCommGrpCat)).mp G.property)

theorem eq_of_base (G : Sheaf J AddCommGrpCat.{u + 1}) {U : C} (𝒰 : Family.{u + 1} U)
    (h𝒰 : Sieve.ofArrows 𝒰.V 𝒰.π ∈ J U) (g g' : ToType (G.obj.obj (op U)))
    (h : ∀ τ : Fin 1 → 𝒰.ι, G.obj.map (base 𝒰 τ).op g = G.obj.map (base 𝒰 τ).op g') :
    g = g' := by
  have hS := isSheaf_forget' G _ (ofArrows_base_mem J 𝒰 h𝒰)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate, Presieve.isSheafFor_arrows_iff] at hS
  have hc : Presieve.Arrows.Compatible (G.obj ⋙ forget AddCommGrpCat)
      (fun τ : Fin 1 → 𝒰.ι ↦ base 𝒰 τ) (fun τ ↦ G.obj.map (base 𝒰 τ).op g) := by
    intro τ₁ τ₂ Z g₁ g₂ hg
    change G.obj.map g₁.op (G.obj.map (base 𝒰 τ₁).op g) = G.obj.map g₂.op (G.obj.map (base 𝒰 τ₂).op g)
    rw [← ConcreteCategory.comp_apply, ← G.obj.map_comp, ← ConcreteCategory.comp_apply,
      ← G.obj.map_comp, ← op_comp, ← op_comp, hg]
  obtain ⟨_, -, huniq⟩ := hS _ hc
  exact (huniq g (fun _ ↦ rfl)).trans (huniq g' (fun τ ↦ (h τ).symm)).symm

section Sections

variable [HasSheafify J AddCommGrpCat.{u + 1}]

lemma sections_exact {S : ShortComplex (Sheaf J AddCommGrpCat.{u + 1})} (hS : S.ShortExact)
    (W : C) {g : ToType (S.X₂.obj.obj (op W))} (hg : S.g.hom.app (op W) g = 0) :
    ∃ f, S.f.hom.app (op W) f = g := by
  let E := sheafToPresheaf J AddCommGrpCat.{u + 1} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{u + 1}).obj (op W)
  have hex : (S.map E).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ hS.fIsKernel E)
  exact (ShortComplex.ab_exact_iff _).mp hex g hg

lemma sections_injective {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G) [Mono ι] (W : C) :
    Function.Injective (ι.hom.app (op W)) := by
  let E := sheafToPresheaf J AddCommGrpCat.{u + 1} ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{u + 1}).obj (op W)
  have : Mono (E.map ι) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).mp this

end Sections

section Cartan

variable [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

variable (J) in

/-- `N` decomposes into members of `𝔅`: the sections of every sheaf on `N` are the product of its sections on the pieces. -/
def Decomp (𝔅 : Set C) (N : C) : Prop :=
  ∃ (ι : Type (u + 1)) (W : ι → C) (f : ∀ j, W j ⟶ N), (∀ j, W j ∈ 𝔅) ∧
    ∀ H : Sheaf J AddCommGrpCat.{u + 1},
      Function.Bijective (fun s : ToType (H.obj.obj (op N)) ↦ fun j ↦ H.obj.map (f j).op s)

lemma Decomp.of_mem {𝔅 : Set C} {N : C} (h : N ∈ 𝔅) : Decomp J 𝔅 N := by
  refine ⟨PUnit, fun _ ↦ N, fun _ ↦ 𝟙 N, fun _ ↦ h, fun H ↦ ⟨fun s t hst ↦ ?_, fun g ↦ ?_⟩⟩
  · have := congr_fun hst PUnit.unit
    simpa using this
  · exact ⟨g PUnit.unit, funext fun _ ↦ by simp⟩

variable (J) in

/-- A set of objects with, for each, covering families refining all covering sieves and whose nerves decompose into members of the set. -/
structure CartanData where

  𝔅 : Set C

  Cov : ∀ U : C, Set (Family.{u + 1} U)
  covering : ∀ U ∈ 𝔅, ∀ 𝒰 ∈ Cov U, Sieve.ofArrows 𝒰.V 𝒰.π ∈ J U
  refines : ∀ U ∈ 𝔅, ∀ S ∈ J U, ∃ 𝒰 ∈ Cov U, ∀ i, S (𝒰.π i)
  nerve_decomp : ∀ U ∈ 𝔅, ∀ 𝒰 ∈ Cov U, ∀ (n : ℕ) (σ : Fin (n + 1) → 𝒰.ι), Decomp J 𝔅 (nerve 𝒰 σ)

variable (D : CartanData J)

/-- The sheaf is Čech acyclic for all the families of the Cartan data. -/
def CechAcyclicFor (F : Sheaf J AddCommGrpCat.{u + 1}) : Prop :=
  ∀ U ∈ D.𝔅, ∀ 𝒰 ∈ D.Cov U, CechAcyclic 𝒰 F.obj

/-- Every sheaf embeds into an injective sheaf that is Čech acyclic for the families of the Cartan data. -/
def HasCechAcyclicEmbedding : Prop :=
  ∀ F : Sheaf J AddCommGrpCat.{u + 1}, ∃ (G : Sheaf J AddCommGrpCat.{u + 1}) (ι : F ⟶ G),
    Mono ι ∧ Injective G ∧ CechAcyclicFor D G

lemma dC_res_zero (G : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) {U : C} (𝒰 : Family.{u + 1} U)
    (s : ToType (G.obj (op U))) :
    dC 𝒰 G 0 (fun τ ↦ G.map (base 𝒰 τ).op s) = 0 := by
  funext σ
  rw [dC_apply, Fin.sum_univ_two, Pi.zero_apply]
  have h : ∀ i : Fin 2, G.map (nerveMap 𝒰 σ (Fin.succAbove i)).op
      (G.map (base 𝒰 (σ ∘ Fin.succAbove i)).op s) = G.map (base 𝒰 σ).op s := fun i ↦ by
    rw [← ConcreteCategory.comp_apply, ← G.map_comp, ← op_comp, nerveMap_base]
  rw [h, h]
  simp

variable {D}

/-- The short exact sequence `F → G → coker` of a monomorphism of sheaves. -/
abbrev embSeq {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G) :
    ShortComplex (Sheaf J AddCommGrpCat.{u + 1}) :=
  ShortComplex.mk ι (cokernel.π ι) (cokernel.condition ι)

lemma embSeq_shortExact {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G) [Mono ι] :
    (embSeq ι).ShortExact where
  exact := ShortComplex.exact_cokernel _

lemma mapCochain_π_ι {F G : Sheaf J AddCommGrpCat.{u + 1}} (ι : F ⟶ G) {U : C}
    (𝒰 : Family.{u + 1} U) {n : ℕ} (e : Cochain 𝒰 F.obj n) :
    mapCochain 𝒰 (cokernel.π ι).hom n (mapCochain 𝒰 ι.hom n e) = 0 := by
  funext σ
  rw [mapCochain_apply, mapCochain_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
  erw [← ObjectProperty.FullSubcategory.comp_hom, cokernel.condition]
  simp

end Cartan

end WeilConjectures.Etale.Cech


