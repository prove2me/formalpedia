-- Prove2me | Definitions.hex_89.hex_51.Def_WeilConjectures_Etale_TorsionInjectiveAcyclic
-- name    : WeilConjectures_Etale_TorsionInjectiveAcyclic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:41.477151+00:00
-- url     : https://prove2.me/theorems/8951bf67-1d11-5f90-b667-95632417bc4a
-- title:
--   n-torsion of injective objects is acyclic for objects without n-torsion, and for free sheaves
-- statement:
--   Let $I$ be an injective object of an abelian category and $I[n]=\ker(n:I\to I)$ (`tors I n`), with the short exact sequence $0\to I[n]\to I\xrightarrow{n}I\to0$ when $n$ is an epimorphism (`torsSeq`).
--   - If $n:A\to A$ is a monomorphism and $n:I\to I$ an epimorphism, then $\operatorname{Ext}^{q+1}(A,I[n])=0$.
--   - For abelian sheaves on a site: $n$ is injective on free abelian groups, hence a monomorphism on free presheaves and free sheaves $\mathbb Z[U]$; $n\ne0$ is an epimorphism on injective sheaves. Hence $\operatorname{Ext}^{q+1}(\mathbb Z[U],I[n])=0$.
-- source:
--   Auxiliary statement of this formalization (standard homological algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a5.hex_34.Def_WeilConjectures_Etale_ExtFilteredColimits
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # n-torsion of injective objects is acyclic for objects without n-torsion, and for free sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.LambdaInj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe w v u

section Abstract

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The `n`-torsion `ker (n • 𝟙 I)` of an object. -/
abbrev tors (I : C) (n : ℕ) : C := kernel (n • 𝟙 I)

/-- The sequence `I[n] → I → I` given by multiplication by `n`. -/
abbrev torsSeq (I : C) (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (n • 𝟙 I)) (n • 𝟙 I) (kernel.condition _)

lemma torsSeq_shortExact (I : C) (n : ℕ) (hI : Epi (n • 𝟙 I)) : (torsSeq I n).ShortExact where
  exact := ShortComplex.exact_kernel _
  mono_f := inferInstance
  epi_g := hI

variable [HasExt.{w} C]

theorem ext_tors_subsingleton {A I : C} [Injective I] (n : ℕ) (hA : Mono (n • 𝟙 A))
    (hI : Epi (n • 𝟙 I)) (q : ℕ) : Subsingleton (Ext A (tors I n) (q + 1)) := by
  have hS := torsSeq_shortExact I n hI
  suffices h : ∀ z : Ext A (tors I n) (q + 1), z = 0 from ⟨fun x y ↦ by rw [h x, h y]⟩
  intro z
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ A hS z (Ext.eq_zero_of_injective _) rfl
  change CohColim.delta hS y = 0
  cases q with
  | zero =>
    obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective A I).2 y
    let ψ := Injective.factorThru φ (n • 𝟙 A)
    have hψ : ψ ≫ (torsSeq I n).g = φ := by
      change ψ ≫ (n • 𝟙 I) = φ
      rw [Preadditive.comp_nsmul, Category.comp_id]
      conv_rhs => rw [← Injective.comp_factorThru φ (n • 𝟙 A)]
      rw [Preadditive.nsmul_comp, Category.id_comp]
    have h1 : CohColim.push (torsSeq I n).g (Ext.mk₀ ψ) = Ext.mk₀ φ := by
      rw [CohColim.push_apply, Ext.mk₀_comp_mk₀, hψ]
    rw [← h1]
    exact CohColim.delta_push_g hS _
  | succ q =>
    rw [Ext.eq_zero_of_injective y, map_zero]

end Abstract

section Sheaf

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

lemma nsmul_injective_freeAbelianGroup (X : Type*) {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun x : FreeAbelianGroup X ↦ n • x) := by
  intro x y h
  apply (FreeAbelianGroup.equivFinsupp X).injective
  ext a
  have e := congrArg (fun z ↦ FreeAbelianGroup.equivFinsupp X z a) h
  simp only [map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at e
  exact mul_left_cancel₀ (by exact_mod_cast hn) e

lemma mono_nsmul_freePresheaf (U : C) {n : ℕ} (hn : n ≠ 0) :
    Mono (n • 𝟙 (freePresheaf U)) := by
  suffices h : ∀ V, Mono ((n • 𝟙 (freePresheaf U)).app V) from NatTrans.mono_of_mono_app _
  intro V
  rw [NatTrans.app_nsmul, NatTrans.id_app, AddCommGrpCat.mono_iff_injective]
  intro x y hxy
  have h1 : ∀ z : ToType ((freePresheaf U).obj V), (n • 𝟙 ((freePresheaf U).obj V)) z = n • z :=
    fun z ↦ by simp [AddCommGrpCat.hom_nsmul]
  rw [h1, h1] at hxy
  exact nsmul_injective_freeAbelianGroup _ hn hxy

lemma mono_nsmul_freeSheaf (U : C) {n : ℕ} (hn : n ≠ 0) : Mono (n • 𝟙 (freeSheaf J U)) := by
  have h : n • 𝟙 (freeSheaf J U) = (presheafToSheaf J Ab.{u + 1}).map (n • 𝟙 (freePresheaf U)) := by
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]; rfl
  rw [h]
  have := mono_nsmul_freePresheaf U hn
  infer_instance

lemma surjective_nsmul_app (I : Sheaf J Ab.{u + 1}) [Injective I] {n : ℕ} (hn : n ≠ 0) (U : C) :
    Function.Surjective ((n • 𝟙 I).hom.app (op U)) := by
  intro s
  have := mono_nsmul_freeSheaf J U hn
  let φ := (homFreeSheafEquiv J U I).symm s
  let ψ := Injective.factorThru φ (n • 𝟙 (freeSheaf J U))
  refine ⟨homFreeSheafEquiv J U I ψ, ?_⟩
  rw [← homFreeSheafEquiv_comp]
  have hψ : ψ ≫ (n • 𝟙 I) = φ := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
    conv_rhs => rw [← Injective.comp_factorThru φ (n • 𝟙 (freeSheaf J U))]
    rw [Preadditive.nsmul_comp, Category.id_comp]
  rw [hψ, Equiv.apply_symm_apply]

lemma epi_nsmul_of_injective (I : Sheaf J Ab.{u + 1}) [Injective I] {n : ℕ} (hn : n ≠ 0) :
    Epi (n • 𝟙 I) := by
  have : Sheaf.IsLocallySurjective (n • 𝟙 I) :=
    Presheaf.isLocallySurjective_of_surjective (J := J) (n • 𝟙 I).hom
      fun (U : Cᵒᵖ) ↦ surjective_nsmul_app J I hn U.unop
  exact Sheaf.epi_of_isLocallySurjective _

variable [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

theorem ext_free_tors_subsingleton (I : Sheaf J Ab.{u + 1}) [Injective I] {n : ℕ} (hn : n ≠ 0)
    (U : C) (q : ℕ) : Subsingleton (Ext (freeSheaf J U) (tors I n) (q + 1)) :=
  ext_tors_subsingleton n (mono_nsmul_freeSheaf J U hn) (epi_nsmul_of_injective J I hn) q

end Sheaf

end WeilConjectures.Etale.LambdaInj


