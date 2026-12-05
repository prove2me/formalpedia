-- Prove2me | Definitions.hex_df.hex_14.Def_WeilConjectures_Etale_ExtTorsDuality
-- name    : WeilConjectures_Etale_ExtTorsDuality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:11.440396+00:00
-- url     : https://prove2.me/theorems/df1403bc-2722-52b5-820e-cec9f6d9df35
-- title:
--   Ext from Z/n and cohomology of n-torsion
-- statement:
--   Let $\mathcal C$ be abelian, $n\ge1$, $B$ an object and $A=\operatorname{coker}(n:B\to B)$. For every $G$ on which $n$ is an epimorphism, there are natural isomorphisms $\operatorname{Ext}^s(A,G)\simeq\operatorname{Ext}^s(B,G[n])$, where $G[n]=\ker(n:G\to G)$, built degree by degree by dimension shifting (`stage`), compatible with connecting maps (`stage_delta`), with exact functors (`stage_map`) and with change of $n$ (`stage_level`). For $A=\mathbb Z/n$, $B=\mathbb Z$ this gives $\operatorname{Ext}^s(\mathbb Z/n,G)=H^s(G[n])$.
-- source:
--   Milne, Lectures on Étale Cohomology, 14.20–14.21; SGA 4, Exp. XVIII, 3.2.6; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a5.hex_34.Def_WeilConjectures_Etale_ExtFilteredColimits
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_89.hex_51.Def_WeilConjectures_Etale_TorsionInjectiveAcyclic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Ext from Z/n and cohomology of n-torsion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace WeilConjectures.Etale.ExtTors

open LambdaInj

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

section Tors

variable (n : ℕ)

lemma nsmul_comm {G H : C} (f : G ⟶ H) : (n • 𝟙 G) ≫ f = f ≫ (n • 𝟙 H) := by
  rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

abbrev torsMap {G H : C} (f : G ⟶ H) : tors G n ⟶ tors H n :=
  kernel.map (n • 𝟙 G) (n • 𝟙 H) f f (nsmul_comm n f)

@[reassoc (attr := simp)]
lemma torsMap_ι {G H : C} (f : G ⟶ H) :
    torsMap n f ≫ kernel.ι (n • 𝟙 H) = kernel.ι (n • 𝟙 G) ≫ f := by
  simp [torsMap]

lemma torsMap_comp {G H K : C} (f : G ⟶ H) (g : H ⟶ K) :
    torsMap n (f ≫ g) = torsMap n f ≫ torsMap n g := by
  ext; simp

lemma torsMap_zero (G H : C) : torsMap n (0 : G ⟶ H) = 0 := by
  ext; simp

abbrev torsSC (S : ShortComplex C) : ShortComplex C :=
  ShortComplex.mk (torsMap n S.f) (torsMap n S.g) (by rw [← torsMap_comp, S.zero, torsMap_zero])

lemma torsSC_shortExact {S : ShortComplex C} (hS : S.ShortExact) (h1 : Epi (n • 𝟙 S.X₁)) :
    (torsSC n S).ShortExact := by
  have := hS.mono_f
  have := hS.epi_g
  have hmono : Mono (torsMap n S.f) := by
    have : Mono (torsMap n S.f ≫ kernel.ι (n • 𝟙 S.X₂)) := by
      rw [torsMap_ι]; infer_instance
    exact mono_of_mono _ (kernel.ι (n • 𝟙 S.X₂))
  refine { exact := ?_, mono_f := hmono, epi_g := ?_ }
  · rw [ShortComplex.exact_iff_exact_up_to_refinements]
    intro A w hw
    have hw' : (w ≫ kernel.ι (n • 𝟙 S.X₂)) ≫ S.g = 0 := by
      have hw2 : (w ≫ torsMap n S.g) ≫ kernel.ι (n • 𝟙 S.X₃) = 0 := by
        rw [hw, zero_comp]
      simpa only [Category.assoc, torsMap_ι] using hw2
    obtain ⟨A', π, hπ, x₁, hx₁⟩ := hS.exact.exact_up_to_refinements _ hw'
    have hx₁n : x₁ ≫ (n • 𝟙 S.X₁) = 0 := by
      rw [← cancel_mono S.f, zero_comp, Category.assoc, nsmul_comm, ← Category.assoc, ← hx₁]
      simp only [Category.assoc, kernel.condition, comp_zero]
    refine ⟨A', π, hπ, kernel.lift _ x₁ hx₁n, ?_⟩
    rw [← cancel_mono (kernel.ι (n • 𝟙 S.X₂))]
    simp only [Category.assoc, torsMap_ι, kernel.lift_ι_assoc]
    exact hx₁
  · rw [epi_iff_surjective_up_to_refinements]
    intro A y
    obtain ⟨A₁, π₁, hπ₁, x₂, hx₂⟩ :=
      surjective_up_to_refinements_of_epi S.g (y ≫ kernel.ι (n • 𝟙 S.X₃))
    have h2 : (x₂ ≫ (n • 𝟙 S.X₂)) ≫ S.g = 0 := by
      rw [Category.assoc, nsmul_comm, ← Category.assoc, ← hx₂]
      simp only [Category.assoc, kernel.condition, comp_zero]
    obtain ⟨A₂, π₂, hπ₂, x₁, hx₁⟩ := hS.exact.exact_up_to_refinements _ h2
    obtain ⟨A₃, π₃, hπ₃, x₁', hx₁'⟩ := surjective_up_to_refinements_of_epi (n • 𝟙 S.X₁) x₁
    have e1 : π₃ ≫ π₂ ≫ x₂ ≫ (n • 𝟙 S.X₂) = x₁' ≫ (n • 𝟙 S.X₁) ≫ S.f := by
      rw [hx₁, ← Category.assoc, hx₁', Category.assoc]
    have hz : (π₃ ≫ π₂ ≫ x₂ - x₁' ≫ S.f) ≫ (n • 𝟙 S.X₂) = 0 := by
      simp only [Preadditive.sub_comp, Category.assoc]
      rw [e1, ← nsmul_comm n S.f, sub_self]
    refine ⟨A₃, π₃ ≫ π₂ ≫ π₁, inferInstance, kernel.lift _ _ hz, ?_⟩
    rw [← cancel_mono (kernel.ι (n • 𝟙 S.X₃))]
    simp only [Category.assoc, torsMap_ι, kernel.lift_ι_assoc, Preadditive.sub_comp,
      ShortComplex.zero, comp_zero, sub_zero]
    rw [hx₂]

end Tors

section Duality

variable [HasExt.{w} C] [EnoughInjectives C]

lemma comp_assoc_mk₀ {X Y Z W : C} {a : ℕ} (α : Ext.{w} X Y a) (β : Ext.{w} Y Z 1) (f : Z ⟶ W) :
    (α.comp β rfl).comp (Ext.mk₀ f) (add_zero (a + 1)) =
      α.comp (β.comp (Ext.mk₀ f) (add_zero 1)) rfl :=
  Ext.comp_assoc _ _ _ _ _ (by omega)

lemma comp_mk₀_assoc {X Y Z W : C} {a : ℕ} (α : Ext.{w} X Y a) (f : Y ⟶ Z) (β : Ext.{w} Z W 1) :
    (α.comp (Ext.mk₀ f) (add_zero a)).comp β rfl =
      α.comp ((Ext.mk₀ f).comp β (zero_add 1)) rfl :=
  Ext.comp_assoc _ _ _ _ _ (by omega)

lemma postcomp_apply' {X Y Z : C} {m a b : ℕ} (β : Ext.{w} Y Z m) (h : a + m = b)
    (α : Ext.{w} X Y a) : β.postcomp X h α = α.comp β h := rfl

lemma addEquiv₀_mk₀ {X Y : C} (f : X ⟶ Y) : Ext.addEquiv₀ (Ext.mk₀.{w} f) = f :=
  (Ext.mk₀_bijective X Y).1 (Ext.mk₀_addEquiv₀_apply _)

variable (n : ℕ)

abbrev hull (G : C) : ShortComplex C :=
  ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)

lemma hull_shortExact (G : C) : (hull G).ShortExact where
  exact := ShortComplex.exact_cokernel _
  mono_f := inferInstance
  epi_g := inferInstance

variable {n}

lemma epi_nsmul_cokernel {G : C} (hI : Epi (n • 𝟙 (Injective.under G))) :
    Epi (n • 𝟙 (cokernel (Injective.ι G))) := by
  have : Epi (cokernel.π (Injective.ι G) ≫ (n • 𝟙 (cokernel (Injective.ι G)))) := by
    rw [← nsmul_comm]; infer_instance
  exact epi_of_epi (cokernel.π (Injective.ι G)) _

variable (n) (A B : C)

structure Stage (s : ℕ) where

  e : ∀ G : C, Epi (n • 𝟙 G) → (Ext.{w} A G s →+ Ext.{w} B (tors G n) s)
  bij : ∀ G hG, Function.Bijective (e G hG)
  nat : ∀ (G H : C) (hG : Epi (n • 𝟙 G)) (hH : Epi (n • 𝟙 H)) (f : G ⟶ H) (x : Ext.{w} A G s),
    e H hH (x.comp (Ext.mk₀ f) (add_zero s)) = (e G hG x).comp (Ext.mk₀ (torsMap n f)) (add_zero s)

variable {n A B} (π : B ⟶ A) (hπ : (n • 𝟙 B) ≫ π = 0)

def phi0 (G : C) : (A ⟶ G) →+ (B ⟶ tors G n) where
  toFun f := kernel.lift _ (π ≫ f) (by
    rw [Category.assoc, ← nsmul_comm, ← Category.assoc, ← nsmul_comm, hπ, zero_comp])
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

@[reassoc (attr := simp)]
lemma phi0_ι (G : C) (f : A ⟶ G) : phi0 π hπ G f ≫ kernel.ι (n • 𝟙 G) = π ≫ f :=
  kernel.lift_ι _ _ _

variable (hA : (ShortComplex.mk _ _ hπ).ShortExact)

include hA in
lemma phi0_bijective (G : C) : Function.Bijective (phi0 π hπ G) := by
  have := hA.epi_g
  refine ⟨fun f f' h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (· ≫ kernel.ι (n • 𝟙 G)) h
    simp only [phi0_ι] at h'
    exact (cancel_epi π).1 h'
  · have hk : (n • 𝟙 B) ≫ (h ≫ kernel.ι (n • 𝟙 G)) = 0 := by
      rw [← Category.assoc, nsmul_comm, Category.assoc, nsmul_comm, kernel.condition, comp_zero]
    refine ⟨hA.exact.desc (h ≫ kernel.ι (n • 𝟙 G)) hk, ?_⟩
    rw [← cancel_mono (kernel.ι (n • 𝟙 G)), phi0_ι]
    exact hA.exact.g_desc _ _

def e0 (G : C) : Ext.{w} A G 0 →+ Ext.{w} B (tors G n) 0 where
  toFun x := Ext.mk₀ (phi0 π hπ G (Ext.addEquiv₀ x))
  map_zero' := by simp
  map_add' x y := by simp [Ext.mk₀_add]

lemma e0_mk₀ (G : C) (a : A ⟶ G) : e0 π hπ G (Ext.mk₀ a) = Ext.mk₀ (phi0 π hπ G a) := by
  show Ext.mk₀ _ = _
  rw [addEquiv₀_mk₀]

def stage0 : Stage n A B 0 where
  e G _ := e0 π hπ G
  bij G _ := (Ext.mk₀_bijective _ _).comp
    ((phi0_bijective π hπ hA G).comp Ext.addEquiv₀.bijective)
  nat G H _ _ f x := by
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective A G).2 x
    show e0 π hπ H _ = (e0 π hπ G _).comp _ _
    rw [Ext.mk₀_comp_mk₀, e0_mk₀, e0_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    ext
    simp

lemma stage0_e_mk₀ (G : C) (hG : Epi (n • 𝟙 G)) (a : A ⟶ G) :
    (stage0 π hπ hA).e G hG (Ext.mk₀ a) = Ext.mk₀ (phi0 π hπ G a) :=
  e0_mk₀ π hπ G a

variable (hInj : ∀ I : C, Injective I → Epi (n • 𝟙 I))

section Succ

variable {π hπ hA hInj} {s : ℕ} (st : Stage n A B s)

abbrev deltaT (G : C) : Ext.{w} A (cokernel (Injective.ι G)) s →+ Ext.{w} A G (s + 1) :=
  (hull_shortExact G).extClass.postcomp A rfl

abbrev deltaU (G : C) (hG : Epi (n • 𝟙 G)) :
    Ext.{w} B (tors (cokernel (Injective.ι G)) n) s →+ Ext.{w} B (tors G n) (s + 1) :=
  (torsSC_shortExact n (hull_shortExact G) hG).extClass.postcomp B rfl

lemma deltaT_surjective (G : C) : Function.Surjective (deltaT (A := A) (s := s) G) := fun x ↦
  Ext.covariant_sequence_exact₁ A (hull_shortExact G) x (Ext.eq_zero_of_injective _) rfl

include hA hInj in
lemma deltaU_surjective (G : C) (hG : Epi (n • 𝟙 G)) :
    Function.Surjective (deltaU (B := B) (s := s) G hG) := fun x ↦ by
  have hsub := ext_tors_subsingleton (A := B) (I := Injective.under G) n hA.mono_f
    (hInj _ inferInstance) s
  exact Ext.covariant_sequence_exact₁ B (torsSC_shortExact n (hull_shortExact G) hG) x
    (Subsingleton.elim _ _) rfl

include hInj in
lemma well (G : C) (hG : Epi (n • 𝟙 G)) (y y' : Ext.{w} A (cokernel (Injective.ι G)) s)
    (h : deltaT G y = deltaT G y') :
    deltaU G hG (st.e _ (epi_nsmul_cokernel (hInj _ inferInstance)) y) =
      deltaU G hG (st.e _ (epi_nsmul_cokernel (hInj _ inferInstance)) y') := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  have h0 : (y - y').comp (hull_shortExact G).extClass rfl = 0 := by
    rw [← postcomp_apply', map_sub, sub_eq_zero]; exact h
  obtain ⟨t, ht⟩ := Ext.covariant_sequence_exact₃ A (hull_shortExact G) (y - y') rfl h0
  rw [← ht, st.nat _ _ (hInj _ inferInstance) (epi_nsmul_cokernel (hInj _ inferInstance))]
  rw [postcomp_apply', comp_mk₀_assoc]
  have := (torsSC_shortExact n (hull_shortExact G) hG).comp_extClass
  change _ = (0 : Ext.{w} B (tors G n) (s + 1))
  rw [show (Ext.mk₀ (torsMap n (cokernel.π (Injective.ι G)))).comp
      (torsSC_shortExact n (hull_shortExact G) hG).extClass (zero_add 1) = 0 from this,
    Ext.comp_zero]

def succFun (G : C) (hG : Epi (n • 𝟙 G)) (x : Ext.{w} A G (s + 1)) : Ext.{w} B (tors G n) (s + 1) :=
  deltaU G hG (st.e _ (epi_nsmul_cokernel (hInj _ inferInstance))
    (deltaT_surjective (A := A) G x).choose)

include hInj in
lemma succFun_delta (G : C) (hG : Epi (n • 𝟙 G)) (y : Ext.{w} A (cokernel (Injective.ι G)) s) :
    succFun (hInj := hInj) st G hG (deltaT G y) =
      deltaU G hG (st.e _ (epi_nsmul_cokernel (hInj _ inferInstance)) y) :=
  well (hInj := hInj) st G hG _ _ (deltaT_surjective (A := A) G (deltaT G y)).choose_spec

def stageSucc : Stage n A B (s + 1) where
  e G hG :=
    { toFun := succFun (hInj := hInj) st G hG
      map_zero' := by
        rw [← map_zero (deltaT (A := A) (s := s) G), succFun_delta, map_zero, map_zero]
      map_add' x x' := by
        obtain ⟨y, rfl⟩ := deltaT_surjective (A := A) (s := s) G x
        obtain ⟨y', rfl⟩ := deltaT_surjective (A := A) (s := s) G x'
        rw [← map_add, succFun_delta, succFun_delta, succFun_delta, map_add, map_add] }
  bij G hG := by
    have hG' := epi_nsmul_cokernel (hInj (Injective.under G) inferInstance)
    refine ⟨?_, ?_⟩
    · intro x x' hxx'
      obtain ⟨y, rfl⟩ := deltaT_surjective (A := A) (s := s) G x
      obtain ⟨y', rfl⟩ := deltaT_surjective (A := A) (s := s) G x'
      change succFun (hInj := hInj) st G hG _ = succFun (hInj := hInj) st G hG _ at hxx'
      rw [succFun_delta, succFun_delta, ← sub_eq_zero, ← map_sub, ← map_sub] at hxx'
      obtain ⟨u, hu⟩ := Ext.covariant_sequence_exact₃ B
        (torsSC_shortExact n (hull_shortExact G) hG) _ rfl hxx'
      obtain ⟨t, rfl⟩ := (st.bij _ (hInj (Injective.under G) inferInstance)).2 u
      rw [← st.nat _ _ (hInj _ inferInstance) hG'] at hu
      have ht := (st.bij _ hG').1 hu
      rw [← sub_eq_zero, ← map_sub, ← ht, postcomp_apply', comp_mk₀_assoc,
        (hull_shortExact G).comp_extClass, Ext.comp_zero]
    · intro v
      obtain ⟨w', rfl⟩ := deltaU_surjective (hA := hA) (hInj := hInj) (s := s) G hG v
      obtain ⟨y, rfl⟩ := (st.bij _ hG').2 w'
      exact ⟨deltaT G y, succFun_delta (hInj := hInj) st G hG y⟩
  nat G H hG hH f x := by
    have hG' := epi_nsmul_cokernel (hInj (Injective.under G) inferInstance)
    have hH' := epi_nsmul_cokernel (hInj (Injective.under H) inferInstance)
    obtain ⟨f₂, h₁₂⟩ : ∃ f₂ : Injective.under G ⟶ Injective.under H,
        Injective.ι G ≫ f₂ = f ≫ Injective.ι H :=
      ⟨Injective.factorThru _ _, Injective.comp_factorThru _ _⟩
    obtain ⟨f₃, hf₃⟩ : ∃ f₃ : cokernel (Injective.ι G) ⟶ cokernel (Injective.ι H),
        cokernel.π _ ≫ f₃ = f₂ ≫ cokernel.π _ :=
      ⟨cokernel.desc _ (f₂ ≫ cokernel.π _) (by
        rw [← Category.assoc, h₁₂, Category.assoc, cokernel.condition, comp_zero]),
        cokernel.π_desc _ _ _⟩
    have hn := (hull_shortExact G).extClass_naturality (hull_shortExact H)
      { τ₁ := f, τ₂ := f₂, τ₃ := f₃, comm₁₂ := h₁₂.symm, comm₂₃ := hf₃.symm }
    have hnt := (torsSC_shortExact n (hull_shortExact G) hG).extClass_naturality
      (torsSC_shortExact n (hull_shortExact H) hH)
      { τ₁ := torsMap n f, τ₂ := torsMap n f₂, τ₃ := torsMap n f₃
        comm₁₂ := by
          show torsMap n f ≫ torsMap n (Injective.ι H) = torsMap n (Injective.ι G) ≫ torsMap n f₂
          rw [← torsMap_comp, ← torsMap_comp, h₁₂]
        comm₂₃ := by
          show torsMap n f₂ ≫ torsMap n (cokernel.π (Injective.ι H)) =
            torsMap n (cokernel.π (Injective.ι G)) ≫ torsMap n f₃
          rw [← torsMap_comp, ← torsMap_comp, hf₃] }
    dsimp only at hn hnt
    obtain ⟨y, rfl⟩ := deltaT_surjective (A := A) (s := s) G x
    show succFun (hInj := hInj) st H hH _ = (succFun (hInj := hInj) st G hG _).comp _ _
    have e1 : (deltaT G y).comp (Ext.mk₀ f) (add_zero (s + 1)) =
        deltaT H (y.comp (Ext.mk₀ f₃) (add_zero s)) := by
      simp only [postcomp_apply']
      rw [comp_assoc_mk₀, comp_mk₀_assoc, hn]
    rw [e1, succFun_delta, succFun_delta, st.nat _ _ hG' hH' f₃]
    simp only [postcomp_apply']
    rw [comp_mk₀_assoc, comp_assoc_mk₀, hnt]

end Succ

def stage : ∀ s, Stage n A B s
  | 0 => stage0 π hπ hA
  | s + 1 => stageSucc (hA := hA) (hInj := hInj) (stage s)

lemma stage_zero_e_mk₀ (G : C) (hG : Epi (n • 𝟙 G)) (a : A ⟶ G) :
    (stage π hπ hA hInj 0).e G hG (Ext.mk₀ a) = Ext.mk₀ (phi0 π hπ G a) :=
  e0_mk₀ π hπ G a

lemma stage_succ_e (s : ℕ) (G : C) (hG : Epi (n • 𝟙 G))
    (y : Ext.{w} A (cokernel (Injective.ι G)) s) :
    (stage π hπ hA hInj (s + 1)).e G hG (deltaT G y) =
      deltaU G hG ((stage π hπ hA hInj s).e _ (epi_nsmul_cokernel (hInj _ inferInstance)) y) :=
  succFun_delta (hInj := hInj) _ G hG y

omit [HasExt C] [EnoughInjectives C] in
lemma torsMap_id (n : ℕ) (G : C) : torsMap n (𝟙 G) = 𝟙 _ := by
  ext; simp

theorem stage_delta (s : ℕ) {S : ShortComplex C} (hS : S.ShortExact) (h1 : Epi (n • 𝟙 S.X₁))
    (h3 : Epi (n • 𝟙 S.X₃)) (y : Ext.{w} A S.X₃ s) :
    (stage π hπ hA hInj (s + 1)).e S.X₁ h1 (y.comp hS.extClass rfl) =
      ((stage π hπ hA hInj s).e S.X₃ h3 y).comp (torsSC_shortExact n hS h1).extClass rfl := by
  have := hS.mono_f
  have := hS.epi_g
  obtain ⟨f₂, hf₂⟩ : ∃ f₂ : S.X₂ ⟶ Injective.under S.X₁, S.f ≫ f₂ = Injective.ι S.X₁ :=
    ⟨Injective.factorThru _ _, Injective.comp_factorThru _ _⟩
  obtain ⟨f₃, hf₃⟩ : ∃ f₃ : S.X₃ ⟶ cokernel (Injective.ι S.X₁), S.g ≫ f₃ = f₂ ≫ cokernel.π _ :=
    ⟨hS.exact.desc (f₂ ≫ cokernel.π _) (by rw [← Category.assoc, hf₂, cokernel.condition]),
      hS.exact.g_desc _ _⟩
  have hn := hS.extClass_naturality (hull_shortExact S.X₁)
    { τ₁ := 𝟙 S.X₁, τ₂ := f₂, τ₃ := f₃
      comm₁₂ := by
        show 𝟙 S.X₁ ≫ Injective.ι S.X₁ = S.f ≫ f₂
        rw [Category.id_comp, hf₂]
      comm₂₃ := hf₃.symm }
  have hnt := (torsSC_shortExact n hS h1).extClass_naturality
    (torsSC_shortExact n (hull_shortExact S.X₁) h1)
    { τ₁ := torsMap n (𝟙 S.X₁), τ₂ := torsMap n f₂, τ₃ := torsMap n f₃
      comm₁₂ := by
        show torsMap n (𝟙 S.X₁) ≫ torsMap n (Injective.ι S.X₁) = torsMap n S.f ≫ torsMap n f₂
        rw [← torsMap_comp, ← torsMap_comp, Category.id_comp, hf₂]
      comm₂₃ := by
        show torsMap n f₂ ≫ torsMap n (cokernel.π (Injective.ι S.X₁)) =
          torsMap n S.g ≫ torsMap n f₃
        rw [← torsMap_comp, ← torsMap_comp, hf₃] }
  dsimp only at hn hnt
  rw [Ext.comp_mk₀_id] at hn
  rw [torsMap_id, Ext.comp_mk₀_id] at hnt
  have hG' := epi_nsmul_cokernel (hInj (Injective.under S.X₁) inferInstance)
  have e1 : y.comp hS.extClass rfl = deltaT S.X₁ (y.comp (Ext.mk₀ f₃) (add_zero s)) := by
    simp only [postcomp_apply']
    rw [comp_mk₀_assoc, ← hn]
  rw [e1, stage_succ_e, (stage π hπ hA hInj s).nat _ _ h3 hG' f₃]
  simp only [postcomp_apply']
  rw [comp_mk₀_assoc, ← hnt]

section Map

variable (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasExt C] [EnoughInjectives C] in
lemma F_nsmul (m : ℕ) (G : C) : F.map (m • 𝟙 G) = m • 𝟙 (F.obj G) := by
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

omit [HasExt C] [EnoughInjectives C] in
lemma epi_F (m : ℕ) {G : C} (hG : Epi (m • 𝟙 G)) : Epi (m • 𝟙 (F.obj G)) := by
  rw [← F_nsmul]; infer_instance

def tIso (m : ℕ) (G : C) : F.obj (tors G m) ≅ tors (F.obj G) m :=
  PreservesKernel.iso F (m • 𝟙 G) ≪≫ kernelIsoOfEq (F_nsmul F m G)

omit [HasExt C] [EnoughInjectives C] in
@[reassoc (attr := simp)]
lemma tIso_hom_ι (m : ℕ) (G : C) :
    (tIso F m G).hom ≫ kernel.ι (m • 𝟙 (F.obj G)) = F.map (kernel.ι (m • 𝟙 G)) := by
  rw [tIso, Iso.trans_hom, Category.assoc, kernelIsoOfEq_hom_comp_ι, PreservesKernel.iso_hom,
    kernelComparison_comp_ι]

omit [HasExt C] [EnoughInjectives C] in
lemma tIso_nat (m : ℕ) {G H : C} (f : G ⟶ H) :
    F.map (torsMap m f) ≫ (tIso F m H).hom = (tIso F m G).hom ≫ torsMap m (F.map f) := by
  rw [← cancel_mono (kernel.ι (m • 𝟙 (F.obj H)))]
  simp only [Category.assoc]
  rw [tIso_hom_ι, torsMap_ι, ← Category.assoc, tIso_hom_ι, ← F.map_comp, torsMap_ι, F.map_comp]

variable (cA : F.obj A ≅ A) (cB : F.obj B ≅ B)

def tT (G : C) {s : ℕ} (x : Ext.{w} A G s) : Ext.{w} A (F.obj G) s :=
  (Ext.mk₀ cA.inv).comp (x.mapExactFunctor F) (zero_add s)

def tU (m : ℕ) (G : C) {s : ℕ} (u : Ext.{w} B (tors G m) s) : Ext.{w} B (tors (F.obj G) m) s :=
  (Ext.mk₀ cB.inv).comp ((u.mapExactFunctor F).comp (Ext.mk₀ (tIso F m G).hom) (add_zero s))
    (zero_add s)

theorem stage_map (hc : π ≫ cA.inv = cB.inv ≫ F.map π) (s : ℕ) :
    ∀ (G : C) (hG : Epi (n • 𝟙 G)) (x : Ext.{w} A G s),
      (stage π hπ hA hInj s).e (F.obj G) (epi_F F n hG) (tT F cA G x) =
        tU F cB n G ((stage π hπ hA hInj s).e G hG x) := by
  induction s with
  | zero =>
    intro G hG x
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective A G).2 x
    simp only [tT, tU]
    rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, stage_zero_e_mk₀, stage_zero_e_mk₀,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    rw [← cancel_mono (kernel.ι (n • 𝟙 (F.obj G)))]
    simp only [phi0_ι, Category.assoc, tIso_hom_ι]
    rw [← F.map_comp, phi0_ι, F.map_comp, ← Category.assoc, hc, Category.assoc]
  | succ s ih =>
    intro G hG x
    have hG' := epi_nsmul_cokernel (hInj (Injective.under G) inferInstance)
    obtain ⟨y, rfl⟩ := deltaT_surjective (A := A) (s := s) G x
    have hSF : (ShortComplex.mk (F.map (Injective.ι G)) (F.map (cokernel.π (Injective.ι G)))
        (by rw [← F.map_comp, cokernel.condition, F.map_zero])).ShortExact :=
      (hull_shortExact G).map_of_exact F
    have e1 : tT F cA G (deltaT G y) = (tT F cA _ y).comp hSF.extClass rfl := by
      simp only [tT, postcomp_apply', Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass]
      exact (Ext.comp_assoc _ _ _ _ _ (by omega)).symm
    rw [e1, stage_delta π hπ hA hInj s hSF (epi_F F n hG) (epi_F F n hG'), ih _ hG', stage_succ_e]
    have htF : (ShortComplex.mk (F.map (torsMap n (Injective.ι G)))
        (F.map (torsMap n (cokernel.π (Injective.ι G))))
        (by rw [← F.map_comp, ← torsMap_comp, cokernel.condition, torsMap_zero,
          F.map_zero])).ShortExact :=
      (torsSC_shortExact n (hull_shortExact G) hG).map_of_exact F
    have hmE : (torsSC_shortExact n (hull_shortExact G) hG).extClass.mapExactFunctor F =
        htF.extClass :=
      Ext.mapExactFunctor_extClass F _
    have hnt := htF.extClass_naturality (torsSC_shortExact n hSF (epi_F F n hG))
      { τ₁ := (tIso F n G).hom, τ₂ := (tIso F n (Injective.under G)).hom,
        τ₃ := (tIso F n (cokernel (Injective.ι G))).hom
        comm₁₂ := (tIso_nat F n _).symm
        comm₂₃ := (tIso_nat F n _).symm }
    dsimp only at hnt
    simp only [tU, postcomp_apply', Ext.mapExactFunctor_comp, hmE]
    rw [Ext.comp_assoc (Ext.mk₀ cB.inv) _ _ (zero_add s) (rfl : s + 1 = s + 1) (by omega),
      comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero, hnt]

end Map

end Duality

section Level

variable [HasExt.{w} C] [EnoughInjectives C]
variable {n₁ n₂ m : ℕ} {A₁ A₂ B : C} (a : A₁ ⟶ A₂)
  (π₁ : B ⟶ A₁) (hπ₁ : (n₁ • 𝟙 B) ≫ π₁ = 0) (hA₁ : (ShortComplex.mk _ _ hπ₁).ShortExact)
  (hInj₁ : ∀ I : C, Injective I → Epi (n₁ • 𝟙 I))
  (π₂ : B ⟶ A₂) (hπ₂ : (n₂ • 𝟙 B) ≫ π₂ = 0) (hA₂ : (ShortComplex.mk _ _ hπ₂).ShortExact)
  (hInj₂ : ∀ I : C, Injective I → Epi (n₂ • 𝟙 I))
  (hm : m * n₁ = n₂)

def torsMul (G : C) : tors G n₂ ⟶ tors G n₁ :=
  kernel.lift _ (kernel.ι (n₂ • 𝟙 G) ≫ (m • 𝟙 G)) (by
    rw [Category.assoc, Preadditive.nsmul_comp, Category.id_comp, smul_smul, hm, kernel.condition])

@[reassoc (attr := simp)]
lemma torsMul_ι (G : C) : torsMul hm G ≫ kernel.ι (n₁ • 𝟙 G) = kernel.ι (n₂ • 𝟙 G) ≫ (m • 𝟙 G) :=
  kernel.lift_ι _ _ _

lemma torsMul_nat {G H : C} (f : G ⟶ H) :
    torsMul hm G ≫ torsMap n₁ f = torsMap n₂ f ≫ torsMul hm H := by
  ext
  simp only [Category.assoc, torsMap_ι, torsMul_ι_assoc, torsMul_ι, torsMap_ι_assoc]
  rw [nsmul_comm]

include hm in

theorem stage_level (ha : π₁ ≫ a = m • π₂) (s : ℕ) :
    ∀ (G : C) (hG₁ : Epi (n₁ • 𝟙 G)) (hG₂ : Epi (n₂ • 𝟙 G)) (x : Ext.{w} A₂ G s),
      (stage π₁ hπ₁ hA₁ hInj₁ s).e G hG₁ ((Ext.mk₀ a).comp x (zero_add s)) =
        ((stage π₂ hπ₂ hA₂ hInj₂ s).e G hG₂ x).comp (Ext.mk₀ (torsMul hm G)) (add_zero s) := by
  induction s with
  | zero =>
    intro G hG₁ hG₂ x
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective A₂ G).2 x
    rw [Ext.mk₀_comp_mk₀, stage_zero_e_mk₀, stage_zero_e_mk₀, Ext.mk₀_comp_mk₀]
    congr 1
    ext
    simp only [phi0_ι, Category.assoc, torsMul_ι, phi0_ι_assoc]
    rw [← Category.assoc, ha, Preadditive.nsmul_comp]
    simp [Preadditive.comp_nsmul]
  | succ s ih =>
    intro G hG₁ hG₂ x
    have hG'₁ := epi_nsmul_cokernel (hInj₁ (Injective.under G) inferInstance)
    have hG'₂ := epi_nsmul_cokernel (hInj₂ (Injective.under G) inferInstance)
    obtain ⟨y, rfl⟩ := deltaT_surjective (A := A₂) (s := s) G x
    have e1 : (Ext.mk₀ a).comp (deltaT G y) (zero_add (s + 1)) =
        deltaT G ((Ext.mk₀ a).comp y (zero_add s)) := by
      simp only [postcomp_apply']
      exact (Ext.comp_assoc _ _ _ _ _ (by omega)).symm
    rw [e1, stage_succ_e, stage_succ_e, ih _ hG'₁ hG'₂]
    have hnt := (torsSC_shortExact n₂ (hull_shortExact G) hG₂).extClass_naturality
      (torsSC_shortExact n₁ (hull_shortExact G) hG₁)
      { τ₁ := torsMul hm G, τ₂ := torsMul hm (Injective.under G),
        τ₃ := torsMul hm (cokernel (Injective.ι G))
        comm₁₂ := torsMul_nat hm _
        comm₂₃ := torsMul_nat hm _ }
    dsimp only at hnt
    simp only [postcomp_apply']
    rw [comp_mk₀_assoc, comp_assoc_mk₀, hnt]

end Level

end WeilConjectures.Etale.ExtTors


