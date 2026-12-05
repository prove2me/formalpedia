-- Prove2me | Definitions.hex_9c.hex_fb.Def_WeilConjectures_Etale_LocallyConstantOnLimit
-- name    : WeilConjectures_Etale_LocallyConstantOnLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:28:58.003501+00:00
-- url     : https://prove2.me/theorems/9cfbd7fb-d1a3-5084-9f6d-536bfc2e2ba9
-- title:
--   Locally constant functions on a cofiltered limit of schemes
-- statement:
--   Let $D\colon I\to\mathrm{Sch}$ be a small cofiltered diagram of quasi-compact quasi-separated schemes with affine transition maps, $c$ a limit cone with apex $X_\infty$, and $M$ a finite set.
--
--   - Every locally constant function $X_\infty\to M$ is the pullback of a locally constant function $D_i\to M$ for some $i$.
--   - If $M$ has a zero and a locally constant function on $D_i$ pulls back to zero on $X_\infty$, it already pulls back to zero on some $D_j$, $j\to i$.
--
--   Auxiliary statements: two quasi-compact opens of $D_i$ with the same preimage in $X_\infty$ have the same preimage in some $D_j$; finitely many properties of morphisms $j\to i$, each stable under precomposition and each satisfied somewhere, hold simultaneously for one $j\to i$.
-- source:
--   The corresponding statement for cohomology is Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.5 (tag 03Q6), p. 76; the degree-zero statement for locally constant functions with values in a finite set is proved here directly. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally constant functions on a cofiltered limit of schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.IntLim

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

universe u v

variable {I : Type u} [Category.{u} I] [IsCofiltered I]

lemma exists_forall_of_stable_co {ι : Type*} {i : I} (Q : ι → ∀ ⦃j : I⦄, (j ⟶ i) → Prop)
    (hQ : ∀ a ⦃j k : I⦄ (f : j ⟶ i) (g : k ⟶ j), Q a f → Q a (g ≫ f))
    (hex : ∀ a, ∃ (j : I) (f : j ⟶ i), Q a f) (s : Finset ι) :
    ∃ (j : I) (f : j ⟶ i), ∀ a ∈ s, Q a f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨i, 𝟙 i, by simp⟩
  | insert a s _ ih =>
    obtain ⟨j₁, f₁, h₁⟩ := hex a
    obtain ⟨j₂, f₂, h₂⟩ := ih
    let m := IsCofiltered.min j₁ j₂
    let u₁ := IsCofiltered.minToLeft j₁ j₂
    let u₂ := IsCofiltered.minToRight j₁ j₂
    let h := IsCofiltered.eqHom (u₁ ≫ f₁) (u₂ ≫ f₂)
    have e : h ≫ u₁ ≫ f₁ = h ≫ u₂ ≫ f₂ := IsCofiltered.eq_condition _ _
    refine ⟨_, h ≫ u₁ ≫ f₁, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with rfl | hb
    · have := hQ b f₁ (h ≫ u₁) h₁
      rwa [Category.assoc] at this
    · rw [e]
      have := hQ b f₂ (h ≫ u₂) (h₂ b hb)
      rwa [Category.assoc] at this

variable (D : I ⥤ Scheme.{u}) [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] {c : Cone D}
  (hc : IsLimit c)

include hc in

lemma exists_preimage_eq_of_compact {i : I} {U V : (D.obj i).Opens}
    (hU : IsCompact (U : Set (D.obj i))) (hV : IsCompact (V : Set (D.obj i)))
    (H : c.π.app i ⁻¹ᵁ U = c.π.app i ⁻¹ᵁ V) :
    ∃ (j : I) (f : j ⟶ i), D.map f ⁻¹ᵁ U = D.map f ⁻¹ᵁ V :=
  exists_map_preimage_eq_map_preimage D c hc hU hV H

lemma preimage_eq_comp {i j k : I} (f : j ⟶ i) (g : k ⟶ j) {U V : (D.obj i).Opens}
    (h : D.map f ⁻¹ᵁ U = D.map f ⁻¹ᵁ V) : D.map (g ≫ f) ⁻¹ᵁ U = D.map (g ≫ f) ⁻¹ᵁ V := by
  rw [Functor.map_comp, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, h]

lemma isCompact_preimage_map {i j : I} (f : j ⟶ i) {U : (D.obj i).Opens}
    (hU : IsCompact (U : Set (D.obj i))) :
    IsCompact ((D.map f ⁻¹ᵁ U : (D.obj j).Opens) : Set (D.obj j)) :=
  QuasiCompact.isCompact_preimage (f := D.map f) _ U.2 hU

variable {M : Type v}

set_option maxHeartbeats 800000 in
include hc in

theorem exists_lc_desc [Finite M] (φ : LocallyConstant c.pt M) :
    ∃ (i : I) (g : LocallyConstant (D.obj i) M), g.comap (c.π.app i).base.hom = φ := by
  classical
  have : CompactSpace c.pt := Scheme.compactSpace_of_isLimit D c hc
  have : Fintype M := Fintype.ofFinite M

  let Um : M → c.pt.Opens := fun m ↦ ⟨φ ⁻¹' {m}, φ.isLocallyConstant.isOpen_fiber m⟩
  have hUm : ∀ m, IsCompact (Um m : Set c.pt) := fun m ↦
    (φ.isLocallyConstant.isClosed_fiber m).isCompact
  choose i V hV hVU using fun m ↦ exists_preimage_eq D c hc (Um m) (hUm m)
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  have a : ∀ m, j ⟶ i m := fun m ↦ (hj (Finset.mem_image_of_mem i (Finset.mem_univ m))).some
  let V1 : M → (D.obj j).Opens := fun m ↦ D.map (a m) ⁻¹ᵁ V m
  have hV1 : ∀ m, IsCompact (V1 m : Set (D.obj j)) := fun m ↦ isCompact_preimage_map D _ (hV m)
  have hV1U : ∀ m, c.π.app j ⁻¹ᵁ V1 m = Um m := by
    intro m
    rw [← hVU m, ← Scheme.Hom.comp_preimage, c.w]

  let Qc : Option (M × M) → ∀ ⦃k : I⦄, (k ⟶ j) → Prop := fun o k f ↦ match o with
    | none => D.map f ⁻¹ᵁ (⨆ m, V1 m) = D.map f ⁻¹ᵁ ⊤
    | some (m, m') => m ≠ m' → D.map f ⁻¹ᵁ (V1 m ⊓ V1 m') = D.map f ⁻¹ᵁ ⊥
  have hQst : ∀ o ⦃k l : I⦄ (f : k ⟶ j) (g : l ⟶ k), Qc o f → Qc o (g ≫ f) := by
    rintro (_ | ⟨m, m'⟩) k l f g h
    · exact preimage_eq_comp D f g h
    · exact fun hm ↦ preimage_eq_comp D f g (h hm)
  have hQex : ∀ o, ∃ (k : I) (f : k ⟶ j), Qc o f := by
    rintro (_ | ⟨m, m'⟩)
    · refine exists_preimage_eq_of_compact D hc ?_ isCompact_univ ?_
      · rw [TopologicalSpace.Opens.coe_iSup]
        exact isCompact_iUnion hV1
      · rw [Scheme.Hom.preimage_iSup]
        simp only [hV1U, Scheme.Hom.preimage_top]
        ext x
        simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, TopologicalSpace.Opens.coe_top,
          Set.mem_univ, iff_true]
        exact ⟨φ x, rfl⟩
    · by_cases hm : m = m'
      · exact ⟨j, 𝟙 j, fun h ↦ absurd hm h⟩
      · obtain ⟨k, f, hf⟩ := exists_preimage_eq_of_compact D hc (U := V1 m ⊓ V1 m') (V := ⊥)
          (QuasiSeparatedSpace.inter_isCompact _ _ (V1 m).2 (hV1 m) (V1 m').2 (hV1 m'))
          (by rw [TopologicalSpace.Opens.coe_bot]; exact isCompact_empty) (by
            rw [Scheme.Hom.preimage_inf, hV1U, hV1U, Scheme.Hom.preimage_bot]
            ext x
            simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff,
              TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false, not_and]
            intro h1 h2
            exact hm (h1.symm.trans h2))
        exact ⟨k, f, fun _ ↦ hf⟩
  obtain ⟨k, e, he⟩ := exists_forall_of_stable_co Qc hQst hQex Finset.univ
  let W : M → (D.obj k).Opens := fun m ↦ D.map e ⁻¹ᵁ V1 m
  have hcov : ∀ x : D.obj k, ∃ m, x ∈ W m := by
    intro x
    have h := he none (Finset.mem_univ _)
    change D.map e ⁻¹ᵁ (⨆ m, V1 m) = D.map e ⁻¹ᵁ ⊤ at h
    have hx : x ∈ D.map e ⁻¹ᵁ (⨆ m, V1 m) := by rw [h]; trivial
    rw [Scheme.Hom.preimage_iSup] at hx
    simpa [W] using hx
  have hdisj : ∀ m m' (x : D.obj k), x ∈ W m → x ∈ W m' → m = m' := by
    intro m m' x hx hx'
    by_contra hmm
    have h := he (some (m, m')) (Finset.mem_univ _) hmm
    change D.map e ⁻¹ᵁ (V1 m ⊓ V1 m') = D.map e ⁻¹ᵁ ⊥ at h
    have : x ∈ D.map e ⁻¹ᵁ (V1 m ⊓ V1 m') := by
      rw [Scheme.Hom.preimage_inf]
      exact ⟨hx, hx'⟩
    rw [h, Scheme.Hom.preimage_bot] at this
    exact this
  let g : D.obj k → M := fun x ↦ (hcov x).choose
  have hg : ∀ x m, x ∈ W m → g x = m := fun x m hx ↦ hdisj _ _ x (hcov x).choose_spec hx
  have hgl : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro m
    have : g ⁻¹' {m} = (W m : Set (D.obj k)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
      exact ⟨fun h ↦ h ▸ (hcov x).choose_spec, fun h ↦ hg x m h⟩
    rw [this]
    exact (W m).2
  refine ⟨k, ⟨g, hgl⟩, ?_⟩
  ext y
  change g ((c.π.app k) y) = φ y
  apply hg
  change y ∈ (c.π.app k ≫ D.map e) ⁻¹ᵁ V1 (φ y)
  rw [c.w, hV1U]
  rfl

set_option maxHeartbeats 800000 in
include hc in

theorem exists_lc_eq_zero [Finite M] [Zero M] {i : I} (g : LocallyConstant (D.obj i) M)
    (hg : g.comap (c.π.app i).base.hom = 0) :
    ∃ (j : I) (f : j ⟶ i), g.comap (D.map f).base.hom = 0 := by
  classical
  have : Fintype M := Fintype.ofFinite M
  let Vm : M → (D.obj i).Opens := fun m ↦ ⟨g ⁻¹' {m}, g.isLocallyConstant.isOpen_fiber m⟩
  have hVm : ∀ m, IsCompact (Vm m : Set (D.obj i)) := fun m ↦
    (g.isLocallyConstant.isClosed_fiber m).isCompact
  let Qc : M → ∀ ⦃k : I⦄, (k ⟶ i) → Prop := fun m k f ↦
    m ≠ 0 → D.map f ⁻¹ᵁ Vm m = D.map f ⁻¹ᵁ ⊥
  have hQst : ∀ m ⦃k l : I⦄ (f : k ⟶ i) (h : l ⟶ k), Qc m f → Qc m (h ≫ f) :=
    fun m k l f h hf hm ↦ preimage_eq_comp D f h (hf hm)
  have hQex : ∀ m, ∃ (k : I) (f : k ⟶ i), Qc m f := by
    intro m
    by_cases hm : m = 0
    · exact ⟨i, 𝟙 i, fun h ↦ absurd hm h⟩
    · obtain ⟨k, f, hf⟩ := exists_preimage_eq_of_compact D hc (hVm m) (by rw [TopologicalSpace.Opens.coe_bot]; exact isCompact_empty) (by
        rw [Scheme.Hom.preimage_bot]
        ext x
        simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
        intro hx
        have h1 : g ((c.π.app i) x) = m := hx
        have h2 := congrArg (fun φ : LocallyConstant c.pt M ↦ φ x) hg
        exact hm (h1.symm.trans h2))
      exact ⟨k, f, fun _ ↦ hf⟩
  obtain ⟨k, e, he⟩ := exists_forall_of_stable_co Qc hQst hQex Finset.univ
  refine ⟨k, e, ?_⟩
  ext x
  change g ((D.map e) x) = 0
  by_contra hne
  have h := he _ (Finset.mem_univ _) hne
  have : x ∈ D.map e ⁻¹ᵁ Vm (g ((D.map e) x)) := rfl
  rw [h, Scheme.Hom.preimage_bot] at this
  exact this

end WeilConjectures.Etale.IntLim


