-- Prove2me | solution 1 for WeilConjectures.Etale.exists_point_cover
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:24.125816+00:00
-- url     : https://prove2.me/submissions/bae40733-6684-406a-861d-681b611ad044

import Mathlib
import Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
import Theorems.hex_d3.hex_e8.Thm_WeilConjectures_Etale_exists_etale_point_split

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_point_cover`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ X)

variable [IsFinite f]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in

/-- Refining étale neighbourhoods of the points of a finite fibre -/
theorem _root_.solution [IsAlgClosed Ω] (V : X.Etale) (l : Spec (.of Ω) ⟶ V.left)
    (hl : l ≫ V.hom = s) (W : FibPt f s → Y.Etale) (k : ∀ t, W t ⟶ (smallEtaleBaseChange f).obj V)
    (w : ∀ t, Spec (.of Ω) ⟶ (W t).left) (hw : ∀ t, w t ≫ (k t).left = fibLift f s l hl t) :
    Finite (FibPt f s) ∧ ∃ (V' : X.Etale) (g : V' ⟶ V) (l' : Spec (.of Ω) ⟶ V'.left)
      (hl' : l' ≫ V'.hom = s) (P : FibPt f s → Y.Etale)
      (ι : ∀ t, P t ⟶ (smallEtaleBaseChange f).obj V') (m : ∀ t, P t ⟶ W t)
      (p : ∀ t, Spec (.of Ω) ⟶ (P t).left),
      l' ≫ g.left = l ∧
      (∀ t, ι t ≫ (smallEtaleBaseChange f).map g = m t ≫ k t) ∧
      (∀ t, IsOpenImmersion (ι t).left) ∧
      (⋃ t, Set.range (ι t).left = Set.univ) ∧
      (∀ t t', t ≠ t' → Disjoint (Set.range (ι t).left) (Set.range (ι t').left)) ∧
      (∀ t, p t ≫ (ι t).left = fibLift f s l' hl' t) ∧
      (∀ t, p t ≫ (m t).left = w t) := by
  classical

  obtain ⟨A, ιA, _, ⟨a₀, ha₀⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := l default) (U := ⊤) trivial
  have hlr : Set.range l ⊆ Set.range ιA := by
    rintro _ ⟨x, rfl⟩
    rw [Subsingleton.elim x default]
    exact ⟨a₀, ha₀⟩
  let lA : Spec (.of Ω) ⟶ Spec A := IsOpenImmersion.lift ιA l hlr
  have hlA : lA ≫ ιA = l := IsOpenImmersion.lift_fac _ _ _
  let φ₀ : A ⟶ CommRingCat.of Ω := Spec.preimage lA
  have hφ₀ : Spec.map φ₀ = lA := Spec.map_preimage lA
  let _ : Algebra A Ω := φ₀.hom.toAlgebra
  let V₀ : X.Etale := MorphismProperty.Over.mk ⊤ (ιA ≫ V.hom) inferInstance
  let g₀ : V₀ ⟶ V := MorphismProperty.Over.homMk ιA rfl trivial

  obtain ⟨B, ψ, eY, hψfin, heY⟩ := exists_spec_model f (ιA ≫ V.hom)
  let _ : Algebra A B := ψ.hom.toAlgebra
  have : Module.Finite A B := hψfin
  have heY' : eY.inv ≫ pullback.fst (ιA ≫ V.hom) f = Spec.map ψ := by
    rw [← heY, Iso.inv_hom_id_assoc]
  have hlAs : lA ≫ ιA ≫ V.hom = s := by rw [← Category.assoc, hlA, hl]

  let ptY : FibPt f s → (Spec (.of Ω) ⟶ pullback (ιA ≫ V.hom) f) := fun t ↦
    pullback.lift lA t.1 (by rw [hlAs, t.2])
  have hρA : ∀ ρ : B ⟶ CommRingCat.of Ω, Spec.map ρ ≫ Spec.map ψ = lA →
      ∀ a : A, ρ.hom (algebraMap A B a) = algebraMap A Ω a := by
    intro ρ h a
    have h1 : ψ ≫ ρ = φ₀ := Spec.map_injective (by rw [Spec.map_comp, h, hφ₀])
    exact congrArg (fun r : A ⟶ CommRingCat.of Ω ↦ r.hom a) h1
  let toβ : FibPt f s → (B →ₐ[A] Ω) := fun t ↦
    { (Spec.preimage (ptY t ≫ eY.hom)).hom with
      commutes' := hρA _ (by rw [Spec.map_preimage, Category.assoc, heY, pullback.lift_fst]) }
  have hβψ : ∀ β : B →ₐ[A] Ω, Spec.map (CommRingCat.ofHom β.toRingHom) ≫ Spec.map ψ = lA := by
    intro β
    rw [← Spec.map_comp, ← hφ₀]
    congr 1
    ext a
    exact β.commutes a
  let ofβ : (B →ₐ[A] Ω) → FibPt f s := fun β ↦
    ⟨Spec.map (CommRingCat.ofHom β.toRingHom) ≫ eY.inv ≫ pullback.snd _ _, by
      simp only [Category.assoc]
      rw [← pullback.condition, ← Category.assoc eY.inv, heY', ← Category.assoc, hβψ, hlAs]⟩
  have hptofβ : ∀ β, ptY (ofβ β) = Spec.map (CommRingCat.ofHom β.toRingHom) ≫ eY.inv := by
    intro β
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, heY', hβψ]
    · rw [pullback.lift_snd]
      rfl
  let E : FibPt f s ≃ (B →ₐ[A] Ω) :=
    { toFun := toβ
      invFun := ofβ
      left_inv := fun t ↦ by
        apply Subtype.ext
        change Spec.map (CommRingCat.ofHom (toβ t).toRingHom) ≫ eY.inv ≫ pullback.snd _ _ = t.1
        have : CommRingCat.ofHom (toβ t).toRingHom = Spec.preimage (ptY t ≫ eY.hom) := rfl
        rw [this, Spec.map_preimage, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_snd]
      right_inv := fun β ↦ by
        apply AlgHom.ext
        intro b
        change (Spec.preimage (ptY (ofβ β) ≫ eY.hom)).hom b = β b
        rw [hptofβ, Category.assoc, Iso.inv_hom_id, Category.comp_id, Spec.preimage_map]
        rfl }
  have hfin : Finite (FibPt f s) := Finite.of_equiv _ E.symm
  have hEt : ∀ t, ptY t ≫ eY.hom = Spec.map (CommRingCat.ofHom (E t).toRingHom) := fun t ↦
    (Spec.map_preimage _).symm

  let jA : pullback (ιA ≫ V.hom) f ⟶ pullback V.hom f :=
    pullback.map _ _ _ _ ιA (𝟙 Y) (𝟙 X) (by simp) (by simp)
  have : Mono (𝟙 X) := ⟨fun _ _ h ↦ by simpa using h⟩
  have : IsOpenImmersion jA := Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _
  have hjA : ((smallEtaleBaseChange f).map g₀).left = jA := by
    apply pullback.hom_ext
    · change pullback.lift (pullback.fst V₀.hom f ≫ g₀.left) (pullback.snd V₀.hom f) _ ≫
        pullback.fst _ _ = _
      simp [jA]
      rfl
    · change pullback.lift (pullback.fst V₀.hom f ≫ g₀.left) (pullback.snd V₀.hom f) _ ≫
        pullback.snd _ _ = _
      simp [jA]
      rfl
  have hptjA : ∀ t, ptY t ≫ jA = fibLift f s l hl t := by
    intro t
    apply pullback.hom_ext
    · simp [jA, ptY, hlA]
    · simp [jA, ptY]
  have hdata : ∀ t : FibPt f s, ∃ (C : Type u) (_ : CommRing C) (_ : Algebra B C)
      (_ : Algebra.Etale B C) (ιC : Spec (.of C) ⟶ (W t).left)
      (κ : Spec (.of C) ⟶ pullback (ιA ≫ V.hom) f) (wC : Spec (.of Ω) ⟶ Spec (.of C)),
      IsOpenImmersion ιC ∧ κ ≫ jA = ιC ≫ (k t).left ∧
        κ ≫ eY.hom = Spec.map (CommRingCat.ofHom (algebraMap B C)) ∧ wC ≫ ιC = w t ∧
        wC ≫ κ = ptY t := by
    intro t
    let U : (W t).left.Opens := (k t).left ⁻¹ᵁ jA.opensRange
    have hwU : w t default ∈ U := by
      change (k t).left (w t default) ∈ jA.opensRange
      rw [← Scheme.Hom.comp_apply, hw, ← hptjA, Scheme.Hom.comp_apply]
      exact ⟨_, rfl⟩
    obtain ⟨C, ιC, _, ⟨c₀, hc₀⟩, hCU⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := w t default) (U := U) hwU
    have hκr : Set.range (ιC ≫ (k t).left) ⊆ Set.range jA := by
      rintro _ ⟨z, rfl⟩
      show (k t).left (ιC z) ∈ Set.range jA
      exact hCU ⟨z, rfl⟩
    let κ := IsOpenImmersion.lift jA (ιC ≫ (k t).left) hκr
    have hκ : κ ≫ jA = ιC ≫ (k t).left := IsOpenImmersion.lift_fac _ _ _
    have : Etale κ := by
      have : Etale (κ ≫ jA) := by rw [hκ]; infer_instance
      exact Etale.of_comp κ jA
    let φs := κ ≫ eY.hom
    have : Etale φs := inferInstance
    let φ : B ⟶ C := Spec.preimage φs
    have hφ : φ.hom.Etale := by
      rw [← HasRingHomProperty.Spec_iff (P := @Etale), Spec.map_preimage]
      infer_instance
    let _ : Algebra B C := φ.hom.toAlgebra
    have : Algebra.Etale B C := hφ
    have hwr : Set.range (w t) ⊆ Set.range ιC := by
      rintro _ ⟨z, rfl⟩
      rw [Subsingleton.elim z default]
      exact ⟨c₀, hc₀⟩
    let wC := IsOpenImmersion.lift ιC (w t) hwr
    have hwC : wC ≫ ιC = w t := IsOpenImmersion.lift_fac _ _ _
    refine ⟨C, inferInstance, inferInstance, inferInstance, ιC, κ, wC, inferInstance, hκ, ?_,
      hwC, ?_⟩
    · change φs = Spec.map φ
      rw [Spec.map_preimage]
    · rw [← cancel_mono jA, Category.assoc, hκ, ← Category.assoc, hwC, hw, hptjA]
  choose C instR instB instE ιC κ wC hιC hκ hκB hwC hwκ using hdata
  let instA : ∀ t, Algebra A (C t) := fun t ↦
    ((algebraMap B (C t)).comp (algebraMap A B)).toAlgebra
  have instT : ∀ t, IsScalarTower A B (C t) := fun t ↦ IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have hγB : ∀ t, CommRingCat.ofHom (algebraMap B (C t)) ≫ Spec.preimage (wC t) =
      CommRingCat.ofHom (E t).toRingHom := by
    intro t
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← hκB, ← Category.assoc, hwκ, hEt]
  let γ : ∀ t, C t →ₐ[A] Ω := fun t ↦
    { (Spec.preimage (wC t)).hom with
      commutes' := fun a ↦ by
        have h1 := congrArg (fun r ↦ r.hom (algebraMap A B a)) (hγB t)
        simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
          Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes] at h1
        exact h1 }
  have hγ : ∀ t b, γ t (algebraMap B (C t) b) = E t b := fun t b ↦
    congrArg (fun r ↦ r.hom b) (hγB t)

  obtain ⟨A', _, _, _, φ, e, σ, hσ, horth, hspan, hiso, hε⟩ :=
    exists_etale_point_split (A := A) (B := B) (Ω := Ω) E E.bijective C γ hγ
  choose ε hεa hεσ using hε

  let πA' : Spec (.of A') ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A A'))
  have : Etale πA' := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.2 inferInstance)
  have : Etale (ιA ≫ V.hom) := inferInstance
  have hVet : Etale (πA' ≫ V₀.hom) := inferInstanceAs (Etale (πA' ≫ ιA ≫ V.hom))
  let V' : X.Etale := MorphismProperty.Over.mk ⊤ (πA' ≫ V₀.hom) hVet
  let g' : V' ⟶ V₀ := MorphismProperty.Over.homMk πA' rfl trivial
  let l' : Spec (.of Ω) ⟶ Spec (.of A') := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hl'A : l' ≫ πA' = lA := by
    rw [← Spec.map_comp, ← hφ₀]
    congr 1
    ext a
    exact φ.commutes a
  have hl' : l' ≫ V'.hom = s := by
    change l' ≫ πA' ≫ ιA ≫ V.hom = s
    rw [← Category.assoc, hl'A, hlAs]

  let B'' := A' ⊗[A] B
  let iL : Spec (.of B'') ⟶ Spec (.of A') := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : A' →+* B''))
  let iR : Spec (.of B'') ⟶ Spec B := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : (B : Type u) →+* B''))
  have sq₁ := isPullback_tensor A A' B
  have hψ' : Spec.map ψ = eY.inv ≫ pullback.fst (ιA ≫ V.hom) f := heY'.symm
  have sq₂ : IsPullback iL (iR ≫ eY.inv) πA' (pullback.fst (ιA ≫ V.hom) f) := by
    refine (sq₁.of_iso (Iso.refl _) eY.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_).flip
    · simp [iR]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      exact hψ'
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  have sq := sq₂.paste_vert (IsPullback.of_hasPullback (ιA ≫ V.hom) f)
  let eV : Spec (.of B'') ≅ pullback V'.hom f := sq.isoPullback
  have heVfst : eV.hom ≫ pullback.fst V'.hom f = iL := sq.isoPullback_hom_fst
  have heVsnd : eV.hom ≫ pullback.snd V'.hom f =
      (iR ≫ eY.inv) ≫ pullback.snd (ιA ≫ V.hom) f := sq.isoPullback_hom_snd
  have hg'e : eV.hom ≫ ((smallEtaleBaseChange f).map g').left = iR ≫ eY.inv := by
    apply pullback.hom_ext
    · change eV.hom ≫ pullback.lift (pullback.fst V'.hom f ≫ g'.left) (pullback.snd V'.hom f) _ ≫
        pullback.fst _ _ = _
      rw [pullback.lift_fst, ← Category.assoc, heVfst]
      exact sq₂.w
    · change eV.hom ≫ pullback.lift (pullback.fst V'.hom f ≫ g'.left) (pullback.snd V'.hom f) _ ≫
        pullback.snd _ _ = _
      rw [pullback.lift_snd, heVsnd]
      rfl

  let loc : ∀ t, Spec (.of (Localization.Away (e t))) ⟶ Spec (.of B'') := fun t ↦
    Spec.map (CommRingCat.ofHom (algebraMap B'' (Localization.Away (e t))))
  have hPet : ∀ t, Etale (loc t ≫ eV.hom ≫ pullback.snd V'.hom f) := fun t ↦ inferInstance
  let P : FibPt f s → Y.Etale := fun t ↦
    MorphismProperty.Over.mk ⊤ (loc t ≫ eV.hom ≫ pullback.snd V'.hom f) (hPet t)
  let ιP : ∀ t, P t ⟶ (smallEtaleBaseChange f).obj V' := fun t ↦
    MorphismProperty.Over.homMk (loc t ≫ eV.hom) (by
      rw [smallEtaleBaseChange_obj_hom, Category.assoc]; rfl) trivial
  have hkey : ∀ t, loc t ≫ eV.hom ≫ ((smallEtaleBaseChange f).map g').left =
      Spec.map (CommRingCat.ofHom (σ t)) ≫ κ t := by
    intro t
    rw [← cancel_mono eY.hom]
    simp only [Category.assoc]
    rw [hκB, reassoc_of% hg'e, Iso.inv_hom_id, Category.comp_id]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact (RingHom.congr_fun (hσ t) x).symm
  let m : ∀ t, P t ⟶ W t := fun t ↦
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom (σ t)) ≫ ιC t) (by
      have hT : (W t).hom = (k t).left ≫ ((smallEtaleBaseChange f).obj V).hom :=
        (MorphismProperty.Over.w (k t)).symm
      rw [hT, Category.assoc, ← Category.assoc (ιC t), ← hκ, Category.assoc, ← Category.assoc,
        ← hkey, ← hjA]
      simp only [Category.assoc]
      erw [MorphismProperty.Over.w ((smallEtaleBaseChange f).map g₀)]
      erw [MorphismProperty.Over.w ((smallEtaleBaseChange f).map g')]
      rfl) trivial
  have hlocpt : ∀ t (z : Spec (.of B'')), z ∈ Set.range (loc t) ↔ e t ∉ z.asIdeal := by
    intro t z
    change z ∈ Set.range (PrimeSpectrum.comap (algebraMap B'' (Localization.Away (e t)))) ↔ _
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (e t)) (e t)]
    rfl
  let p : ∀ t, Spec (.of Ω) ⟶ (P t).left := fun t ↦ Spec.map (CommRingCat.ofHom (ε t))
  refine ⟨hfin, V', g' ≫ g₀, l', hl', P, ιP, m, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change l' ≫ πA' ≫ ιA = l
    rw [← Category.assoc, hl'A, hlA]
  · intro t
    apply MorphismProperty.Over.Hom.ext
    change (loc t ≫ eV.hom) ≫ ((smallEtaleBaseChange f).map (g' ≫ g₀)).left =
      (Spec.map (CommRingCat.ofHom (σ t)) ≫ ιC t) ≫ (k t).left
    rw [Functor.map_comp]
    change (loc t ≫ eV.hom) ≫ ((smallEtaleBaseChange f).map g').left ≫
      ((smallEtaleBaseChange f).map g₀).left = _
    rw [hjA]
    simp only [Category.assoc]
    rw [reassoc_of% (hkey t), hκ]
  · intro t
    change IsOpenImmersion (loc t ≫ eV.hom)
    infer_instance
  · ext z
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    have hspan' : ¬ (Ideal.span (Set.range e) ≤ (eV.inv z).asIdeal) := by
      rw [hspan, top_le_iff]
      exact (eV.inv z).isPrime.ne_top
    rw [Ideal.span_le, Set.not_subset] at hspan'
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hspan'
    obtain ⟨y, hy⟩ := (hlocpt t (eV.inv z)).2 ht
    refine ⟨t, y, ?_⟩
    change eV.hom (loc t y) = z
    rw [hy, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  · intro t t' htt'
    rw [Set.disjoint_left]
    rintro z ⟨y₁, rfl⟩ ⟨y₂, hy⟩
    have h12 : loc t' y₂ = loc t y₁ := eV.hom.isOpenEmbedding.injective hy
    have hi := (hlocpt t (loc t y₁)).1 ⟨y₁, rfl⟩
    have hj := (hlocpt t' (loc t y₁)).1 ⟨y₂, h12⟩
    exact (loc t y₁).isPrime.mul_notMem hi hj (by rw [horth t t' htt']; exact Ideal.zero_mem _)
  · intro t
    change p t ≫ loc t ≫ eV.hom = fibLift f s l' hl' t
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, heVfst, fibLift_fst]
      change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      have := RingHom.congr_fun (hεa t) (x ⊗ₜ 1)
      simp only [RingHom.comp_apply] at this
      change ε t (algebraMap B'' _ (x ⊗ₜ 1)) = φ x
      rw [this]
      simp
    · rw [Category.assoc, Category.assoc, heVsnd, fibLift_snd]
      have h1 : p t ≫ loc t ≫ iR = Spec.map (CommRingCat.ofHom (E t).toRingHom) := by
        change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
        rw [← Spec.map_comp, ← Spec.map_comp]
        congr 1
        ext b
        have := RingHom.congr_fun (hεa t) ((1 : A') ⊗ₜ b)
        simp only [RingHom.comp_apply] at this
        change ε t (algebraMap B'' _ ((1 : A') ⊗ₜ b)) = E t b
        rw [this]
        simp
      simp only [Category.assoc] at h1 ⊢
      rw [reassoc_of% h1]
      change (ofβ (E t)).1 = t.1
      rw [show ofβ (E t) = E.symm (E t) from rfl, E.symm_apply_apply]
  · intro t
    change p t ≫ Spec.map (CommRingCat.ofHom (σ t)) ≫ ιC t = w t
    rw [← Category.assoc, ← hwC t]
    congr 1
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    have h1 : CommRingCat.ofHom (σ t) ≫ CommRingCat.ofHom (ε t) = Spec.preimage (wC t) := by
      ext c
      exact RingHom.congr_fun (hεσ t) c
    rw [h1, Spec.map_preimage]

end WeilConjectures.Etale
end

end
