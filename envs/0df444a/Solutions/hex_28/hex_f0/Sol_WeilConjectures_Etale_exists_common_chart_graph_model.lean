-- Prove2me | solution 1 for WeilConjectures.Etale.exists_common_chart_graph_model
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:56:52.686248+00:00
-- url     : https://prove2.me/submissions/572c1365-e896-48c3-800e-aa1969656569

import Mathlib
import Definitions.hex_3a.hex_20.Def_WeilConjectures_PoincareDuality_FundSuccProjective
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace
import Definitions.hex_d2.hex_93.Def_WeilConjectures_TraceFormula_GlueFibrationRf
import Definitions.hex_8d.hex_41.Def_WeilConjectures_Etale_DimClosureHeavy
import Theorems.hex_ce.hex_1c.Thm_WeilConjectures_Etale_DimClosure_exists_specializes_of_mem_closure
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_common_chart_graph_model`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TopologicalSpace
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

section Topo

attribute [local instance] specializationOrder

private theorem g_chain {Γ : Type*} [TopologicalSpace Γ] [QuasiSober Γ] [T0Space Γ]
    (hd : topologicalKrullDim Γ ≤ 1) {η z z' : Γ} (h1 : η ⤳ z) (h1' : η ≠ z) (h2 : z ⤳ z')
    (h2' : z ≠ z') : False := by
  have hd' : Order.krullDim Γ ≤ 1 := by
    rwa [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints] at hd
  have h2o : z' ≤ z := h2
  have h1o : z ≤ η := h1
  rcases Order.krullDim_le_one_iff.mp hd' z with hmin | hmax
  · exact h2' (le_antisymm (hmin h2o) h2o)
  · exact h1' (le_antisymm h1o (hmax h1o)).symm

private theorem g_finite_fibre {Γ Y : Type*} [TopologicalSpace Γ] [TopologicalSpace Y] [NoetherianSpace Γ]
    [QuasiSober Γ] [T0Space Γ] (f : Γ → Y) (hf : Continuous f) (hfc : IsClosedMap f)
    (hd : topologicalKrullDim Γ ≤ 1)
    (hgen : ∀ z : Γ, (∀ ξ, ξ ⤳ z → ξ = z) → ¬ IsClosed ({f z} : Set Y)) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  have hnc : ∀ z : Γ, ¬ IsClosed ({z} : Set Γ) → ∃ z', z ⤳ z' ∧ z ≠ z' := by
    intro z hz
    by_contra! h
    apply hz
    have : closure ({z} : Set Γ) = {z} :=
      Set.Subset.antisymm (fun w hw ↦ (h w (specializes_iff_mem_closure.mpr hw)).symm) subset_closure
    rw [← this]
    exact isClosed_closure
  have hG : {z : Γ | ∀ ξ, ξ ⤳ z → ξ = z}.Finite := by
    refine ((NoetherianSpace.finite_irreducibleComponents (α := Γ)).biUnion
      (t := fun C ↦ {w : Γ | IsGenericPoint w C})
      fun C _ ↦ Set.Subsingleton.finite fun a ha b hb ↦ IsGenericPoint.eq ha hb).subset ?_
    intro z hz
    obtain ⟨w, hw⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := z))
      (isClosed_irreducibleComponent (x := z))
    have hwz : w = z := hz w (hw.specializes mem_irreducibleComponent)
    subst hwz
    exact Set.mem_biUnion (irreducibleComponent_mem_irreducibleComponents w) hw
  by_cases hy : IsClosed ({y} : Set Y)
  · have hF : IsClosed (f ⁻¹' {y}) := hy.preimage hf
    have hcl : ∀ z ∈ f ⁻¹' {y}, IsClosed ({z} : Set Γ) := by
      intro z hz
      by_contra hz'
      obtain ⟨z', h2, h2'⟩ := hnc z hz'
      have hfz : f z = y := hz
      have hnotG : ¬ ∀ ξ, ξ ⤳ z → ξ = z := fun hG' ↦ hgen z hG' (by rw [hfz]; exact hy)
      push_neg at hnotG
      obtain ⟨ξ, h1, h1'⟩ := hnotG
      exact g_chain hd h1 h1' h2 h2'
    obtain ⟨S, hSf, hSc, hSi, hS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hF
    have hsub : ∀ t ∈ S, t ⊆ f ⁻¹' {y} := fun t ht ↦ by rw [hS]; exact Set.subset_sUnion_of_mem ht
    rw [hS]
    refine hSf.sUnion fun t ht ↦ ?_
    obtain ⟨w, hw⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
    have ht' : t = {w} := by rw [← hw.def, (hcl w (hsub t ht hw.mem)).closure_eq]
    rw [ht']
    exact Set.finite_singleton w
  · refine hG.subset fun z hz ξ hξ ↦ ?_
    by_contra hne
    have hfz : f z = y := hz
    have hzc : ¬ IsClosed ({z} : Set Γ) := fun hzc ↦ hy (by
      have := hfc _ hzc
      rwa [Set.image_singleton, hfz] at this)
    obtain ⟨z', h2, h2'⟩ := hnc z hzc
    exact g_chain hd hξ hne h2 h2'

private theorem g_dimA1 (K : Type) [Field K] : topologicalKrullDim (Spec (.of (Polynomial K))) = 1 := by
  have h := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := Polynomial K)
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at h
  exact h

private theorem g_dim_le_one {K : Type} [Field K] {X : Scheme.{0}} (u : X ⟶ Spec (.of (Polynomial K)))
    [LocallyQuasiFinite u] : topologicalKrullDim X ≤ 1 := by
  have hmono : Monotone (u : X → Spec (.of (Polynomial K))) := fun a b (h : b ⤳ a) ↦
    (h.map u.continuous : u b ⤳ u a)
  have h := Order.krullDim_le_of_krullDim_preimage_le' (m := 0) (u : X → Spec (.of (Polynomial K))) hmono
    (fun y ↦ by
      refine Order.krullDim_nonpos_iff_forall_isMax.mpr fun a b hab ↦ ?_
      have := (u.isDiscrete_preimage_singleton y).to_subtype
      have hab' : (b : X) ⤳ (a : X) := hab
      have hs : b ⤳ a := Topology.IsInducing.subtypeVal.specializes_iff.mp hab'
      rw [hs.eq])
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints, ← g_dimA1 K,
    topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints]
  simpa using h

end Topo

set_option backward.isDefEq.respectTransparency.types false in

private theorem g_isFinite {K : Type} [Field K] {X Γ : Scheme.{0}} (jΓ : X ⟶ Γ) [IsOpenImmersion jΓ]
    (hd : DenseRange jΓ) (e : Γ ⟶ Spec (.of K)) [IsProper e]
    (w : X ⟶ Spec (.of (Polynomial K))) [Flat w] [LocallyQuasiFinite w]
    (pr : Γ ⟶ P1 K) [IsProper pr] (h : jΓ ≫ pr = w ≫ P1.ιU K) : IsFinite pr := by
  have : IsLocallyNoetherian Γ := LocallyOfFiniteType.isLocallyNoetherian e
  have : CompactSpace Γ := QuasiCompact.compactSpace_of_compactSpace e
  have : IsNoetherian Γ := {}
  have hdense : closure (Set.range jΓ.base) = Set.univ := hd.closure_eq
  have hdΓ : topologicalKrullDim Γ ≤ 1 := by
    have h1 := DimClosure.topologicalKrullDim_closure_range_le jΓ e
    rw [hdense] at h1
    rw [← IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ Γ).isHomeomorph]
    exact h1.trans (g_dim_le_one w)
  have hgen : ∀ z : Γ, (∀ ξ, ξ ⤳ z → ξ = z) → ¬ IsClosed ({pr z} : Set (P1 K)) := by
    intro z hz hcl
    obtain ⟨ξ, ⟨x0, rfl⟩, hξ⟩ := DimClosure.exists_specializes_of_mem_closure e
      jΓ.isOpenEmbedding.isOpen_range (η := z) (by rw [hdense]; trivial)
    have hx0 : jΓ x0 = z := hz _ hξ
    have hmax : ∀ a, a ⤳ w x0 → a = w x0 := by
      intro a ha
      obtain ⟨x1, hx1, rfl⟩ := Flat.generalizingMap w ha
      have h1 : jΓ x1 = z := hz _ (hx0 ▸ hx1.map jΓ.continuous)
      rw [jΓ.isOpenEmbedding.injective (h1.trans hx0.symm)]
    have hpz : pr z = P1.ιU K (w x0) := by
      rw [← hx0, ← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]
    have hux : IsClosed ({w x0} : Set (Spec (.of (Polynomial K)))) := by
      have := hcl.preimage (P1.ιU K).continuous
      rwa [hpz, ← Set.image_singleton, (P1.ιU K).isOpenEmbedding.injective.preimage_image] at this
    have hg : genericPoint (Spec (.of (Polynomial K))) = w x0 := hmax _ (genericPoint_specializes _)
    have : Subsingleton (Spec (.of (Polynomial K))) := ⟨fun a b ↦ by
      have hu : ∀ c : Spec (.of (Polynomial K)), c = w x0 := fun c ↦ by
        have hc : c ∈ closure ({genericPoint (Spec (.of (Polynomial K)))} : Set _) := by
          rw [(genericPoint_spec (Spec (.of (Polynomial K)))).def]; trivial
        rw [hg, hux.closure_eq] at hc
        exact hc
      rw [hu a, hu b]⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology (Spec (.of (Polynomial K)))
    rw [g_dimA1 K] at h0
    exact absurd h0 (by decide)
  have : LocallyQuasiFinite pr := LocallyQuasiFinite.of_finite_preimage_singleton pr
    (g_finite_fibre pr pr.continuous pr.isClosedMap hdΓ hgen)
  exact IsFinite.of_isProper_of_locallyQuasiFinite pr

set_option backward.isDefEq.respectTransparency.types false in

/-- Two line charts have a common graph model -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u v : X ⟶ Spec (.of (Polynomial K))) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [Flat v] [LocallyOfFinitePresentation v] [LocallyQuasiFinite v]
    {x : X ⟶ Spec (.of K)} (hu : u ≫ (P1.ιU K ≫ P1.π K) = x) (hv : v ≫ (P1.ιU K ≫ P1.π K) = x)
    (c : Model x) (hc : LocallyProjective K c.p) :
    ∃ (Γ : Scheme.{0}) (jΓ : X ⟶ Γ) (pu pv : Γ ⟶ P1 K) (b : Γ ⟶ c.P)
      (_ : IsOpenImmersion jΓ) (_ : IsFinite pu) (_ : IsFinite pv) (_ : IsProper b),
      jΓ ≫ pu = u ≫ P1.ιU K ∧ jΓ ≫ pv = v ≫ P1.ιU K ∧ IsPullback (𝟙 X) jΓ c.j b ∧ DenseRange jΓ ∧
        pu ≫ P1.π K = b ≫ c.p ∧ pv ≫ P1.π K = b ≫ c.p ∧ LocallyProjective K (b ≫ c.p) := by

  let wq : pullback (P1.π K) (P1.π K) ⟶ Spec (.of K) := pullback.fst (P1.π K) (P1.π K) ≫ P1.π K
  let g : X ⟶ pullback (P1.π K) (P1.π K) :=
    pullback.lift (u ≫ P1.ιU K) (v ≫ P1.ιU K) (by simp only [Category.assoc]; rw [hu, hv])
  have hgx : g ≫ wq = x := by
    simp only [g, wq, ← Category.assoc, pullback.lift_fst]
    simpa only [Category.assoc] using hu
  let f : X ⟶ pullback c.p wq := pullback.lift c.j g (c.fac.trans hgx.symm)
  have hf1 : f ≫ pullback.fst c.p wq = c.j := pullback.lift_fst _ _ _
  have hf2 : f ≫ pullback.snd c.p wq = g := pullback.lift_snd _ _ _
  have : IsImmersion f := by
    have : IsImmersion (f ≫ pullback.fst c.p wq) := by rw [hf1]; infer_instance
    exact IsImmersion.of_comp f (pullback.fst c.p wq)
  have : IsProper (pullback.fst (P1.π K) (P1.π K)) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsProper (pullback.snd (P1.π K) (P1.π K)) := MorphismProperty.pullback_snd _ _ inferInstance
  have : IsProper (pullback.fst c.p wq) := MorphismProperty.pullback_fst _ _ inferInstance
  have : IsProper (pullback.snd c.p wq) := MorphismProperty.pullback_snd _ _ inferInstance

  let b : f.image ⟶ c.P := f.imageι ≫ pullback.fst c.p wq
  let pu : f.image ⟶ P1 K := f.imageι ≫ pullback.snd c.p wq ≫ pullback.fst (P1.π K) (P1.π K)
  let pv : f.image ⟶ P1 K := f.imageι ≫ pullback.snd c.p wq ≫ pullback.snd (P1.π K) (P1.π K)
  have hbp : pu ≫ P1.π K = b ≫ c.p := by
    simp only [pu, b, wq, Category.assoc, pullback.condition]
  have hvp : pv ≫ P1.π K = b ≫ c.p := by
    rw [← hbp]
    simp only [pu, pv, Category.assoc, pullback.condition]
  have hju : f.toImage ≫ pu = u ≫ P1.ιU K := by
    simp only [pu, ← Category.assoc, Scheme.Hom.toImage_imageι, hf2]
    exact pullback.lift_fst _ _ _
  have hjv : f.toImage ≫ pv = v ≫ P1.ιU K := by
    simp only [pv, ← Category.assoc, Scheme.Hom.toImage_imageι, hf2]
    exact pullback.lift_snd _ _ _
  have hdense : DenseRange f.toImage := f.toImage.denseRange
  have : IsProper (b ≫ c.p) := inferInstance
  have hfu : IsFinite pu := g_isFinite f.toImage hdense (b ≫ c.p) u pu hju
  have hfv : IsFinite pv := g_isFinite f.toImage hdense (b ≫ c.p) v pv hjv
  have hP1 : LocallyProjective K (P1.π K) := by
    simpa using WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K K (Iso.refl (Spec (.of K)))
  have hLP : LocallyProjective K (b ≫ c.p) := by
    rw [← hbp]
    exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_finite K (P1.π K) hP1 pu
  exact ⟨f.image, f.toImage, pu, pv, b, inferInstance, hfu, hfv, inferInstance, hju, hjv,
    (WeilConjectures.TraceFormula.Glue.isPullback_toImage_of_section f (pullback.fst c.p wq) c.j hf1).flip,
    hdense, hbp, hvp, hLP⟩

end WeilConjectures.Etale
end

end
