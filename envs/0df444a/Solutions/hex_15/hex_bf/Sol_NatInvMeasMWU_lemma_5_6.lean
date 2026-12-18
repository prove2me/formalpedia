-- Prove2me | solution 1 for NatInvMeasMWU.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:06:57.165859+00:00
-- url     : https://prove2.me/submissions/f1f35241-cdfb-47c0-93c3-62205317ac59

import Mathlib
import Theorems.hex_b5.hex_3f.Thm_Plasticity_Ext_NoRetraction

set_option autoImplicit false

open Set Metric Topology

namespace Lemma56Aux

/-- The frontier of a connected component of an open set `F` (in a locally connected space)
lies outside `F`. -/
theorem frontier_cc_subset {α : Type*} [TopologicalSpace α] [LocallyConnectedSpace α]
    {F : Set α} (hF : IsOpen F) (z : α) :
    frontier (connectedComponentIn F z) ⊆ Fᶜ := by
  intro y hy hyF
  have hCo : IsOpen (connectedComponentIn F z) := hF.connectedComponentIn
  rw [hCo.frontier_eq] at hy
  obtain ⟨hcl, hnot⟩ := hy
  have hDo : IsOpen (connectedComponentIn F y) := hF.connectedComponentIn
  have hyD : y ∈ connectedComponentIn F y := mem_connectedComponentIn hyF
  obtain ⟨w, hwD, hwC⟩ := mem_closure_iff.1 hcl _ hDo hyD
  have h1 := connectedComponentIn_eq hwC
  have h2 := connectedComponentIn_eq hwD
  apply hnot
  rw [h1, ← h2]
  exact hyD

theorem norm_unit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V} (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem cont_glue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : Set V) [DecidablePred (· ∈ C)] (hCo : IsOpen C) (z : V) (hzC : z ∈ C)
    (U : V → V) (hU : Continuous U)
    (hfr : ∀ x ∈ frontier C, U x = ‖x - z‖⁻¹ • (x - z)) :
    Continuous (fun x => if x ∈ C then U x else ‖x - z‖⁻¹ • (x - z)) := by
  rw [← continuousOn_univ]
  refine ContinuousOn.if (p := fun x => x ∈ C) ?_ ?_ ?_
  · intro a ha
    exact hfr a ha.2
  · exact hU.continuousOn
  · have hcl : closure {a | ¬ a ∈ C} = Cᶜ := hCo.isClosed_compl.closure_eq
    rw [hcl]
    have hs : ContinuousOn (fun x : V => x - z) (univ ∩ Cᶜ) :=
      (continuous_id.sub continuous_const).continuousOn
    refine ContinuousOn.smul ?_ hs
    refine hs.norm.inv₀ ?_
    intro x hx
    refine norm_ne_zero_iff.2 (sub_ne_zero.2 ?_)
    rintro rfl
    exact hx.2 hzC

end Lemma56Aux

open Lemma56Aux

theorem lemma56_main {E : Type*} [TopologicalSpace E]
    (h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ E)
    (G : E → EuclideanSpace ℝ (Fin 2)) (hG : Continuous G)
    (hinj : Set.InjOn G (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1})) :
    ∀ z ∉ G '' (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1}),
      Bornology.IsBounded
          (connectedComponentIn (G '' (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1}))ᶜ z) →
        z ∈ Set.range G := by
  classical
  intro z hz hbdd
  by_contra hzG
  have hGz : ∀ e, G e ≠ z := fun e he => hzG ⟨e, he⟩
  set B : Set (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1} with hB
  set T : Set E := h '' B with hT
  set X : Set (EuclideanSpace ℝ (Fin 2)) := G '' T with hX
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hBc : IsCompact B :=
    (isClosed_eq (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
  have hTc : IsCompact T := hBc.image h.continuous
  have hXc : IsCompact X := hTc.image hG
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc
  -- `G` restricted to `T` is a homeomorphism onto its image
  let g : T → EuclideanSpace ℝ (Fin 2) := fun t => G t
  have hgc : Continuous g := hG.comp continuous_subtype_val
  have hginj : Function.Injective g := fun t1 t2 h12 => Subtype.ext (hinj t1.2 t2.2 h12)
  have hemb : IsClosedEmbedding g := hgc.isClosedEmbedding hginj
  let e := hemb.isEmbedding.toHomeomorph
  -- the inverse map `G(T) → S¹ ⊆ D`, extended to the plane by Tietze
  let ψ0 : C(range g, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun x => h.symm (e.symm x).1, h.symm.continuous.comp
      (continuous_subtype_val.comp e.symm.continuous)⟩
  obtain ⟨ψ, hψ⟩ := ContinuousMap.exists_restrict_eq hemb.isClosed_range ψ0
  have hψX : ∀ q ∈ B, ψ (G (h q)) = q := by
    intro q hq
    have ht : h q ∈ T := ⟨q, hq, rfl⟩
    have hx : G (h q) ∈ range g := ⟨⟨h q, ht⟩, rfl⟩
    have h1 := congrArg (fun F : C(range g, closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =>
      F ⟨G (h q), hx⟩) hψ
    simp only [ContinuousMap.restrict_apply] at h1
    rw [h1]
    show h.symm (e.symm ⟨g ⟨h q, ht⟩, hx⟩).1 = q
    rw [hemb.isEmbedding.toHomeomorph_symm_apply]
    simp
  -- the radial direction from `z`
  let v : E → EuclideanSpace ℝ (Fin 2) := fun e => ‖G e - z‖⁻¹ • (G e - z)
  have hv : Continuous v :=
    ((hG.sub continuous_const).norm.inv₀
      (fun e => norm_ne_zero_iff.2 (sub_ne_zero.2 (hGz e)))).smul (hG.sub continuous_const)
  have hvn : ∀ e, ‖v e‖ = 1 := fun e => norm_unit (sub_ne_zero.2 (hGz e))
  let U : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => v (h (ψ x))
  have hU : Continuous U := hv.comp (h.continuous.comp ψ.continuous)
  have hUX : ∀ x ∈ X, U x = ‖x - z‖⁻¹ • (x - z) := by
    rintro x ⟨t, ⟨q, hq, rfl⟩, rfl⟩
    simp only [U, v]
    rw [hψX q hq]
  -- the bounded component `C`
  set C := connectedComponentIn Xᶜ z with hC
  have hXo : IsOpen Xᶜ := hXc.isClosed.isOpen_compl
  have hCo : IsOpen C := hXo.connectedComponentIn
  have hzC : z ∈ C := mem_connectedComponentIn hz
  have hfr : frontier C ⊆ X := fun y hy => by
    have h1 : y ∈ Xᶜᶜ := frontier_cc_subset hXo z hy
    exact compl_compl X ▸ h1
  -- glue: `U` on `C`, the radial projection outside
  let W : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x => if x ∈ C then U x else ‖x - z‖⁻¹ • (x - z)
  have hWc : Continuous W := cont_glue C hCo z hzC U hU (fun x hx => hUX x (hfr hx))
  have hWn : ∀ x, ‖W x‖ = 1 := by
    intro x
    by_cases hx : x ∈ C
    · have hW : W x = U x := if_pos hx
      rw [hW]; exact hvn _
    · have hW : W x = ‖x - z‖⁻¹ • (x - z) := if_neg hx
      rw [hW]
      have hxz : x ≠ z := fun h' => hx (h' ▸ hzC)
      exact norm_unit (sub_ne_zero.2 hxz)
  -- a retraction of the unit disk onto the unit circle
  obtain ⟨ρ, hρ0, hCρ⟩ := hbdd.subset_ball_lt 0 z
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y => W (z + ρ • y)
  have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin 2) => z + ρ • y) :=
    continuous_const.add (continuous_const_smul ρ)
  have hr : Continuous (W ∘ fun y : EuclideanSpace ℝ (Fin 2) => z + ρ • y) := hWc.comp hlin
  have hrc : ContinuousOn r (closedBall 0 1) := hr.continuousOn
  have hmaps : MapsTo r (closedBall 0 1) (sphere 0 1) := fun y _ =>
    mem_sphere_zero_iff_norm.2 (hWn _)
  obtain ⟨y, hy, hry⟩ := Plasticity.Ext.NoRetraction r hrc hmaps
  apply hry
  have hyn : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have hnorm : ‖z + ρ • y - z‖ = ρ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0, hyn, mul_one]
  have hnot : z + ρ • y ∉ C := fun hm => by
    have h1 := hCρ hm
    rw [mem_ball, dist_eq_norm, hnorm] at h1
    exact lt_irrefl _ h1
  have hW : r y = ‖z + ρ • y - z‖⁻¹ • (z + ρ • y - z) := if_neg hnot
  rw [hW, hnorm, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]

theorem solution {E : Type*} [TopologicalSpace E]
    (h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ E)
    (G : E → EuclideanSpace ℝ (Fin 2)) (hG : Continuous G)
    (hinj : Set.InjOn G (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1})) :
    ∀ z ∉ G '' (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1}),
      Bornology.IsBounded
          (connectedComponentIn (G '' (h '' {q | ‖(q : EuclideanSpace ℝ (Fin 2))‖ = 1}))ᶜ z) →
        z ∈ Set.range G :=
  lemma56_main h G hG hinj
