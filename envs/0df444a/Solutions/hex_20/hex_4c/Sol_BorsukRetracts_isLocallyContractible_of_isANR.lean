-- Prove2me | solution 1 for BorsukRetracts.isLocallyContractible_of_isANR
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-19T03:32:41.759655+00:00
-- url     : https://prove2.me/submissions/501dfe43-e2d4-4b5a-85f9-b48ba328146e

import Definitions.hex_85.hex_7b.Def_BorsukRetractsDefs
import Definitions.hex_26.hex_a8.Def_BorsukPhase2Defs
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Homotopy.Basic
universe u v
namespace BorsukRetracts
private lemma kuratowski_emb_prod {X : Type u} [TopologicalSpace X]
    (hX : ClassMetrizable.{u} X) (x : X) :
    ∃ eFun : X → BoundedContinuousFunction X ℝ,
      Topology.IsEmbedding eFun ∧ Topology.IsEmbedding (fun y : X => (eFun y, (0 : ℝ))) := by
  have : Nonempty X := ⟨x⟩
  have hmet : TopologicalSpace.PseudoMetrizableSpace X := hX.1
  have ht2 : T2Space X := hX.2
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let eFun : X → BoundedContinuousFunction X ℝ := fun y =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun z => dist y z - dist x z,
        (continuous_const.dist continuous_id).sub (continuous_const.dist continuous_id)⟩
      (2 * dist y x)
      (fun z₁ z₂ => by
        change |(dist y z₁ - dist x z₁) - (dist y z₂ - dist x z₂)| ≤ 2 * dist y x
        have h1 : |dist y z₁ - dist x z₁| ≤ dist y x := abs_dist_sub_le y x z₁
        have h2 : |dist y z₂ - dist x z₂| ≤ dist y x := abs_dist_sub_le y x z₂
        have h3 := abs_sub (dist y z₁ - dist x z₁) (dist y z₂ - dist x z₂)
        linarith)
  have he_isom : Isometry eFun := by
    rw [isometry_iff_dist_eq]
    intro x₁ x₂
    rw [BoundedContinuousFunction.dist_eq_iSup]
    apply le_antisymm
    · refine ciSup_le fun z => ?_
      change |(dist x₁ z - dist x z) - (dist x₂ z - dist x z)| ≤ dist x₁ x₂
      rw [sub_sub_sub_cancel_right]
      exact abs_dist_sub_le x₁ x₂ z
    · have hbd : BddAbove (Set.range fun z : X => dist (eFun x₁ z) (eFun x₂ z)) := by
        refine ⟨dist x₁ x₂, ?_⟩
        rintro _ ⟨z, rfl⟩
        change |(dist x₁ z - dist x z) - (dist x₂ z - dist x z)| ≤ dist x₁ x₂
        rw [sub_sub_sub_cancel_right]
        exact abs_dist_sub_le x₁ x₂ z
      calc dist x₁ x₂ = |(dist x₁ x₂ - dist x x₂) - (dist x₂ x₂ - dist x x₂)| := by
            rw [dist_self, sub_sub_sub_cancel_right, sub_zero, abs_of_nonneg dist_nonneg]
        _ = dist (eFun x₁ x₂) (eFun x₂ x₂) := rfl
        _ ≤ ⨆ z : X, dist (eFun x₁ z) (eFun x₂ z) := le_ciSup hbd x₂
  have h1 : Isometry (fun y : X => (eFun y, (0 : ℝ))) := by
    rw [isometry_iff_dist_eq]; intro x₁ x₂; simp [Prod.dist_eq, he_isom.dist_eq x₁ x₂]
  exact ⟨eFun, he_isom.isEmbedding, h1.isEmbedding⟩

theorem _root_.solution {X : Type u} [TopologicalSpace X]
    (hX : IsANR ClassMetrizable.{u} X) :
    IsLocallyContractible X := by
  intro x U hU hx
  obtain ⟨eFun, he_emb_fun, h1_emb⟩ := kuratowski_emb_prod hX.1 x
  let Y : Set (BoundedContinuousFunction X ℝ × ℝ) :=
    {p | 0 ≤ p.2 ∧ (p.2 = 0 → p.1 ∈ Set.range eFun)}
  let e : X → Y := fun y => ⟨(eFun y, 0), ⟨le_refl 0, fun _ => ⟨y, rfl⟩⟩⟩
  have he_emb : Topology.IsEmbedding e := h1_emb.codRestrict Y _
  have he_range : Set.range e = {p : Y | p.1.2 = 0} := by
    ext p
    simp only [Set.mem_range, Set.mem_setOf_eq]
    constructor
    · rintro ⟨y, rfl⟩; rfl
    · intro hp0
      obtain ⟨y, hy⟩ := p.2.2 hp0
      refine ⟨y, Subtype.ext (Prod.ext hy hp0.symm)⟩
  have he_closed : Topology.IsClosedEmbedding e := by
    refine ⟨he_emb, ?_⟩
    rw [he_range]
    exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  have hY_met : ClassMetrizable.{u} Y := ⟨inferInstance, inferInstance⟩
  obtain ⟨W, hW_open, hW_sub, r, hr⟩ := hX.2 Y hY_met e he_closed
  let eHomeo : X ≃ₜ Set.range e := he_emb.toHomeomorph
  let g : C(W, X) := ⟨fun p => eHomeo.symm (r p), eHomeo.symm.continuous.comp r.continuous⟩
  have hge : ∀ y : X, g ⟨e y, hW_sub ⟨y, rfl⟩⟩ = y := by
    intro y
    change eHomeo.symm (r ⟨e y, hW_sub ⟨y, rfl⟩⟩) = y
    have hry : r ⟨e y, hW_sub ⟨y, rfl⟩⟩ = ⟨e y, ⟨y, rfl⟩⟩ := hr ⟨e y, ⟨y, rfl⟩⟩
    rw [hry]
    exact eHomeo.symm_apply_apply y
  let W' : Set Y := {p | ∃ h : p ∈ W, g ⟨p, h⟩ ∈ U}
  have hW'_open : IsOpen W' := by
    have h1 : IsOpen ((Subtype.val : W → Y) '' (g ⁻¹' U)) :=
      hW_open.isOpenMap_subtype_val _ (hU.preimage g.continuous)
    have h2 : (Subtype.val : W → Y) '' (g ⁻¹' U) = W' := by
      ext p; simp only [Set.mem_image, Set.mem_preimage, W', Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨q, hq⟩, hgu, rfl⟩; exact ⟨hq, hgu⟩
      · rintro ⟨hp, hgu⟩; exact ⟨⟨p, hp⟩, hgu, rfl⟩
    rw [← h2]; exact h1
  have hex_W' : e x ∈ W' := ⟨hW_sub ⟨x, rfl⟩, by rw [hge x]; exact hx⟩
  obtain ⟨W_amb, hW_amb_open, hW_amb_eq⟩ := isOpen_induced_iff.mp hW'_open
  have hex_amb : (eFun x, (0 : ℝ)) ∈ W_amb := by
    have : e x ∈ Subtype.val ⁻¹' W_amb := by rw [hW_amb_eq]; exact hex_W'
    exact this
  obtain ⟨δ, hδ_pos, hδ_amb⟩ := Metric.isOpen_iff.mp hW_amb_open (eFun x, (0 : ℝ)) hex_amb
  have hδ_sub : ∀ p : Y, dist p.1 (eFun x, (0 : ℝ)) < δ → p ∈ W' := fun p hp => by
    rw [← hW_amb_eq]; exact hδ_amb (Metric.mem_ball.mpr hp)
  let V : Set X := (fun y => (eFun y, (0 : ℝ))) ⁻¹' Metric.ball (eFun x, (0 : ℝ)) δ
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage h1_emb.continuous
  have hx_V : x ∈ V := Metric.mem_ball_self hδ_pos
  have hVU : V ⊆ U := by
    intro v hv
    obtain ⟨hW_v, hg_v⟩ := hδ_sub (e v) (Metric.mem_ball.mp hv)
    have : g ⟨e v, hW_v⟩ = v := hge v
    rwa [this] at hg_v
  let p₀ : Y := ⟨(eFun x, δ / 2), ⟨by linarith, fun h => by linarith⟩⟩
  have hp₀_dist : dist p₀.1 (eFun x, (0 : ℝ)) < δ := by
    change dist (eFun x, δ / 2) (eFun x, (0 : ℝ)) < δ
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos), max_lt_iff]
    exact ⟨hδ_pos, by linarith⟩
  have hp₀_W' : p₀ ∈ W' := hδ_sub p₀ hp₀_dist
  let u₀ : U := ⟨g ⟨p₀, hp₀_W'.1⟩, hp₀_W'.2⟩
  have hq_mem : ∀ (t : unitInterval) (v : V),
      let p : BoundedContinuousFunction X ℝ × ℝ :=
        ((1 - (t : ℝ)) • eFun v.1 + (t : ℝ) • eFun x, (t : ℝ) * (δ / 2))
      p ∈ Y ∧ dist p (eFun x, (0 : ℝ)) < δ := by
    intro t v
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have h2 : 0 ≤ (t : ℝ) := t.2.1
    refine ⟨⟨by positivity, fun h0 => ?_⟩, ?_⟩
    · have ht0 : (t : ℝ) = 0 := by
        rcases mul_eq_zero.mp h0 with ht | hd
        · exact ht
        · linarith
      rw [ht0, sub_zero, one_smul, zero_smul, add_zero]
      exact ⟨v.1, rfl⟩
    · have hv_dist : dist (eFun v.1) (eFun x) < δ := by
        have hv' : dist (eFun v.1, (0 : ℝ)) (eFun x, (0 : ℝ)) < δ := Metric.mem_ball.mp v.2
        simpa [Prod.dist_eq] using hv'
      rw [Prod.dist_eq, max_lt_iff]
      constructor
      · rw [dist_eq_norm]
        have hrew : (1 - (t : ℝ)) • eFun v.1 + (t : ℝ) • eFun x - eFun x =
            (1 - (t : ℝ)) • (eFun v.1 - eFun x) := by
          ext z; simp; ring
        rw [hrew, norm_smul, Real.norm_of_nonneg h1, ← dist_eq_norm]
        have hle : (1 - (t : ℝ)) * dist (eFun v.1) (eFun x) ≤ 1 * dist (eFun v.1) (eFun x) :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        linarith
      · rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
        nlinarith [t.2.2]
  let qY : C(unitInterval × V, W) := {
    toFun := fun tv =>
      let p : Y := ⟨((1 - (tv.1 : ℝ)) • eFun tv.2.1 + (tv.1 : ℝ) • eFun x, (tv.1 : ℝ) * (δ / 2)),
        (hq_mem tv.1 tv.2).1⟩
      ⟨p, (hδ_sub p (hq_mem tv.1 tv.2).2).1⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
      · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (he_emb_fun.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
      · exact (continuous_subtype_val.comp continuous_fst).mul continuous_const
  }
  let H : ContinuousMap.Homotopy
      (⟨fun v : V => ⟨v.1, hVU v.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(V, U))
      (ContinuousMap.const V u₀) := {
    toFun := fun tv => ⟨g (qY tv), (hδ_sub (qY tv).1 (hq_mem tv.1 tv.2).2).2⟩
    continuous_toFun := (g.continuous.comp qY.continuous).subtype_mk _
    map_zero_left := fun v => by
      apply Subtype.ext
      change g (qY (0, v)) = v.1
      have hq0 : (qY (0, v)).1 = e v.1 := by
        apply Subtype.ext; apply Prod.ext <;> simp [qY, e]
      have : qY (0, v) = ⟨e v.1, hW_sub ⟨v.1, rfl⟩⟩ := Subtype.ext hq0
      rw [this]
      exact hge v.1
    map_one_left := fun v => by
      apply Subtype.ext
      change g (qY (1, v)) = g ⟨p₀, hp₀_W'.1⟩
      have hq1 : (qY (1, v)).1 = p₀ := by
        apply Subtype.ext; apply Prod.ext <;> simp [qY, p₀]
      have : qY (1, v) = ⟨p₀, hp₀_W'.1⟩ := Subtype.ext hq1
      rw [this]
  }
  exact ⟨V, hV_open, hx_V, hVU, u₀, ⟨H⟩⟩
end BorsukRetracts
