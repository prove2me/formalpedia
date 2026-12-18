-- Prove2me | solution 1 for AnonPricingLarge.weighted_payment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:43:37.27148+00:00
-- url     : https://prove2.me/submissions/b6818641-3d0e-43a6-96c5-b115cd53b569

import Definitions.hex_81.hex_7b.Def_AnonPricingLarge_IsValueLaw
open AnonPricingLarge MeasureTheory Set Filter Topology
open scoped NNReal BigOperators
noncomputable section

private def snap (s : Finset ℝ≥0) (t : ℝ) : ℝ≥0 := s.sup (fun p => if (p:ℝ) ≤ t then p else 0)

private lemma snap_le (s : Finset ℝ≥0) {t : ℝ} (ht : 0 ≤ t) : (snap s t : ℝ) ≤ t := by
  apply le_trans (b:=((t.toNNReal:ℝ≥0):ℝ)) _ (Real.coe_toNNReal t ht).le
  apply NNReal.coe_le_coe.mpr; apply Finset.sup_le; intro p _
  by_cases h : (p:ℝ) ≤ t
  · rw [if_pos h]; exact NNReal.coe_le_coe.mp ((Real.coe_toNNReal t ht).symm ▸ h)
  · simp [h]

private lemma snap_ge (s : Finset ℝ≥0) {p : ℝ≥0} (hp : p ∈ s) {t : ℝ} (hpt : (p:ℝ) ≤ t) : p ≤ snap s t := by
  exact (if_pos hpt : (if (p:ℝ) ≤ t then p else 0) = p) ▸ Finset.le_sup (f:=fun a : ℝ≥0 => if (a:ℝ) ≤ t then a else 0) hp

private lemma snap_top (s : Finset ℝ≥0) {t : ℝ} (h : ∀ p ∈ s, (p:ℝ) ≤ t) : snap s t = s.sup id := by
  unfold snap; apply Finset.sup_congr rfl; intro p hp; simp [h p hp]

private lemma weighted_grid (μ : Measure ℝ) [IsProbabilityMeasure μ] (X P Y : ℝ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hY : Integrable Y μ) (hy : ∀ᵐ t ∂μ, 0 ≤ Y t)
    (hx : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1) (hm : MonotoneOn X (Ici 0))
    (hic : ∀ t r, 0 ≤ t → 0 ≤ r → t*X r-P r ≤ t*X t-P t) (hir : P 0 ≤ 0)
    (hb : ∀ t, 0 ≤ t → (∫ v in Ici t, (t-Y v) ∂μ) ≤ B) (s : Finset ℝ≥0) :
    let f := fun t : ℝ => P (snap s t)-Y t*X (snap s t)
    Integrable f μ ∧ (∫ t, f t ∂μ) ≤ B*X ((s.sup id : ℝ≥0):ℝ) := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
    dsimp [snap]; simp only [Finset.sup_empty,NNReal.coe_zero]
    refine ⟨(integrable_const _).sub (hY.mul_const _),?_⟩
    rw [integral_sub (integrable_const _) (hY.mul_const _),integral_mul_const]; simp only [integral_const,probReal_univ,one_smul]
    change P 0-(∫ t, Y t ∂μ)*X 0 ≤ B*X 0
    nlinarith [mul_nonneg (integral_nonneg_of_ae hy) (hx 0 le_rfl).1,mul_nonneg hB (hx 0 le_rfl).1]
  | insert p s hlt ih =>
    let r := s.sup id
    have hr : r ≤ p := Finset.sup_le (fun i hi => (hlt _ hi).le)
    have hd : 0 ≤ X p-X r := sub_nonneg.mpr (hm r.coe_nonneg p.coe_nonneg hr)
    let f := fun t : ℝ => P (snap s t)-Y t*X (snap s t)
    let g := fun t : ℝ => P p-P r-Y t*(X p-X r)
    have hg : Integrable g μ := (integrable_const _).sub (hY.mul_const _)
    have he : (fun t : ℝ => P (snap (insert p s) t)-Y t*X (snap (insert p s) t)) =
        fun t => f t + (Ici (p:ℝ)).indicator g t := by
      funext t
      by_cases hp : (p:ℝ) ≤ t
      · have h₁ : snap s t = r := snap_top s (fun i hi => ((show (i:ℝ) < p from hlt i hi).le.trans hp))
        have h₂ : snap (insert p s) t = p := by
          rw [snap_top _ (fun i hi => by rcases Finset.mem_insert.mp hi with rfl|hs; exact hp; exact (show (i:ℝ)<p from hlt i hs).le.trans hp),Finset.sup_insert]; exact sup_eq_left.mpr hr
        rw [indicator_of_mem (show t ∈ Ici (p:ℝ) from hp),h₂]; dsimp [f,g]; rw [h₁]; ring
      · simp [snap,Finset.sup_insert,hp,f]
    dsimp only; rw [he]
    have hf := ih.1
    change Integrable f μ at hf
    refine ⟨hf.add (hg.indicator measurableSet_Ici),?_⟩
    rw [integral_add hf (hg.indicator measurableSet_Ici),integral_indicator measurableSet_Ici,Finset.sup_insert,id_eq,max_eq_left (show s.sup id ≤ p from hr)]
    have hdiff : (∫ t in Ici (p:ℝ), g t ∂μ) ≤ B*(X p-X r) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (hb p p.coe_nonneg) hd)
      rw [← integral_mul_const]
      apply integral_mono hg.integrableOn (((integrable_const _).sub hY).mul_const _).integrableOn
      intro t; dsimp [g]; linarith only [hic p r p.coe_nonneg r.coe_nonneg]
    have h0 : (∫ t, f t ∂μ) ≤ B*X r := ih.2
    linarith only [h0,hdiff]


theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hv : IsValueLaw μ)
    (X P Y : ℝ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hY : Integrable Y μ) (hy : ∀ᵐ t ∂μ, 0 ≤ Y t)
    (hp : Integrable P μ) (hx : ∀ t, 0 ≤ t → 0 ≤ X t ∧ X t ≤ 1)
    (hic : ∀ t r, 0 ≤ t → 0 ≤ r → t*X r-P r ≤ t*X t-P t) (hir : P 0 ≤ 0)
    (hb : ∀ t, 0 ≤ t → (∫ v in Ici t, (t-Y v) ∂μ) ≤ B) :
    (∫ t, P t-Y t*X t ∂μ) ≤ B := by
  classical
  have hm : MonotoneOn X (Ici 0) := by
    intro x hx y hy hxy; obtain rfl|h := hxy.eq_or_lt; rfl
    by_contra! hn
    nlinarith [hic x y hx hy,hic y x hy hx,mul_pos (sub_pos.mpr h) (sub_pos.mpr hn)]
  have hpm : MonotoneOn P (Ici 0) := by
    intro x hx y hy hxy; nlinarith [hic x y hx hy,mul_nonneg hx (sub_nonneg.mpr (hm hx hy hxy))]
  let D := (range (fun q : ℚ => (q:ℝ)) ∪ {t ∈ Ici 0 | ¬ ContinuousWithinAt X (Ici 0) t}) ∪
    {t ∈ Ici 0 | ¬ ContinuousWithinAt P (Ici 0) t}
  obtain ⟨e,he⟩ := ((countable_range (fun q : ℚ => (q:ℝ))).union hm.countable_not_continuousWithinAt |>.union hpm.countable_not_continuousWithinAt).exists_eq_range
    (show D.Nonempty from ⟨0,Or.inl (Or.inl ⟨0,by simp⟩)⟩)
  let s (m : ℕ) := (Finset.range m).image (fun j => (e j).toNNReal)
  let v (m : ℕ) (t : ℝ) := (snap (s m) t : ℝ)
  have key (x : ℝ) (hx₀ : 0 ≤ x) (hD : x ∈ D) (t : ℝ) (hxt : x ≤ t) : ∀ᶠ m in atTop, x ≤ v m t := by
    have hh : x ∈ range e := (show D = range e from he) ▸ hD
    obtain ⟨j,hj⟩ := hh
    filter_upwards [eventually_gt_atTop j] with m hm
    have hi : x.toNNReal ∈ s m := Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hm,by rw [hj]⟩
    exact (Real.coe_toNNReal x hx₀) ▸ (show (x.toNNReal:ℝ) ≤ v m t from snap_ge (s m) hi (by simpa [Real.coe_toNNReal _ hx₀] using hxt))
  have conv (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun m => v m t) atTop (𝓝[Ici 0] t) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_order.mpr ⟨?_,fun l hl => .of_forall (fun m => (snap_le _ ht).trans_lt hl)⟩,
      .of_forall (fun m => (snap (s m) t).coe_nonneg)⟩
    intro l hl
    by_cases ht' : 0 < t
    · obtain ⟨q,hq,hqt⟩ := exists_rat_btwn (max_lt hl ht')
      filter_upwards [key q ((le_max_right l 0).trans hq.le) (Or.inl (Or.inl ⟨q,rfl⟩)) t hqt.le] with m hm
      exact ((le_max_left _ _).trans_lt hq).trans_le hm
    · exact .of_forall (fun m => (by linarith : l < 0).trans_le (snap (s m) t).coe_nonneg)
  have each (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun m => P (v m t)-Y t*X (v m t)) atTop (𝓝 (P t-Y t*X t)) := by
    by_cases h : t ∈ D
    · apply tendsto_const_nhds.congr'
      filter_upwards [key t ht h t le_rfl] with m hh
      rw [show v m t = t from le_antisymm (snap_le _ ht) hh]
    · have hX : ContinuousWithinAt X (Ici 0) t := by by_contra hh; exact h (Or.inl (Or.inr ⟨ht,hh⟩))
      have hP : ContinuousWithinAt P (Ici 0) t := by by_contra hh; exact h (Or.inr ⟨ht,hh⟩)
      exact (hP.tendsto.comp (conv t ht)).sub (tendsto_const_nhds.mul (hX.tendsto.comp (conv t ht)))
  have ht : ∀ᵐ t ∂μ, 0 ≤ t := by simpa [ae_iff,not_le,IsValueLaw,Iio] using hv
  have G (m : ℕ) := weighted_grid μ X P Y B hB hY hy hx hm hic hir hb (s m)
  have hc : Tendsto (fun m => ∫ t, P (v m t)-Y t*X (v m t) ∂μ) atTop (𝓝 (∫ t, P t-Y t*X t ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => |P 0|+|P t|+|Y t|)
    · exact fun m => (G m).1.aestronglyMeasurable
    · exact ((integrable_const _).add hp.abs).add hY.abs
    · intro m; filter_upwards [ht] with t ht
      rw [Real.norm_eq_abs]
      apply (abs_sub _ _).trans
      have hvt : 0 ≤ v m t := (snap (s m) t).coe_nonneg
      have h1 := hpm (show (0:ℝ) ∈ Ici 0 by simp) hvt hvt
      have h2 := hpm hvt ht (snap_le _ ht)
      have hP : |P (v m t)| ≤ |P 0|+|P t| := by
        apply abs_le.mpr; exact ⟨by linarith [neg_abs_le (P 0),abs_nonneg (P t)],by linarith [le_abs_self (P t),abs_nonneg (P 0)]⟩
      rw [abs_mul,abs_of_nonneg (hx _ hvt).1]
      linarith only [hP,mul_le_of_le_one_right (abs_nonneg (Y t)) (hx _ hvt).2]
    · filter_upwards [ht] with t ht; exact each t ht
  apply le_of_tendsto' hc
  intro m; exact (G m).2.trans (mul_le_of_le_one_right hB (hx _ (s m |>.sup id).coe_nonneg).2)
