-- Prove2me | solution 1 for ReferencePricing.LossAversion.lemma4_convex_combination
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:26:54.264826+00:00
-- url     : https://prove2.me/submissions/0a394be9-5af2-4887-9717-b2601fe8f309

import Mathlib
import Definitions.hex_31.hex_a1.Def_RobustBooking_Shared_optPrice
import Definitions.hex_40.hex_f1.Def_ReferencePricing_LossAversion_Kinked
open RobustBooking.Shared ReferencePricing.LossAversion
open Filter Topology

lemma lw_cvx {α a b pbar : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (ha : a ∈ Set.Icc (0:ℝ) pbar)
    (hb : b ∈ Set.Icc (0:ℝ) pbar) : α * a + (1 - α) * b ∈ Set.Icc (0:ℝ) pbar := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  constructor <;> nlinarith

lemma lw_refPath_mem {α pbar r₀ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hr : r₀ ∈ Set.Icc (0:ℝ) pbar) (p : ℕ → ℝ) (hp : ∀ t, p t ∈ Set.Icc (0:ℝ) pbar) :
    ∀ t, refPath α r₀ p t ∈ Set.Icc (0:ℝ) pbar
  | 0 => hr
  | t + 1 => lw_cvx hα₀ hα₁ (lw_refPath_mem hα₀ hα₁ hr p hp t) (hp t)

lemma lw_refPath_sub (α r r' : ℝ) (p : ℕ → ℝ) :
    ∀ t, refPath α r p t - refPath α r' p t = α ^ t * (r - r')
  | 0 => by simp [refPath]
  | t + 1 => by
    have ih := lw_refPath_sub α r r' p t
    show α * refPath α r p t + (1 - α) * p t - (α * refPath α r' p t + (1 - α) * p t) = _
    rw [pow_succ]; linear_combination α * ih

lemma lw_refPath_succ (α r : ℝ) (p : ℕ → ℝ) :
    ∀ t, refPath α r p (t + 1) = refPath α (α * r + (1 - α) * p 0) (fun u => p (u + 1)) t
  | 0 => rfl
  | t + 1 => by
    show α * refPath α r p (t + 1) + (1 - α) * p (t + 1) =
      α * refPath α (α * r + (1 - α) * p 0) (fun u => p (u + 1)) t + (1 - α) * p (t + 1)
    rw [lw_refPath_succ α r p t]

lemma lw_refPath_const (α p : ℝ) : ∀ t, refPath α p (fun _ => p) t = p
  | 0 => rfl
  | t + 1 => by
    show α * refPath α p (fun _ => p) t + (1 - α) * p = p
    rw [lw_refPath_const α p t]; ring

section generic

variable {prof : ℝ → ℝ → ℝ} {α β pbar M : ℝ}

structure LWHyp (prof : ℝ → ℝ → ℝ) (α β pbar M : ℝ) : Prop where
  hpbar : 0 < pbar
  hα₀ : 0 ≤ α
  hα₁ : α < 1
  hβ₀ : 0 < β
  hβ₁ : β < 1
  cont : Continuous (fun q : ℝ × ℝ => prof q.1 q.2)
  nonneg : ∀ p ∈ Set.Icc (0:ℝ) pbar, ∀ r ∈ Set.Icc (0:ℝ) pbar, 0 ≤ prof p r
  bdd : ∀ p ∈ Set.Icc (0:ℝ) pbar, ∀ r ∈ Set.Icc (0:ℝ) pbar, prof p r ≤ M

noncomputable def lwF (prof : ℝ → ℝ → ℝ) (α β pbar : ℝ) (s : ℕ → Set.Icc (0:ℝ) pbar) (r : ℝ) : ℝ :=
  ∑' t, β ^ t * prof (s t) (refPath α r (fun u => (s u : ℝ)) t)

lemma lw_path_mem (H : LWHyp prof α β pbar M) (s : ℕ → Set.Icc (0:ℝ) pbar) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) pbar) (t : ℕ) :
    refPath α r (fun u => (s u : ℝ)) t ∈ Set.Icc (0:ℝ) pbar :=
  lw_refPath_mem H.hα₀ H.hα₁ hr _ (fun u => (s u).2) t

lemma lw_summable (H : LWHyp prof α β pbar M) (s : ℕ → Set.Icc (0:ℝ) pbar) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    Summable (fun t => β ^ t * prof (s t) (refPath α r (fun u => (s u : ℝ)) t)) := by
  refine Summable.of_nonneg_of_le (fun t => ?_) (fun t => ?_)
    ((summable_geometric_of_lt_one H.hβ₀.le H.hβ₁).mul_left M)
  · exact mul_nonneg (pow_nonneg H.hβ₀.le t) (H.nonneg _ (s t).2 _ (lw_path_mem H s hr t))
  · rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (H.bdd _ (s t).2 _ (lw_path_mem H s hr t))
      (pow_nonneg H.hβ₀.le t)

lemma lw_F_le (H : LWHyp prof α β pbar M) (s : ℕ → Set.Icc (0:ℝ) pbar) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) pbar) : lwF prof α β pbar s r ≤ M * (1 - β)⁻¹ := by
  unfold lwF
  rw [← tsum_geometric_of_lt_one H.hβ₀.le H.hβ₁, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun t => ?_) (lw_summable H s hr)
    ((summable_geometric_of_lt_one H.hβ₀.le H.hβ₁).mul_left M)
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (H.bdd _ (s t).2 _ (lw_path_mem H s hr t))
      (pow_nonneg H.hβ₀.le t)

lemma lw_bddAbove (H : LWHyp prof α β pbar M) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    BddAbove (Set.range fun s => lwF prof α β pbar s r) :=
  ⟨M * (1 - β)⁻¹, by rintro _ ⟨s, rfl⟩; exact lw_F_le H s hr⟩

lemma lw_value_eq : value prof α β pbar = fun r => ⨆ s, lwF prof α β pbar s r := rfl

lemma lw_nonempty (H : LWHyp prof α β pbar M) : Nonempty (ℕ → Set.Icc (0:ℝ) pbar) :=
  ⟨fun _ => ⟨0, le_rfl, H.hpbar.le⟩⟩

lemma lw_value_close (H : LWHyp prof α β pbar M) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : ∀ x ∈ Set.Icc (0:ℝ) pbar ×ˢ Set.Icc (0:ℝ) pbar,
      ∀ y ∈ Set.Icc (0:ℝ) pbar ×ˢ Set.Icc (0:ℝ) pbar,
      dist x y < δ → dist (prof x.1 x.2) (prof y.1 y.2) < ε)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) pbar) (hy : y ∈ Set.Icc (0:ℝ) pbar) (hxy : dist x y < δ) :
    value prof α β pbar x ≤ value prof α β pbar y + ε * (1 - β)⁻¹ := by
  have := lw_nonempty H
  rw [lw_value_eq]
  refine ciSup_le fun s => ?_
  have hle : lwF prof α β pbar s x ≤ lwF prof α β pbar s y + ε * (1 - β)⁻¹ := by
    unfold lwF
    rw [← tsum_geometric_of_lt_one H.hβ₀.le H.hβ₁, ← tsum_mul_left,
      ← Summable.tsum_add (lw_summable H s hy)
        ((summable_geometric_of_lt_one H.hβ₀.le H.hβ₁).mul_left ε)]
    refine Summable.tsum_le_tsum (fun t => ?_) (lw_summable H s hx)
      ((lw_summable H s hy).add ((summable_geometric_of_lt_one H.hβ₀.le H.hβ₁).mul_left ε))
    have hd := hδ ((s t : ℝ), refPath α x (fun u => (s u : ℝ)) t)
      ⟨(s t).2, lw_path_mem H s hx t⟩ ((s t : ℝ), refPath α y (fun u => (s u : ℝ)) t)
      ⟨(s t).2, lw_path_mem H s hy t⟩ (by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, lw_refPath_sub, abs_mul, abs_pow]
        refine lt_of_le_of_lt ?_ hxy
        rw [Real.dist_eq]
        refine max_le (abs_nonneg _) (le_trans (mul_le_mul_of_nonneg_right
          (pow_le_one₀ (abs_nonneg α) (by rw [abs_of_nonneg H.hα₀]; exact H.hα₁.le))
          (abs_nonneg _)) (by simp)))
    rw [Real.dist_eq] at hd
    have := (abs_lt.mp hd).2
    have hb := pow_nonneg H.hβ₀.le t
    nlinarith
  exact le_trans hle (by have := le_ciSup (lw_bddAbove H hy) s; simp only; linarith)

lemma lw_value_cont (H : LWHyp prof α β pbar M) :
    ContinuousOn (value prof α β pbar) (Set.Icc (0:ℝ) pbar) := by
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => prof q.1 q.2)
      (Set.Icc (0:ℝ) pbar ×ˢ Set.Icc (0:ℝ) pbar) :=
    (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous H.cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  have h1β : 0 < 1 - β := by linarith [H.hβ₁]
  obtain ⟨δ, hδ, hδ'⟩ := huc (ε * (1 - β) / 2) (by positivity)
  refine ⟨δ, hδ, fun a ha hab => ?_⟩
  have e : ε * (1 - β) / 2 * (1 - β)⁻¹ = ε / 2 := by field_simp
  have h1 := lw_value_close H (by positivity) hδ' ha hb hab
  have h2 := lw_value_close H (by positivity) hδ' hb ha (by rwa [dist_comm])
  rw [e] at h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

lemma lw_contp (H : LWHyp prof α β pbar M) (r : ℝ) : Continuous (fun p => prof p r) :=
  H.cont.comp (continuous_id.prodMk continuous_const)

lemma lw_W_cont (H : LWHyp prof α β pbar M) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    ContinuousOn (fun p => bellmanObj prof α β pbar p r) (Set.Icc (0:ℝ) pbar) := by
  unfold bellmanObj
  refine (lw_contp H r).continuousOn.add (continuousOn_const.mul ?_)
  exact (lw_value_cont H).comp (by fun_prop) (fun p hp => lw_cvx H.hα₀ H.hα₁ hr hp)

lemma lw_F_le_W (H : LWHyp prof α β pbar M) (s : ℕ → Set.Icc (0:ℝ) pbar) {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) pbar) :
    lwF prof α β pbar s r ≤ bellmanObj prof α β pbar (s 0) r := by
  unfold lwF bellmanObj
  rw [(lw_summable H s hr).tsum_eq_zero_add]
  have hr' : α * r + (1 - α) * (s 0 : ℝ) ∈ Set.Icc (0:ℝ) pbar := lw_cvx H.hα₀ H.hα₁ hr (s 0).2
  have htail : (∑' t : ℕ, β ^ (t + 1) * prof (s (t + 1))
      (refPath α r (fun u => (s u : ℝ)) (t + 1))) =
      β * lwF prof α β pbar (fun u => s (u + 1)) (α * r + (1 - α) * (s 0 : ℝ)) := by
    unfold lwF
    rw [← tsum_mul_left]
    congr 1
    funext t
    rw [lw_refPath_succ, pow_succ]
    ring
  rw [htail]
  simp only [pow_zero, one_mul]
  have h0 : refPath α r (fun u => (s u : ℝ)) 0 = r := rfl
  rw [h0]
  have := le_ciSup (lw_bddAbove H hr') (fun u => s (u + 1))
  have hb := H.hβ₀
  rw [lw_value_eq]
  nlinarith

lemma lw_value_ge_const (H : LWHyp prof α β pbar M) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) pbar) :
    prof p p / (1 - β) ≤ value prof α β pbar p := by
  have h := le_ciSup (lw_bddAbove H hp) (fun _ => ⟨p, hp⟩)
  have e : lwF prof α β pbar (fun _ => ⟨p, hp⟩) p = prof p p / (1 - β) := by
    unfold lwF
    simp only [lw_refPath_const]
    rw [tsum_mul_right, tsum_geometric_of_lt_one H.hβ₀.le H.hβ₁]
    ring
  rw [lw_value_eq]
  simp only at h ⊢
  rw [e] at h
  exact h

lemma lw_steady (H : LWHyp prof α β pbar M) {p : ℝ} (hp : IsSteadyState prof α β pbar p) :
    p ∈ {q | q ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar,
      bellmanObj prof α β pbar p' p ≤ bellmanObj prof α β pbar q p} ∧
    value prof α β pbar p = prof p p / (1 - β) := by
  obtain ⟨hpP, hpe⟩ := hp
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 H.hpbar.le)
    (lw_W_cont H hpP)
  have hmax' := isMaxOn_iff.mp hmax
  have hS : {q | q ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar,
      bellmanObj prof α β pbar p' p ≤ bellmanObj prof α β pbar q p} =
      Set.Icc (0:ℝ) pbar ∩ (fun q => bellmanObj prof α β pbar q p) ⁻¹'
        Set.Ici (bellmanObj prof α β pbar m p) := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
    constructor
    · rintro ⟨hq, h⟩; exact ⟨hq, h m hm⟩
    · rintro ⟨hq, h⟩; exact ⟨hq, fun p' hp' => (hmax' p' hp').trans h⟩
  have hcl : IsClosed {q | q ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar,
      bellmanObj prof α β pbar p' p ≤ bellmanObj prof α β pbar q p} := by
    rw [hS]
    exact (lw_W_cont H hpP).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmem := hcl.csSup_mem ⟨m, hm, hmax'⟩ ⟨pbar, fun q hq => hq.1.2⟩
  unfold optPrice at hpe
  rw [hpe] at hmem
  refine ⟨hmem, ?_⟩
  have := lw_nonempty H
  have hup : value prof α β pbar p ≤ bellmanObj prof α β pbar p p := by
    rw [lw_value_eq]
    exact ciSup_le fun s => (lw_F_le_W H s hpP).trans (hmem.2 _ (s 0).2)
  have e : α * p + (1 - α) * p = p := by ring
  unfold bellmanObj at hup
  rw [e] at hup
  have hlow := lw_value_ge_const H hpP
  have h1β : 0 < 1 - β := by linarith [H.hβ₁]
  rw [div_le_iff₀ h1β] at hlow
  rw [eq_div_iff h1β.ne']
  linarith

end generic

lemma lw_hyp {d : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {α β pbar : ℝ}
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hd : Differentiable ℝ d) (hA1 : Assumption1 pbar d R) (hR : Continuous (Function.uncurry R)) :
    ∃ M, LWHyp (profit d R) α β pbar M := by
  obtain ⟨Md, hMd⟩ := hA1.bounded
  refine ⟨pbar * Md, hpbar, hα₀, hα₁, hβ₀, hβ₁, ?_, ?_, ?_⟩
  · unfold profit demand
    exact continuous_fst.mul ((hd.continuous.comp continuous_fst).add
      (hR.comp ((continuous_snd.sub continuous_fst).prodMk continuous_snd)))
  · intro p hp r hr
    exact mul_nonneg hp.1 (hA1.nonneg p hp r hr)
  · intro p hp r hr
    have h1 := hA1.nonneg p hp r hr
    have h2 := hMd p hp r hr
    unfold profit
    nlinarith [hp.1, hp.2]

lemma lw_slice_diff {R : ℝ → ℝ → ℝ} (h : Assumption2 R) (r : ℝ) :
    Differentiable ℝ (fun x => R x r) := by
  intro x
  have hpm : DifferentiableAt ℝ (fun x : ℝ => (x, r)) x := by fun_prop
  exact (h.1 (x, r)).comp x hpm

lemma lw_kink {pbar : ℝ} {d : ℝ → ℝ} {RG RL : ℝ → ℝ → ℝ}
    (hA1G : Assumption1 pbar d RG) (hA1L : Assumption1 pbar d RL)
    (hA4 : Assumption4 pbar RG RL) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) pbar)
    {x : ℝ} (hx : x ∈ Set.Icc (r - pbar) r) :
    (0 ≤ x → RG x r ≤ RL x r) ∧ (x < 0 → RL x r ≤ RG x r) := by
  set g : ℝ → ℝ := fun x => RG x r - RL x r with hg
  have hgc : Continuous g :=
    ((lw_slice_diff hA4.smooth_gain r).sub (lw_slice_diff hA4.smooth_loss r)).continuous
  have hg' : HasDerivAt g (refSlope RG r - refSlope RL r) 0 :=
    ((lw_slice_diff hA4.smooth_gain r) 0).hasDerivAt.sub
      ((lw_slice_diff hA4.smooth_loss r) 0).hasDerivAt
  have g0 : g 0 = 0 := by simp [hg, hA1G.R_zero, hA1L.R_zero]
  have hneg : refSlope RG r - refSlope RL r < 0 := by linarith [hA4.loss_aversion r]
  have h0I : (0:ℝ) ∈ Set.Icc (r - pbar) r := ⟨by linarith [hr.2], hr.1⟩
  have huniq : ∀ z ∈ Set.Icc (r - pbar) r, g z = 0 → z = 0 := by
    intro z hz hgz
    obtain ⟨z0, _, hu⟩ := hA4.single_crossing r hr
    rw [hu z ⟨hz, hgz⟩, hu 0 ⟨h0I, g0⟩]
  constructor
  · intro hx0
    rcases hx0.eq_or_lt with h | h
    · subst h; rw [hA1G.R_zero, hA1L.R_zero]
    · by_contra hc
      push_neg at hc
      have hgx : 0 < g x := by simp only [hg]; linarith
      have ev := hg'.tendsto_slope_zero_right.eventually (Iio_mem_nhds hneg)
      obtain ⟨t, ht1, ht2⟩ := (ev.and (Ioo_mem_nhdsGT h)).exists
      simp only [zero_add, g0, sub_zero, smul_eq_mul, Set.mem_Iio] at ht1
      have hgt : g t < 0 := by
        by_contra hh; push_neg at hh
        have := mul_nonneg (inv_nonneg.2 ht2.1.le) hh; linarith
      obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc ht2.2.le hgc.continuousOn
        ⟨hgt.le, hgx.le⟩
      have := huniq z ⟨by linarith [hz.1, ht2.1, hr.2], by linarith [hz.2, hx.2]⟩ hgz
      linarith [hz.1, ht2.1]
  · intro h
    by_contra hc
    push_neg at hc
    have hgx : g x < 0 := by simp only [hg]; linarith
    have ev := hg'.tendsto_slope_zero_left.eventually (Iio_mem_nhds hneg)
    obtain ⟨t, ht1, ht2⟩ := (ev.and (Ioo_mem_nhdsLT h)).exists
    simp only [zero_add, g0, sub_zero, smul_eq_mul, Set.mem_Iio] at ht1
    have hgt : 0 < g t := by
      by_contra hh; push_neg at hh
      have := mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 ht2.2.le) hh; linarith
    obtain ⟨z, hz, hgz⟩ := intermediate_value_Icc ht2.1.le hgc.continuousOn
      ⟨hgx.le, hgt.le⟩
    have := huniq z ⟨by linarith [hz.1, hx.1], by linarith [hz.2, ht2.2, hr.1]⟩ hgz
    linarith [hz.2, ht2.2]

theorem solution (pbar α β : ℝ) (d : ℝ → ℝ) (RG RL : ℝ → ℝ → ℝ)
    (hpbar : 0 < pbar) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hd : Differentiable ℝ d)
    (hA1K : Assumption1 pbar d (RK RG RL))
    (hA1G : Assumption1 pbar d RG) (hA1L : Assumption1 pbar d RL)
    (hA4 : Assumption4 pbar RG RL) (hA5 : Assumption5 pbar d RG RL)
    (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (Assumption1 pbar d (Rtheta RG RL θ) ∧ Assumption2 (Rtheta RG RL θ) ∧
        Assumption3 pbar d (Rtheta RG RL θ)) ∧
      (∀ r ∈ Set.Icc (0 : ℝ) pbar,
        value (profit d (RK RG RL)) α β pbar r ≤ value (profit d (Rtheta RG RL θ)) α β pbar r) ∧
      (∀ p : ℝ, IsSteadyState (profit d (Rtheta RG RL θ)) α β pbar p →
        IsSteadyState (profit d (RK RG RL)) α β pbar p) := by
  obtain ⟨hθ0, hθ1⟩ := hθ
  have h1θ : 0 ≤ 1 - θ := by linarith
  have hdem : ∀ p r, demand d (Rtheta RG RL θ) p r =
      θ * demand d RG p r + (1 - θ) * demand d RL p r := by
    intro p r; unfold demand Rtheta; ring
  -- Assumption 1
  have hA1θ : Assumption1 pbar d (Rtheta RG RL θ) := by
    obtain ⟨MG, hMG⟩ := hA1G.bounded
    obtain ⟨ML, hML⟩ := hA1L.bounded
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r; simp [Rtheta, hA1G.R_zero, hA1L.R_zero]
    · intro p hp r hr
      rw [hdem]
      have := hA1G.nonneg p hp r hr; have := hA1L.nonneg p hp r hr
      positivity
    · refine ⟨max MG ML, fun p hp r hr => ?_⟩
      rw [hdem]
      have := hMG p hp r hr; have := hML p hp r hr
      have := le_max_left MG ML; have := le_max_right MG ML
      nlinarith
    · have e : Function.uncurry (demand d (Rtheta RG RL θ)) =
          fun z => θ * Function.uncurry (demand d RG) z + (1 - θ) * Function.uncurry (demand d RL) z := by
        funext z; exact hdem z.1 z.2
      rw [e]
      exact (continuousOn_const.mul hA1G.continuous).add (continuousOn_const.mul hA1L.continuous)
    · intro r hr a ha b hb hab
      simp only [hdem]
      have := hA1G.antitone_price r hr ha hb hab; have := hA1L.antitone_price r hr ha hb hab
      simp only at *
      nlinarith
    · intro p hp a ha b hb hab
      simp only [hdem]
      have := hA1G.monotone_ref p hp ha hb hab; have := hA1L.monotone_ref p hp ha hb hab
      simp only at *
      nlinarith
    · intro r hr a ha b hb hab
      simp only [Rtheta]
      have := hA1G.monotone_gain r hr ha hb hab; have := hA1L.monotone_gain r hr ha hb hab
      simp only at *
      nlinarith
  -- Assumption 2
  have hG2 := hA4.smooth_gain
  have hL2 := hA4.smooth_loss
  have euθ : Function.uncurry (Rtheta RG RL θ) =
      fun z => θ * Function.uncurry RG z + (1 - θ) * Function.uncurry RL z := by
    funext z; rfl
  have hA2θ : Assumption2 (Rtheta RG RL θ) := by
    refine ⟨?_, ?_⟩
    · rw [euθ]; exact (hG2.1.const_mul θ).add (hL2.1.const_mul _)
    · have : fderiv ℝ (Function.uncurry (Rtheta RG RL θ)) =
          fun z => θ • fderiv ℝ (Function.uncurry RG) z +
            (1 - θ) • fderiv ℝ (Function.uncurry RL) z := by
        funext z
        rw [euθ]
        exact (((hG2.1 z).hasFDerivAt.const_mul θ).add
          ((hL2.1 z).hasFDerivAt.const_mul (1 - θ))).fderiv
      rw [this]
      exact fun z => ((hG2.2 z).const_smul θ).add ((hL2.2 z).const_smul (1 - θ))
  -- Assumption 3
  have hslope : ∀ r, refSlope (Rtheta RG RL θ) r = θ * refSlope RG r + (1 - θ) * refSlope RL r := by
    intro r
    unfold refSlope Rtheta
    have h1 := lw_slice_diff hG2 r 0
    have h2 := lw_slice_diff hL2 r 0
    rw [deriv_fun_add (h1.const_mul θ) (h2.const_mul _), deriv_const_mul _ h1,
      deriv_const_mul _ h2]
  have hrefP : ∀ p r, refProfit (Rtheta RG RL θ) p r =
      θ * refProfit RG p r + (1 - θ) * refProfit RL p r := by
    intro p r; unfold refProfit Rtheta; ring
  have hA3θ : Assumption3 pbar d (Rtheta RG RL θ) := by
    obtain hG3 := hA5.gain
    obtain hL3 := hA5.loss
    refine ⟨hG3.base_not_monotone, hG3.base_not_antitone, hG3.base_concave, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      have h1 := hG3.diag_strictAnti ha hb hab
      have h2 := hL3.diag_strictAnti ha hb hab
      simp only [hslope] at *
      rcases hθ0.eq_or_lt with h | h
      · subst h; nlinarith
      · nlinarith
    · intro r hr
      have e : (fun p => refProfit (Rtheta RG RL θ) p r) =
          fun p => θ • refProfit RG p r + (1 - θ) • refProfit RL p r := by
        funext p; simp [hrefP, smul_eq_mul]
      rw [e]
      exact ((hG3.ref_concave r hr).smul hθ0).add ((hL3.ref_concave r hr).smul h1θ)
    · intro p₁ hp₁ p₂ hp₂ r₁ hr₁ r₂ hr₂ h1 h2
      have := hG3.ref_supermodular p₁ hp₁ p₂ hp₂ r₁ hr₁ r₂ hr₂ h1 h2
      have := hL3.ref_supermodular p₁ hp₁ p₂ hp₂ r₁ hr₁ r₂ hr₂ h1 h2
      simp only [hrefP]
      nlinarith
  -- continuity
  have hcG : Continuous (Function.uncurry RG) := hG2.1.continuous
  have hcL : Continuous (Function.uncurry RL) := hL2.1.continuous
  have hcθ : Continuous (Function.uncurry (Rtheta RG RL θ)) := hA2θ.1.continuous
  have hcK : Continuous (Function.uncurry (RK RG RL)) := by
    have e : Function.uncurry (RK RG RL) =
        fun z : ℝ × ℝ => if (fun _ => (0:ℝ)) z ≤ z.1 then RG z.1 z.2 else RL z.1 z.2 := by
      funext z; rfl
    rw [e]
    refine Continuous.if_le hcG hcL continuous_const continuous_fst ?_
    intro z hz
    show RG z.1 z.2 = RL z.1 z.2
    rw [← hz, hA1G.R_zero, hA1L.R_zero]
  obtain ⟨Mθ, Hθ⟩ := lw_hyp (α := α) (β := β) hpbar hα₀ hα₁ hβ₀ hβ₁ hd hA1θ hcθ
  obtain ⟨MK, HK⟩ := lw_hyp (α := α) (β := β) hpbar hα₀ hα₁ hβ₀ hβ₁ hd hA1K hcK
  have hPi : ∀ p ∈ Set.Icc (0:ℝ) pbar, ∀ r ∈ Set.Icc (0:ℝ) pbar,
      profit d (RK RG RL) p r ≤ profit d (Rtheta RG RL θ) p r := by
    intro p hp r hr
    have hk := lw_kink hA1G hA1L hA4 hr (x := r - p) ⟨by linarith [hp.2], by linarith [hp.1]⟩
    unfold profit demand RK Rtheta
    split_ifs with h
    · have := hk.1 h
      have := mul_nonneg hp.1 (mul_nonneg h1θ (sub_nonneg.2 this))
      nlinarith
    · have := hk.2 (lt_of_not_ge h)
      have := mul_nonneg hp.1 (mul_nonneg hθ0 (sub_nonneg.2 this))
      nlinarith
  have hV : ∀ r ∈ Set.Icc (0 : ℝ) pbar,
      value (profit d (RK RG RL)) α β pbar r ≤ value (profit d (Rtheta RG RL θ)) α β pbar r := by
    intro r hr
    have := lw_nonempty HK
    rw [lw_value_eq, lw_value_eq]
    refine ciSup_le fun s => le_trans ?_ (le_ciSup (lw_bddAbove Hθ hr) s)
    refine Summable.tsum_le_tsum (fun t => ?_) (lw_summable HK s hr) (lw_summable Hθ s hr)
    exact mul_le_mul_of_nonneg_left (hPi _ (s t).2 _ (lw_path_mem HK s hr t))
      (pow_nonneg hβ₀.le t)
  refine ⟨⟨hA1θ, hA2θ, hA3θ⟩, hV, ?_⟩
  intro p hp
  obtain ⟨hpS, hVp⟩ := lw_steady Hθ hp
  have hpP := hp.1
  have hPipp : profit d (RK RG RL) p p = profit d (Rtheta RG RL θ) p p := by
    unfold profit demand RK Rtheta; simp [hA1G.R_zero, hA1L.R_zero]
  have hVK : value (profit d (RK RG RL)) α β pbar p = value (profit d (Rtheta RG RL θ)) α β pbar p :=
    le_antisymm (hV p hpP) (by rw [hVp, ← hPipp]; exact lw_value_ge_const HK hpP)
  have hWle : ∀ q ∈ Set.Icc (0:ℝ) pbar, bellmanObj (profit d (RK RG RL)) α β pbar q p ≤
      bellmanObj (profit d (Rtheta RG RL θ)) α β pbar q p := by
    intro q hq
    unfold bellmanObj
    exact add_le_add (hPi q hq p hpP)
      (mul_le_mul_of_nonneg_left (hV _ (lw_cvx hα₀ hα₁ hpP hq)) hβ₀.le)
  have hWeq : bellmanObj (profit d (RK RG RL)) α β pbar p p =
      bellmanObj (profit d (Rtheta RG RL θ)) α β pbar p p := by
    have e : α * p + (1 - α) * p = p := by ring
    unfold bellmanObj; rw [e, hPipp, hVK]
  refine ⟨hpP, ?_⟩
  have hpe := hp.2
  unfold optPrice at hpe ⊢
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨hpP, fun p' hp' => ?_⟩
    rw [hWeq]
    exact (hWle p' hp').trans (hpS.2 p' hp')
  · rintro q ⟨hq, hqmax⟩
    have hqS : q ∈ {q | q ∈ Set.Icc (0 : ℝ) pbar ∧ ∀ p' ∈ Set.Icc (0 : ℝ) pbar,
        bellmanObj (profit d (Rtheta RG RL θ)) α β pbar p' p ≤
          bellmanObj (profit d (Rtheta RG RL θ)) α β pbar q p} := by
      refine ⟨hq, fun p' hp' => ?_⟩
      calc bellmanObj (profit d (Rtheta RG RL θ)) α β pbar p' p
          ≤ bellmanObj (profit d (Rtheta RG RL θ)) α β pbar p p := hpS.2 p' hp'
        _ = bellmanObj (profit d (RK RG RL)) α β pbar p p := hWeq.symm
        _ ≤ bellmanObj (profit d (RK RG RL)) α β pbar q p := hqmax p hpP
        _ ≤ bellmanObj (profit d (Rtheta RG RL θ)) α β pbar q p := hWle q hq
    have := le_csSup ⟨pbar, fun x hx => hx.1.2⟩ hqS
    rw [hpe] at this
    exact this
