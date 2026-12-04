-- Prove2me | solution 1 for ThreshRankBIS.lemma_6_geometry
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:39:50.352212+00:00
-- url     : https://prove2.me/submissions/8fbf26bb-15bb-49f9-9844-13d250f558ab

import Mathlib
import Definitions.hex_c3.hex_c2.Def_ThreshRankBIS_thresholdRank

section
set_option autoImplicit false
open Finset MeasureTheory

namespace ThreshRankBIS.Dev.L6

variable {N k : ℕ}

def box (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}

def body (W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    Set (EuclideanSpace ℝ (Fin k)) := {a | Metric.infDist (W a) (box N) ^ 2 ≤ s}

lemma zero_mem_box : (0 : EuclideanSpace ℝ (Fin N)) ∈ box N := by
  intro i; simp

lemma box_convex : Convex ℝ (box N) := by
  intro x hx y hy a b ha hb hab i
  have h : (a • x + b • y).ofLp i = a * x.ofLp i + b * y.ofLp i := by simp
  rw [h]
  have := (convex_Icc (0:ℝ) 1) (hx i) (hy i) ha hb hab
  simpa using this

lemma indE_mem_box (S : Finset (Fin N)) : indE S ∈ box N := by
  intro i
  simp only [indE]
  split_ifs <;> simp

lemma norm_le_of_mem_box {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ box N) :
    ‖x‖ ^ 2 ≤ (N : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i, x.ofLp i ^ 2 ≤ ∑ _i : Fin N, (1:ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := hx i
        exact pow_le_one₀ h.1 h.2
    _ = N := by simp

lemma mem_body_iff (W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) {s : ℝ}
    (hs : 0 ≤ s) (a : EuclideanSpace ℝ (Fin k)) :
    a ∈ body W s ↔ Metric.infDist (W a) (box N) ≤ √s :=
  (Real.le_sqrt Metric.infDist_nonneg hs).symm

lemma infDist_convexOn :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin N) => Metric.infDist x (box N)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hne : (box N).Nonempty := ⟨0, zero_mem_box⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨p, hp, hxp⟩ := (Metric.infDist_lt_iff hne).1
    (show Metric.infDist x (box N) < Metric.infDist x (box N) + ε by linarith)
  obtain ⟨q, hq, hyq⟩ := (Metric.infDist_lt_iff hne).1
    (show Metric.infDist y (box N) < Metric.infDist y (box N) + ε by linarith)
  have hm : a • p + b • q ∈ box N := box_convex hp hq ha hb hab
  refine (Metric.infDist_le_dist_of_mem hm).trans ?_
  rw [dist_eq_norm] at hxp hyq ⊢
  have e : a • x + b • y - (a • p + b • q) = a • (x - p) + b • (y - q) := by
    rw [smul_sub, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h1 := mul_le_mul_of_nonneg_left hxp.le ha
  have h2 := mul_le_mul_of_nonneg_left hyq.le hb
  have h3 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
  linarith

lemma body_convex (W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) {s : ℝ}
    (hs : 0 ≤ s) : Convex ℝ (body W s) := by
  intro a ha' b hb' x y hx hy hxy
  rw [mem_body_iff W hs] at ha' hb' ⊢
  have h := infDist_convexOn.2 (Set.mem_univ (W a)) (Set.mem_univ (W b)) hx hy hxy
  simp only [smul_eq_mul] at h
  rw [map_add, map_smul, map_smul]
  refine h.trans ?_
  have h1 := mul_le_mul_of_nonneg_left ha' hx
  have h2 := mul_le_mul_of_nonneg_left hb' hy
  have h3 : x * √s + y * √s = √s := by rw [← add_mul, hxy, one_mul]
  linarith

lemma body_closed (W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) (s : ℝ) :
    IsClosed (body W s) :=
  isClosed_le (((Metric.continuous_infDist_pt _).comp W.continuous).pow 2) continuous_const

lemma ball_sub_body (W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) {s : ℝ}
    (hs : 1 ≤ s) : Metric.closedBall 0 1 ⊆ body W s := by
  intro a ha
  have hs0 : 0 ≤ s := le_trans zero_le_one hs
  rw [mem_body_iff W hs0]
  refine (Metric.infDist_le_dist_of_mem zero_mem_box).trans ?_
  rw [dist_zero_right, W.norm_map]
  rw [mem_closedBall_zero_iff] at ha
  exact ha.trans (Real.one_le_sqrt.2 hs)

lemma body_sub_ball (W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s ≤ 2 * (N:ℝ)) (hN : 1 ≤ N) :
    body W s ⊆ Metric.ball 0 (32 * ((N : ℝ) + 1)) := by
  intro a ha
  rw [mem_body_iff W hs0] at ha
  have hne : (box N).Nonempty := ⟨0, zero_mem_box⟩
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hsq : √s ≤ 2 * (N:ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  obtain ⟨p, hp, hap⟩ := (Metric.infDist_lt_iff hne).1
    (show Metric.infDist (W a) (box N) < √s + 1 by linarith)
  have hpn : ‖p‖ ≤ (N:ℝ) := by
    have := norm_le_of_mem_box hp
    nlinarith [norm_nonneg p]
  rw [mem_ball_zero_iff, ← W.norm_map]
  rw [dist_eq_norm] at hap
  have := norm_le_norm_sub_add (W a) p
  linarith

lemma err_bound (W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (S : Finset (Fin N)) (astar b : EuclideanSpace ℝ (Fin k)) {s : ℝ} (hs : 0 ≤ s)
    (hu : ‖W astar - indE S‖ ≤ √s) (hb : b ∈ body W s) :
    (#(univ.filter (fun i => ¬ ((1 / 2 : ℝ) ≤ (W ((8 : ℝ)⁻¹ • ((7 : ℝ) • astar + b))).ofLp i
        ↔ i ∈ S))) : ℝ) ≤ 64 * s / 9 := by
  set a := (8 : ℝ)⁻¹ • ((7 : ℝ) • astar + b) with ha
  rw [mem_body_iff W hs] at hb
  set v : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (fun i => max 0 (min 1 ((W b).ofLp i))) with hv
  have hvb : v ∈ box N := by
    intro i
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hne : (box N).Nonempty := ⟨0, zero_mem_box⟩
  have hclip : ‖W b - v‖ ≤ Metric.infDist (W b) (box N) := by
    rw [Metric.le_infDist hne]
    intro p hp
    rw [dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := hp i
    have e1 : (W b - v).ofLp i = (W b).ofLp i - max 0 (min 1 ((W b).ofLp i)) := by simp [hv]
    have e2 : (W b - p).ofLp i = (W b).ofLp i - p.ofLp i := by simp
    rw [e1, e2, sq_le_sq]
    obtain ⟨h0, h1⟩ := h
    generalize (W b).ofLp i = t
    rcases le_total t 0 with ht | ht
    · rw [min_eq_right (ht.trans zero_le_one), max_eq_left ht, sub_zero,
        abs_of_nonpos ht, abs_of_nonpos (by linarith)]
      linarith
    rcases le_total t 1 with ht1 | ht1
    · rw [min_eq_right ht1, max_eq_right ht, sub_self, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left ht1, max_eq_right zero_le_one,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
  set w : EuclideanSpace ℝ (Fin N) := (8 : ℝ)⁻¹ • ((7 : ℝ) • indE S + v) with hw
  have hdist : ‖W a - w‖ ≤ √s := by
    have e : W a - w = (8 : ℝ)⁻¹ • ((7 : ℝ) • (W astar - indE S) + (W b - v)) := by
      rw [ha, hw, map_smul, map_add, map_smul, ← smul_sub, smul_sub (7:ℝ)]
      congr 1
      abel
    rw [e, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ (8:ℝ)⁻¹)]
    have h1 := norm_add_le ((7 : ℝ) • (W astar - indE S)) (W b - v)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 7)] at h1
    have h2 := hclip.trans hb
    linarith
  have hsum : ∑ i, (W a - w).ofLp i ^ 2 ≤ s := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    exact (Real.le_sqrt (norm_nonneg _) hs).1 hdist
  set E := univ.filter (fun i => ¬ ((1 / 2 : ℝ) ≤ (W a).ofLp i ↔ i ∈ S)) with hE
  have hterm : ∀ i ∈ E, (9/64 : ℝ) ≤ (W a - w).ofLp i ^ 2 := by
    intro i hi
    rw [hE, Finset.mem_filter] at hi
    have hi := hi.2
    have e : (W a - w).ofLp i
        = (W a).ofLp i - (8:ℝ)⁻¹ * (7 * (indE S).ofLp i + v.ofLp i) := by
      simp [hw]
      ring
    have hvi := hvb i
    rw [e]
    by_cases hiS : i ∈ S
    · have h1 : (indE S).ofLp i = 1 := by simp [indE, hiS]
      have h2 : (W a).ofLp i < 1/2 := by
        by_contra h
        exact hi ⟨fun _ => hiS, fun _ => not_lt.1 h⟩
      rw [h1]
      have := hvi.1
      nlinarith
    · have h1 : (indE S).ofLp i = 0 := by simp [indE, hiS]
      have h2 : 1/2 ≤ (W a).ofLp i := by
        by_contra h
        exact hi ⟨fun h' => absurd h' h, fun h' => absurd h' hiS⟩
      rw [h1]
      have := hvi.2
      nlinarith
  have h1 : (#E : ℝ) * (9/64) ≤ ∑ i ∈ E, (W a - w).ofLp i ^ 2 := by
    have := Finset.card_nsmul_le_sum E _ _ hterm
    simpa [nsmul_eq_mul] using this
  have h2 : ∑ i ∈ E, (W a - w).ofLp i ^ 2 ≤ ∑ i, (W a - w).ofLp i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
  linarith

lemma miss {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (L : Set α) (hL : MeasurableSet L) (m : ℕ) (p : ℝ) (hp : p ≤ ν.real L) :
    (Measure.pi (fun _ : Fin m => ν)).real {x | ∀ i, x i ∉ L} ≤ Real.exp (-(p * m)) := by
  have e : {x : Fin m → α | ∀ i, x i ∉ L} = Set.univ.pi (fun _ => Lᶜ) := by
    ext x; simp
  rw [e, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← measureReal_def, probReal_compl_eq_one_sub hL]
  have h0 : 0 ≤ 1 - ν.real L := by
    have : ν.real L ≤ 1 := measureReal_le_one
    linarith
  have h1 : 1 - ν.real L ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  refine (pow_le_pow_left₀ h0 h1 m).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  ring

lemma numeric (N k : ℕ) (β : ℝ) (hβ : 0 < β) (hβ1 : β < 1) :
    Real.exp (-((3 * (8 : ℝ)⁻¹ ^ k / 4) *
        (⌈4 * (8 : ℝ) ^ k * ((N : ℝ) + Real.log (1 / β) + 1)⌉₊ : ℝ)))
      ≤ (2 : ℝ)⁻¹ ^ N * β := by
  have hlog : 0 ≤ Real.log (1 / β) :=
    Real.log_nonneg (by rw [le_div_iff₀ hβ]; linarith)
  have hm := Nat.le_ceil (4 * (8 : ℝ) ^ k * ((N : ℝ) + Real.log (1 / β) + 1))
  generalize (⌈4 * (8 : ℝ) ^ k * ((N : ℝ) + Real.log (1 / β) + 1)⌉₊ : ℝ) = m at hm ⊢
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : 3 * ((N : ℝ) + Real.log (1 / β) + 1) ≤ (3 * (8 : ℝ)⁻¹ ^ k / 4) * m := by
    have h8 : (8 : ℝ)⁻¹ ^ k * 8 ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have := mul_le_mul_of_nonneg_left hm
      (show (0:ℝ) ≤ 3 * (8 : ℝ)⁻¹ ^ k / 4 by positivity)
    refine le_trans (le_of_eq ?_) this
    linear_combination (-(3 * ((N : ℝ) + Real.log (1 / β) + 1))) * h8
  have e : (2 : ℝ)⁻¹ ^ N * β = Real.exp (-(N * Real.log 2) - Real.log (1/β)) := by
    rw [one_div, Real.log_inv, sub_neg_eq_add, Real.exp_add, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log hβ, inv_pow]
  rw [e, Real.exp_le_exp]
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hN
  linarith

end ThreshRankBIS.Dev.L6

open ThreshRankBIS ThreshRankBIS.Dev.L6 in
theorem ThreshRankBIS.chk_lemma_6_geometry (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (W : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    let P : Set (EuclideanSpace ℝ (Fin N)) := {x | ∀ i, x.ofLp i ∈ Set.Icc (0 : ℝ) 1}
    let K : ℝ → Set (EuclideanSpace ℝ (Fin k)) := fun s => {a | Metric.infDist (W a) P ^ 2 ≤ s}
    let U : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := LinearMap.range W.toLinearMap
    (∀ j : ℕ, j ≤ Nat.clog 2 N →
      Convex ℝ (K (2 ^ j)) ∧ Metric.closedBall 0 1 ⊆ K (2 ^ j) ∧
        K (2 ^ j) ⊆ Metric.ball 0 (32 * ((N : ℝ) + 1))) ∧
    (∀ (S : Finset (Fin N)) (astar : EuclideanSpace ℝ (Fin k)),
      W astar = U.starProjection (indE S) →
      let D : ℝ := Metric.infDist (indE S) (U : Set (EuclideanSpace ℝ (Fin N))) ^ 2
      let L : ℝ → Set (EuclideanSpace ℝ (Fin k)) :=
        fun s => (fun b => (8 : ℝ)⁻¹ • ((7 : ℝ) • astar + b)) '' K s
      let errs : EuclideanSpace ℝ (Fin k) → ℕ :=
        fun a => #(univ.filter (fun i => ¬ ((1 / 2 : ℝ) ≤ (W a).ofLp i ↔ i ∈ S)))
      (∀ j : ℕ, j ≤ Nat.clog 2 N → max 1 D ≤ (2 : ℝ) ^ j →
        astar ∈ K (2 ^ j) ∧ L (2 ^ j) ⊆ K (2 ^ j) ∧
        volume (L (2 ^ j)) = (8 : ENNReal)⁻¹ ^ k * volume (K (2 ^ j)) ∧
        (∀ a ∈ L (2 ^ j), (errs a : ℝ) ≤ 64 * (2 : ℝ) ^ j / 9) ∧
        (∀ (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν],
          (∀ B : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet B →
            |ν.real B - volume.real (B ∩ K (2 ^ j)) / volume.real (K (2 ^ j))| ≤
              (8 : ℝ)⁻¹ ^ k / 4) →
          3 * (8 : ℝ)⁻¹ ^ k / 4 ≤ ν.real (L (2 ^ j)) ∧
          ∀ β : ℝ, 0 < β → β < 1 →
            (Measure.pi (fun _ : Fin ⌈4 * (8 : ℝ) ^ k * ((N : ℝ) + Real.log (1 / β) + 1)⌉₊ => ν)).real
                {x | ∀ i, x i ∉ L (2 ^ j)} ≤ (2 : ℝ)⁻¹ ^ N * β)) ∧
      (∃ j : ℕ, j ≤ Nat.clog 2 N ∧ max 1 D ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ 2 * max 1 D ∧
        ∀ a ∈ L (2 ^ j), (errs a : ℝ) ≤ 16 * (D + 1))) := by
  intro P K U
  have hK : ∀ s, K s = body W s := fun s => rfl
  have h2N : ∀ j : ℕ, j ≤ Nat.clog 2 N → (2:ℝ) ^ j ≤ 2 * (N:ℝ) := by
    intro j hj
    have h : 2 ^ j ≤ 2 * N := by
      refine (Nat.pow_le_pow_right two_pos hj).trans ?_
      rcases eq_or_lt_of_le hN with h1 | h1
      · rw [← h1]; simp
      · have h2 := Nat.pow_pred_clog_lt_self one_lt_two h1
        have h3 : 0 < Nat.clog 2 N := Nat.clog_pos one_lt_two h1
        have h4 : 2 ^ Nat.clog 2 N = 2 * 2 ^ (Nat.clog 2 N).pred := by
          rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel h3]
        omega
    exact_mod_cast h
  have hone : ∀ j : ℕ, (1:ℝ) ≤ 2 ^ j := fun j => one_le_pow₀ one_le_two
  have hpos : ∀ j : ℕ, (0:ℝ) ≤ 2 ^ j := fun j => le_trans zero_le_one (hone j)
  refine ⟨fun j hj => ?_, ?_⟩
  · simp only [hK]
    exact ⟨body_convex W (hpos j), ball_sub_body W (hone j),
      body_sub_ball W (hpos j) (h2N j hj) hN⟩
  intro S astar hastar D L errs
  have hz : indE S ∈ box N := indE_mem_box S
  have hdistu : ‖W astar - indE S‖ ^ 2 = D := by
    have h : ‖indE S - W astar‖ = Metric.infDist (indE S) (U : Set (EuclideanSpace ℝ (Fin N))) := by
      rw [hastar, Submodule.starProjection_minimal, Metric.infDist_eq_iInf]
      simp only [dist_eq_norm]
      rfl
    rw [norm_sub_rev, h]
  have hu : ∀ s : ℝ, max 1 D ≤ s → ‖W astar - indE S‖ ≤ √s := by
    intro s hs
    have h0 : 0 ≤ s := le_trans zero_le_one ((le_max_left _ _).trans hs)
    rw [Real.le_sqrt (norm_nonneg _) h0, hdistu]
    exact (le_max_right _ _).trans hs
  have herr : ∀ s : ℝ, max 1 D ≤ s → ∀ a ∈ L s, (errs a : ℝ) ≤ 64 * s / 9 := by
    intro s hs a ha
    have h0 : 0 ≤ s := le_trans zero_le_one ((le_max_left _ _).trans hs)
    obtain ⟨b, hb, rfl⟩ := ha
    exact err_bound W S astar b h0 (hu s hs) hb
  refine ⟨fun j hj hD => ?_, ?_⟩
  · have hs0 := hpos j
    have hastarK : astar ∈ body W (2 ^ j) := by
      rw [mem_body_iff W hs0]
      refine (Metric.infDist_le_dist_of_mem hz).trans ?_
      rw [dist_eq_norm]
      exact hu _ hD
    have hLK : L (2 ^ j) ⊆ K (2 ^ j) := by
      rintro a ⟨b, hb, rfl⟩
      have h := body_convex W hs0 hastarK hb (show (0:ℝ) ≤ 7/8 by norm_num)
        (show (0:ℝ) ≤ 1/8 by norm_num) (by norm_num)
      have e : (8 : ℝ)⁻¹ • ((7 : ℝ) • astar + b) = (7/8 : ℝ) • astar + (1/8 : ℝ) • b := by
        rw [smul_add, smul_smul]
        norm_num
      show (8 : ℝ)⁻¹ • ((7 : ℝ) • astar + b) ∈ body W (2 ^ j)
      rw [e]; exact h
    have himg : L (2 ^ j) = (fun x => (8 : ℝ)⁻¹ • x) ''
        ((fun b => (7 : ℝ) • astar + b) '' K (2 ^ j)) := by
      rw [Set.image_image]
    have hvol : volume (L (2 ^ j)) = (8 : ENNReal)⁻¹ ^ k * volume (K (2 ^ j)) := by
      rw [himg, Set.image_smul, Measure.addHaar_smul, Set.image_add_left,
        measure_preimage_add, finrank_euclideanSpace_fin]
      congr 1
      rw [abs_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    refine ⟨hastarK, hLK, hvol, herr _ hD, ?_⟩
    intro ν _ hν
    have hLm : MeasurableSet (L (2 ^ j)) := by
      have hc : IsClosed (L (2 ^ j)) := by
        rw [himg]
        exact (isClosedMap_smul_of_ne_zero (show (8:ℝ)⁻¹ ≠ 0 by norm_num)) _
          ((isClosedMap_add_left ((7 : ℝ) • astar)) _ (body_closed W _))
      exact hc.measurableSet
    have hKpos : 0 < volume (K (2 ^ j)) :=
      lt_of_lt_of_le (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin k)) one_pos)
        (measure_mono (ball_sub_body W (hone j)))
    have hKtop : volume (K (2 ^ j)) < ⊤ :=
      lt_of_le_of_lt (measure_mono (body_sub_ball W hs0 (h2N j hj) hN)) measure_ball_lt_top
    have hKr : 0 < volume.real (K (2 ^ j)) :=
      ENNReal.toReal_pos hKpos.ne' hKtop.ne
    have hLr : volume.real (L (2 ^ j)) = (8 : ℝ)⁻¹ ^ k * volume.real (K (2 ^ j)) := by
      rw [measureReal_def, measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    have hνL : 3 * (8 : ℝ)⁻¹ ^ k / 4 ≤ ν.real (L (2 ^ j)) := by
      have h := hν _ hLm
      rw [Set.inter_eq_left.2 hLK, hLr, mul_div_cancel_right₀ _ hKr.ne', abs_le] at h
      linarith [h.1]
    refine ⟨hνL, fun β hβ hβ1 => ?_⟩
    exact (miss ν _ hLm _ _ hνL).trans (numeric N k β hβ hβ1)
  · have hDN : D ≤ (N : ℝ) := by
      have h : Metric.infDist (indE S) (U : Set (EuclideanSpace ℝ (Fin N))) ≤ ‖indE S‖ := by
        have := Metric.infDist_le_dist_of_mem (x := indE S) U.zero_mem
        rwa [dist_zero_right] at this
      exact (pow_le_pow_left₀ Metric.infDist_nonneg h 2).trans (norm_le_of_mem_box hz)
    have hex : ∃ j : ℕ, max 1 D ≤ (2:ℝ) ^ j := by
      refine ⟨Nat.clog 2 N, max_le (hone _) (hDN.trans ?_)⟩
      exact_mod_cast Nat.le_pow_clog one_lt_two N
    classical
    have hspec := Nat.find_spec hex
    have hle : Nat.find hex ≤ Nat.clog 2 N := by
      refine Nat.find_min' hex (max_le (hone _) (hDN.trans ?_))
      exact_mod_cast Nat.le_pow_clog one_lt_two N
    have hup : (2:ℝ) ^ Nat.find hex ≤ 2 * max 1 D := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
      · rw [h0, pow_zero]
        have := le_max_left (1:ℝ) D
        linarith
      · have h := Nat.find_min hex (Nat.sub_lt h0 one_pos)
        have e : (2:ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h0]
        rw [e]
        linarith [not_le.1 h]
    refine ⟨Nat.find hex, hle, hspec, hup, fun a ha => ?_⟩
    have h1 := herr _ hspec a ha
    have hD0 : 0 ≤ D := sq_nonneg _
    have h2 : max 1 D ≤ D + 1 := max_le (by linarith) (by linarith)
    linarith

end

theorem solution : type_of% @ThreshRankBIS.chk_lemma_6_geometry := @ThreshRankBIS.chk_lemma_6_geometry
