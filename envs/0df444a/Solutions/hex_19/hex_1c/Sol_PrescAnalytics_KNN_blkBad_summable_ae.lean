-- Prove2me | solution 1 for PrescAnalytics.KNN.blkBad_summable_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:39:39.365546+00:00
-- url     : https://prove2.me/submissions/517ec0d0-3189-4cdf-b71a-d48580800555

import Mathlib
import Definitions.hex_3c.hex_aa.Def_PrescAnalytics_KNN_WalkBlocks
import Theorems.hex_c6.hex_f4.Thm_PrescAnalytics_KNN_blk_asymptotics
import Theorems.hex_9e.hex_e4.Thm_PrescAnalytics_KNN_qRad_tIdx_props
import Theorems.hex_6f.hex_dd.Thm_PrescAnalytics_KNN_qRad_tIdx_measurable
import Theorems.hex_0d.hex_ed.Thm_PrescAnalytics_KNN_nn_covering_lemma

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace PrescAnalytics.KNN.Aux_blkBad

open Classical in
/-- weight: number of indices `i < n'` in the lex set, as a function of the distance. -/
noncomputable def wt (r : ℝ) (t n' : ℕ) (d : ℝ) : ℝ≥0∞ :=
  if d < r then (n' : ℝ≥0∞) else if d = r then (t : ℝ≥0∞) else 0

open Classical in
theorem count_le (r : ℝ) (t n' : ℕ) (d a : ℝ) :
    ∑ i ∈ Finset.range n', ENNReal.ofReal (if PrescAnalytics.KNN.InLex r t d i then a else 0)
      ≤ ENNReal.ofReal a * wt r t n' d := by
  unfold wt PrescAnalytics.KNN.InLex
  by_cases h1 : d < r
  · simp [h1, mul_comm]
  · by_cases h2 : d = r
    · simp only [h2, false_or, true_and, if_false, if_true, lt_irrefl]
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n') (fun i => i < t)]
      have h0 : ∑ i ∈ (Finset.range n').filter (fun i => ¬ i < t),
          ENNReal.ofReal (if i < t then a else 0) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        simp only [Finset.mem_filter] at hi; simp [hi.2]
      rw [h0, add_zero]
      have : ∑ i ∈ (Finset.range n').filter (fun i => i < t),
          ENNReal.ofReal (if i < t then a else 0)
          = ∑ i ∈ (Finset.range n').filter (fun i => i < t), ENNReal.ofReal a := by
        apply Finset.sum_congr rfl; intro i hi
        simp only [Finset.mem_filter] at hi; simp [hi.2]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_comm]
      gcongr
      have : (Finset.range n').filter (fun i => i < t) ⊆ Finset.range t := by
        intro i hi; simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact hi.2
      exact_mod_cast (Finset.card_le_card this).trans (by simp)
    · have h3 : ¬ (d = r) := h2
      simp [h1, h3]


theorem inner_bound {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (r : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d) → ℕ) (n' : ℕ)
    (p Q : ℝ≥0∞) (γ : ℕ)
    (hcov : ∀ z, ν {x | x ≠ z ∧ dist x z ≤ r x} ≤ γ * p)
    (hball : ∀ x, ν (Metric.ball x (r x)) ≤ p) (hr0 : ∀ x, 0 ≤ r x) (htn : ∀ x, t x ≤ n')
    (hsph : ∀ z, r z = 0 → (t z : ℝ≥0∞) * ν {z} ≤ Q) (z : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x, wt (r x) (t x) n' (dist x z) ∂ν ≤ (n' : ℝ≥0∞) * p + Q + 2 * n' * (γ * p) := by
  set A : Set (EuclideanSpace ℝ (Fin d)) := {x | x ≠ z ∧ dist x z ≤ r x}
  have hpt : ∀ x, wt (r x) (t x) n' (dist x z) ≤
      ({z} : Set _).indicator (fun _ => wt (r z) (t z) n' 0) x + A.indicator (fun _ => 2 * (n' : ℝ≥0∞)) x := by
    intro x
    by_cases hx : x = z
    · subst hx; simp [Set.indicator, A]
    · have h1 : ({z} : Set _).indicator (fun _ => wt (r z) (t z) n' 0) x = 0 := by simp [hx]
      rw [h1, zero_add]
      unfold wt
      by_cases hd : dist x z ≤ r x
      · have hA : x ∈ A := ⟨hx, hd⟩
        rw [Set.indicator_of_mem hA]
        have ht : (t x : ℝ≥0∞) ≤ n' := by exact_mod_cast htn x
        split_ifs
        · calc (n' : ℝ≥0∞) ≤ 1 * n' := by simp
            _ ≤ 2 * n' := by gcongr; norm_num
        · calc (t x : ℝ≥0∞) ≤ n' := ht
            _ ≤ 2 * n' := by calc (n' : ℝ≥0∞) = 1 * n' := by simp
                                _ ≤ 2 * n' := by gcongr; norm_num
        · exact zero_le
      · have h1 : ¬ dist x z < r x := fun h => hd h.le
        have h2 : ¬ dist x z = r x := fun h => hd h.le
        simp [h1, h2]
  calc ∫⁻ x, wt (r x) (t x) n' (dist x z) ∂ν
      ≤ ∫⁻ x, (({z} : Set _).indicator (fun _ => wt (r z) (t z) n' 0) x
          + A.indicator (fun _ => 2 * (n' : ℝ≥0∞)) x) ∂ν := lintegral_mono hpt
    _ = ∫⁻ x, ({z} : Set _).indicator (fun _ => wt (r z) (t z) n' 0) x ∂ν
          + ∫⁻ x, A.indicator (fun _ => 2 * (n' : ℝ≥0∞)) x ∂ν := by
        rw [lintegral_add_left]
        exact measurable_const.indicator (measurableSet_singleton z)
    _ ≤ wt (r z) (t z) n' 0 * ν {z} + 2 * (n' : ℝ≥0∞) * ν A := by
        gcongr
        · rw [lintegral_indicator_const (measurableSet_singleton z)]
        · exact lintegral_indicator_const_le _ _
    _ ≤ ((n' : ℝ≥0∞) * p + Q) + 2 * n' * (γ * p) := by
        gcongr
        · unfold wt
          rcases (hr0 z).lt_or_eq with hpos | hzero
          · rw [if_pos (by simpa using hpos)]
            calc (n' : ℝ≥0∞) * ν {z} ≤ n' * ν (Metric.ball z (r z)) := by
                  gcongr; intro y hy; rw [Set.mem_singleton_iff.1 hy]; exact Metric.mem_ball_self hpos
              _ ≤ n' * p := by gcongr; exact hball z
              _ ≤ n' * p + Q := le_self_add
          · rw [if_neg (by rw [← hzero]; exact lt_irrefl _), if_pos hzero]
            exact (hsph z hzero.symm).trans le_add_self
        · exact hcov z

open Classical in
noncomputable def psi (K ε v : ℝ) : ℝ :=
  (if K < v then 1 else 0) + (if v ≤ K then v ^ 2 else 0) / (ε * K) ^ 2

theorem psi_nonneg (K ε v : ℝ) : 0 ≤ psi K ε v := by
  unfold psi; split_ifs <;> positivity

theorem measurable_psi (K ε : ℝ) : Measurable (psi K ε) := by
  classical
  unfold psi
  refine Measurable.add ?_ (Measurable.div_const ?_ _)
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const
  · exact Measurable.ite (measurableSet_le measurable_id measurable_const) (measurable_id.pow_const 2)
      measurable_const

open Classical in
theorem bad_le {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsFiniteMeasure μ]
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg : Measurable g) (C δ α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ) :
    ENNReal.ofReal (PrescAnalytics.KNN.blkBad μ g C δ α ε x j) ≤
      ∫⁻ q, ENNReal.ofReal (psi (PrescAnalytics.KNN.blkK C δ α j) ε (g q.2)) *
        wt (PrescAnalytics.KNN.blkRad μ C δ α ε x j) (PrescAnalytics.KNN.blkT μ C δ α ε x j)
          (PrescAnalytics.KNN.blk α (j + 1)) (dist x q.1) ∂μ := by
  set R := PrescAnalytics.KNN.blkRad μ C δ α ε x j
  set T := PrescAnalytics.KNN.blkT μ C δ α ε x j
  set K : ℝ := (PrescAnalytics.KNN.blkK C δ α j : ℝ)
  set n' := PrescAnalytics.KNN.blk α (j + 1)
  have hD : Measurable (fun q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => dist x q.1) :=
    measurable_const.dist measurable_fst
  have hψ : Measurable (fun q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) => psi K ε (g q.2)) :=
    (measurable_psi K ε).comp (hg.comp measurable_snd)
  have hmeas : ∀ i, Measurable (fun q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
      if PrescAnalytics.KNN.InLex R T (dist x q.1) i then psi K ε (g q.2) else 0) := by
    intro i
    refine Measurable.ite ?_ hψ measurable_const
    have : {q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) |
        PrescAnalytics.KNN.InLex R T (dist x q.1) i} =
        {q | dist x q.1 < R} ∪ ({q | dist x q.1 = R} ∩ {_q | i < T}) := by
      ext q; simp [PrescAnalytics.KNN.InLex]
    rw [this]
    exact (measurableSet_lt hD measurable_const).union
      ((measurableSet_eq_fun hD measurable_const).inter (MeasurableSet.const _))
  have hbad : PrescAnalytics.KNN.blkBad μ g C δ α ε x j = ∑ i ∈ Finset.range n',
      ∫ q, (if PrescAnalytics.KNN.InLex R T (dist x q.1) i then psi K ε (g q.2) else 0) ∂μ := rfl
  rw [hbad]
  have hnn : ∀ i q, 0 ≤ (if PrescAnalytics.KNN.InLex R T (dist x (q : EuclideanSpace ℝ (Fin dx) ×
      EuclideanSpace ℝ (Fin dy)).1) i then psi K ε (g q.2) else 0) := by
    intro i q; split_ifs; exact psi_nonneg _ _ _; exact le_rfl
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (hnn i))]
  calc ∑ i ∈ Finset.range n', ENNReal.ofReal (∫ q, (if PrescAnalytics.KNN.InLex R T (dist x q.1) i
          then psi K ε (g q.2) else 0) ∂μ)
      ≤ ∑ i ∈ Finset.range n', ∫⁻ q, ENNReal.ofReal (if PrescAnalytics.KNN.InLex R T (dist x q.1) i
          then psi K ε (g q.2) else 0) ∂μ := by
        gcongr with i hi
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (hnn i))
          (hmeas i).aestronglyMeasurable]
        exact ENNReal.ofReal_toReal_le
    _ = ∫⁻ q, ∑ i ∈ Finset.range n', ENNReal.ofReal (if PrescAnalytics.KNN.InLex R T (dist x q.1) i
          then psi K ε (g q.2) else 0) ∂μ := by
        rw [lintegral_finsetSum]
        intro i _; exact ENNReal.measurable_ofReal.comp (hmeas i)
    _ ≤ _ := lintegral_mono fun q => count_le R T n' (dist x q.1) _

theorem measurable_wt {β : Type*} [MeasurableSpace β] (R D : β → ℝ) (T : β → ℕ) (n' : ℕ)
    (hR : Measurable R) (hD : Measurable D) (hT : Measurable T) :
    Measurable (fun y => wt (R y) (T y) n' (D y)) := by
  classical
  unfold wt
  exact Measurable.ite (measurableSet_lt hD hR) measurable_const
    (Measurable.ite (measurableSet_eq_fun hD hR) (measurable_from_nat.comp hT) measurable_const)

theorem int_bound {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (F : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) → ℝ≥0∞) (hF : Measurable F)
    (r : EuclideanSpace ℝ (Fin dx) → ℝ) (t : EuclideanSpace ℝ (Fin dx) → ℕ)
    (hr : Measurable r) (ht : Measurable t) (n' : ℕ) (Gb : ℝ≥0∞)
    (hG : ∀ z, ∫⁻ x, wt (r x) (t x) n' (dist x z) ∂(μ.map Prod.fst) ≤ Gb) :
    Measurable (fun x => ∫⁻ q, F q * wt (r x) (t x) n' (dist x q.1) ∂μ) ∧
    ∫⁻ x, (∫⁻ q, F q * wt (r x) (t x) n' (dist x q.1) ∂μ) ∂(μ.map Prod.fst)
      ≤ (∫⁻ q, F q ∂μ) * Gb := by
  have hJ : Measurable (fun xq : EuclideanSpace ℝ (Fin dx) ×
      (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)) =>
      F xq.2 * wt (r xq.1) (t xq.1) n' (dist xq.1 xq.2.1)) :=
    (hF.comp measurable_snd).mul (measurable_wt _ _ _ n' (hr.comp measurable_fst)
      (measurable_fst.dist (measurable_fst.comp measurable_snd)) (ht.comp measurable_fst))
  refine ⟨hJ.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap hJ.aemeasurable]
  calc ∫⁻ q, ∫⁻ x, F q * wt (r x) (t x) n' (dist x q.1) ∂(μ.map Prod.fst) ∂μ
      = ∫⁻ q, F q * ∫⁻ x, wt (r x) (t x) n' (dist x q.1) ∂(μ.map Prod.fst) ∂μ := by
        congr 1; funext q
        rw [lintegral_const_mul]
        exact measurable_wt _ _ _ n' hr (measurable_id.dist measurable_const) ht
    _ ≤ ∫⁻ q, F q * Gb ∂μ := lintegral_mono fun q => mul_le_mul_right (hG q.1) _
    _ = (∫⁻ q, F q ∂μ) * Gb := lintegral_mul_const _ hF

theorem sum_psi (Kf : ℕ → ℕ) (ε A c : ℝ) (hε : 0 < ε) (hA : 0 ≤ A) (hc : 0 < c) (j0 : ℕ)
    (hK : ∀ j, 1 ≤ (Kf (j + j0) : ℝ))
    (hgeo : ∀ v : ℝ, 0 < v →
      (∑' j, ENNReal.ofReal (if (Kf j : ℝ) < v then (Kf j : ℝ) else 0)) ≤ ENNReal.ofReal (c * v) ∧
      (∑' j, ENNReal.ofReal (if v ≤ (Kf j : ℝ) then 1 / (Kf j : ℝ) else 0)) ≤ ENNReal.ofReal (c / v))
    (v : ℝ) (hv : 0 ≤ v) :
    ∑' j, ENNReal.ofReal (A * Kf (j + j0)) * ENNReal.ofReal (psi (Kf (j + j0)) ε v)
      ≤ ENNReal.ofReal (A * c * (1 + 1 / ε ^ 2) * v) := by
  classical
  rcases hv.lt_or_eq with hv | hv
  · have hterm : ∀ j, ENNReal.ofReal (A * Kf (j + j0)) * ENNReal.ofReal (psi (Kf (j + j0)) ε v)
        ≤ ENNReal.ofReal A * ENNReal.ofReal (if (Kf (j + j0) : ℝ) < v then (Kf (j + j0) : ℝ) else 0)
          + ENNReal.ofReal (A * v ^ 2 / ε ^ 2) *
            ENNReal.ofReal (if v ≤ (Kf (j + j0) : ℝ) then 1 / (Kf (j + j0) : ℝ) else 0) := by
      intro j
      have hK0 : (0 : ℝ) < Kf (j + j0) := lt_of_lt_of_le one_pos (hK j)
      have hid : A * Kf (j + j0) * psi (Kf (j + j0)) ε v =
          A * (if (Kf (j + j0) : ℝ) < v then (Kf (j + j0) : ℝ) else 0)
            + (A * v ^ 2 / ε ^ 2) * (if v ≤ (Kf (j + j0) : ℝ) then 1 / (Kf (j + j0) : ℝ) else 0) := by
        unfold psi
        split_ifs with h1 h2 h2
        · exact absurd h2 (not_le.2 h1)
        · ring
        · field_simp; ring
        · exact absurd (le_of_not_gt h1) h2
      rw [← ENNReal.ofReal_mul (by positivity), hid, ← ENNReal.ofReal_mul hA,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_add_le
    calc _ ≤ ∑' j, (ENNReal.ofReal A * ENNReal.ofReal (if (Kf (j + j0) : ℝ) < v then (Kf (j + j0) : ℝ) else 0)
          + ENNReal.ofReal (A * v ^ 2 / ε ^ 2) *
            ENNReal.ofReal (if v ≤ (Kf (j + j0) : ℝ) then 1 / (Kf (j + j0) : ℝ) else 0)) :=
          ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal A * ∑' j, ENNReal.ofReal (if (Kf (j + j0) : ℝ) < v then (Kf (j + j0) : ℝ) else 0)
          + ENNReal.ofReal (A * v ^ 2 / ε ^ 2) *
            ∑' j, ENNReal.ofReal (if v ≤ (Kf (j + j0) : ℝ) then 1 / (Kf (j + j0) : ℝ) else 0) := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal A * ENNReal.ofReal (c * v) + ENNReal.ofReal (A * v ^ 2 / ε ^ 2) *
            ENNReal.ofReal (c / v) := by
          gcongr
          · exact (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective j0)
              (fun j => ENNReal.ofReal (if (Kf j : ℝ) < v then (Kf j : ℝ) else 0))).trans (hgeo v hv).1
          · exact (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective j0)
              (fun j => ENNReal.ofReal (if v ≤ (Kf j : ℝ) then 1 / (Kf j : ℝ) else 0))).trans (hgeo v hv).2
      _ = ENNReal.ofReal (A * c * (1 + 1 / ε ^ 2) * v) := by
          rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; field_simp
  · subst hv
    have : ∀ j, ENNReal.ofReal (A * Kf (j + j0)) * ENNReal.ofReal (psi (Kf (j + j0)) ε 0) = 0 := by
      intro j
      have hK0 : (0 : ℝ) < Kf (j + j0) := lt_of_lt_of_le one_pos (hK j)
      have : psi (Kf (j + j0)) ε 0 = 0 := by
        unfold psi; rw [if_neg (not_lt.2 hK0.le), if_pos hK0.le]; simp
      rw [this, ENNReal.ofReal_zero, mul_zero]
    simp [this]

open Classical in
theorem bad_nonneg {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy)))
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (C δ α ε : ℝ)
    (x : EuclideanSpace ℝ (Fin dx)) (j : ℕ) :
    0 ≤ PrescAnalytics.KNN.blkBad μ g C δ α ε x j := by
  have hbad : PrescAnalytics.KNN.blkBad μ g C δ α ε x j = ∑ i ∈ Finset.range (PrescAnalytics.KNN.blk α (j + 1)),
      ∫ q, (if PrescAnalytics.KNN.InLex (PrescAnalytics.KNN.blkRad μ C δ α ε x j)
        (PrescAnalytics.KNN.blkT μ C δ α ε x j) (dist x q.1) i
        then psi (PrescAnalytics.KNN.blkK C δ α j) ε (g q.2) else 0) ∂μ := rfl
  rw [hbad]
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun q => by
    split_ifs; exact psi_nonneg _ _ _; exact le_rfl

theorem per_j {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg : Measurable g) (C δ α ε : ℝ) (hα : 0 < α) (hε : 0 < ε)
    (γ : ℕ) (hγ : ∀ (ν : Measure (EuclideanSpace ℝ (Fin dx))) (r : EuclideanSpace ℝ (Fin dx) → ℝ)
      (p : ENNReal), (∀ x, ν (Metric.ball x (r x)) ≤ p) →
      ∀ z, ν {x | x ≠ z ∧ dist x z ≤ r x} ≤ γ * p)
    (j : ℕ) (hp0 : 0 < PrescAnalytics.KNN.blkMass C δ α ε j)
    (hp1 : PrescAnalytics.KNN.blkMass C δ α ε j < 1)
    (hK : 1 ≤ (PrescAnalytics.KNN.blkK C δ α j : ℝ)) (hn1 : 1 ≤ PrescAnalytics.KNN.blk α j)
    (h2α : (PrescAnalytics.KNN.blk α (j + 1) : ℝ) ≤ 2 * α * PrescAnalytics.KNN.blk α j)
    (hmono : PrescAnalytics.KNN.blk α j ≤ PrescAnalytics.KNN.blk α (j + 1)) :
    Measurable (fun x => ∫⁻ q, ENNReal.ofReal (psi (PrescAnalytics.KNN.blkK C δ α j) ε (g q.2)) *
        wt (PrescAnalytics.KNN.blkRad μ C δ α ε x j) (PrescAnalytics.KNN.blkT μ C δ α ε x j)
          (PrescAnalytics.KNN.blk α (j + 1)) (dist x q.1) ∂μ) ∧
    ∫⁻ x, (∫⁻ q, ENNReal.ofReal (psi (PrescAnalytics.KNN.blkK C δ α j) ε (g q.2)) *
        wt (PrescAnalytics.KNN.blkRad μ C δ α ε x j) (PrescAnalytics.KNN.blkT μ C δ α ε x j)
          (PrescAnalytics.KNN.blk α (j + 1)) (dist x q.1) ∂μ) ∂(μ.map Prod.fst)
      ≤ (∫⁻ q, ENNReal.ofReal (psi (PrescAnalytics.KNN.blkK C δ α j) ε (g q.2)) ∂μ) *
        ENNReal.ofReal ((2 * α * (1 + ε) + (1 + ε) + 1 + 4 * α * γ * (1 + ε)) *
          (PrescAnalytics.KNN.blkK C δ α j : ℝ)) := by
  have : IsProbabilityMeasure (μ.map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  set ν := μ.map Prod.fst
  set p := PrescAnalytics.KNN.blkMass C δ α ε j
  set K : ℝ := (PrescAnalytics.KNN.blkK C δ α j : ℝ)
  set nj := PrescAnalytics.KNN.blk α j
  set n' := PrescAnalytics.KNN.blk α (j + 1)
  have hprops := fun x => PrescAnalytics.KNN.qRad_tIdx_props ν x p hp0 hp1
  have hmeasr := PrescAnalytics.KNN.qRad_tIdx_measurable ν p hp0 hp1
  have hnp : (nj : ℝ) * p = (1 + ε) * K := by
    have : (1 : ℝ) ≤ nj := by exact_mod_cast hn1
    have h0 : (nj : ℝ) ≠ 0 := by positivity
    show (nj : ℝ) * ((1 + ε) * K / nj) = (1 + ε) * K
    field_simp
  refine int_bound μ _ ((ENNReal.measurable_ofReal.comp ((measurable_psi _ ε).comp
    (hg.comp measurable_snd)))) (fun x => PrescAnalytics.KNN.qRad ν x p)
    (fun x => PrescAnalytics.KNN.tIdx ν x p nj) hmeasr.1 (hmeasr.2 nj) n' _ ?_
  intro z
  refine (inner_bound ν (fun x => PrescAnalytics.KNN.qRad ν x p)
    (fun x => PrescAnalytics.KNN.tIdx ν x p nj) n' (ENNReal.ofReal p)
    (ENNReal.ofReal ((nj : ℝ) * p + 1)) γ (hγ ν _ _ fun x => (hprops x).2.2.1)
    (fun x => (hprops x).2.2.1) (fun x => (hprops x).1)
    (fun x => ((hprops x).2.2.2.2 nj).1.trans hmono) ?_ z).trans ?_
  · intro z hz
    have h := ((hprops z).2.2.2.2 nj).2.2
    rw [hz, Metric.ball_zero, Metric.sphere_zero, measure_empty, ENNReal.toReal_zero, mul_zero,
      zero_add] at h
    rw [← ENNReal.ofReal_toReal (measure_ne_top ν {z}), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h
  · have e1 : (n' : ℝ≥0∞) * ENNReal.ofReal p = ENNReal.ofReal (n' * p) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    have e2 : 2 * (n' : ℝ≥0∞) * ((γ : ℝ≥0∞) * ENNReal.ofReal p) = ENNReal.ofReal (2 * n' * (γ * p)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity)]
      simp [ENNReal.ofReal_natCast]
    rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : (n' : ℝ) * p ≤ 2 * α * ((1 + ε) * K) := by
      rw [← hnp]; have := mul_le_mul_of_nonneg_right h2α hp0.le; linarith
    have hγ0 : (0 : ℝ) ≤ γ := Nat.cast_nonneg _
    have h2 : 2 * (n' : ℝ) * (γ * p) ≤ 4 * α * γ * (1 + ε) * K := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * γ)
      nlinarith
    nlinarith

end PrescAnalytics.KNN.Aux_blkBad

open PrescAnalytics.KNN PrescAnalytics.KNN.Aux_blkBad

theorem solution {dx dy : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy))) [IsProbabilityMeasure μ]
    (C δ α ε : ℝ) (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hα : 1 < α) (hε : 0 < ε)
    (g : EuclideanSpace ℝ (Fin dy) → ℝ) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hg_int : Integrable (fun p => g p.2) μ) :
    ∀ᵐ x ∂(μ.map Prod.fst), Summable (fun j => blkBad μ g C δ α ε x j) := by
  obtain ⟨hn1, hmono, -, h2α, -, hev, hmass, c, hc, hgeo⟩ := blk_asymptotics C δ α ε hC hδ0 hδ1 hα hε
  obtain ⟨γ, hγ⟩ := nn_covering_lemma dx
  obtain ⟨j0, hj0⟩ := eventually_atTop.1 (hev.and ((tendsto_order.1 hmass).2 1 one_pos))
  set A : ℝ := 2 * α * (1 + ε) + (1 + ε) + 1 + 4 * α * γ * (1 + ε) with hA
  have hA0 : 0 ≤ A := by positivity
  have hK1 : ∀ j, 1 ≤ (blkK C δ α (j + j0) : ℝ) := by
    intro j
    have h := (hj0 (j + j0) (Nat.le_add_left _ _)).1.2.2.1
    have hpos : (0 : ℝ) < blkK C δ α (j + j0) := by
      by_contra hn; push Not at hn; nlinarith
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hpos.ne')
  have hp0 : ∀ j, 0 < blkMass C δ α ε (j + j0) := by
    intro j
    have : (1 : ℝ) ≤ blk α (j + j0) := by exact_mod_cast hn1 _
    unfold blkMass; have := hK1 j; positivity
  have hp1 : ∀ j, blkMass C δ α ε (j + j0) < 1 := fun j => (hj0 (j + j0) (Nat.le_add_left _ _)).2
  set B : ℕ → EuclideanSpace ℝ (Fin dx) → ℝ≥0∞ := fun j x =>
    ∫⁻ q, ENNReal.ofReal (psi (blkK C δ α (j + j0)) ε (g q.2)) *
        wt (blkRad μ C δ α ε x (j + j0)) (blkT μ C δ α ε x (j + j0))
          (blk α (j + j0 + 1)) (dist x q.1) ∂μ with hB
  have hBj := fun j => per_j μ g hg_meas C δ α ε (by linarith) hε γ hγ (j + j0) (hp0 j) (hp1 j)
    (hK1 j) (hn1 _) (h2α _) (hmono (Nat.le_succ _))
  have hBm : ∀ j, Measurable (B j) := fun j => (hBj j).1
  have hFm : ∀ j, Measurable (fun q : EuclideanSpace ℝ (Fin dx) × EuclideanSpace ℝ (Fin dy) =>
      ENNReal.ofReal (psi (blkK C δ α (j + j0)) ε (g q.2))) := fun j =>
    ENNReal.measurable_ofReal.comp ((measurable_psi _ ε).comp (hg_meas.comp measurable_snd))
  have hint : ∫⁻ x, ∑' j, B j x ∂(μ.map Prod.fst) ≠ ∞ := by
    rw [lintegral_tsum fun j => (hBm j).aemeasurable]
    refine ne_of_lt (lt_of_le_of_lt ?_ ((hg_int.const_mul (A * c * (1 + 1 / ε ^ 2))).lintegral_lt_top))
    calc ∑' j, ∫⁻ x, B j x ∂(μ.map Prod.fst)
        ≤ ∑' j, (∫⁻ q, ENNReal.ofReal (psi (blkK C δ α (j + j0)) ε (g q.2)) ∂μ) *
            ENNReal.ofReal (A * (blkK C δ α (j + j0) : ℝ)) := ENNReal.tsum_le_tsum fun j => (hBj j).2
      _ = ∑' j, ∫⁻ q, ENNReal.ofReal (A * (blkK C δ α (j + j0) : ℝ)) *
            ENNReal.ofReal (psi (blkK C δ α (j + j0)) ε (g q.2)) ∂μ := by
          congr 1; funext j; rw [lintegral_const_mul _ (hFm j), mul_comm]
      _ = ∫⁻ q, ∑' j, ENNReal.ofReal (A * (blkK C δ α (j + j0) : ℝ)) *
            ENNReal.ofReal (psi (blkK C δ α (j + j0)) ε (g q.2)) ∂μ := by
          exact (lintegral_tsum fun j => ((hFm j).const_mul _).aemeasurable).symm
      _ ≤ ∫⁻ q, ENNReal.ofReal (A * c * (1 + 1 / ε ^ 2) * g q.2) ∂μ :=
          lintegral_mono fun q => sum_psi (blkK C δ α) ε A c hε hA0 hc j0 hK1 hgeo (g q.2) (hg_nn _)
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hBm) hint] with x hx
  have hle : ∑' j, ENNReal.ofReal (blkBad μ g C δ α ε x (j + j0)) ≤ ∑' j, B j x :=
    ENNReal.tsum_le_tsum fun j => bad_le μ g hg_meas C δ α ε x (j + j0)
  have hs := ENNReal.summable_toReal (ne_top_of_le_ne_top hx.ne hle)
  simp only [ENNReal.toReal_ofReal (bad_nonneg μ g C δ α ε x _)] at hs
  exact (summable_nat_add_iff j0).1 hs
