-- Prove2me | Definitions.hex_63.hex_66.Def_SparseIncidenceHom_Lanzinger_Rounding4
-- name    : SparseIncidenceHom_Lanzinger_Rounding4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:06:31.353403+00:00
-- url     : https://prove2.me/theorems/63660ef9-9aaf-49dc-9be6-56127de1895d
-- title:
--   Lanzinger formalization: threshold averaging and the independence bound
-- statement:
--   Files RoundingAveraging and RoundingIndependence: layer-cake averaging over random thresholds and the independence-number branch of the rounding cost bound, with factor $8+4\ln\alpha(J[\mathrm{supp}\,x])$.
--
--   **Formalization Note** Supporting library module (definitions together with proofs).
-- source:
--   M. Lanzinger, Lean formalization accompanying *FPT iff PTIME for Homomorphism Problems on Sparse-Incidence and Bounded-Independence Patterns* (STOC 2027 submission #662), CC0 repository https://github.com/lnz/sparse-incidence-homomorphisms (commit eaaead47), file(s) Paper/{RoundingAveraging, RoundingIndependence}.lean; ported to Mathlib 0df444a. Paper: Section 3 (pp. 9-14), Theorem 1.1; rounding follows Korchemna-Lokshtanov-Saurabh-Surianarayanan-Xue 2024, arXiv:2409.20172, Theorem 5.6.

import Definitions.hex_d3.hex_7f.Def_SparseIncidenceHom_Lanzinger_Rounding2
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

-- ===== from Paper/RoundingAveraging.lean =====
section

noncomputable section
open scoped BigOperators
open MeasureTheory Set

namespace Paper.Hypergraph

def levelMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

instance : IsProbabilityMeasure levelMeasure := by
  constructor
  simp [levelMeasure]

/-- The integration step following Observation 4.6 for a bounded multiplier. -/
theorem integral_le_one_add_two_log {f : ℝ → ℝ} {M : ℝ}
    (hf : Measurable f) (hn : ∀ r, 0 ≤ f r) (hM : 1 ≤ M)
    (hb : ∀ r, f r ≤ M)
    (htail : ∀ t, 1 ≤ t → levelMeasure.real {r | t ≤ f r} ≤ 2 / t) :
    ∫ r, f r ∂levelMeasure ≤ 1 + 2 * Real.log M := by
  have hi : Integrable f levelMeasure :=
    (integrable_const M).mono' hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r => by simpa [Real.norm_eq_abs, abs_of_nonneg (hn r)] using hb r)
  let g : ℝ → ℝ := fun t => levelMeasure.real {r | t ≤ f r}
  have hganti : Antitone g := by
    intro a b hab
    exact measureReal_mono (fun r hr => hab.trans hr)
  have hgn : ∀ t, 0 ≤ g t := fun _ => ENNReal.toReal_nonneg
  have hgb : ∀ t, g t ≤ 1 := fun _ => measureReal_le_one
  have hgi (a b : ℝ) : IntervalIntegrable g volume a b := by
    have h : IntegrableOn g (uIcc a b) volume :=
      (integrableOn_const (C := (1 : ℝ)) isCompact_uIcc.measure_ne_top).mono' hganti.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs, abs_of_nonneg (hgn t)] using hgb t)
    exact h.intervalIntegrable
  rw [hi.integral_eq_integral_Ioc_meas_le
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hb)]
  change (∫ t in Ioc 0 M, g t) ≤ _
  rw [← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ M),
    ← intervalIntegral.integral_add_adjacent_intervals (hgi 0 1) (hgi 1 M)]
  have hfirst : (∫ t in (0 : ℝ)..1, g t) ≤ 1 := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num) (hgi 0 1) intervalIntegrable_const
          (fun t ht => hgb t)
      _ = 1 := by simp
  have hinv : IntervalIntegrable (fun t : ℝ => 2 / t) volume 1 M := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.div continuousOn_id
    intro t ht
    rw [uIcc_of_le hM] at ht
    change t ≠ 0
    linarith [ht.1]
  have hlast : (∫ t in (1 : ℝ)..M, g t) ≤ 2 * Real.log M := by
    calc
      _ ≤ ∫ t in (1 : ℝ)..M, 2 / t :=
        intervalIntegral.integral_mono_on hM (hgi 1 M) hinv (fun t ht => htail t ht.1)
      _ = 2 * Real.log M := by
        simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul,
          integral_inv_of_pos (by norm_num : (0 : ℝ) < 1) (by linarith : 0 < M), inv_one, mul_one]
  exact add_le_add hfirst hlast

def vertexMultiplier (x d : ℕ → ℝ) (v : ℕ) : ℝ → ℝ :=
  (Icc (d v - x v) (d v)).indicator (fun _ => 1 / x v)

def intervalMultiplier (V : Finset ℕ) (hne : V.Nonempty) (x d : ℕ → ℝ) (r : ℝ) : ℝ :=
  V.sup' hne (fun v => vertexMultiplier x d v r)

theorem vertexMultiplier_measurable (x d : ℕ → ℝ) (v : ℕ) :
    Measurable (vertexMultiplier x d v) := measurable_const.indicator measurableSet_Icc

theorem intervalMultiplier_measurable (V : Finset ℕ) (hne : V.Nonempty) (x d : ℕ → ℝ) :
    Measurable (intervalMultiplier V hne x d) := by
  convert Finset.measurable_sup' hne (fun v _ => vertexMultiplier_measurable x d v) using 1
  funext r
  simp [intervalMultiplier, Finset.sup'_apply]

theorem vertexMultiplier_nonneg {x d : ℕ → ℝ} {v : ℕ} (hx : 0 ≤ x v) (r : ℝ) :
    0 ≤ vertexMultiplier x d v r := by
  exact Set.indicator_nonneg (fun _ _ => div_nonneg zero_le_one hx) r

theorem intervalMultiplier_nonneg {V : Finset ℕ} (hne : V.Nonempty) {x d : ℕ → ℝ}
    (hx : ∀ v ∈ V, 0 ≤ x v) (r : ℝ) : 0 ≤ intervalMultiplier V hne x d r := by
  obtain ⟨v, hv⟩ := hne
  unfold intervalMultiplier
  exact (vertexMultiplier_nonneg (d := d) (hx v hv) r).trans
    (Finset.le_sup' (fun w => vertexMultiplier x d w r) hv)

theorem intervalMultiplier_le {V : Finset ℕ} (hne : V.Nonempty) {x d : ℕ → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hx : ∀ v ∈ V, x v = 0 ∨ ε ≤ x v) (r : ℝ) :
    intervalMultiplier V hne x d r ≤ 1 / ε := by
  apply Finset.sup'_le
  intro v hv
  rcases hx v hv with h0 | hpos
  · simp [vertexMultiplier, h0]
    positivity
  · by_cases hr : r ∈ Icc (d v - x v) (d v)
    · simpa [vertexMultiplier, hr] using one_div_le_one_div_of_le hε hpos
    · simp [vertexMultiplier, hr, le_of_lt hε]

theorem levelMeasure_Icc_le (a b : ℝ) : levelMeasure.real (Icc a b) ≤ max (b - a) 0 := by
  calc
    _ = volume.real (Icc a b ∩ Ioo 0 1) := measureReal_restrict_apply measurableSet_Icc
    _ ≤ volume.real (Icc a b) := measureReal_mono inter_subset_left isCompact_Icc.measure_ne_top
    _ = _ := Real.volume_real_Icc

/-- All intervals on one edge contain a common point, so their short members
lie in an interval of length at most twice their maximum length. -/
theorem intervalMultiplier_tail {V : Finset ℕ} (hne : V.Nonempty) {x d : ℕ → ℝ} {q : ℝ}
    (hq : ∀ v ∈ V, d v - x v ≤ q ∧ q ≤ d v) {t : ℝ} (ht : 0 < t) :
    levelMeasure.real {r | t ≤ intervalMultiplier V hne x d r} ≤ 2 / t := by
  have hsub : {r | t ≤ intervalMultiplier V hne x d r} ⊆ Icc (q - 1 / t) (q + 1 / t) := by
    intro r hr
    obtain ⟨v, hv, heq⟩ := Finset.exists_mem_eq_sup' hne (fun v => vertexMultiplier x d v r)
    change t ≤ V.sup' hne _ at hr
    rw [heq] at hr
    by_cases hrv : r ∈ Icc (d v - x v) (d v)
    swap
    · simp [vertexMultiplier, hrv] at hr
      linarith
    have hsmall : t ≤ 1 / x v := by simpa [vertexMultiplier, hrv] using hr
    have hxv : 0 < x v := one_div_pos.mp (ht.trans_le hsmall)
    have hxt : x v ≤ 1 / t := (le_div_iff₀ ht).2 (by
      have := (le_div_iff₀ hxv).1 hsmall
      nlinarith)
    have hqv := hq v hv
    exact ⟨by linarith [hrv.1, hrv.2], by linarith [hrv.1, hrv.2]⟩
  calc
    _ ≤ levelMeasure.real (Icc (q - 1 / t) (q + 1 / t)) := measureReal_mono hsub
    _ ≤ max ((q + 1 / t) - (q - 1 / t)) 0 := levelMeasure_Icc_le _ _
    _ = 2 / t := by
      have hn : 0 ≤ (q + 1 / t) - (q - 1 / t) := by linarith [one_div_pos.mpr ht]
      rw [max_eq_left hn]
      ring

theorem intervalMultiplier_integral_le {V : Finset ℕ} (hne : V.Nonempty) {x d : ℕ → ℝ}
    {ε q : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hx : ∀ v ∈ V, x v = 0 ∨ ε ≤ x v)
    (hq : ∀ v ∈ V, d v - x v ≤ q ∧ q ≤ d v) :
    ∫ r, intervalMultiplier V hne x d r ∂levelMeasure ≤ 1 + 2 * Real.log (1 / ε) := by
  apply integral_le_one_add_two_log (intervalMultiplier_measurable V hne x d)
    (intervalMultiplier_nonneg hne (fun v hv => by rcases hx v hv with h | h <;> linarith))
    ((le_div_iff₀ hε).2 (by simpa using hε1)) (intervalMultiplier_le hne hε hx)
  intro t ht
  exact intervalMultiplier_tail hne hq (by linarith)

/-- Select an interior level whose cover cost is at most its expectation. -/
theorem rounding_by_average (H : Hypergraph) {A B : Finset ℕ} {x d : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hB : B ⊆ H.vertices)
    (ha : ∀ v ∈ A, d v ≤ x v) (hb : ∀ v ∈ B, 1 ≤ d v)
    (hstep : ∀ u ∈ H.vertices, ∀ v ∈ H.vertices, H.primal.Adj u v → d v ≤ d u + x v)
    (m : ℕ → ℝ → ℝ) (hi : ∀ e ∈ H.edges, Integrable (m e) levelMeasure)
    (hc : ∀ r ∈ Ioo 0 1, H.Cover (indicator (H.levelSeparator x d r)) (fun e => m e r)) :
    ∃ S ⊆ H.vertices.filter (fun v => x v ≠ 0), H.IntegralSeparator A B S ∧
      H.setCoverCost S ≤ ∑ e ∈ H.edges, ∫ r, m e r ∂levelMeasure := by
  have hsum : Integrable (fun r => ∑ e ∈ H.edges, m e r) levelMeasure := integrable_finsetSum _ hi
  have hnull : levelMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := by simp [levelMeasure]
  obtain ⟨r, hr, hcost⟩ := exists_notMem_null_le_integral hsum hnull
  have hr' : r ∈ Ioo (0 : ℝ) 1 := by simpa using hr
  refine ⟨H.levelSeparator x d r, H.levelSeparator_subset_support x d r,
    H.levelSeparator_integral hA hB ha hb hstep hr', ?_⟩
  apply (H.coverCost_le (hc r hr')).trans
  rwa [integral_finsetSum _ hi] at hcost

/-- The minimum-demand bound from Section 4.1 with an explicit positive threshold. -/
theorem twoTerminal_minimum_weight_rounding (H : Hypergraph) {A B : Finset ℕ} {x : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hB : B ⊆ H.vertices) (hx : H.FractionalSeparator A B x)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsmall : ∀ v ∈ H.vertices, x v = 0 ∨ ε ≤ x v) :
    ∃ S ⊆ H.vertices.filter (fun v => x v ≠ 0), H.IntegralSeparator A B S ∧
      H.setCoverCost S ≤ (1 + 2 * Real.log (1 / ε)) * H.coverCost x := by
  obtain ⟨d, hd, ha, hb, hstep⟩ := H.twoTerminal_distance_labels hA hx
  obtain ⟨y, hy, _, hcost⟩ := H.coverCost_attained hx.1
  let m : ℕ → ℝ → ℝ := fun e r => if he : e ∈ H.edges then
    intervalMultiplier (H.edge e) (H.edge_nonempty e he) x d r * y e else 0
  have hmult_i (e : ℕ) (he : e ∈ H.edges) :
      Integrable (intervalMultiplier (H.edge e) (H.edge_nonempty e he) x d) levelMeasure := by
    apply (integrable_const (1 / ε)).mono'
      (intervalMultiplier_measurable _ _ _ _).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalMultiplier_nonneg _
      (fun v hv => (hx.1 v (H.edge_subset e he hv)).1) r)]
    exact intervalMultiplier_le _ hε (fun v hv => hsmall v (H.edge_subset e he hv)) r
  have hi : ∀ e ∈ H.edges, Integrable (m e) levelMeasure := by
    intro e he
    simpa [m, he] using (hmult_i e he).mul_const (y e)
  obtain ⟨S, hS, hsep, hbound⟩ := H.rounding_by_average hA hB ha hb hstep m hi (by
    intro r hr
    have hm0 : ∀ e ∈ H.edges, 0 ≤ m e r := by
      intro e he
      simp only [m, dif_pos he]
      exact mul_nonneg (intervalMultiplier_nonneg _
        (fun v hv => (hx.1 v (H.edge_subset e he hv)).1) r) (hy.1 e he)
    refine ⟨hm0, ?_⟩
    intro v hv
    by_cases hvS : v ∈ H.levelSeparator x d r
    swap
    · simp only [indicator, if_neg hvS]
      exact Finset.sum_nonneg (fun e he => hm0 e (Finset.mem_filter.mp he).1)
    have hvsel := (Finset.mem_filter.mp hvS).2
    have hxv : 0 < x v := lt_of_le_of_ne (hx.1 v hv).1 hvsel.1.symm
    have hmul : 1 ≤ (1 / x v) * ∑ e ∈ H.edges.filter (fun e => v ∈ H.edge e), y e := by
      have h := mul_le_mul_of_nonneg_left (hy.2 v hv) (by positivity : 0 ≤ 1 / x v)
      simpa [ne_of_gt hxv] using h
    simp only [indicator, if_pos hvS]
    apply hmul.trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨he, hve⟩ := Finset.mem_filter.mp he
    simp only [m, dif_pos he]
    apply mul_le_mul_of_nonneg_right _ (hy.1 e he)
    have h := Finset.le_sup' (fun w => vertexMultiplier x d w r) hve
    change 1 / x v ≤ (H.edge e).sup' _ (fun w => vertexMultiplier x d w r)
    have heq : vertexMultiplier x d v r = 1 / x v :=
      Set.indicator_of_mem (show r ∈ Icc (d v - x v) (d v) from hvsel.2) _
    rwa [heq] at h)
  refine ⟨S, hS, hsep, hbound.trans ?_⟩
  rw [hcost, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  obtain ⟨q, hq⟩ := H.edge_intervals_common_point hstep (fun v hv => (hx.1 v hv).1) he
  simp only [m, dif_pos he, integral_mul_const]
  exact mul_le_mul_of_nonneg_right (intervalMultiplier_integral_le _ hε hε1
    (fun v hv => hsmall v (H.edge_subset e he hv)) hq) (hy.1 e he)

end Paper.Hypergraph
end

-- ===== from Paper/RoundingIndependence.lean =====
section

noncomputable section
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

namespace Paper.Hypergraph

theorem independent_card_le (H : Hypergraph) {S : Finset ℕ}
    (hS : S ⊆ H.vertices) (hi : H.independent S) : S.card ≤ H.independenceNumber :=
  Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hS, hi⟩)

/-- The vertices of a shortest path split into two independent sets. -/
theorem shortest_path_support_card_le_twice_independence (H : Hypergraph)
    (Q R : Finset ℕ) {u v : ℕ} (hu : u ∈ (H.induce Q).vertices)
    (p : (H.induce Q).primal.Walk u v) (hp : p.length = (H.induce Q).primal.dist u v)
    {S : Finset ℕ} (hS : ∀ w ∈ S, w ∈ p.support) (hR : S ⊆ R) :
    S.card ≤ 2 * (H.induce R).independenceNumber := by
  let J := H.induce Q
  let c := fun w => J.primal.dist u w
  have hinj : ∀ a ∈ S, ∀ b ∈ S, c a = c b → a = b := by
    intro a ha b hb heq
    obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hS a ha)
    obtain ⟨j, hj, hjl⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp (hS b hb)
    have hdi := shortest_path_prefix_distance p hp hil
    have hdj := shortest_path_prefix_distance p hp hjl
    rw [hi] at hdi
    rw [hj] at hdj
    have hij : i = j := by change (H.induce Q).primal.dist u a = (H.induce Q).primal.dist u b at heq; omega
    exact hi.symm.trans ((congrArg p.getVert hij).trans hj)
  have hpart (k : ℕ) : (S.filter (fun w => c w % 2 = k)).card ≤ (H.induce R).independenceNumber := by
    apply (H.induce R).independent_card_le
    · intro w hw
      have hwS := (mem_filter.mp hw).1
      exact mem_inter.mpr ⟨(mem_inter.mp (J.walk_vertices p hu w (hS w hwS))).1, hR hwS⟩
    · intro a ha b hb hab
      obtain ⟨haS, hac⟩ := mem_filter.mp ha
      obtain ⟨hbS, hbc⟩ := mem_filter.mp hb
      have haJ := J.walk_vertices p hu a (hS a haS)
      have hbJ := J.walk_vertices p hu b (hS b hbS)
      have hadj : J.primal.Adj a b :=
        (H.primal_induce_adj Q (mem_inter.mp haJ).2 (mem_inter.mp hbJ).2).mpr
          (H.primal_induce_le R hab)
      have h₁ := hadj.reachable.dist_triangle_right u
      have h₂ := hadj.symm.reachable.dist_triangle_right u
      rw [J.primal.dist_eq_one_iff_adj.mpr hadj] at h₁
      rw [J.primal.dist_eq_one_iff_adj.mpr hadj.symm] at h₂
      have heq : c a = c b := by dsimp [c] at *; omega
      exact hab.ne (hinj a haS b hbS heq)
  have hcover : S = S.filter (fun w => c w % 2 = 0) ∪ S.filter (fun w => c w % 2 = 1) := by
    ext w
    simp only [mem_union, mem_filter]
    have := Nat.mod_lt (c w) (by decide : 0 < 2)
    by_cases hw : w ∈ S
    · simp only [hw, true_and, true_iff]
      omega
    · simp [hw]
  calc
    S.card ≤ (S.filter (fun w => c w % 2 = 0)).card + (S.filter (fun w => c w % 2 = 1)).card := by
      conv_lhs => rw [hcover]
      exact card_union_le _ _
    _ ≤ _ := by have h0 := hpart 0; have h1 := hpart 1; omega

def trimDemand (x : ℕ → ℝ) (ε : ℝ) (v : ℕ) : ℝ :=
  if ε ≤ x v then min (2 * x v) 1 else 0

theorem trimDemand_unit (H : Hypergraph) {x : ℕ → ℝ} (hx : H.UnitDemand x) (ε : ℝ) :
    H.UnitDemand (trimDemand x ε) := by
  intro v hv
  dsimp [trimDemand]
  split_ifs
  · exact ⟨le_min (by linarith [(hx v hv).1]) zero_le_one, min_le_right _ _⟩
  · norm_num

theorem trimDemand_support (H : Hypergraph) (x : ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    H.vertices.filter (fun v => trimDemand x ε v ≠ 0) ⊆ H.vertices.filter (fun v => x v ≠ 0) := by
  intro v hv
  obtain ⟨hv, hz⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨hv, ?_⟩
  intro h0
  simp [trimDemand, h0, not_le.mpr hε] at hz

theorem trimDemand_cost_le (H : Hypergraph) {x : ℕ → ℝ} (hx : H.UnitDemand x) (ε : ℝ) :
    H.coverCost (trimDemand x ε) ≤ 2 * H.coverCost x := by
  rw [← H.coverCost_smul x (by norm_num : (0 : ℝ) < 2)]
  apply H.coverCost_mono
  intro v hv
  change trimDemand x ε v ≤ 2 * x v
  dsimp [trimDemand]
  split_ifs
  · exact min_le_left _ _
  · linarith [(hx v hv).1]

/-- Removing small demands loses at most half the weight of a shortest path. -/
theorem trimDemand_fractionalSeparator (H : Hypergraph) {A B : Finset ℕ} {x : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hx : H.FractionalSeparator A B x) {ε : ℝ} (hε : 0 < ε)
    (hbudget : ε * (2 * (H.induce (H.vertices.filter (fun v => x v ≠ 0))).independenceNumber : ℝ) ≤ 1 / 2) :
    H.FractionalSeparator A B (trimDemand x ε) := by
  let z := trimDemand x ε
  have hz := H.trimDemand_unit hx.1 ε
  refine ⟨hz, ?_⟩
  intro u hu v hv
  apply le_csInf ⟨1, Set.mem_insert _ _⟩
  rintro t (rfl | ⟨p, hp, rfl⟩)
  · exact le_rfl
  let Q := p.support.toFinset
  let R := H.vertices.filter (fun v => x v ≠ 0)
  have huQ : u ∈ (H.induce Q).vertices := mem_inter.mpr
    ⟨hA hu, List.mem_toFinset.mpr p.start_mem_support⟩
  have hpQ := H.walk_reachable_induce p (fun w hw => List.mem_toFinset.mpr hw)
  obtain ⟨q, hq⟩ := hpQ.exists_walk_length_eq_dist
  let T := q.support.toFinset
  have hTV : T ⊆ H.vertices := fun w hw =>
    (mem_inter.mp ((H.induce Q).walk_vertices q huQ w (List.mem_toFinset.mp hw))).1
  have hTQ : T ⊆ Q := fun w hw =>
    (mem_inter.mp ((H.induce Q).walk_vertices q huQ w (List.mem_toFinset.mp hw))).2
  have hxs : 1 ≤ ∑ w ∈ T, x w := by
    have hdist := H.vertexDistance_le_walk (fun w hw => (hx.1 w hw).1) (hA hu)
      (q.mapLe (H.primal_induce_le Q))
    simpa only [SimpleGraph.Walk.support_mapLe_eq_support] using (hx.2 u hu v hv).trans hdist
  have hzs : 1 ≤ ∑ w ∈ T, z w := by
    by_cases hbig : ∃ w ∈ T, 1 ≤ z w
    · obtain ⟨w, hw, hwz⟩ := hbig
      exact hwz.trans (single_le_sum (fun w hw => (hz w (hTV hw)).1) hw)
    have hsmall : ∀ w ∈ T, z w < 1 := by
      intro w hw
      exact lt_of_not_ge (fun h => hbig ⟨w, hw, h⟩)
    have hcard : (T.filter (fun w => x w ≠ 0)).card ≤ 2 * (H.induce R).independenceNumber :=
      H.shortest_path_support_card_le_twice_independence Q R huQ q hq
        (fun w hw => List.mem_toFinset.mp (mem_filter.mp hw).1)
        (fun w hw => mem_filter.mpr ⟨hTV (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩)
    have hpoint : ∀ w ∈ T, x w ≤ z w / 2 + if x w ≠ 0 then ε else 0 := by
      intro w hw
      by_cases hx0 : x w = 0
      · simp only [hx0, ne_eq, not_true_eq_false, if_false, add_zero]
        exact div_nonneg (hz w (hTV hw)).1 (by norm_num)
      · simp only [hx0, ne_eq, not_false_eq_true, if_true]
        by_cases hlarge : ε ≤ x w
        · have hcap : 2 * x w < 1 := by
            have h := hsmall w hw
            change (if ε ≤ x w then min (2 * x w) 1 else 0) < 1 at h
            rw [if_pos hlarge] at h
            exact (min_lt_iff.mp h).resolve_right (lt_irrefl _)
          have heq : z w = 2 * x w := by simp [z, trimDemand, hlarge, min_eq_left hcap.le]
          rw [heq]
          linarith
        · have heq : z w = 0 := by simp [z, trimDemand, hlarge]
          rw [heq]
          linarith
    have hsum := sum_le_sum hpoint
    rw [sum_add_distrib, ← sum_div, ← sum_filter, sum_const, nsmul_eq_mul] at hsum
    have hc : ((T.filter (fun w => x w ≠ 0)).card : ℝ) ≤ 2 * (H.induce R).independenceNumber := by
      exact_mod_cast hcard
    have hb : ε * (2 * (H.induce R).independenceNumber : ℝ) ≤ 1 / 2 := hbudget
    nlinarith
  exact hzs.trans (sum_le_sum_of_subset_of_nonneg hTQ (fun w hw _ =>
    (hz w (H.walk_vertices p (hA hu) w (List.mem_toFinset.mp hw))).1))

/-- The independence-number branch of Theorem 4.1. -/
theorem twoTerminal_independence_rounding (H : Hypergraph) {A B : Finset ℕ} {x : ℕ → ℝ}
    (hA : A ⊆ H.vertices) (hB : B ⊆ H.vertices) (hx : H.FractionalSeparator A B x) :
    ∃ S ⊆ H.vertices.filter (fun v => x v ≠ 0), H.IntegralSeparator A B S ∧
      H.setCoverCost S ≤
        (8 + 4 * Real.log ((H.induce (H.vertices.filter (fun v => x v ≠ 0))).independenceNumber : ℝ)) *
          H.coverCost x := by
  let R := H.vertices.filter (fun v => x v ≠ 0)
  let α : ℝ := (H.induce R).independenceNumber
  by_cases hR : R.Nonempty
  swap
  · have hR0 := Finset.not_nonempty_iff_eq_empty.mp hR
    refine ⟨R, Subset.refl _, H.support_integralSeparator hA hx, ?_⟩
    have hempty : H.setCoverCost ∅ = 0 := H.coverCost_eq_zero_of_nonpos (fun v hv => by simp [indicator])
    rw [hR0, hempty]
    apply mul_nonneg _ (H.coverCost_nonneg x)
    have := log_nat_nonneg (H.induce R).independenceNumber
    change 0 ≤ 8 + 4 * Real.log α
    dsimp [α]
    linarith
  have hα1 : 1 ≤ α := by
    obtain ⟨v, hv⟩ := hR
    have hcard : ({v} : Finset ℕ).card ≤ (H.induce R).independenceNumber := by
      apply (H.induce R).independent_card_le
      · intro w hw
        have hwv := mem_singleton.mp hw
        subst w
        exact mem_inter.mpr ⟨(mem_filter.mp hv).1, hv⟩
      · intro a ha b hb
        have ha' := mem_singleton.mp ha
        have hb' := mem_singleton.mp hb
        subst a b
        exact fun h => h.ne rfl
    simpa [α] using (show (1 : ℝ) ≤ (H.induce R).independenceNumber by exact_mod_cast hcard)
  have hα : 0 < α := by linarith
  let ε : ℝ := 1 / (4 * α)
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (div_le_one (by positivity : 0 < 4 * α)).2 (by linarith)
  have hbudget : ε * (2 * (H.induce R).independenceNumber : ℝ) ≤ 1 / 2 := by
    change (1 / (4 * α)) * (2 * α) ≤ 1 / 2
    field_simp
    linarith
  have hz := H.trimDemand_fractionalSeparator hA hx hε hbudget
  have hsmall : ∀ v ∈ H.vertices, trimDemand x ε v = 0 ∨ ε ≤ trimDemand x ε v := by
    intro v hv
    dsimp [trimDemand]
    split_ifs with h
    · exact Or.inr (le_min (by linarith) hε1)
    · exact Or.inl rfl
  obtain ⟨S, hS, hsep, hcost⟩ := H.twoTerminal_minimum_weight_rounding hA hB hz hε hε1 hsmall
  refine ⟨S, hS.trans (H.trimDemand_support x hε), hsep, ?_⟩
  have hlog : Real.log (1 / ε) = Real.log 4 + Real.log α := by
    rw [show 1 / ε = 4 * α by simp [ε], Real.log_mul (by norm_num) (ne_of_gt hα)]
  have hlog4 : Real.log 4 < 3 / 2 := by
    have h := Real.log_two_lt_d9
    have heq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    linarith
  have hc : 0 ≤ 1 + 2 * Real.log (1 / ε) := by
    have h := Real.log_nonneg ((le_div_iff₀ hε).2 (by simpa using hε1))
    linarith
  calc
    H.setCoverCost S ≤ (1 + 2 * Real.log (1 / ε)) * (2 * H.coverCost x) :=
      hcost.trans (mul_le_mul_of_nonneg_left (H.trimDemand_cost_le hx.1 ε) hc)
    _ = ((1 + 2 * Real.log (1 / ε)) * 2) * H.coverCost x := by ring
    _ ≤ (8 + 4 * Real.log α) * H.coverCost x := by
      apply mul_le_mul_of_nonneg_right _ (H.coverCost_nonneg x)
      rw [hlog]
      linarith

end Paper.Hypergraph
end


