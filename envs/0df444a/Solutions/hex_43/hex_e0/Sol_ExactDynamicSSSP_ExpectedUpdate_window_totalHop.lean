-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.window_totalHop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:49:44.340513+00:00
-- url     : https://prove2.me/submissions/b5b6f0c3-7339-41d1-9c5c-39aa13bdf9fb

import Mathlib
import Definitions.hex_8b.hex_1e.Def_ExactDynamicSSSP_ExpectedUpdate_RandomModel
import Theorems.hex_21.hex_1b.Thm_ExactDynamicSSSP_ExpectedUpdate_lemma_6_5
import Theorems.hex_54.hex_b9.Thm_ExactDynamicSSSP_ExpectedUpdate_critical_radius
import Theorems.hex_9f.hex_37.Thm_ExactDynamicSSSP_ExpectedUpdate_simple_paths_first_moment

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GlueW

open ExactDynamicSSSP.ExpectedUpdate

variable {n : ℕ}

theorem walk_ne_nil {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : l ≠ [] := h.1.1

theorem walk_eq_cons {G : WDigraph n} {a b : Fin n} {l : List (Fin n)}
    (h : G.IsWalkFrom a b l) : ∃ t, l = a :: t := by
  cases l with
  | nil => exact absurd rfl (walk_ne_nil h)
  | cons c t =>
    have := h.2.1
    simp only [List.head?_cons, Option.some.injEq] at this
    exact ⟨t, by rw [this]⟩

theorem isWalkFrom_singleton (G : WDigraph n) (a b c : Fin n) :
    G.IsWalkFrom a b [c] ↔ a = c ∧ b = c := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_singleton,
    Option.some.injEq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨⟨by simp, List.isChain_singleton _⟩, rfl, rfl⟩

theorem isWalkFrom_cons_cons (G : WDigraph n) (a b c d : Fin n) (l : List (Fin n)) :
    G.IsWalkFrom a b (c :: d :: l) ↔ a = c ∧ G.Adj c d ∧ G.IsWalkFrom d b (d :: l) := by
  simp only [WDigraph.IsWalkFrom, WDigraph.IsWalk, List.head?_cons, List.getLast?_cons_cons,
    Option.some.injEq, List.isChain_cons_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h3.symm, h1, h2, h4⟩
  · rintro ⟨h3, h1, h2, h4⟩; exact ⟨⟨h1, h2⟩, h3.symm, h4⟩

theorem isWalkFrom_suffix (G : WDigraph n) {a b c : Fin n} (q : List (Fin n)) :
    ∀ (p : List (Fin n)), G.IsWalkFrom a b (p ++ c :: q) → G.IsWalkFrom c b (c :: q) := by
  intro p
  induction p generalizing a with
  | nil => intro h; exact ⟨h.1, rfl, h.2.2⟩
  | cons d p ih =>
    intro h
    cases p with
    | nil => exact ((isWalkFrom_cons_cons G a b d c q).1 h).2.2
    | cons e p =>
      have h' := ((isWalkFrom_cons_cons G a b d e (p ++ c :: q)).1 h).2.2
      exact ih h'

/-- Every walk can be shortcut to a simple walk that is not longer. -/
theorem exists_nodup_len (G : WDigraph n) (b : Fin n) :
    ∀ (l : List (Fin n)) (a : Fin n), G.IsWalkFrom a b l →
      ∃ l', G.IsWalkFrom a b l' ∧ l'.Nodup ∧ l'.length ≤ l.length := by
  intro l
  induction l with
  | nil => intro a h; exact absurd rfl (walk_ne_nil h)
  | cons c l ih =>
    intro a h
    cases l with
    | nil => exact ⟨[c], h, List.nodup_singleton c, le_rfl⟩
    | cons d l =>
      obtain ⟨rfl, hcd, hw⟩ := (isWalkFrom_cons_cons G a b c d l).1 h
      obtain ⟨r, hr, hrn, hrw⟩ := ih d hw
      by_cases hmem : a ∈ r
      · obtain ⟨p, q, rfl⟩ := List.append_of_mem hmem
        refine ⟨a :: q, isWalkFrom_suffix G q p hr, hrn.sublist (List.sublist_append_right p _), ?_⟩
        simp only [List.length_append, List.length_cons] at hrw ⊢
        omega
      · obtain ⟨t, rfl⟩ := walk_eq_cons hr
        refine ⟨a :: d :: t, (isWalkFrom_cons_cons G a b a d t).2 ⟨rfl, hcd, hr⟩,
          List.nodup_cons.2 ⟨hmem, hrn⟩, ?_⟩
        simp only [List.length_cons] at hrw ⊢
        omega

/-- A reachable vertex has a simple walk whose hop count is the unweighted distance. -/
theorem udist_walk (G : WDigraph n) (s x : Fin n) (h : G.Reach s x) :
    ∃ l, G.IsWalkFrom s x l ∧ l.Nodup ∧ WDigraph.hops l = G.udist s x := by
  classical
  have hne : ({k | ∃ l, G.IsWalkFrom s x l ∧ WDigraph.hops l = k} : Set ℕ).Nonempty := by
    obtain ⟨l, hl⟩ := h; exact ⟨_, l, hl, rfl⟩
  have hu : G.udist s x = sInf {k | ∃ l, G.IsWalkFrom s x l ∧ WDigraph.hops l = k} := by
    unfold WDigraph.udist; rw [if_pos h]
  obtain ⟨l, hl, hlk⟩ := Nat.sInf_mem hne
  obtain ⟨l', hl', hnd, hlen⟩ := exists_nodup_len G x l s hl
  refine ⟨l', hl', hnd, ?_⟩
  have h1 : sInf {k | ∃ l, G.IsWalkFrom s x l ∧ WDigraph.hops l = k} ≤ WDigraph.hops l' :=
    Nat.sInf_le ⟨l', hl', rfl⟩
  have h2 : WDigraph.hops l' ≤ WDigraph.hops l := by
    unfold WDigraph.hops; omega
  rw [hu]; omega

theorem udist_lt (G : WDigraph n) (s x : Fin n) : G.udist s x < n := by
  classical
  have hn : 0 < n := Fin.pos s
  by_cases h : G.Reach s x
  · obtain ⟨l, hl, hnd, hh⟩ := udist_walk G s x h
    have := hnd.length_le_card
    simp only [Fintype.card_fin] at this
    have hne := walk_ne_nil hl
    have : 0 < l.length := List.length_pos_iff.2 hne
    rw [← hh]; unfold WDigraph.hops; omega
  · unfold WDigraph.udist; rw [if_neg h]; exact hn

/-- The set of simple `k`-arc paths from `s`, as injective vertex sequences. -/
def pathSet (G : WDigraph n) (s : Fin n) (k : ℕ) : Finset (Fin (k + 1) → Fin n) :=
  Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧ f 0 = s ∧
    ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ))

theorem card_level_le (G : WDigraph n) (s : Fin n) (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter (fun x => G.udist s x = k)).card ≤ (pathSet G s k).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := fun f => f (Fin.last k)))
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hr : G.Reach s x := by
    by_contra h
    unfold WDigraph.udist at hx; rw [if_neg h] at hx; omega
  obtain ⟨l, hl, hnd, hh⟩ := udist_walk G s x hr
  have hlen : l.length = k + 1 := by
    have hne := walk_ne_nil hl
    have : 0 < l.length := List.length_pos_iff.2 hne
    unfold WDigraph.hops at hh; omega
  simp only [Finset.mem_image, pathSet, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun i => l[i.val]'(by omega), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    have := (List.Nodup.getElem_inj_iff hnd).1 hij
    exact Fin.ext this
  · have h0 := hl.2.1
    rw [List.head?_eq_getElem?] at h0
    simp only [Fin.val_zero]
    rw [List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  · intro i
    have hc := hl.1.2
    have := List.IsChain.getElem hc i.val (by omega)
    simpa using this
  · have h1 := hl.2.2
    rw [List.getLast?_eq_getElem?] at h1
    rw [List.getElem?_eq_getElem (by omega)] at h1
    have h1 := Option.some.inj h1
    simp only [Fin.val_last]
    convert h1 using 2
    omega

theorem sum_udist_le (G : WDigraph n) (s : Fin n) (r : ℕ) (hr : ∀ x, G.udist s x ≤ r) :
    ∑ x, G.udist s x ≤ ∑ k ∈ Finset.range (r + 1), k * (pathSet G s k).card := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (r + 1))
    (g := fun x => G.udist s x) (fun x _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hr x)))]
  refine Finset.sum_le_sum fun k _ => ?_
  calc ∑ x ∈ Finset.univ with G.udist s x = k, G.udist s x
      = ∑ x ∈ Finset.univ with G.udist s x = k, k := Finset.sum_congr rfl (fun x hx => by
          simp only [Finset.mem_filter] at hx; exact hx.2)
    _ = k * (Finset.univ.filter (fun x => G.udist s x = k)).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ k * (pathSet G s k).card := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · exact Nat.mul_le_mul_left _ (card_level_le G s k hk)

theorem sum_udist_le_sq (G : WDigraph n) (s : Fin n) : ∑ x, G.udist s x ≤ n * n := by
  calc ∑ x, G.udist s x ≤ ∑ _x : Fin n, n := Finset.sum_le_sum fun x _ => (udist_lt G s x).le
    _ = n * n := by simp

theorem sample_adj (g : Sample n) (x y : Fin n) : g.graph.Adj x y ↔ ((x, y) ∈ g.1 ∧ x ≠ y) := by
  unfold WDigraph.Adj Sample.graph
  dsimp only
  split_ifs with h <;> simp [h] <;> rfl

theorem pathSet_sample (g : Sample n) (s : Fin n) (k : ℕ) :
    pathSet g.graph s k = Finset.univ.filter (fun f : Fin (k + 1) → Fin n => Function.Injective f ∧
      f 0 = s ∧ ∀ i : Fin k, ((f i.castSucc, f i.succ) ∈ g.1 ∧ f i.castSucc ≠ f i.succ)) := by
  unfold pathSet
  refine Finset.filter_congr fun f _ => ?_
  simp only [sample_adj]

theorem measurable_pathSet_card (s : Fin n) (k : ℕ) :
    Measurable (fun g : Sample n => ((pathSet g.graph s k).card : ℝ≥0∞)) := by
  have : (fun g : Sample n => ((pathSet g.graph s k).card : ℝ≥0∞)) =
      (fun S : Finset (Fin n × Fin n) => ((Finset.univ.filter (fun f : Fin (k + 1) → Fin n =>
        Function.Injective f ∧ f 0 = s ∧ ∀ i : Fin k, ((f i.castSucc, f i.succ) ∈ S ∧
          f i.castSucc ≠ f i.succ))).card : ℝ≥0∞)) ∘ Prod.fst := by
    funext g; simp only [Function.comp, pathSet_sample]
  rw [this]
  exact (measurable_of_countable _).comp measurable_fst

end ExactDynamicSSSP.ExpectedUpdate.GlueW


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ExactDynamicSSSP.ExpectedUpdate.GlueW

open ExactDynamicSSSP.ExpectedUpdate

/-- `F_j` is bounded by the first-moment path count up to depth `r` plus `n²` times the
probability that some finite distance exceeds the threshold. -/
theorem totalUdist_le {C : ℝ} (hC : 0 < C) {n : ℕ} (s : Fin n) (j : ℕ) (hjN : j ≤ numPairs n)
    (θ : ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hE : gnm n C j {g | θ < (maxFinDist s g : ℝ)} ≤ ENNReal.ofReal ε) :
    totalUdist n C s j ≤ ENNReal.ofReal (∑ k ∈ Finset.range (⌊θ⌋₊ + 1), (k : ℝ) * ((j : ℝ) / n) ^ k +
      (n : ℝ) * n * ε) := by
  classical
  set μ := gnm n C j
  set E : Set (Sample n) := {g | θ < (maxFinDist s g : ℝ)}
  set r := ⌊θ⌋₊
  have hpt : ∀ g : Sample n, (((∑ x, udistFrom s g x : ℕ)) : ℝ≥0∞) ≤
      (∑ k ∈ Finset.range (r + 1), (k : ℝ≥0∞) * ((pathSet g.graph s k).card : ℝ≥0∞)) +
        ((n * n : ℕ) : ℝ≥0∞) * (toMeasurable μ E).indicator 1 g := by
    intro g
    by_cases hg : g ∈ E
    · have hin : g ∈ toMeasurable μ E := subset_toMeasurable μ E hg
      rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]
      refine le_trans ?_ le_add_self
      exact_mod_cast sum_udist_le_sq g.graph s
    · refine le_trans ?_ le_self_add
      have hr : ∀ x, g.graph.udist s x ≤ r := by
        intro x
        have h1 : udistFrom s g x ≤ maxFinDist s g :=
          Finset.le_sup (f := udistFrom s g) (Finset.mem_univ x)
        have h2 : (maxFinDist s g : ℝ) ≤ θ := by
          simp only [E, Set.mem_setOf_eq, not_lt] at hg; exact hg
        apply Nat.le_floor
        have : (udistFrom s g x : ℝ) ≤ maxFinDist s g := by exact_mod_cast h1
        exact le_trans this h2
      have := sum_udist_le g.graph s r hr
      calc (((∑ x, udistFrom s g x : ℕ)) : ℝ≥0∞)
          ≤ ((∑ k ∈ Finset.range (r + 1), k * (pathSet g.graph s k).card : ℕ) : ℝ≥0∞) := by
            exact_mod_cast this
        _ = _ := by push_cast; rfl
  have hmeas : Measurable (fun g : Sample n => ∑ k ∈ Finset.range (r + 1),
      (k : ℝ≥0∞) * ((pathSet g.graph s k).card : ℝ≥0∞)) :=
    Finset.measurable_sum _ (fun k _ => (measurable_pathSet_card s k).const_mul _)
  calc totalUdist n C s j
      ≤ ∫⁻ g, (∑ k ∈ Finset.range (r + 1), (k : ℝ≥0∞) * ((pathSet g.graph s k).card : ℝ≥0∞)) +
          ((n * n : ℕ) : ℝ≥0∞) * (toMeasurable μ E).indicator 1 g ∂μ := lintegral_mono hpt
    _ = (∑ k ∈ Finset.range (r + 1), (k : ℝ≥0∞) * ∫⁻ g, ((pathSet g.graph s k).card : ℝ≥0∞) ∂μ) +
          ((n * n : ℕ) : ℝ≥0∞) * μ E := by
        rw [lintegral_add_left hmeas, lintegral_finset_sum _ (fun k _ =>
          (measurable_pathSet_card s k).const_mul _)]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [lintegral_const_mul _ (measurable_pathSet_card s k)]
        · rw [lintegral_const_mul _ ((measurable_one.indicator
            (measurableSet_toMeasurable μ E))), lintegral_indicator_one
            (measurableSet_toMeasurable μ E), measure_toMeasurable]
    _ ≤ (∑ k ∈ Finset.range (r + 1), (k : ℝ≥0∞) * ENNReal.ofReal (((j : ℝ) / n) ^ k)) +
          ((n * n : ℕ) : ℝ≥0∞) * ENNReal.ofReal ε := by
        gcongr with k hk
        exact simple_paths_first_moment C hC s j k hjN
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (r + 1), (k : ℝ) * ((j : ℝ) / n) ^ k +
          (n : ℝ) * n * ε) := by
        rw [ENNReal.ofReal_add (Finset.sum_nonneg fun k _ => by positivity) (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
        congr 1
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        · rw [ENNReal.ofReal_mul (by positivity)]; push_cast
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end ExactDynamicSSSP.ExpectedUpdate.GlueW

namespace ExactDynamicSSSP.ExpectedUpdate.GlueW

theorem eventually_log_cube :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Real.log n ^ 3 ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
  have h := (isLittleO_log_rpow_atTop (r := (1 : ℝ) / 18) (by norm_num)).bound
    (c := 1) (by norm_num)
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (h.and (Filter.eventually_ge_atTop (1 : ℝ)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h2
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h1, h3⟩ := hN n hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg h3
  have hp0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 18) := Real.rpow_nonneg hn0 _
  rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg hp0, one_mul] at h1
  calc Real.log n ^ 3 ≤ ((n : ℝ) ^ ((1 : ℝ) / 18)) ^ 3 := pow_le_pow_left₀ hl0 h1 3
    _ = (n : ℝ) ^ ((1 : ℝ) / 6) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num

/-- The real-arithmetic core: the depth-`r` first-moment sum in the critical window. -/
theorem path_sum_bound {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 3 ≤ n) {j : ℕ}
    (hj : (j : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3)) :
    ∑ k ∈ Finset.range (⌊1 / (6 * (a + 1)) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n⌋₊ + 1),
        (k : ℝ) * ((j : ℝ) / n) ^ k ≤
      2 * ((n : ℝ) ^ ((1 : ℝ) / 6)) ^ 5 * Real.log n ^ 2 := by
  set δ : ℝ := 1 / (6 * (a + 1)) with hδ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (0 : ℝ) ≤ n := hnpos.le
  set v : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6) with hv
  set L : ℝ := Real.log n with hL
  have hL1 : 1 ≤ L := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : Real.exp 1 ≤ n := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this
  have hv1 : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hv0 : 0 < v := by linarith
  have hv2 : (n : ℝ) ^ ((1 : ℝ) / 3) = v ^ 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hv4 : (n : ℝ) ^ ((2 : ℝ) / 3) = v ^ 4 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hv6 : (n : ℝ) = v ^ 6 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hvL : v = Real.exp (L / 6) := by
    rw [hv, Real.rpow_def_of_pos hnpos, hL]; ring_nf
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; linarith
  have haδ : a * δ ≤ 1 / 6 := by
    rw [hδ]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  rw [hv2]
  set r := ⌊δ * v ^ 2 * L⌋₊ with hr
  have hrle : (r : ℝ) ≤ δ * v ^ 2 * L := Nat.floor_le (by positivity)
  set lam : ℝ := (j : ℝ) / n
  have hlam0 : 0 ≤ lam := by positivity
  set Λ : ℝ := max 1 lam
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hlamle : lam ≤ 1 + a / v ^ 2 := by
    rw [div_le_iff₀ hnpos]
    have : (1 + a / v ^ 2) * n = n + a * v ^ 4 := by
      rw [hv6]; field_simp
    rw [this, ← hv4]; exact hj
  have hΛle : Λ ≤ 1 + a / v ^ 2 := max_le (by have : 0 ≤ a / v ^ 2 := by positivity
                                              linarith) hlamle
  have hΛr : Λ ^ r ≤ v := by
    calc Λ ^ r ≤ (Real.exp (a / v ^ 2)) ^ r := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (a / v ^ 2); linarith
      _ = Real.exp (a / v ^ 2 * r) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (L / 6) := by
          apply Real.exp_le_exp.2
          calc a / v ^ 2 * r ≤ a / v ^ 2 * (δ * v ^ 2 * L) :=
                mul_le_mul_of_nonneg_left hrle (by positivity)
            _ = a * δ * L := by field_simp
            _ ≤ 1 / 6 * L := mul_le_mul_of_nonneg_right haδ (by linarith)
            _ = L / 6 := by ring
      _ = v := hvL.symm
  calc ∑ k ∈ Finset.range (r + 1), (k : ℝ) * lam ^ k
      ≤ ∑ k ∈ Finset.range (r + 1), (r : ℝ) * v := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkr : k ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have h1 : lam ^ k ≤ Λ ^ k := pow_le_pow_left₀ hlam0 (le_max_right _ _) k
        have h2 : Λ ^ k ≤ Λ ^ r := pow_le_pow_right₀ hΛ1 hkr
        have h3 : (k : ℝ) ≤ r := by exact_mod_cast hkr
        calc (k : ℝ) * lam ^ k ≤ r * Λ ^ r :=
              mul_le_mul h3 (h1.trans h2) (by positivity) (by positivity)
          _ ≤ r * v := mul_le_mul_of_nonneg_left hΛr (by positivity)
    _ = ((r : ℝ) + 1) * r * v := by rw [Finset.sum_const, Finset.card_range]; push_cast; ring
    _ ≤ (2 * (v ^ 2 * L)) * (v ^ 2 * L) * v := by
        have hx : 1 ≤ v ^ 2 * L := by nlinarith
        have hr1 : (r : ℝ) ≤ v ^ 2 * L := hrle.trans (by nlinarith)
        have hr0 : (0 : ℝ) ≤ r := by positivity
        apply mul_le_mul_of_nonneg_right _ hv0.le
        apply mul_le_mul (by linarith) hr1 hr0 (by positivity)
    _ = 2 * v ^ 5 * L ^ 2 := by ring

end ExactDynamicSSSP.ExpectedUpdate.GlueW

open ExactDynamicSSSP.ExpectedUpdate ExactDynamicSSSP.ExpectedUpdate.GlueW in
theorem solution (C : ℝ) (hC : 0 < C) (a : ℝ) (ha : 0 ≤ a) :
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (s : Fin n) (j : ℕ),
      3 * (n : ℝ) / 4 ≤ j → (j : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3) → j ≤ numPairs n →
        totalHop n C s j ≤ ENNReal.ofReal (K * n / Real.log n) := by
  obtain ⟨K5, hK5, n5, h5⟩ := (lemma_6_5 C hC).2
  have hδ : (0 : ℝ) < 1 / (6 * (a + 1)) := by positivity
  obtain ⟨nc, hc⟩ := critical_radius C hC a ha (1 / (6 * (a + 1))) hδ
  obtain ⟨nL, hL⟩ := eventually_log_cube
  refine ⟨6 * Real.exp 2 * (1 + a) + K5, by positivity, max (max n5 nc) (max nL 3), ?_⟩
  intro n hn s j hj34 hj hjN
  have hn5 : n5 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnc : nc ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnL : nL ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : (0 : ℝ) ≤ n := hnpos.le
  set v : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6) with hv
  set L : ℝ := Real.log n with hLdef
  have hL1 : 1 ≤ L := by
    have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have : Real.exp 1 ≤ n := le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log n := Real.log_le_log (Real.exp_pos 1) this
  have hLn : L ≤ n := (Real.log_le_sub_one_of_pos hnpos).trans (by linarith)
  have hv1 : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hv6 : (n : ℝ) = v ^ 6 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hv4 : (n : ℝ) ^ ((2 : ℝ) / 3) = v ^ 4 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hLv : L ^ 3 ≤ v := hL n hnL
  -- F_j bound
  have hF := totalUdist_le hC s j hjN
    (1 / (6 * (a + 1)) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n) ((n : ℝ) ^ (-3 : ℝ))
    (Real.rpow_nonneg hn0 _) (hc n hnc s j hj hjN)
  have hS := path_sum_bound ha hn3 hj
  have hnn : (n : ℝ) * n * (n : ℝ) ^ (-3 : ℝ) ≤ 1 := by
    have : (n : ℝ) ^ (-3 : ℝ) = 1 / (n : ℝ) ^ 3 := by
      rw [Real.rpow_neg hn0]; norm_num
    rw [this]
    have : (n : ℝ) * n * (1 / (n : ℝ) ^ 3) = 1 / n := by field_simp
    rw [this, div_le_one hnpos]; exact_mod_cast (by omega : 1 ≤ n)
  have hjpos : (0 : ℝ) < j := by
    have : (0 : ℝ) < 3 * (n : ℝ) / 4 := by positivity
    linarith
  have hj0 : j ≠ 0 := by intro h; rw [h] at hjpos; simp at hjpos
  -- β bound
  have hN : (numPairs n : ℝ) = n * ((n : ℝ) - 1) := by
    unfold numPairs; rw [Nat.cast_mul, Nat.cast_sub (by omega)]; simp
  have hβ : (n : ℝ) * ((j : ℝ) / numPairs n) ≤ 2 * (1 + a) := by
    rw [hN]
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have e : (n : ℝ) * ((j : ℝ) / (n * ((n : ℝ) - 1))) = j / ((n : ℝ) - 1) := by field_simp
    rw [e, div_le_iff₀ hn1]
    have hv4n : v ^ 4 ≤ n := by rw [hv6]; nlinarith [pow_le_pow_right₀ hv1 (by norm_num : 4 ≤ 6)]
    have : (j : ℝ) ≤ (1 + a) * n := by
      calc (j : ℝ) ≤ n + a * v ^ 4 := by rw [← hv4]; exact hj
        _ ≤ n + a * n := by nlinarith
        _ = (1 + a) * n := by ring
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    nlinarith
  have hβ0 : 0 ≤ (n : ℝ) * ((j : ℝ) / numPairs n) := by positivity
  -- combine
  have hA := h5 n hn5 hn3 s j hjN
  set F := ∑ k ∈ Finset.range (⌊1 / (6 * (a + 1)) * (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log n⌋₊ + 1),
        (k : ℝ) * ((j : ℝ) / n) ^ k + (n : ℝ) * n * (n : ℝ) ^ (-3 : ℝ) with hFdef
  have hF0 : 0 ≤ F := by
    rw [hFdef]; exact add_nonneg (Finset.sum_nonneg fun k _ => by positivity)
      (by positivity)
  have hFle : F ≤ 2 * v ^ 5 * L ^ 2 + 1 := by rw [hFdef]; linarith
  have hkey : v ^ 5 * L ^ 2 ≤ n / L := by
    rw [le_div_iff₀ (by linarith), hv6]
    have : v ^ 5 * L ^ 2 * L = v ^ 5 * L ^ 3 := by ring
    rw [this]
    have : v ^ 5 * L ^ 3 ≤ v ^ 5 * v := mul_le_mul_of_nonneg_left hLv (by positivity)
    linarith [show v ^ 5 * v = v ^ 6 by ring]
  have hnL1 : 1 ≤ n / L := by rw [le_div_iff₀ (by linarith)]; linarith
  calc totalHop n C s j
      ≤ ENNReal.ofReal (Real.exp 2 * (n * ((j : ℝ) / numPairs n))) * totalUdist n C s j +
          ENNReal.ofReal K5 := hA
    _ ≤ ENNReal.ofReal (Real.exp 2 * (n * ((j : ℝ) / numPairs n))) * ENNReal.ofReal F +
          ENNReal.ofReal K5 := by gcongr
    _ = ENNReal.ofReal (Real.exp 2 * (n * ((j : ℝ) / numPairs n)) * F + K5) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hK5.le]
    _ ≤ ENNReal.ofReal ((6 * Real.exp 2 * (1 + a) + K5) * n / L) := by
        apply ENNReal.ofReal_le_ofReal
        have he : 0 < Real.exp 2 := Real.exp_pos 2
        have h1 : Real.exp 2 * (n * ((j : ℝ) / numPairs n)) * F ≤
            Real.exp 2 * (2 * (1 + a)) * (2 * v ^ 5 * L ^ 2 + 1) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hβ he.le) hFle hF0 (by positivity)
        have h2 : 2 * v ^ 5 * L ^ 2 + 1 ≤ 3 * (n / L) := by linarith
        have h3 : Real.exp 2 * (2 * (1 + a)) * (2 * v ^ 5 * L ^ 2 + 1) ≤
            Real.exp 2 * (2 * (1 + a)) * (3 * (n / L)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h4 : K5 ≤ K5 * (n / L) := le_mul_of_one_le_right hK5.le hnL1
        have e : (6 * Real.exp 2 * (1 + a) + K5) * n / L =
            Real.exp 2 * (2 * (1 + a)) * (3 * (n / L)) + K5 * (n / L) := by ring
        rw [e]; linarith
