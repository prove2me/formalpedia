-- Prove2me | solution 1 for TightContinualCounting.LowerBounds.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:57:41.714501+00:00
-- url     : https://prove2.me/submissions/1342b0b2-ca1b-49ff-b4ac-a81c39e2593b

import Mathlib
import Definitions.hex_e2.hex_8e.Def_ContinualCounting_IsDP
import Definitions.hex_94.hex_f9.Def_TightContinualCounting_LowerBounds_parameters
import Definitions.hex_f6.hex_9e.Def_TightContinualCounting_LowerBounds_sampling

open MeasureTheory
open scoped ENNReal
open TightContinualCounting.LowerBounds

lemma lemma12_hoeff (a l : ℝ) (ha : 0 < a) (w : Fin 4 → ℝ) (hs : ∑ i, w i = 0)
    (hb : ∀ i, |w i| ≤ a) :
    ∑ i, Real.exp (l * w i) ≤ 4 * Real.exp (l ^ 2 * a ^ 2 / 2) := by
  have key : ∀ x, |x| ≤ a → Real.exp (l * x) ≤
      (a + x) / (2 * a) * Real.exp (l * a) + (a - x) / (2 * a) * Real.exp (-(l * a)) := by
    intro x hx
    rw [abs_le] at hx
    have h1 : 0 ≤ (a + x) / (2 * a) := div_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (a - x) / (2 * a) := div_nonneg (by linarith) (by linarith)
    have h3 : (a + x) / (2 * a) + (a - x) / (2 * a) = 1 := by field_simp; ring
    have := convexOn_exp.2 (Set.mem_univ (l * a)) (Set.mem_univ (-(l * a))) h1 h2 h3
    simp only [smul_eq_mul] at this
    have hx' : l * x = (a + x) / (2 * a) * (l * a) + (a - x) / (2 * a) * (-(l * a)) := by
      field_simp; ring
    rw [hx']; exact this
  calc ∑ i, Real.exp (l * w i)
      ≤ ∑ i, ((a + w i) / (2 * a) * Real.exp (l * a) +
          (a - w i) / (2 * a) * Real.exp (-(l * a))) :=
        Finset.sum_le_sum fun i _ => key _ (hb i)
    _ = 2 * (Real.exp (l * a) + Real.exp (-(l * a))) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div,
          ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs]
        simp
        field_simp
        ring
    _ = 4 * Real.cosh (l * a) := by rw [Real.cosh_eq]; ring
    _ ≤ 4 * Real.exp ((l * a) ^ 2 / 2) := by gcongr; exact Real.cosh_le_exp_half_sq _
    _ = _ := by ring_nf

lemma lemma12_anc_div (H : ℕ) (x : Fin (4 ^ H)) {h i : ℕ} (hhi : h ≤ i) (hi : i ≤ H) :
    ancestor H x h = ancestor H x i / 4 ^ (i - h) := by
  unfold ancestor
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; omega

lemma lemma12_factor (H : ℕ) (w : ℕ → ℕ → Fin 4 → ℝ) (s i : ℕ) (hsi : s ≤ i) (hi : i ≤ H) :
    ∃ g : ℕ → ℝ, ∀ x, pathSum H w s x = g (ancestor H x i) := by
  refine ⟨fun n => ∑ h ∈ Finset.range (min s H),
    w h (n / 4 ^ (i - h)) ⟨(n / 4 ^ (i - (h + 1))) % 4, Nat.mod_lt _ (by decide)⟩, fun x => ?_⟩
  unfold pathSum
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mem_range] at hh
  have h1 : h + 1 ≤ i := by omega
  rw [lemma12_anc_div H x (by omega : h ≤ i) hi]
  congr 1
  ext
  simp only [pathChild]
  have := lemma12_anc_div H x h1 hi
  unfold ancestor at this
  rw [this]
  rfl

lemma lemma12_step (H t : ℕ) (ht : t < H) (w : ℕ → ℕ → Fin 4 → ℝ) (a l : ℝ) (ha : 0 < a)
    (hs : ∀ h v, ∑ i : Fin 4, w h v i = 0) (hb : ∀ h v i, |w h v i| ≤ a) :
    ∑ j : Fin (4 ^ H), Real.exp (l * pathSum H w (t + 1) j) ≤
      Real.exp (l ^ 2 * a ^ 2 / 2) * ∑ j : Fin (4 ^ H), Real.exp (l * pathSum H w t j) := by
  obtain ⟨g, hg⟩ := lemma12_factor H w t t le_rfl ht.le
  have hsplit : ∀ j, pathSum H w (t + 1) j =
      g (ancestor H j t) + w t (ancestor H j t) (pathChild H j t) := by
    intro j
    rw [← hg]
    unfold pathSum
    rw [min_eq_left (by omega : t + 1 ≤ H), min_eq_left ht.le, Finset.sum_range_succ]
  set M := 4 ^ (H - (t + 1)) with hM
  have hMpos : 0 < M := by positivity
  have hcard : 4 ^ t * 4 * M = 4 ^ H := by
    rw [hM, ← pow_succ, ← pow_add]; congr 1; omega
  let e : Fin (4 ^ t) × Fin 4 × Fin M ≃ Fin (4 ^ H) :=
    (((Equiv.prodAssoc _ _ _).symm.trans
      ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans (finCongr hcard))
  have he : ∀ u c s, ((e (u, c, s)) : ℕ) = s + M * (c + 4 * u) := by
    intro u c s; simp [e, finProdFinEquiv]
  have hq : ∀ (u : Fin (4 ^ t)) (c : Fin 4) (s : Fin M),
      ((e (u, c, s)) : ℕ) / M = c + 4 * u := by
    intro u c s
    rw [he, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt s.isLt, zero_add]
  have hanc : ∀ u c s, ancestor H (e (u, c, s)) t = u := by
    intro u c s
    unfold ancestor
    have : 4 ^ (H - t) = M * 4 := by rw [hM, ← pow_succ]; congr 1; omega
    rw [this, ← Nat.div_div_eq_div_mul, hq]
    omega
  have hchild : ∀ u c s, pathChild H (e (u, c, s)) t = c := by
    intro u c s
    ext
    simp only [pathChild]
    rw [← hM, hq]
    omega
  simp only [hsplit, hg]
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [hanc, hchild, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, Real.exp_add]
  have h4 := lemma12_hoeff a l ha (w t u) (hs t u) (hb t u)
  have hpos : 0 ≤ (M : ℝ) * Real.exp (l * g u) := by positivity
  calc ∑ i, (M : ℝ) * (Real.exp (l * g u) * Real.exp (l * w t u i))
      = (M * Real.exp (l * g u)) * ∑ i, Real.exp (l * w t u i) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ (M * Real.exp (l * g u)) * (4 * Real.exp (l ^ 2 * a ^ 2 / 2)) := by gcongr
    _ = _ := by push_cast; ring

lemma lemma12_iter (H : ℕ) (w : ℕ → ℕ → Fin 4 → ℝ) (a l : ℝ) (ha : 0 < a)
    (hs : ∀ h v, ∑ i : Fin 4, w h v i = 0) (hb : ∀ h v i, |w h v i| ≤ a) :
    ∀ t ≤ H, ∑ j : Fin (4 ^ H), Real.exp (l * pathSum H w t j) ≤
      Real.exp (l ^ 2 * a ^ 2 / 2) ^ t * 4 ^ H := by
  intro t
  induction t with
  | zero => intro _; simp [pathSum]
  | succ t ih =>
    intro ht
    calc _ ≤ Real.exp (l ^ 2 * a ^ 2 / 2) * ∑ j : Fin (4 ^ H), Real.exp (l * pathSum H w t j) :=
          lemma12_step H t (by omega) w a l ha hs hb
      _ ≤ Real.exp (l ^ 2 * a ^ 2 / 2) * (Real.exp (l ^ 2 * a ^ 2 / 2) ^ t * 4 ^ H) := by
          gcongr; exact ih (by omega)
      _ = _ := by ring

lemma lemma12_tail (H : ℕ) (hH : 1 ≤ H) (w : ℕ → ℕ → Fin 4 → ℝ) (a : ℝ) (ha : 0 < a)
    (hs : ∀ h v, ∑ i : Fin 4, w h v i = 0) (hb : ∀ h v i, |w h v i| ≤ a) :
    ((Finset.univ.filter fun j : Fin (4 ^ H) => (H : ℝ) / 4 ≤ pathSum H w H j).card : ℝ) ≤
      4 ^ H * Real.exp (-((H : ℝ) / (32 * a ^ 2))) := by
  set l : ℝ := 1 / (4 * a ^ 2)
  have hl : 0 ≤ l := by positivity
  have hsum := lemma12_iter H w a l ha hs hb H le_rfl
  have hch : ((Finset.univ.filter fun j : Fin (4 ^ H) => (H : ℝ) / 4 ≤ pathSum H w H j).card : ℝ) *
      Real.exp (l * ((H : ℝ) / 4)) ≤ ∑ j : Fin (4 ^ H), Real.exp (l * pathSum H w H j) := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => (Real.exp_pos _).le)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    gcongr
  have hE : Real.exp (l ^ 2 * a ^ 2 / 2) ^ H * 4 ^ H =
      4 ^ H * Real.exp (-((H : ℝ) / (32 * a ^ 2))) * Real.exp (l * ((H : ℝ) / 4)) := by
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_comm]
    congr 2
    simp only [l]
    field_simp
    ring
  have := hch.trans (hsum.trans hE.le)
  exact le_of_mul_le_mul_right this (Real.exp_pos _)


lemma lemma12_clip (a z : ℝ) (ha : 0 ≤ a) : |clip a z| ≤ a := by
  unfold clip
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma lemma12_sw_sum (H k : ℕ) (a : ℝ) (φ : ProbeRule) (τ : ℝ) (y : Fin (k * 4 ^ H) → ℝ)
    (h v : ℕ) : ∑ i : Fin 4, scoreWeight H k a φ τ y h v i = 0 := by
  simp [Fin.sum_univ_four, scoreWeight]

lemma lemma12_sw_bound (H k : ℕ) (a : ℝ) (ha : 0 ≤ a) (φ : ProbeRule) (τ : ℝ)
    (y : Fin (k * 4 ^ H) → ℝ) (h v : ℕ) (i : Fin 4) : |scoreWeight H k a φ τ y h v i| ≤ a := by
  unfold scoreWeight
  split_ifs <;> simp only [abs_neg] <;> exact lemma12_clip _ _ ha

lemma lemma12_score_count (H k : ℕ) (hH : 1 ≤ H) (a : ℝ) (ha : 0 < a) (φ : ProbeRule)
    (y : Fin (k * 4 ^ H) → ℝ) :
    ((Finset.univ.filter fun j : Fin (4 ^ H) => (H : ℝ) / 4 ≤ score H k a φ j y).card : ℝ) ≤
      4 ^ H * (2 * Real.exp (-((H : ℝ) / (32 * a ^ 2)))) := by
  have hsub : (Finset.univ.filter fun j : Fin (4 ^ H) => (H : ℝ) / 4 ≤ score H k a φ j y) ⊆
      (Finset.univ.filter fun j : Fin (4 ^ H) =>
          (H : ℝ) / 4 ≤ pathSum H (scoreWeight H k a φ (-1) y) H j) ∪
        (Finset.univ.filter fun j : Fin (4 ^ H) =>
          (H : ℝ) / 4 ≤ pathSum H (scoreWeight H k a φ 1 y) H j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, score, le_max_iff] at hj
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hj
  have t1 := lemma12_tail H hH (scoreWeight H k a φ (-1) y) a ha (lemma12_sw_sum H k a φ _ y)
    (lemma12_sw_bound H k a ha.le φ _ y)
  have t2 := lemma12_tail H hH (scoreWeight H k a φ 1 y) a ha (lemma12_sw_sum H k a φ _ y)
    (lemma12_sw_bound H k a ha.le φ _ y)
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 : ((Finset.univ.filter fun j : Fin (4 ^ H) => (H : ℝ) / 4 ≤ score H k a φ j y).card : ℝ)
      ≤ ((Finset.univ.filter fun j : Fin (4 ^ H) =>
          (H : ℝ) / 4 ≤ pathSum H (scoreWeight H k a φ (-1) y) H j).card : ℝ) +
        ((Finset.univ.filter fun j : Fin (4 ^ H) =>
          (H : ℝ) / 4 ≤ pathSum H (scoreWeight H k a φ 1 y) H j).card : ℝ) := by
    exact_mod_cast h3
  linarith

lemma lemma12_meas_probe {d : ℕ} (φ : ProbeRule) (u : Finset (Fin d)) :
    Measurable fun y : Fin d → ℝ => probe φ u y := by
  cases φ with
  | mid =>
    simp only [probe, midProbe, coordinateMax, coordinateMin]
    by_cases h : u.Nonempty
    · simp only [h, dif_pos]
      have h1 : (fun y : Fin d → ℝ => u.sup' h y) = u.sup' h (fun i y => y i) := by
        funext y; rw [Finset.sup'_apply]
      have h2 : (fun y : Fin d → ℝ => u.inf' h y) = u.inf' h (fun i y => y i) := by
        funext y; rw [Finset.inf'_apply]
      have m1 : Measurable fun y : Fin d → ℝ => u.sup' h y := by
        rw [h1]; exact Finset.measurable_sup' h fun i _ => measurable_pi_apply i
      have m2 : Measurable fun y : Fin d → ℝ => u.inf' h y := by
        rw [h2]
        exact Finset.inf'_induction h _ (fun _ hf _ hg => hf.inf hg) fun i _ => measurable_pi_apply i
      fun_prop
    · simp only [h, dif_neg, not_false_eq_true]
      fun_prop
  | mean =>
    simp only [probe, meanProbe]
    fun_prop

lemma lemma12_meas_score (H k : ℕ) (a : ℝ) (φ : ProbeRule) (j : Fin (4 ^ H)) :
    Measurable fun y : Fin (k * 4 ^ H) → ℝ => score H k a φ j y := by
  have hp := fun u : Finset (Fin (k * 4 ^ H)) => lemma12_meas_probe φ u
  have hw : ∀ τ h v i, Measurable fun y : Fin (k * 4 ^ H) → ℝ => scoreWeight H k a φ τ y h v i := by
    intro τ h v i
    unfold scoreWeight clip
    split_ifs <;> fun_prop
  unfold score pathSum
  fun_prop

lemma lemma12_groupDelta_succ (ε δ : ℝ) (k : ℕ) :
    groupDelta ε δ (k + 1) = Real.exp ε * groupDelta ε δ k + δ := by
  unfold groupDelta
  rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  rw [add_mul, one_mul, Real.exp_add]; ring

lemma lemma12_groupDelta_nonneg (ε δ : ℝ) (hδ : 0 ≤ δ) (k : ℕ) : 0 ≤ groupDelta ε δ k :=
  mul_nonneg hδ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma lemma12_hamming_update {n : ℕ} (x x' : Fin n → Bool) (i : Fin n) (hi : x i ≠ x' i) :
    hamming x (Function.update x i (x' i)) ≤ 1 ∧
      hamming (Function.update x i (x' i)) x' + 1 = hamming x x' := by
  constructor
  · unfold hamming
    calc _ ≤ ({i} : Finset (Fin n)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_contra h
          simp only [Finset.mem_singleton] at h
          exact hj (by rw [Function.update_of_ne h])
      _ = 1 := Finset.card_singleton i
  · unfold hamming
    have : (Finset.univ.filter fun j => x j ≠ x' j) =
        insert i (Finset.univ.filter fun j => Function.update x i (x' i) j ≠ x' j) := by
      ext j
      by_cases h : j = i
      · subst h; simp [hi]
      · simp [h]
    rw [this, Finset.card_insert_of_notMem (by simp)]

lemma lemma12_group {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (M : (Fin n → Bool) → Measure Y) (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hDP : ContinualCounting.IsApproxDP (fun x x' => hamming x x' ≤ 1) M ε δ)
    (k : ℕ) (x x' : Fin n → Bool) (hk : hamming x x' ≤ k)
    (S : Set Y) (hS : MeasurableSet S) :
    M x S ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * M x' S +
      ENNReal.ofReal (groupDelta ε δ k) := by
  induction k generalizing x with
  | zero =>
    have hx : x = x' := by
      funext j
      by_contra h
      have : 0 < hamming x x' :=
        Finset.card_pos.mpr ⟨j, by simp [h]⟩
      omega
    subst hx
    simp [groupDelta]
  | succ k ih =>
    by_cases hle : hamming x x' ≤ k
    · refine (ih x hle).trans (add_le_add (by gcongr; nlinarith) ?_)
      · apply ENNReal.ofReal_le_ofReal
        rw [lemma12_groupDelta_succ]
        have := lemma12_groupDelta_nonneg ε δ hδ k
        nlinarith [Real.add_one_le_exp ε]
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ x' i := by
        by_contra h
        push Not at h
        have : hamming x x' = 0 := by simp [hamming, h]
        omega
      obtain ⟨h1, h2⟩ := lemma12_hamming_update x x' i hi
      set z := Function.update x i (x' i)
      have hz := ih z (by omega)
      have hstep := hDP x z h1 S hS
      have hgd := lemma12_groupDelta_nonneg ε δ hδ k
      calc M x S ≤ ENNReal.ofReal (Real.exp ε) * M z S + ENNReal.ofReal δ := hstep
        _ ≤ ENNReal.ofReal (Real.exp ε) * (ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * M x' S +
              ENNReal.ofReal (groupDelta ε δ k)) + ENNReal.ofReal δ := by gcongr
        _ = ENNReal.ofReal (Real.exp (((k + 1 : ℕ) : ℝ) * ε)) * M x' S +
              ENNReal.ofReal (groupDelta ε δ (k + 1)) := by
          rw [lemma12_groupDelta_succ, ENNReal.ofReal_add (by positivity) hδ,
            ENNReal.ofReal_mul (Real.exp_pos _).le, mul_add, ← mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_assoc]
          congr 3
          congr 1; push_cast; ring

lemma lemma12_flip_flip {m : ℕ} (x : Fin m → Bool) (j : Fin m) : TightContinualCounting.LowerBounds.flip (TightContinualCounting.LowerBounds.flip x j) j = x := by
  funext i
  unfold TightContinualCounting.LowerBounds.flip
  split_ifs <;> simp

lemma lemma12_ham (n k m : ℕ) (hk : 1 ≤ k) (x : Fin m → Bool) (j : Fin m) :
    hamming (expand n k x) (expand n k (TightContinualCounting.LowerBounds.flip x j)) ≤ k := by
  have hdiv : ∀ t ∈ Finset.univ.filter fun t : Fin n => expand n k x t ≠ expand n k (TightContinualCounting.LowerBounds.flip x j) t,
      t.val / k = j.val := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    by_contra hne
    apply ht
    unfold expand
    split_ifs with h1
    · simp only [TightContinualCounting.LowerBounds.flip]
      rw [if_neg (by rw [Fin.ext_iff]; exact hne)]
    · rfl
  unfold hamming
  calc _ ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn (fun t : Fin n => t.val % k) ?_ ?_
        · intro t _
          simp only [Finset.coe_range, Set.mem_Iio]
          exact Nat.mod_lt _ (by omega)
        · intro t ht t' ht' heq
          have e1 := hdiv t ht
          have e2 := hdiv t' ht'
          simp only at heq
          ext
          rw [← Nat.div_add_mod t.val k, ← Nat.div_add_mod t'.val k, e1, e2, heq]
    _ = k := Finset.card_range k

theorem solution (n H k : ℕ) (hn : 1 ≤ n) (hH : 1 ≤ H) (hk : 1 ≤ k)
    (hq : k * 4 ^ H ≤ n)
    (M : (Fin n → Bool) → Measure (Fin n → ℝ)) (hM : ∀ x, IsProbabilityMeasure (M x))
    (ε δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hDP : ContinualCounting.IsDP M ε δ)
    (a : ℝ) (ha : 1 < a) (φ : ProbeRule) :
    taggingProbability H k hq M a φ ≤
      ENNReal.ofReal (2 * Real.exp ((k : ℝ) * ε - (H : ℝ) / (32 * a ^ 2)) +
        groupDelta ε δ k) := by
  classical
  have ha0 : 0 < a := by linarith
  set E := Real.exp (-((H : ℝ) / (32 * a ^ 2))) with hE
  set S : (Fin (4 ^ H) → Bool) → Fin (4 ^ H) → Set (Fin n → ℝ) := fun x j =>
    {W | (H : ℝ) / 4 ≤ score H k a φ j (shiftedResidual H k hq x W j)} with hSdef
  have hS : ∀ x j, MeasurableSet (S x j) := by
    intro x j
    refine measurableSet_le measurable_const ((lemma12_meas_score H k a φ j).comp ?_)
    unfold shiftedResidual
    fun_prop
  have hDP' : ContinualCounting.IsApproxDP (fun x x' => hamming x x' ≤ 1) M ε δ := by
    intro x x' h T hT
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · have hx : x = x' := by
        funext j
        by_contra hj
        have : 0 < hamming x x' := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
        omega
      subst hx
      calc M x T = 1 * M x T := (one_mul _).symm
        _ ≤ ENNReal.ofReal (Real.exp ε) * M x T := by
          gcongr; exact ENNReal.one_le_ofReal.2 (Real.one_le_exp hε)
        _ ≤ _ := le_self_add
    · exact hDP x x' h1 T hT
  have hgp : ∀ x j, M (expand n k x) (S x j) ≤
      ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * M (expand n k (TightContinualCounting.LowerBounds.flip x j)) (S x j) +
        ENNReal.ofReal (groupDelta ε δ k) := fun x j =>
    lemma12_group M ε δ hε hδ hDP' k _ _ (lemma12_ham n k _ hk x j) _ (hS x j)
  have hre : ∀ j, ∑ x, M (expand n k (TightContinualCounting.LowerBounds.flip x j)) (S x j) =
      ∑ x, M (expand n k x) (S (TightContinualCounting.LowerBounds.flip x j) j) := by
    intro j
    refine Fintype.sum_equiv (Function.Involutive.toPerm (fun x => TightContinualCounting.LowerBounds.flip x j)
      (by intro x; exact lemma12_flip_flip x j)) _ _ fun x => ?_
    show _ = M (expand n k (TightContinualCounting.LowerBounds.flip x j)) (S (TightContinualCounting.LowerBounds.flip (TightContinualCounting.LowerBounds.flip x j) j) j)
    rw [lemma12_flip_flip]
  have hx : ∀ x, ∑ j, M (expand n k x) (S (TightContinualCounting.LowerBounds.flip x j) j) ≤
      ((4 ^ H : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * E) := by
    intro x
    have hres : ∀ W j j', shiftedResidual H k hq (TightContinualCounting.LowerBounds.flip x j) W j =
        shiftedResidual H k hq (TightContinualCounting.LowerBounds.flip x j') W j' := by
      intro W j j'
      unfold shiftedResidual
      rw [lemma12_flip_flip, lemma12_flip_flip]
    have j0 : Fin (4 ^ H) := ⟨0, by positivity⟩
    simp only [← lintegral_indicator_one (hS _ _)]
    rw [← lintegral_finsetSum _ fun j _ => measurable_one.indicator (hS _ _)]
    calc _ ≤ ∫⁻ _, ((4 ^ H : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * E) ∂M (expand n k x) :=
          lintegral_mono fun W => ?_
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
    have hW : ∀ j, (S (TightContinualCounting.LowerBounds.flip x j) j).indicator 1 W = if (H : ℝ) / 4 ≤
        score H k a φ j (shiftedResidual H k hq (TightContinualCounting.LowerBounds.flip x j0) W j0) then (1 : ℝ≥0∞) else 0 := by
      intro j
      simp only [Set.indicator_apply, hSdef, Set.mem_ofPred_eq, Pi.one_apply, hres W j j0]
    simp only [hW]
    rw [Finset.sum_boole]
    have hc := lemma12_score_count H k hH a ha0 φ (shiftedResidual H k hq (TightContinualCounting.LowerBounds.flip x j0) W j0)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by push_cast; linarith)
  unfold taggingProbability
  set e := ENNReal.ofReal (Real.exp ((k : ℝ) * ε))
  set b := ENNReal.ofReal (2 * E)
  set d := ENNReal.ofReal (groupDelta ε δ k)
  set N := (Fintype.card (Fin (4 ^ H) → Bool) : ℝ≥0∞)
  set m := ((4 ^ H : ℕ) : ℝ≥0∞)
  have hNm : N * m ≠ 0 := by simp [N, m]
  have hNm' : N * m ≠ ⊤ := by simp [N, m, ENNReal.mul_eq_top]
  have hsum : ∑ x, ∑ j, M (expand n k x) (S x j) ≤ (N * m) * (e * b + d) := by
    calc _ ≤ ∑ x, ∑ j, (e * M (expand n k (TightContinualCounting.LowerBounds.flip x j)) (S x j) + d) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => hgp x j
      _ = e * ∑ j, ∑ x, M (expand n k (TightContinualCounting.LowerBounds.flip x j)) (S x j) +
            ∑ _x : Fin (4 ^ H) → Bool, ∑ _j : Fin (4 ^ H), d := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [Finset.sum_comm]
      _ = e * ∑ x, ∑ j, M (expand n k x) (S (TightContinualCounting.LowerBounds.flip x j) j) +
            ∑ _x : Fin (4 ^ H) → Bool, ∑ _j : Fin (4 ^ H), d := by
          simp only [hre]; rw [Finset.sum_comm]
      _ ≤ e * ∑ _x : Fin (4 ^ H) → Bool, m * b +
            ∑ _x : Fin (4 ^ H) → Bool, ∑ _j : Fin (4 ^ H), d := by
          gcongr with x; exact hx x
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin, N, m]
          push_cast; ring
  calc _ ≤ (N * m)⁻¹ * ((N * m) * (e * b + d)) := mul_le_mul_right hsum _
    _ = e * b + d := ENNReal.inv_mul_cancel_left hNm hNm'
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (lemma12_groupDelta_nonneg ε δ hδ k)]
      congr 1
      rw [hE, sub_eq_add_neg, Real.exp_add]; ring
