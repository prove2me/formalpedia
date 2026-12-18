-- Prove2me | solution 1 for LearnFairAlloc.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:40:39.207674+00:00
-- url     : https://prove2.me/submissions/ead08666-9ba3-48e4-85ca-547897431bfd

import Theorems.hex_01.hex_65.Thm_LearnFairAlloc_lemma_3
import Theorems.hex_44.hex_8e.Thm_LearnFairAlloc_lemma_4

open MeasureTheory

namespace LearnFairAlloc.T5

open Classical

/-- number of value-1 items of `S` under `b` -/
def cnt {m : ℕ} (b : Fin m → Bool) (S : Finset (Fin m)) : ℕ := (S.filter fun x => b x = true).card

lemma cnt_erase_le {m : ℕ} (b : Fin m → Bool) (S : Finset (Fin m)) (x : Fin m) :
    cnt b (S.erase x) ≤ cnt b S := by
  unfold cnt; rw [Finset.filter_erase]; exact Finset.card_erase_le

lemma cnt_erase_ge {m : ℕ} (b : Fin m → Bool) (S : Finset (Fin m)) (x : Fin m) :
    cnt b S - 1 ≤ cnt b (S.erase x) := by
  unfold cnt; rw [Finset.filter_erase]; exact Finset.pred_card_le_card_erase

lemma cnt_le_card {m : ℕ} (b : Fin m → Bool) (S : Finset (Fin m)) : cnt b S ≤ S.card :=
  Finset.card_filter_le _ _

/-- EF1 under identical binary valuations forces the spread to be at most one. -/
lemma spread_of_EF1 {n m : ℕ} (b : Fin m → Bool) (A : Fin n → Finset (Fin m))
    (h : IsEF1 (binVal n m b) A) (i j : Fin n) : cnt b (A j) ≤ cnt b (A i) + 1 := by
  by_contra hc
  push Not at hc
  apply h i j
  refine ⟨?_, ?_⟩
  · show ((cnt b (A i) : ℕ) : ℝ) < ((cnt b (A j) : ℕ) : ℝ)
    exact_mod_cast (by omega : cnt b (A i) < cnt b (A j))
  · intro x _
    show ((cnt b ((A i).erase x) : ℕ) : ℝ) < ((cnt b ((A j).erase x) : ℕ) : ℝ)
    have h1 := cnt_erase_le b (A i) x
    have h2 := cnt_erase_ge b (A j) x
    exact_mod_cast (by omega : cnt b ((A i).erase x) < cnt b ((A j).erase x))

/-- number of Boolean functions with exactly `j` trues -/
lemma card_bool_fun_count {α : Type} [Fintype α] [DecidableEq α] (j : ℕ) :
    (Finset.univ.filter fun c : α → Bool => (Finset.univ.filter fun x => c x = true).card = j).card
      = (Fintype.card α).choose j := by
  rw [← Finset.card_univ (α := α), ← Finset.card_powersetCard]
  refine Finset.card_bij' (fun c _ => Finset.univ.filter fun x => c x = true)
    (fun S _ => fun x => decide (x ∈ S)) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp [Finset.mem_powersetCard, hc]
  · intro S hS
    simp only [Finset.mem_powersetCard] at hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]; exact hS.2
  · intro c _; funext x; simp
  · intro S _; ext x; simp

lemma card_Q_eq {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) :
    Fintype.card {c : α → Bool //
      (Finset.univ.filter fun x => c x = true).card = k ∨
      (Finset.univ.filter fun x => c x = true).card = k + 1}
      = (Fintype.card α).choose k + (Fintype.card α).choose (k + 1) := by
  rw [Fintype.card_subtype, Finset.filter_or, Finset.card_union_of_disjoint,
    card_bool_fun_count, card_bool_fun_count]
  rw [Finset.disjoint_filter]; intro c _ h1 h2; omega

lemma card_Q_le {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) (hs : 2 ≤ Fintype.card α) :
    (Fintype.card {c : α → Bool //
      (Finset.univ.filter fun x => c x = true).card = k ∨
      (Finset.univ.filter fun x => c x = true).card = k + 1} : ℝ)
      ≤ 3 / 4 * 2 ^ Fintype.card α := by
  rw [card_Q_eq]
  set s := Fintype.card α
  have hpos : (0 : ℝ) < 2 ^ s := by positivity
  by_cases hk : k ≤ s
  · have := lemma_4 s hs k hk
    rw [div_le_iff₀ hpos] at this
    push_cast at this ⊢; linarith
  · push Not at hk
    rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma card_Q_le' {α : Type} [Fintype α] [DecidableEq α] (k : ℕ) :
    (Fintype.card {c : α → Bool //
      (Finset.univ.filter fun x => c x = true).card = k ∨
      (Finset.univ.filter fun x => c x = true).card = k + 1} : ℝ)
      ≤ 2 ^ Fintype.card α := by
  have := Fintype.card_subtype_le (fun c : α → Bool =>
      (Finset.univ.filter fun x => c x = true).card = k ∨
      (Finset.univ.filter fun x => c x = true).card = k + 1)
  rw [Fintype.card_fun, Fintype.card_bool] at this
  exact_mod_cast this

lemma cnt_eq_sub {m : ℕ} (b : Fin m → Bool) (S : Finset (Fin m)) :
    (Finset.univ.filter fun x : S => b x.1 = true).card = cnt b S := by
  unfold cnt
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1; ext y; simp [and_comm]

/-- the set `S_k`: all bundle counts in `{k, k+1}` -/
def Sk {n m : ℕ} (A : Fin n → Finset (Fin m)) (k : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.filter fun b => ∀ i, cnt b (A i) = k ∨ cnt b (A i) = k + 1

lemma card_Sk_le {n m : ℕ} (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) (k : ℕ) :
    ((Sk A k).card : ℝ) ≤ ∏ i, (if 2 ≤ (A i).card then 3 / 4 * (2 : ℝ) ^ (A i).card
      else 2 ^ (A i).card) := by
  let Q : Fin n → Type := fun i => {c : (A i) → Bool //
      (Finset.univ.filter fun x => c x = true).card = k ∨
      (Finset.univ.filter fun x => c x = true).card = k + 1}
  let φ : (Sk A k) → ((i : Fin n) → Q i) := fun b i =>
    ⟨fun x => b.1 x.1, by
      have hb := b.2
      simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rw [cnt_eq_sub]; exact hb i⟩
  have hφ : Function.Injective φ := by
    intro b b' h
    apply Subtype.ext; funext x
    obtain ⟨i, hi⟩ := hA.2 x
    have := congrArg (fun f => (f i).1 ⟨x, hi⟩) h
    simpa [φ] using this
  have h1 := Fintype.card_le_of_injective φ hφ
  rw [Fintype.card_pi, Fintype.card_coe] at h1
  calc ((Sk A k).card : ℝ) ≤ ((∏ i, Fintype.card (Q i) : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ∏ i, (Fintype.card (Q i) : ℝ) := by push_cast; rfl
    _ ≤ _ := by
      apply Finset.prod_le_prod
      · intro i _; positivity
      · intro i _
        have hc : Fintype.card (A i) = (A i).card := Fintype.card_coe _
        split_ifs with h2
        · have := card_Q_le (α := A i) k (by rw [hc]; exact h2)
          rw [hc] at this; exact this
        · have := card_Q_le' (α := A i) k
          rw [hc] at this; exact this

lemma sum_card_eq {n m : ℕ} (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) :
    ∑ i, (A i).card = m := by
  rw [← Finset.card_biUnion]
  · have : Finset.univ.biUnion A = Finset.univ := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact hA.2 x
    rw [this, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij; exact hA.1 i j hij

lemma prod_bound {n m : ℕ} (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) :
    ∏ i, (if 2 ≤ (A i).card then 3 / 4 * (2 : ℝ) ^ (A i).card else 2 ^ (A i).card)
      = (3 / 4 : ℝ) ^ (Finset.univ.filter fun i => 2 ≤ (A i).card).card * 2 ^ m := by
  have : ∀ i, (if 2 ≤ (A i).card then 3 / 4 * (2 : ℝ) ^ (A i).card else 2 ^ (A i).card)
      = (if 2 ≤ (A i).card then (3 / 4 : ℝ) else 1) * 2 ^ (A i).card := by
    intro i; split_ifs <;> ring
  simp_rw [this]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, sum_card_eq A hA,
    Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Counting form of the per-allocation bound for normalized allocations. -/
lemma card_EF1_le {n m : ℕ} (hn : 0 < n) (A : Fin n → Finset (Fin m)) (hA : IsAllocation A) :
    ((Finset.univ.filter fun b : Fin m → Bool => IsEF1 (binVal n m b) A).card : ℝ) ≤
      ((m / n : ℕ) + 1 : ℝ) * ((3 / 4 : ℝ) ^ (Finset.univ.filter fun i => 2 ≤ (A i).card).card
        * 2 ^ m) := by
  have hsub : (Finset.univ.filter fun b : Fin m → Bool => IsEF1 (binVal n m b) A) ⊆
      (Finset.range (m / n + 1)).biUnion (Sk A) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ (fun i => cnt b (A i)) hne
    obtain ⟨j0, -, hj0⟩ := Finset.exists_min_image Finset.univ (fun i => (A i).card) hne
    simp only [Finset.mem_biUnion, Finset.mem_range]
    refine ⟨cnt b (A i0), ?_, ?_⟩
    · have h1 : cnt b (A i0) ≤ (A j0).card :=
        (hi0 j0 (Finset.mem_univ _)).trans (cnt_le_card b _)
      have h2 : n * (A j0).card ≤ m := by
        have hs := sum_card_eq A hA
        have : n * (A j0).card ≤ ∑ i, (A i).card := by
          calc n * (A j0).card = ∑ _i : Fin n, (A j0).card := by simp
            _ ≤ _ := Finset.sum_le_sum fun i _ => hj0 i (Finset.mem_univ _)
        omega
      have h3 : (A j0).card ≤ m / n := (Nat.le_div_iff_mul_le hn).2 (by linarith)
      omega
    · simp only [Sk, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      have := spread_of_EF1 b A hb i0 i
      have := hi0 i (Finset.mem_univ _)
      omega
  calc _ ≤ (((Finset.range (m / n + 1)).biUnion (Sk A)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (m / n + 1), ((Sk A k).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (m / n + 1),
          ((3 / 4 : ℝ) ^ (Finset.univ.filter fun i => 2 ≤ (A i).card).card * 2 ^ m) := by
        apply Finset.sum_le_sum; intro k _
        rw [← prod_bound A hA]; exact card_Sk_le A hA k
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring


instance gamma_isProb (m : ℕ) : IsProbabilityMeasure (gammaMeasure m) := by
  unfold gammaMeasure; infer_instance

lemma gamma_apply {m : ℕ} (S : Set (Fin m → Bool)) :
    gammaMeasure m S = ((Finset.univ.filter (· ∈ S)).card : ENNReal) / 2 ^ m := by
  unfold gammaMeasure
  rw [PMF.toMeasure_apply_fintype]
  simp only [Set.indicator, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    div_eq_mul_inv]
  push_cast; rfl

lemma thresholdT_pos (n m : ℕ) : 0 < thresholdT n m := by
  unfold thresholdT; positivity

/-- Per-allocation bound: `P_Γ[A is EF1] ≤ 1/T`. -/
lemma gamma_EF1_le {n m : ℕ} (hn : 0 < n) (hnm : n < m) (A : Fin n → Finset (Fin m))
    (hA : IsAllocation A) :
    gammaMeasure m {b | IsEF1 (binVal n m b) A} ≤ ENNReal.ofReal (1 / thresholdT n m) := by
  obtain ⟨A', hA', hne, hsing, hle⟩ := lemma_3 n m hn hnm A hA
  refine hle.trans ?_
  rw [gamma_apply]
  have hc := card_EF1_le hn A' hA'
  -- count the bundles of size ≥ 2
  have hq : (Finset.univ.filter fun i => 2 ≤ (A' i).card).card = min (m - n) n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n => 2 ≤ (A' i).card)
    have h2 : (Finset.univ.filter fun i : Fin n => ¬ 2 ≤ (A' i).card) =
        Finset.univ.filter fun i => (A' i).card = 1 := by
      apply Finset.filter_congr; intro i _
      have := (hne i).card_pos; omega
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    have : ((Finset.univ.filter fun i => (A' i).card = 1).card : ℤ) + 
      ((Finset.univ.filter fun i => 2 ≤ (A' i).card).card : ℤ) = n := by exact_mod_cast (by omega)
    rw [hsing] at this
    omega
  rw [hq] at hc
  have hpow : (2 : ENNReal) ^ m = ENNReal.ofReal ((2 : ℝ) ^ m) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  have hcard : (((Finset.univ.filter (· ∈ {b | IsEF1 (binVal n m b) A'})).card : ℕ) : ENNReal)
      = ENNReal.ofReal (((Finset.univ.filter fun b : Fin m → Bool =>
          IsEF1 (binVal n m b) A').card : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_natCast]; rfl
  rw [hcard, hpow, ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ (by positivity)]
  unfold thresholdT
  have h43 : (1 : ℝ) / ((1 / (((m / n : ℕ) : ℝ) + 1)) * (4 / 3) ^ min (m - n) n) =
      (((m / n : ℕ) : ℝ) + 1) * (3 / 4) ^ min (m - n) n := by
    rw [one_div_mul_eq_div, one_div_div, div_eq_mul_inv, ← inv_pow]; norm_num
  rw [h43]; linarith

/-- Deterministic adaptivity: success with fewer than `T` proposals happens along the
all-`false` history at an index `t` with `t + 1 < T`. -/
@[simp] lemma obind_some {α β : Type} (a : α) (f : α → Option β) : (some a).bind f = f a := rfl
@[simp] lemma obind_none {α β : Type} (f : α → Option β) : (none : Option α).bind f = none := rfl

lemma hist_none {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) (s : ℕ)
    (h : history alg b s = none) (k : ℕ) : history alg b (s + k) = none := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [← Nat.add_assoc]; simp [history, ih]

lemma hist_succ {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) {s : ℕ} {l : List Bool}
    (h : history alg b s = some l) : history alg b (s + 1) =
      (alg l).map (fun A => l ++ [decide (IsEF1 (binVal n m b) A.1)]) := by
  simp [history, h]

lemma prop_of {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) {s : ℕ} {l : List Bool}
    (h : history alg b s = some l) : proposal alg b s = alg l := by
  unfold proposal; rw [h]; rfl

lemma prop_of_none {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) {s : ℕ}
    (h : history alg b s = none) : proposal alg b s = none := by
  unfold proposal; rw [h]; rfl

lemma first_success {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) (T : ℝ)
    (hs : Succeeds alg b) (hf : MakesFewerThan alg b T) :
    ∃ t : ℕ, ((t : ℝ) + 1 < T) ∧ ∃ A, alg (List.replicate t false) = some A ∧
      IsEF1 (binVal n m b) A.1 := by
  classical
  let t0 := Nat.find hs
  have hspec : ∃ A, proposal alg b t0 = some A ∧ IsEF1 (binVal n m b) A.1 := Nat.find_spec hs
  have hnone : ∀ s, s < t0 → history alg b (s + 1) = none → False := by
    intro s hs1 h
    have := hist_none alg b (s + 1) h (t0 - (s + 1))
    rw [show s + 1 + (t0 - (s + 1)) = t0 by omega] at this
    obtain ⟨A, hA, -⟩ := hspec
    rw [prop_of_none alg b this] at hA; exact absurd hA (by simp)
  have hhist : ∀ s, s ≤ t0 → history alg b s = some (List.replicate s false) := by
    intro s
    induction s with
    | zero => intro _; rfl
    | succ s ih =>
      intro hs1
      have ih' := ih (by omega)
      have hstep := hist_succ alg b ih'
      rcases hA : alg (List.replicate s false) with _ | A
      · exact absurd (by rw [hstep, hA]; rfl) (fun h => hnone s (by omega) h)
      · have hmin := Nat.find_min hs (show s < t0 by omega)
        have hprop : proposal alg b s = some A := by rw [prop_of alg b ih']; exact hA
        have hnot : ¬ IsEF1 (binVal n m b) A.1 := fun h => hmin ⟨A, hprop, h⟩
        rw [hstep, hA]; simp [hnot, List.replicate_succ']
  obtain ⟨t1, ht1, hp1⟩ := hf
  have hlt : t0 < t1 := by
    by_contra hc; push Not at hc
    have h1 := hhist t1 hc
    have hp : alg (List.replicate t1 false) = none := by rw [← prop_of alg b h1]; exact hp1
    rcases Nat.lt_or_ge t1 t0 with h | h
    · exact hnone t1 h (by rw [hist_succ alg b h1, hp]; rfl)
    · have : t1 = t0 := le_antisymm hc h
      obtain ⟨A, hA, -⟩ := hspec
      rw [← this, prop_of alg b h1, hp] at hA; exact absurd hA (by simp)
  obtain ⟨A, hA, hEF⟩ := hspec
  refine ⟨t0, ?_, A, ?_, hEF⟩
  · have : ((t0 + 1 : ℕ) : ℝ) ≤ t1 := by exact_mod_cast hlt
    push_cast at this; linarith
  · rw [← prop_of alg b (hhist t0 le_rfl)]; exact hA


instance alloc_countable (n m : ℕ) : Countable (Allocation n m) := by
  unfold Allocation; infer_instance

lemma core_cover {n m : ℕ} (hn : 0 < n) (hnm : n < m) (Ω : Type) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (alg : Ω → MembershipAlg n m)
    (hmeas : ∀ (h : List Bool) (a : Option (Allocation n m)), MeasurableSet {ω | alg ω h = a})
    (hfew : ∀ ω b, MakesFewerThan (alg ω) b (thresholdT n m)) :
    ∃ C : Set ((Fin m → Bool) × Ω), MeasurableSet C ∧
      {p | Succeeds (alg p.2) p.1} ⊆ C ∧ (gammaMeasure m).prod μ C < 1 := by
  set T := thresholdT n m with hTdef
  have hT : 0 < T := thresholdT_pos n m
  set N := ⌈T⌉₊ - 1 with hN
  have hNT : (N : ℝ) < T := by
    have h1 := Nat.ceil_lt_add_one hT.le
    rcases Nat.eq_zero_or_pos ⌈T⌉₊ with h0 | h0
    · have : N = 0 := by omega
      rw [this]; simpa using hT
    · have : ((N + 1 : ℕ) : ℝ) = (⌈T⌉₊ : ℝ) := by congr 1; omega
      push_cast at this; linarith
  let E : Allocation n m → Set (Fin m → Bool) := fun A => {b | IsEF1 (binVal n m b) A.1}
  let W : ℕ → Allocation n m → Set Ω := fun t A => {ω | alg ω (List.replicate t false) = some A}
  refine ⟨⋃ t ∈ Finset.range N, ⋃ A, E A ×ˢ W t A, ?_, ?_, ?_⟩
  · refine Finset.measurableSet_biUnion _ fun t _ => MeasurableSet.iUnion fun A => ?_
    exact (Set.toFinite _).measurableSet.prod (hmeas _ _)
  · rintro ⟨b, ω⟩ hp
    obtain ⟨t, ht, A, hA, hEF⟩ := first_success (alg ω) b T hp (hfew ω b)
    simp only [Set.mem_iUnion, Set.mem_prod, Finset.mem_range]
    refine ⟨t, ?_, A, hEF, hA⟩
    have h1 : (t : ℝ) + 1 < ⌈T⌉₊ := lt_of_lt_of_le ht (Nat.le_ceil T)
    have : t + 1 < ⌈T⌉₊ := by exact_mod_cast h1
    omega
  · have hstep : ∀ t, (gammaMeasure m).prod μ (⋃ A, E A ×ˢ W t A) ≤ ENNReal.ofReal (1 / T) := by
      intro t
      calc (gammaMeasure m).prod μ (⋃ A, E A ×ˢ W t A)
          ≤ ∑' A, (gammaMeasure m).prod μ (E A ×ˢ W t A) := measure_iUnion_le _
        _ = ∑' A, gammaMeasure m (E A) * μ (W t A) := by
            congr 1; funext A; exact Measure.prod_prod _ _
        _ ≤ ∑' A, ENNReal.ofReal (1 / T) * μ (W t A) := by
            refine ENNReal.tsum_le_tsum fun A => ?_
            gcongr
            exact gamma_EF1_le hn hnm A.1 A.2
        _ = ENNReal.ofReal (1 / T) * μ (⋃ A, W t A) := by
            rw [ENNReal.tsum_mul_left, measure_iUnion]
            · intro A A' hAA'
              rw [Function.onFun, Set.disjoint_left]
              intro ω h1 h2
              simp only [W, Set.mem_setOf_eq] at h1 h2
              rw [h1] at h2; exact hAA' (Option.some_injective _ h2)
            · intro A; exact hmeas _ _
        _ ≤ ENNReal.ofReal (1 / T) * 1 := by gcongr; exact prob_le_one
        _ = ENNReal.ofReal (1 / T) := mul_one _
    calc (gammaMeasure m).prod μ (⋃ t ∈ Finset.range N, ⋃ A, E A ×ˢ W t A)
        ≤ ∑ t ∈ Finset.range N, (gammaMeasure m).prod μ (⋃ A, E A ×ˢ W t A) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _t ∈ Finset.range N, ENNReal.ofReal (1 / T) := Finset.sum_le_sum fun t _ => hstep t
      _ = ENNReal.ofReal (N * (1 / T)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < 1 := by
          rw [ENNReal.ofReal_lt_one, mul_one_div, div_lt_one hT]; exact hNT

end LearnFairAlloc.T5

open LearnFairAlloc LearnFairAlloc.T5 in
theorem solution (n m : ℕ) (hn : 0 < n) (hnm : n < m) :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (alg : Ω → MembershipAlg n m),
        (∀ (h : List Bool) (a : Option (Allocation n m)), MeasurableSet {ω | alg ω h = a}) →
        (∀ ω b, MakesFewerThan (alg ω) b (thresholdT n m)) →
        ((gammaMeasure m).prod μ) {p | Succeeds (alg p.2) p.1} < 1) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (alg : Ω → MembershipAlg n m),
        (∀ (h : List Bool) (a : Option (Allocation n m)), MeasurableSet {ω | alg ω h = a}) →
        (∀ b : Fin m → Bool, μ {ω | Succeeds (alg ω) b} = 1) →
        ∃ ω b, ∀ t : ℕ, (t : ℝ) < thresholdT n m → proposal (alg ω) b t ≠ none) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ _ alg hmeas hfew
    obtain ⟨C, -, hsub, hC⟩ := core_cover hn hnm Ω μ alg hmeas hfew
    exact lt_of_le_of_lt (measure_mono hsub) hC
  · intro Ω _ μ _ alg hmeas hsucc
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hCm, hsub, hC⟩ := core_cover hn hnm Ω μ alg hmeas hcon
    have hge : 1 ≤ (gammaMeasure m).prod μ C := by
      rw [Measure.prod_apply hCm]
      calc (1 : ENNReal) = ∫⁻ _x, 1 ∂(gammaMeasure m) := by simp
        _ ≤ _ := by
          apply lintegral_mono
          intro b
          rw [← hsucc b]
          apply measure_mono
          intro ω hω
          exact hsub (show (b, ω) ∈ {p : (Fin m → Bool) × Ω | Succeeds (alg p.2) p.1} from hω)
    exact absurd hC (not_lt.2 hge)
