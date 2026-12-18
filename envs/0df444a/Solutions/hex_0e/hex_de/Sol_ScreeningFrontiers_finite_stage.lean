-- Prove2me | solution 1 for ScreeningFrontiers.finite_stage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:37.641514+00:00
-- url     : https://prove2.me/submissions/b12c472d-26ca-4bd6-a47c-747e4c5736a7

import Theorems.hex_9b.hex_2a.Thm_ScreeningFrontiers_fin_downward_sufficiency
import Theorems.hex_83.hex_a1.Thm_ScreeningFrontiers_loc_binding_ic
import Theorems.hex_bc.hex_9c.Thm_ScreeningFrontiers_purify_chain

open MeasureTheory Set ScreeningFrontiers

lemma fs_swap (n : ℕ) (a e d : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (a i - e i * ∑ j ∈ Finset.range i, d j) =
      ∑ j ∈ Finset.range n, (a j - (∑ i ∈ Finset.Ico (j + 1) n, e i) * d j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : ∀ j ∈ Finset.range n, (a j - (∑ i ∈ Finset.Ico (j + 1) (n + 1), e i) * d j) =
        (a j - (∑ i ∈ Finset.Ico (j + 1) n, e i) * d j) - e n * d j := by
      intro j hj
      rw [Finset.sum_Ico_succ_top (by simp at hj; omega)]
      ring
    rw [Finset.sum_congr rfl h1, Finset.mul_sum, Finset.Ico_self, Finset.sum_empty]
    simp only [Finset.sum_sub_distrib]
    ring

theorem solution {X : Type*} [MeasurableSpace X]
    (n : ℕ) (t m lw : ℕ → ℝ) (ht : ∀ i j, i < j → j < n → t i < t j)
    (hm : ∀ i < n, 0 ≤ m i) (hlw0 : ∀ i < n, 0 ≤ lw i)
    (hlw : ∀ i j, i ≤ j → j < n → lw j ≤ lw i)
    (hsum : ∑ i ∈ Finset.range n, m i * lw i ≤ ∑ i ∈ Finset.range n, m i)
    (v : X → ℝ → ℝ) (Y : Set X) (hYne : Y.Nonempty) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (V : ℝ) (hvB : ∀ x, ∀ i < n, |v x (t i)| ≤ V)
    (hvmeas : ∀ i < n, Measurable (fun x => v x (t i)))
    (hvmono : ∀ y ∈ Y, ∀ i j, i ≤ j → j < n → v y (t i) ≤ v y (t j))
    (hsid : ∀ y ∈ Y, ∀ y' ∈ Y, r y y' → ∀ i j, i ≤ j → j < n →
      v y' (t i) - v y (t i) ≤ v y' (t j) - v y (t j))
    (ψ : X → ℝ) (hψ : Measurable ψ) (hψr : ∀ y ∈ Y, ∀ y' ∈ Y, ψ y ≤ ψ y' → r y y')
    (hrψ : ∀ y ∈ Y, ∀ y' ∈ Y, r y y' → ψ y ≤ ψ y')
    (β : ℕ → Measure X) (hβ : ∀ i < n, IsLotteryOn Y (β i))
    (hβtot : ∀ i < n, ∀ j < n, stLE r Y (β i) (β j) ∨ stLE r Y (β j) (β i))
    (p : ℕ → ℝ)
    (hdic : ∀ i < n, ∀ j < i, lotteryValue v (β j) (t i) - p j ≤ lotteryValue v (β i) (t i) - p i)
    (hir : ∀ i < n, 0 ≤ lotteryValue v (β i) (t i) - p i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (y : ℕ → X) (q : ℕ → ℝ), (∀ i < n, y i ∈ Y) ∧
      (∀ i < n, ∀ j < n, v (y j) (t i) - q j ≤ v (y i) (t i) - q i) ∧
      (∀ i < n, 0 ≤ v (y i) (t i) - q i) ∧ (∀ i < n, v (y i) (t i) - q i ≤ 2 * V) ∧
      (∀ i < n, |q i| ≤ 3 * V) ∧
      ∑ i ∈ Finset.range n, m i * (lw i * (lotteryValue v (β i) (t i) - p i) + p i) ≤
        ∑ i ∈ Finset.range n, m i * (lw i * (v (y i) (t i) - q i) + q i) + ε := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨fun _ => hYne.some, fun _ => 0, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun i hi => absurd hi (by omega), ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty]
    linarith
  obtain ⟨x0, hx0⟩ := hYne
  have hV : 0 ≤ V := le_trans (abs_nonneg _) (hvB x0 0 hn)
  have hint : ∀ i < n, ∀ k < n, Integrable (fun x => v x (t k)) (β i) := by
    intro i hi k hk
    have := (hβ i hi).1
    exact Integrable.of_bound (hvmeas k hk).aestronglyMeasurable V
      (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using hvB x k hk))
  have hae : ∀ i < n, ∀ᵐ x ∂(β i), x ∈ Y := by
    intro i hi; rw [ae_iff]; exact (hβ i hi).2
  -- Step A: downward sufficiency on the lotteries
  obtain ⟨σ, hσn, hσle, hA⟩ := fin_downward_sufficiency n t m lw ht hm hlw0 hlw hsum
    (lotteryValue v) (stLE r Y) β
    (fun i _ h _ _ _ => le_rfl)
    (fun i _ j _ k _ hij hjk h h1 h2 h3 => le_trans (hij h h1 h2 h3) (hjk h h1 h2 h3))
    hβtot
    (by
      intro i hi j hj hij k l hkl hl
      have hk : k < n := lt_of_le_of_lt hkl hl
      have := hij (fun x => v x (t l) - v x (t k)) ((hvmeas l hl).sub (hvmeas k hk))
        ⟨2 * V, fun x => by
          have h1 := abs_le.1 (hvB x l hl); have h2 := abs_le.1 (hvB x k hk)
          rw [abs_le]; constructor <;> linarith⟩
        (fun x hx y hy hxy => by have := hsid x hx y hy hxy k l hkl hl; linarith)
      rw [integral_sub (hint i hi l hl) (hint i hi k hk),
        integral_sub (hint j hj l hl) (hint j hj k hk)] at this
      unfold lotteryValue
      linarith)
    (by
      intro i hi k l hkl hl
      unfold lotteryValue
      apply integral_mono_ae (hint i hi k (lt_of_le_of_lt hkl hl)) (hint i hi l hl)
      filter_upwards [hae i hi] with x hx
      exact hvmono x hx k l hkl hl)
    p hdic hir
  -- Step B: the objective as a sum of expectations
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ j, c j = ∑ i ∈ Finset.Ico (j + 1) n, m i * (1 - lw i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, ∀ j, s j = min (j + 1) (n - 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → X → ℝ, ∀ j x,
      g j x = m j * v x (t j) - c j * (v x (t (s j)) - v x (t j)) := ⟨_, fun _ _ => rfl⟩
  have hsn : ∀ j < n, s j < n := fun j hj => by rw [hs]; omega
  have hcs : ∀ j < n, ∀ F : ℕ → ℝ, c j * (F (j + 1) - F j) = c j * (F (s j) - F j) := by
    intro j hj F
    by_cases h : j + 1 < n
    · rw [show s j = j + 1 by rw [hs]; omega]
    · have : c j = 0 := by
        rw [hc, Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      rw [this]; ring
  have hgint : ∀ j < n, ∫ x, g j x ∂(β (σ j)) = m j * lotteryValue v (β (σ j)) (t j) -
      c j * (lotteryValue v (β (σ j)) (t (s j)) - lotteryValue v (β (σ j)) (t j)) := by
    intro j hj
    have hσ := hσn j hj
    simp only [hg]
    have I1 : Integrable (fun x => m j * v x (t j)) (β (σ j)) := (hint _ hσ j hj).const_mul _
    have I2 : Integrable (fun x => v x (t (s j)) - v x (t j)) (β (σ j)) :=
      (hint _ hσ _ (hsn j hj)).sub (hint _ hσ j hj)
    have I3 : Integrable (fun x => c j * (v x (t (s j)) - v x (t j))) (β (σ j)) := I2.const_mul _
    rw [integral_sub I1 I3, integral_const_mul, integral_const_mul,
      integral_sub (hint _ hσ _ (hsn j hj)) (hint _ hσ j hj)]
    rfl
  have hB : ∑ i ∈ Finset.range n, m i * (lotteryValue v (β (σ i)) (t i) - (1 - lw i) *
          ∑ j ∈ Finset.range i,
            (lotteryValue v (β (σ j)) (t (j + 1)) - lotteryValue v (β (σ j)) (t j)))
      = ∑ j ∈ Finset.range n, ∫ x, g j x ∂(β (σ j)) := by
    rw [Finset.sum_congr rfl (fun i _ => show m i * (lotteryValue v (β (σ i)) (t i) - (1 - lw i) *
          ∑ j ∈ Finset.range i,
            (lotteryValue v (β (σ j)) (t (j + 1)) - lotteryValue v (β (σ j)) (t j))) =
          m i * lotteryValue v (β (σ i)) (t i) - (m i * (1 - lw i)) *
          ∑ j ∈ Finset.range i,
            (lotteryValue v (β (σ j)) (t (j + 1)) - lotteryValue v (β (σ j)) (t j)) by ring)]
    rw [fs_swap]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n := Finset.mem_range.1 hj
    rw [hgint j hj', ← hc j]
    have := hcs j hj' (fun k => lotteryValue v (β (σ j)) (t k))
    linarith
  -- Step C: purification
  have hgmeas : ∀ i < n, Measurable (g i) := by
    intro i hi
    have : g i = fun x => m i * v x (t i) - c i * (v x (t (s i)) - v x (t i)) := funext (hg i)
    rw [this]
    exact ((hvmeas i hi).const_mul _).sub
      (((hvmeas _ (hsn i hi)).sub (hvmeas i hi)).const_mul _)
  have hgbd : ∃ C, ∀ i < n, ∀ x, |g i x| ≤ C := by
    refine ⟨∑ k ∈ Finset.range n, (|m k| * V + |c k| * (2 * V)), fun i hi x => ?_⟩
    have h1 : |g i x| ≤ |m i| * V + |c i| * (2 * V) := by
      rw [hg]
      have a1 := abs_le.1 (hvB x i hi); have a2 := abs_le.1 (hvB x (s i) (hsn i hi))
      have h3 := norm_sub_le (m i * v x (t i)) (c i * (v x (t (s i)) - v x (t i)))
      simp only [Real.norm_eq_abs, abs_mul] at h3
      have h4 : |v x (t (s i)) - v x (t i)| ≤ 2 * V := by
        rw [abs_le]; constructor <;> linarith
      have h5 : |m i| * |v x (t i)| ≤ |m i| * V :=
        mul_le_mul_of_nonneg_left (hvB x i hi) (abs_nonneg _)
      have h6 : |c i| * |v x (t (s i)) - v x (t i)| ≤ |c i| * (2 * V) :=
        mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
      linarith
    refine h1.trans ?_
    exact Finset.single_le_sum (f := fun k => |m k| * V + |c k| * (2 * V))
      (fun k _ => add_nonneg (mul_nonneg (abs_nonneg _) hV)
        (mul_nonneg (abs_nonneg _) (by linarith))) (Finset.mem_range.2 hi)
  obtain ⟨y, hyY, hyψ, hC⟩ := purify_chain Y ⟨x0, hx0⟩ ψ hψ n (fun i => β (σ i))
    (fun i hi => hβ (σ i) (hσn i hi))
    (fun i hi h hmeas hbd hmon => hσle i (i + 1) (by omega) hi h hmeas hbd
      (fun x hx y hy hxy => hmon x hx y hy (hrψ x hx y hy hxy)))
    g hgmeas hgbd ε hε
  -- Step D: local binding payments on the deterministic chain
  obtain ⟨hIC, hIR, hUb⟩ := loc_binding_ic n t ht v y
    (fun i j hij hj k l hkl hl => hsid (y i) (hyY i (by omega)) (y j) (hyY j hj)
       (hψr _ (hyY i (by omega)) _ (hyY j hj) (hyψ i j hij hj)) k l hkl hl)
    (fun i hi k l hkl hl => hvmono (y i) (hyY i hi) k l hkl hl)
  obtain ⟨U, hU⟩ : ∃ U : ℕ → ℝ, ∀ i,
      U i = ∑ k ∈ Finset.range i, (v (y k) (t (k + 1)) - v (y k) (t k)) := ⟨_, fun _ => rfl⟩
  simp only [← hU] at hIC hIR hUb
  have hD : ∑ i ∈ Finset.range n,
      m i * (lw i * (v (y i) (t i) - (v (y i) (t i) - U i)) + (v (y i) (t i) - U i)) =
      ∑ j ∈ Finset.range n, g j (y j) := by
    rw [Finset.sum_congr rfl (fun i _ => show
        m i * (lw i * (v (y i) (t i) - (v (y i) (t i) - U i)) + (v (y i) (t i) - U i)) =
        m i * v (y i) (t i) - (m i * (1 - lw i)) *
          ∑ k ∈ Finset.range i, (v (y k) (t (k + 1)) - v (y k) (t k)) by rw [← hU]; ring)]
    rw [fs_swap]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n := Finset.mem_range.1 hj
    rw [hg, ← hc j]
    have := hcs j hj' (fun k => v (y j) (t k))
    linarith
  refine ⟨y, fun i => v (y i) (t i) - U i, hyY, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    have := hIC i hi j hj
    beta_reduce
    linarith
  · intro i hi
    have := hIR i hi
    beta_reduce
    linarith
  · intro i hi
    have h1 := hUb i hi
    have a1 := abs_le.1 (hvB (y i) i hi); have a2 := abs_le.1 (hvB (y i) 0 hn)
    beta_reduce
    linarith
  · intro i hi
    have h0 := hIR i hi
    have h1 := hUb i hi
    have a1 := abs_le.1 (hvB (y i) i hi); have a2 := abs_le.1 (hvB (y i) 0 hn)
    beta_reduce
    rw [abs_le]; constructor <;> linarith
  · beta_reduce
    rw [hD]
    linarith [hA, hB, hC]
