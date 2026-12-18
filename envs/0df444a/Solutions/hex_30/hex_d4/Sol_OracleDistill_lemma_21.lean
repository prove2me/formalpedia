-- Prove2me | solution 1 for OracleDistill.lemma_21
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:32:25.319421+00:00
-- url     : https://prove2.me/submissions/a9f31682-042c-4976-9b3a-64b755526586

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2
import Definitions.hex_b1.hex_d1.Def_OracleDistill_IidProtocol
import Theorems.hex_96.hex_7d.Thm_OracleDistill_lemma_20

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L21

lemma thr_le (α αseq h B ν : ℝ) : thr α αseq h B ν ≤ 3 / 4 := by
  unfold thr
  by_cases hne : {p : ℝ | p ∈ Set.Ioo 0 (3 / 4) ∧ BelowThr α αseq h B ν p}.Nonempty
  · exact csSup_le hne (fun p hp => hp.1.2.le)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; norm_num

lemma bDecay_cases {n : ℕ} (Θ : Bits n → ℂ) (r rseq : ℕ) :
    bDecay Θ r rseq = ⊤ ∨ ∃ x : ℝ, bDecay Θ r rseq = (x : EReal) := by
  unfold bDecay
  dsimp only
  split_ifs
  · left; rfl
  · right; exact ⟨_, rfl⟩
  · left; rfl

/-- `log₂ n / n → 0` along the naturals, with an additive constant. -/
lemma log_small (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C + 2 * Real.logb 2 n < δ * n := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => C / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
  have h4 : Tendsto (fun n : ℕ => C / n + 2 / Real.log 2 * (Real.log n / n)) atTop (𝓝 0) := by
    have := h3.add (h2.const_mul (2 / Real.log 2))
    simpa using this
  have hev := h4.eventually (gt_mem_nhds hδ)
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : C / n + 2 / Real.log 2 * (Real.log n / n) = (C + 2 * Real.logb 2 n) / n := by
    unfold Real.logb; field_simp
  rw [e, div_lt_iff₀ hn0] at hn
  linarith

/-- The left-hand side of (C35) is eventually below any `θ > h + ν`. -/
lemma lhs_eventually (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 3 / 4) (h ν θ : ℝ) (hh : 0 < h)
    (hν0 : 0 ≤ ν) (hθ : h + ν < θ) (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1)
    (hν : decayRate ϵ = (ν : EReal)) (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (η : ℕ → ℝ) (hη : ∀ n, 0 < η n)
    (hhη : limsup (fun n : ℕ => ((Real.logb 2 (1 / η n) / n : ℝ) : EReal)) atTop ≤ (h : EReal)) :
    ∀ᶠ n : ℕ in atTop,
      Real.logb 2 (48 * n * (L0iid p (η n) (m n) (ϵ n) + 1) / ϵ n) / n < θ := by
  set δ := (θ - h - ν) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hA : ∀ᶠ n : ℕ in atTop, Real.logb 2 (1 / η n) / n < h + δ := by
    have : limsup (fun n : ℕ => ((Real.logb 2 (1 / η n) / n : ℝ) : EReal)) atTop <
        ((h + δ : ℝ) : EReal) := lt_of_le_of_lt hhη (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [eventually_lt_of_limsup_lt this] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  have hE : ∀ᶠ n : ℕ in atTop, Real.logb 2 (1 / ϵ n) / n < ν + δ := by
    have : limsup (fun n : ℕ => ((Real.logb 2 (1 / ϵ n) / n : ℝ) : EReal)) atTop <
        ((ν + δ : ℝ) : EReal) := by
      have h1 : decayRate ϵ = limsup (fun n : ℕ => ((Real.logb 2 (1 / ϵ n) / n : ℝ) : EReal)) atTop := rfl
      rw [← h1, hν]
      exact EReal.coe_lt_coe_iff.mpr (by linarith)
    filter_upwards [eventually_lt_of_limsup_lt this] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  have hM : ∀ᶠ n : ℕ in atTop, Real.logb 2 (m n) / n < δ :=
    hm.eventually (gt_mem_nhds hδ0)
  set pt := 2 * p / 3 with hpt
  have hpt0 : 0 ≤ pt := by rw [hpt]; linarith
  have hpt1 : pt < 1 / 2 := by rw [hpt]; linarith
  set K := 16 * (3 - 2 * pt) / (1 - 2 * pt) ^ 2 with hK
  have hK0 : 0 < K := by
    rw [hK]; apply div_pos (by linarith); have : 0 < 1 - 2 * pt := by linarith
    positivity
  set C' := 4 + ν + 2 * δ with hC'
  have hC'0 : 0 < C' := by rw [hC']; linarith
  set C0 := Real.logb 2 48 + Real.logb 2 (K + 1) + 1 + Real.logb 2 C' with hC0
  filter_upwards [hA, hE, hM, log_small C0 δ hδ0, eventually_ge_atTop 1] with n hAn hEn hMn hLn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hε0, hε1⟩ := hϵ n
  have hη0 := hη n
  have hmn : (1 : ℝ) ≤ m n := by exact_mod_cast hm1 n
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hn0] at hAn hEn hMn
  -- the logarithm `L = ln(12m/ε)`
  set L := Real.log (12 * m n / ϵ n) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε0]; nlinarith)
  have hLsplit : L = Real.log 12 + Real.log (m n) + Real.log (1 / ϵ n) := by
    rw [hL, div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity)]
  have hlog12 : Real.log 12 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h1 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    norm_num at h1
    linarith
  have hl2lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlogm : Real.log (m n) < δ * n := by
    have : Real.log (m n) = Real.logb 2 (m n) * Real.log 2 := by
      unfold Real.logb; field_simp
    rw [this]
    have hm0 : 0 ≤ Real.logb 2 (m n) := Real.logb_nonneg (by norm_num) hmn
    nlinarith
  have hloge : Real.log (1 / ϵ n) < (ν + δ) * n := by
    have : Real.log (1 / ϵ n) = Real.logb 2 (1 / ϵ n) * Real.log 2 := by
      unfold Real.logb; field_simp
    rw [this]
    have he0 : 0 ≤ Real.logb 2 (1 / ϵ n) :=
      Real.logb_nonneg (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
    have : (0 : ℝ) ≤ (ν + δ) * n := by positivity
    nlinarith
  have hL1 : L + 1 < C' * n := by
    rw [hLsplit, hC']
    have : (4 : ℝ) ≤ 4 * n := by linarith
    linarith
  -- `L₀ + 1 ≤ (K+1)(1/η+1)(L+1)`
  have hL0iid : L0iid p (η n) (m n) (ϵ n) = K * (1 / η n) * L := by
    unfold L0iid; rw [hK, hpt, hL]
  have hbound : L0iid p (η n) (m n) (ϵ n) + 1 ≤ (K + 1) * (1 / η n + 1) * (L + 1) := by
    rw [hL0iid]
    have h1 : 0 ≤ 1 / η n := by positivity
    have hexp : (K + 1) * (1 / η n + 1) = K * (1 / η n) + (K + 1 / η n + 1) := by ring
    have hKη : 0 ≤ K * (1 / η n) := mul_nonneg hK0.le h1
    have e1 : K * (1 / η n) ≤ (K + 1) * (1 / η n + 1) := by rw [hexp]; linarith
    have e2 : 1 ≤ (K + 1) * (1 / η n + 1) := by rw [hexp]; linarith
    calc K * (1 / η n) * L + 1 ≤ (K + 1) * (1 / η n + 1) * L + (K + 1) * (1 / η n + 1) :=
          add_le_add (mul_le_mul_of_nonneg_right e1 hL0) e2
      _ = (K + 1) * (1 / η n + 1) * (L + 1) := by ring
  have hpos1 : 0 < L0iid p (η n) (m n) (ϵ n) + 1 := by
    rw [hL0iid]; have : 0 ≤ K * (1 / η n) * L := by positivity
    linarith
  -- `log₂(1/η + 1) ≤ 1 + max(log₂(1/η), 0)`
  have hlogη : Real.logb 2 (1 / η n + 1) < 1 + (h + δ) * n := by
    have hmax : 1 / η n + 1 ≤ 2 * max (1 / η n) 1 := by
      rcases le_total (1 / η n) 1 with h1 | h1
      · rw [max_eq_right h1]; linarith
      · rw [max_eq_left h1]; linarith
    have h2 : Real.logb 2 (1 / η n + 1) ≤ 1 + Real.logb 2 (max (1 / η n) 1) := by
      calc Real.logb 2 (1 / η n + 1) ≤ Real.logb 2 (2 * max (1 / η n) 1) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hmax
        _ = 1 + Real.logb 2 (max (1 / η n) 1) := by
            rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
    have h3 : Real.logb 2 (max (1 / η n) 1) < (h + δ) * n := by
      rcases le_total (1 / η n) 1 with h1 | h1
      · rw [max_eq_right h1, Real.logb_one]; positivity
      · rw [max_eq_left h1]; exact hAn
    linarith
  have hlogL : Real.logb 2 (L + 1) ≤ Real.logb 2 C' + Real.logb 2 n := by
    rw [← Real.logb_mul hC'0.ne' hn0.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) hL1.le
  have hlogsum : Real.logb 2 (L0iid p (η n) (m n) (ϵ n) + 1) ≤
      Real.logb 2 (K + 1) + Real.logb 2 (1 / η n + 1) + Real.logb 2 (L + 1) := by
    calc Real.logb 2 (L0iid p (η n) (m n) (ϵ n) + 1)
        ≤ Real.logb 2 ((K + 1) * (1 / η n + 1) * (L + 1)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos1 hbound
      _ = _ := by
          rw [Real.logb_mul (by positivity) (by linarith), Real.logb_mul (by positivity) (by positivity)]
  have hmain : Real.logb 2 (48 * n * (L0iid p (η n) (m n) (ϵ n) + 1) / ϵ n) =
      Real.logb 2 48 + Real.logb 2 n + Real.logb 2 (L0iid p (η n) (m n) (ϵ n) + 1) +
        Real.logb 2 (1 / ϵ n) := by
    rw [div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) hpos1.ne', Real.logb_mul (by norm_num) hn0.ne']
  rw [hmain, div_lt_iff₀ hn0]
  rw [hC0] at hLn
  have hθeq : θ = h + ν + 4 * δ := by rw [hδ]; ring
  rw [hθeq]
  have hδn : 0 < δ * n := mul_pos hδ0 hn0
  have e1 : (h + ν + 4 * δ) * (n : ℝ) = (h + δ) * n + (ν + δ) * n + δ * n + δ * n := by ring
  rw [e1]
  linarith [hlogsum, hlogη, hlogL, hEn, hLn, hδn]

lemma two_bDecay {n : ℕ} (Θ : Bits n → ℂ) (r rseq : ℕ) :
    2 * bDecay Θ r rseq = ⊤ ∨ ∃ x : ℝ, 2 * bDecay Θ r rseq = (x : EReal) := by
  rcases bDecay_cases Θ r rseq with h | ⟨x, hx⟩
  · left; rw [h]; exact EReal.mul_top_of_pos (by norm_num)
  · right; refine ⟨2 * x, ?_⟩; rw [hx, EReal.coe_mul]; rfl

lemma klB_zero (a : ℝ) (ha : a ≠ 0) : klB a 0 = ⊤ := by
  unfold klB klTerm
  rw [if_neg ha, if_pos rfl]
  by_cases h1 : 1 - a = 0
  · rw [if_pos h1]; simp
  · rw [if_neg h1, if_neg (by norm_num : (1 : ℝ) - 0 ≠ 0)]
    exact EReal.top_add_coe _

lemma E0_zero (α αseq : ℝ) (hα : 0 < α) : E0 0 α αseq = ⊤ := by
  unfold E0
  apply le_antisymm le_top
  apply le_iInf₂
  intro l hl
  rw [klB_zero l (by linarith [hl.1]), EReal.top_sub_coe]

end L21

/-- **Lemma 21** (Constant threshold for the conditions of Lemma 19; arXiv:2609.31596v1, Lemma 21,
p. 56). For any constants `α`, `α_seq`, precision `ϵ = ϵ(n) ∈ (0, 1)` and `m` with `log₂ m = o(n)`,
let the query states satisfy the EOC for `r = ⌊αn⌋` errors with matched query power `η`. Suppose
`ν = limsup (1/n) log₂(1/ϵ) < ∞`, `h ≥ limsup (1/n) log₂(1/η)`, `B ≤ liminf 2b(n)` (C41), for
constants `h > 0`, `B ≥ 0` such that `α, α_seq, h, B, ν` satisfy condition (i) or (ii) of Lemma 20,
and let `p_th` be the threshold of that lemma. Then for every constant `p < p_th` and all
sufficiently large `n`, the three conditions of Lemma 19 hold: `p < 3/4`, `p_eff ≤ min{α_seq, 1/2}`,
and (C35).
Encoded: `p ≥ 0`; `ν` is a real number equal to the limsup; `η(n) > 0`; `m(n) ≥ 1`. -/
theorem solution (α αseq h B ν : ℝ) (hh : 0 < h) (hB : 0 ≤ B)
    (hcond : (0 < α ∧ α < αseq ∧ αseq ≤ 1 / 2) ∨ (0 < α ∧ α ≤ 1 / 2 ∧ αseq = 1 ∧ B - 1 < h + ν))
    (ϵ : ℕ → ℝ) (hϵ : ∀ n, 0 < ϵ n ∧ ϵ n < 1) (hν : decayRate ϵ = (ν : EReal))
    (m : ℕ → ℕ) (hm1 : ∀ n, 1 ≤ m n) (hm : LogLittleO m)
    (Θs : (n : ℕ) → Bits n → ℂ) (hEOC : ∀ n, EOC (Θs n) (Nat.floor (α * n)))
    (hη : ∀ n, 0 < matchedPower (Θs n))
    (hhη : limsup (fun n : ℕ => ((Real.logb 2 (1 / matchedPower (Θs n)) / n : ℝ) : EReal)) atTop
      ≤ (h : EReal))
    (hBb : (B : EReal) ≤ liminf (fun n : ℕ =>
      2 * bDecay (Θs n) (Nat.floor (α * n)) (Nat.floor (αseq * n))) atTop)
    (p : ℝ) (hp0 : 0 ≤ p) (hp : p < thr α αseq h B ν) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, p < 3 / 4 ∧ peffOf p ≤ min αseq (1 / 2) ∧
      Cond35 (Θs n) (Nat.floor (α * n)) (Nat.floor (αseq * n)) (m n) α αseq p (ϵ n) := by
  have hp34 : p < 3 / 4 := lt_of_lt_of_le hp (L21.thr_le _ _ _ _ _)
  have hα0 : 0 < α := by rcases hcond with h1 | h1 <;> exact h1.1
  have hαs0 : 0 < αseq := by
    rcases hcond with h1 | h1
    · linarith [h1.1, h1.2.1]
    · rw [h1.2.2.1]; norm_num
  -- `ν ≥ 0`
  have hν0 : 0 ≤ ν := by
    have h1 : (0 : EReal) ≤ decayRate ϵ := by
      apply le_limsup_of_frequently_le'
      apply Filter.Frequently.of_forall
      intro n
      apply EReal.coe_nonneg.mpr
      apply div_nonneg _ (Nat.cast_nonneg n)
      apply Real.logb_nonneg (by norm_num)
      rw [le_div_iff₀ (hϵ n).1]; linarith [(hϵ n).2]
    rw [hν] at h1
    exact EReal.coe_nonneg.mp h1
  -- the threshold inequality at `p`
  have hkey : peffOf p ≤ min αseq (1 / 2) ∧ ((h + ν : ℝ) : EReal) <
      min ((B : EReal) + E0 (peffOf p) α αseq) (klB αseq (peffOf p)) := by
    rcases eq_or_lt_of_le hp0 with hpz | hppos
    · subst hpz
      have hz : peffOf 0 = 0 := by unfold peffOf; ring
      rw [hz, L21.E0_zero α αseq hα0, L21.klB_zero αseq hαs0.ne']
      refine ⟨le_min hαs0.le (by norm_num), ?_⟩
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot B), min_self]
      exact EReal.coe_lt_top _
    · have hpmem : p ∈ Set.Ioo (0 : ℝ) (3 / 4) := ⟨hppos, hp34⟩
      have h20 := (lemma_20 α αseq h B ν hh hB hν0 hcond).2.2.2 p hpmem
      obtain ⟨hb1, hb2⟩ := h20.mp hp
      refine ⟨le_min hb1 ?_, hb2⟩
      unfold peffOf; nlinarith [hpmem.1, hpmem.2, sq_nonneg (4 * p / 3 - 1)]
  obtain ⟨hpeff, hM⟩ := hkey
  obtain ⟨θ, hθ1, hθ2⟩ := EReal.lt_iff_exists_real_btwn.mp hM
  have hθ1' : h + ν < θ := EReal.coe_lt_coe_iff.mp hθ1
  have hθB : (θ : EReal) < (B : EReal) + E0 (peffOf p) α αseq := lt_of_lt_of_le hθ2 (min_le_left _ _)
  have hθD : (θ : EReal) < klB αseq (peffOf p) := lt_of_lt_of_le hθ2 (min_le_right _ _)
  -- the left-hand side is eventually below `θ`
  have hL := L21.lhs_eventually p hp0 hp34 h ν θ hh hν0 hθ1' ϵ hϵ hν m hm1 hm
    (fun n => matchedPower (Θs n)) hη hhη
  -- the right-hand side is eventually above `θ`
  have hR : ∀ᶠ n : ℕ in atTop, (θ : EReal) <
      2 * bDecay (Θs n) (Nat.floor (α * n)) (Nat.floor (αseq * n)) + E0 (peffOf p) α αseq := by
    generalize hE : E0 (peffOf p) α αseq = E at hθB ⊢
    induction E using EReal.rec with
    | bot => simp at hθB
    | coe e =>
      have hθe : ((θ - e : ℝ) : EReal) < (B : EReal) := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hθB
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      have hlt : ((θ - e : ℝ) : EReal) < liminf (fun n : ℕ =>
          2 * bDecay (Θs n) (Nat.floor (α * n)) (Nat.floor (αseq * n))) atTop :=
        lt_of_lt_of_le hθe hBb
      filter_upwards [eventually_lt_of_lt_liminf hlt] with n hn
      rcases L21.two_bDecay (Θs n) (Nat.floor (α * n)) (Nat.floor (αseq * n)) with h2 | ⟨x, hx⟩
      · rw [h2, EReal.top_add_coe]; exact EReal.coe_lt_top _
      · rw [hx] at hn ⊢
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        have := EReal.coe_lt_coe_iff.mp hn
        linarith
    | top =>
      apply Filter.Eventually.of_forall
      intro n
      rcases L21.two_bDecay (Θs n) (Nat.floor (α * n)) (Nat.floor (αseq * n)) with h2 | ⟨x, hx⟩
      · rw [h2]; simp
      · rw [hx, EReal.coe_add_top]; exact EReal.coe_lt_top _
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp (hL.and hR)
  refine ⟨n₀, fun n hn => ⟨hp34, hpeff, ?_⟩⟩
  obtain ⟨hLn, hRn⟩ := hn₀ n hn
  unfold Cond35
  have hLn' : ((Real.logb 2 (48 * n * (L0iid p (matchedPower (Θs n)) (m n) (ϵ n) + 1) / ϵ n) / n :
      ℝ) : EReal) < (θ : EReal) := EReal.coe_lt_coe_iff.mpr hLn
  exact lt_min (hLn'.trans hRn) (hLn'.trans hθD)

