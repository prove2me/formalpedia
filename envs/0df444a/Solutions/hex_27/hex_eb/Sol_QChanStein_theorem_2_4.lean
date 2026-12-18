-- Prove2me | solution 1 for QChanStein.theorem_2_4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:23:21.392495+00:00
-- url     : https://prove2.me/submissions/8da106f2-2852-41a5-b435-05a528e3b385
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_36.hex_85.Thm_QChanStein_parallel_achievability
import Theorems.hex_00.hex_9c.Thm_QChanStein_finite_use_converse
import Theorems.hex_23.hex_ef.Thm_QChanStein_tester_inclusions
import Theorems.hex_5c.hex_8c.Thm_RegChannelRenyi_theorem_1_1

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

open QChanStein
open RegChannelRenyi

namespace W3T24

lemma ereal_aux (n : ℝ) (hn : 0 < n) (x : EReal) (C : ℝ) :
    ((n⁻¹ : ℝ) : EReal) * ((n : EReal) * x + (C : EReal)) = x + ((C / n : ℝ) : EReal) := by
  induction x using EReal.rec with
  | bot =>
    rw [EReal.coe_mul_bot_of_pos hn, EReal.bot_add, EReal.coe_mul_bot_of_pos (inv_pos.2 hn),
      EReal.bot_add]
  | top =>
    rw [EReal.coe_mul_top_of_pos hn, EReal.top_add_coe, EReal.coe_mul_top_of_pos (inv_pos.2 hn),
      EReal.top_add_coe]
  | coe y =>
    rw [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1
    field_simp

lemma tendsto_log_div (d : ℝ) :
    Tendsto (fun n : ℕ => Real.log ((n : ℝ) + d) / n) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 (-d) 1 one_ne_zero
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) + d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have := h.comp h2
  refine this.congr (fun n => ?_)
  simp only [Function.comp, pow_one, one_mul]
  ring_nf

lemma gFactor_le {a b : Type} [Fintype a] [Fintype b] (n : ℕ) (hn : 1 ≤ n) :
    (gFactor a b n : ℝ) ≤ ((n : ℝ) + (Fintype.card a ^ 2 * Fintype.card b ^ 2 : ℕ)) ^
      (Fintype.card a ^ 2 * Fintype.card b ^ 2) := by
  unfold gFactor
  set d := Fintype.card a ^ 2 * Fintype.card b ^ 2 with hd
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · rw [h0]
    have : (n + 0 - 1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this]
    simp
  · have hsym : (n + d - 1).choose n = (n + d - 1).choose (d - 1) :=
      Nat.choose_symm_of_eq_add (by omega)
    rw [hsym]
    have h1 : ((n + d - 1).choose (d - 1) : ℝ) ≤ ((n + d - 1 : ℕ) : ℝ) ^ (d - 1) / (d - 1).factorial :=
      Nat.choose_le_pow_div (d - 1) (n + d - 1)
    have h2 : ((n + d - 1 : ℕ) : ℝ) ^ (d - 1) / (d - 1).factorial ≤ ((n + d - 1 : ℕ) : ℝ) ^ (d - 1) :=
      div_le_self (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _))
    have h3 : ((n + d - 1 : ℕ) : ℝ) ≤ (n : ℝ) + d := by
      have : n + d - 1 ≤ n + d := Nat.sub_le _ _
      exact_mod_cast this
    have h4 : ((n + d - 1 : ℕ) : ℝ) ^ (d - 1) ≤ ((n : ℝ) + d) ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) h3 _
    have h5 : ((n : ℝ) + d) ^ (d - 1) ≤ ((n : ℝ) + d) ^ d := by
      apply pow_le_pow_right₀ _ (Nat.sub_le _ _)
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [show (0 : ℝ) ≤ d by positivity]
    linarith

lemma log_gFactor_le {a b : Type} [Fintype a] [Fintype b] (n : ℕ) (hn : 1 ≤ n) :
    Real.log (gFactor a b n) ≤ (Fintype.card a ^ 2 * Fintype.card b ^ 2 : ℕ) *
      Real.log ((n : ℝ) + (Fintype.card a ^ 2 * Fintype.card b ^ 2 : ℕ)) := by
  set d := Fintype.card a ^ 2 * Fintype.card b ^ 2 with hd
  have hnd : (1 : ℝ) ≤ (n : ℝ) + d := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [show (0 : ℝ) ≤ d by positivity]
  rcases Nat.eq_zero_or_pos (gFactor a b n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg hnd)
  · rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast hpos)
    exact gFactor_le n hn

lemma rpow_gFactor_le {a b : Type} [Fintype a] [Fintype b] (n : ℕ) (hn : 1 ≤ n) (p : ℝ)
    (hp : 1 < p) :
    (gFactor a b n : ℝ) ^ (1 / p) ≤ Real.exp ((Fintype.card a ^ 2 * Fintype.card b ^ 2 : ℕ) *
      Real.log ((n : ℝ) + (Fintype.card a ^ 2 * Fintype.card b ^ 2 : ℕ))) := by
  set d := Fintype.card a ^ 2 * Fintype.card b ^ 2 with hd
  have hnd : (0 : ℝ) < (n : ℝ) + d := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [show (0 : ℝ) ≤ d by positivity]
  have hexp : Real.exp ((d : ℝ) * Real.log ((n : ℝ) + d)) = ((n : ℝ) + d) ^ d := by
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  rw [hexp]
  rcases Nat.eq_zero_or_pos (gFactor a b n) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.zero_rpow (by positivity)]
    positivity
  · have h1 : (1 : ℝ) ≤ gFactor a b n := by exact_mod_cast hpos
    calc (gFactor a b n : ℝ) ^ (1 / p) ≤ (gFactor a b n : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le h1
          rw [div_le_one (by linarith)]; linarith
      _ = gFactor a b n := Real.rpow_one _
      _ ≤ _ := gFactor_le n hn

lemma beta_gen_le {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (S : TesterClass) (ε : ℝ) (n : ℕ) (hn : 1 ≤ n) (N M : MatrixMap a b ℂ) :
    beta .gen ε n N M ≤ beta S ε n N M := by
  unfold beta
  apply biInf_mono
  rintro T ⟨hT, hacc⟩
  refine ⟨?_, hacc⟩
  have hinc := tester_inclusions (a := a) (b := b) n hn
  cases S with
  | par => exact hinc.2 (hinc.1 hT)
  | ada => exact hinc.2 hT
  | gen => exact hT

lemma DH_le_gen {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (S : TesterClass) (ε : ℝ) (n : ℕ) (hn : 1 ≤ n) (N M : MatrixMap a b ℂ) :
    DH S ε n N M ≤ DH .gen ε n N M := by
  unfold DH
  exact EReal.neg_le_neg_iff.2 (ENNReal.log_monotone (beta_gen_le S ε n hn N M))

end W3T24

/-- Theorem 2.4 (Channel Stein theorem and exponential strong converse), arXiv:2609.30268v1,
p. 5. -/
theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ S : TesterClass,
      Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * DH S ε n N M) atTop
        (𝓝 (regRelEnt N M))) ∧
    (regRelEnt N M < ⊤ → ∀ r : ℝ, regRelEnt N M < (r : EReal) →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T ∈ genTesters a b n,
        accProb M n T.1 ≤ Real.exp (-((n : ℝ) * r)) →
        accProb N n T.1 ≤ Real.exp (-(c * n))) := by
  have hPA := parallel_achievability N M hN hM ε hε0 hε1
  have hcont := RegChannelRenyi.theorem_1_1 N M hN hM.1
  have hexp : ∀ x : EReal, regRelEnt N M < x → ∃ p : ℝ, 1 < p ∧ regDiv p N M < x := by
    intro x hx
    have h1 : ∀ᶠ α in 𝓝[>] (1 : ℝ), regDiv α N M < x := hcont (Iio_mem_nhds hx)
    have h2 : ∀ᶠ α in 𝓝[>] (1 : ℝ), 1 < α := self_mem_nhdsWithin
    obtain ⟨p, hp1, hp2⟩ := (h2.and h1).exists
    exact ⟨p, hp1, hp2⟩
  set d : ℕ := Fintype.card a ^ 2 * Fintype.card b ^ 2 with hd
  have hlogd := W3T24.tendsto_log_div (d : ℝ)
  constructor
  · intro S
    rw [tendsto_order]
    constructor
    · intro a' ha'
      exact Filter.eventually_lt_of_lt_liminf (lt_of_lt_of_le ha' (hPA.1 S))
    · intro b' hb'
      by_cases hsupp : SuppLE (choi N) (choi M)
      · obtain ⟨p, hp1, hpb⟩ := hexp b' hb'
        obtain ⟨d1, hd1, hd1b⟩ := EReal.lt_iff_exists_real_btwn.1 hpb
        obtain ⟨d2, hd2, hd2b⟩ := EReal.lt_iff_exists_real_btwn.1 hd1b
        have hd12 : d1 < d2 := EReal.coe_lt_coe_iff.1 hd2
        set K := p * Real.log (1 / (1 - ε)) with hK
        have hCt : Tendsto (fun n : ℕ => (d : ℝ) / (p - 1) * (Real.log ((n : ℝ) + d) / n) +
            K / (p - 1) * (1 / (n : ℝ))) atTop (𝓝 0) := by
          have h1 := hlogd.const_mul ((d : ℝ) / (p - 1))
          have h2 := (tendsto_one_div_atTop_nhds_zero_nat).const_mul (K / (p - 1))
          have := h1.add h2
          simpa using this
        have hev := hCt.eventually (gt_mem_nhds (sub_pos.2 hd12))
        filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hDH := W3T24.DH_le_gen S ε n hn1 N M
        have hconv := (finite_use_converse N M hN hM hsupp n hn1 p hp1).2.2.1 ε hε0.le hε1
        set C : ℝ := (Real.log (gFactor a b n) + p * Real.log (1 / (1 - ε))) / (p - 1) with hC
        have hClog := W3T24.log_gFactor_le (a := a) (b := b) n hn1
        have hCle : C / n ≤ (d : ℝ) / (p - 1) * (Real.log ((n : ℝ) + d) / n) +
            K / (p - 1) * (1 / (n : ℝ)) := by
          rw [hC, div_div]
          have hp0 : 0 < p - 1 := by linarith
          rw [div_le_iff₀ (by positivity)]
          have e : ((d : ℝ) / (p - 1) * (Real.log ((n : ℝ) + d) / n) + K / (p - 1) * (1 / (n : ℝ))) *
              ((p - 1) * n) = d * Real.log ((n : ℝ) + d) + K := by
            field_simp
          rw [e, hK]
          linarith
        have hinv : (0 : EReal) ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) := by
          exact_mod_cast (inv_pos.2 hnpos).le
        calc (((n : ℝ)⁻¹ : ℝ) : EReal) * DH S ε n N M
            ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) * DH .gen ε n N M := mul_le_mul_of_nonneg_left hDH hinv
          _ ≤ (((n : ℝ)⁻¹ : ℝ) : EReal) * (((n : ℝ) : EReal) * regDiv p N M + (C : EReal)) :=
              mul_le_mul_of_nonneg_left hconv hinv
          _ = regDiv p N M + ((C / n : ℝ) : EReal) := W3T24.ereal_aux n hnpos _ _
          _ ≤ (d1 : EReal) + ((C / n : ℝ) : EReal) := add_le_add hd1.le le_rfl
          _ = ((d1 + C / n : ℝ) : EReal) := (EReal.coe_add _ _).symm
          _ < (d2 : EReal) := by
              rw [EReal.coe_lt_coe_iff]
              linarith
          _ ≤ b' := hd2b.le
      · have htop := (hPA.2 hsupp).2.2.2.2
        rw [htop] at hb'
        exact absurd hb' not_top_lt
  · intro hfin r hr
    have hsupp : SuppLE (choi N) (choi M) := by
      by_contra hns
      have := (hPA.2 hns).2.2.2.2
      rw [this] at hfin
      exact lt_irrefl _ hfin
    obtain ⟨p, hp1, hpr⟩ := hexp r hr
    have hp0 : 0 < p - 1 := by linarith
    have key : ∀ x : EReal, regDiv p N M = x → x < (r : EReal) →
        ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T ∈ genTesters a b n,
          accProb M n T.1 ≤ Real.exp (-((n : ℝ) * r)) →
          accProb N n T.1 ≤ Real.exp (-(c * n)) := by
      intro x
      induction x using EReal.rec with
      | bot =>
        intro hx _
        refine ⟨1, one_pos, 1, fun n hn T hT hb => ?_⟩
        have h4 := (finite_use_converse N M hN hM hsupp n hn p hp1).2.2.2 r T hT hb
        have hcn : (0 : ℝ) < (n : ℝ) * (p - 1) / p := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          positivity
        rw [hx, EReal.coe_sub_bot, EReal.coe_mul_top_of_pos hcn, EReal.neg_top, EReal.exp_bot,
          mul_zero] at h4
        have h0 : ENNReal.ofReal (accProb N n T.1) = 0 := le_antisymm h4 bot_le
        rw [ENNReal.ofReal_eq_zero] at h0
        exact h0.trans (Real.exp_pos _).le
      | top =>
        intro _ hx
        exact absurd hx not_top_lt
      | coe y =>
        intro hx hy
        have hyr : y < r := EReal.coe_lt_coe_iff.1 hy
        set κ := (p - 1) / p * (r - y) with hκ
        have hκpos : 0 < κ := by
          have : 0 < p := by linarith
          positivity
        have hev : ∀ᶠ n : ℕ in atTop, (d : ℝ) * (Real.log ((n : ℝ) + d) / n) < κ / 2 := by
          have := hlogd.const_mul (d : ℝ)
          rw [mul_zero] at this
          exact this.eventually (gt_mem_nhds (by positivity))
        obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 hev
        refine ⟨κ / 2, by positivity, max N₀ 1, fun n hn T hT hb => ?_⟩
        have hn1 : 1 ≤ n := le_of_max_le_right hn
        have hnN : N₀ ≤ n := le_of_max_le_left hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
        have h4 := (finite_use_converse N M hN hM hsupp n hn1 p hp1).2.2.2 r T hT hb
        rw [hx, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe,
          ← ENNReal.ofReal_mul (by positivity)] at h4
        set G : ℝ := (gFactor a b n : ℝ) ^ (1 / p) with hG
        have hGle := W3T24.rpow_gFactor_le (a := a) (b := b) n hn1 p hp1
        have hlog : (d : ℝ) * Real.log ((n : ℝ) + d) ≤ n * (κ / 2) := by
          have := (hN₀ n hnN).le
          rw [mul_div_assoc'] at this
          rw [div_le_iff₀ hnpos] at this
          linarith
        have hexpn : (n : ℝ) * (p - 1) / p * (r - y) = n * κ := by
          rw [hκ]; ring
        by_cases ha : accProb N n T.1 ≤ 0
        · exact ha.trans (Real.exp_pos _).le
        · push Not at ha
          rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
          calc accProb N n T.1 ≤ G * Real.exp (-((n : ℝ) * (p - 1) / p * (r - y))) := h4
            _ ≤ Real.exp ((d : ℝ) * Real.log ((n : ℝ) + d)) *
                Real.exp (-((n : ℝ) * (p - 1) / p * (r - y))) :=
                mul_le_mul_of_nonneg_right hGle (Real.exp_pos _).le
            _ ≤ Real.exp (n * (κ / 2)) * Real.exp (-((n : ℝ) * (p - 1) / p * (r - y))) :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hlog) (Real.exp_pos _).le
            _ = Real.exp (-(κ / 2 * n)) := by
                rw [← Real.exp_add, hexpn]
                congr 1
                ring
    exact key _ rfl hpr
