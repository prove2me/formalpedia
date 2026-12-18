-- Prove2me | solution 1 for AutobidInapprox.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:49:41.671487+00:00
-- url     : https://prove2.me/submissions/9eeef018-8a42-429d-86c9-d61dac0fad46

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem lib_highestOther_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max 0).2 (Or.inl le_rfl)

theorem lib_bid_le_highestOther (m : N → ℝ) {i i' : N} (h : i' ≠ i) (j : S) :
    I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, le_rfl⟩)

theorem lib_highestOther_le (m : N → ℝ) (i : N) (j : S) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) : I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (Finset.ne_of_mem_erase hi')⟩

theorem lib_highestOther_eq (m : N → ℝ) (i i' : N) (h : i' ≠ i) (j : S)
    (hc : 0 ≤ I.bid m i' j) (hle : ∀ i'', i'' ≠ i → I.bid m i'' j ≤ I.bid m i' j) :
    I.highestOther m i j = I.bid m i' j :=
  le_antisymm (I.lib_highestOther_le m i j hc hle) (I.lib_bid_le_highestOther m h j)

theorem lib_price_ge_highestOther (m : N → ℝ) (i : N) (j : S) :
    I.highestOther m i j ≤ I.price m i j := le_max_right _ _

theorem lib_price_ge_reserve (m : N → ℝ) (i : N) (j : S) :
    I.effReserve i j ≤ I.price m i j := le_max_left _ _

theorem lib_price_eq_of_zero (m : N → ℝ) (i : N) (j : S) (h : I.effReserve i j = 0) :
    I.price m i j = I.highestOther m i j := by
  unfold price; rw [h]; exact max_eq_right (I.lib_highestOther_nonneg m i j)

section eq
variable {I} {m : N → ℝ} {x : N → S → ℝ}

theorem lib_m_ge (h : I.IsEquilibrium m x) (i : N) : 1 ≤ m i := (h.1 i).1
theorem lib_m_le (h : I.IsEquilibrium m x) (i : N) : m i ≤ I.M := (h.1 i).2
theorem lib_x_nonneg (h : I.IsEquilibrium m x) (i : N) (j : S) : 0 ≤ x i j := (h.2.1 i j).1
theorem lib_x_le_one (h : I.IsEquilibrium m x) (i : N) (j : S) : x i j ≤ 1 := (h.2.1 i j).2
theorem lib_top_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.IsTopBid m i j := (h.2.2.1 i j hx).1
theorem lib_res_of_pos (h : I.IsEquilibrium m x) {i : N} {j : S} (hx : 0 < x i j) :
    I.effReserve i j ≤ I.bid m i j := (h.2.2.1 i j hx).2
theorem lib_x_zero_of_lt (h : I.IsEquilibrium m x) {i i' : N} {j : S}
    (hlt : I.bid m i j < I.bid m i' j) : x i j = 0 := by
  rcases (lib_x_nonneg h i j).lt_or_eq with hx | hx
  · exact absurd ((lib_top_of_pos h hx) i') (not_le.2 hlt)
  · exact hx.symm
theorem lib_sum_le (h : I.IsEquilibrium m x) (j : S) : ∑ i, x i j ≤ 1 := (h.2.2.2.1 j).1
theorem lib_ros (h : I.IsEquilibrium m x) (i : N) :
    ∑ j, x i j * I.price m i j ≤ ∑ j, x i j * I.val i j := h.2.2.2.2.1 i
theorem lib_pacing (h : I.IsEquilibrium m x) (i : N) (hi : m i ≠ I.M) :
    ∑ j, x i j * I.val i j = ∑ j, x i j * I.price m i j := h.2.2.2.2.2 i hi

/-- Some autobidder has a highest bid on every item (when there is an autobidder). -/
theorem lib_exists_top [Nonempty N] (m : N → ℝ) (j : S) : ∃ i, I.IsTopBid m i j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j) Finset.univ_nonempty
  exact ⟨i, fun i' => hi i' (Finset.mem_univ _)⟩

/-- An item whose top bidders face no reserve price is fully allocated. -/
theorem lib_sum_eq_one (h : I.IsEquilibrium m x) (j : S) (i : N) (hi : I.IsTopBid m i j)
    (hr : I.effReserve i j = 0) : ∑ i, x i j = 1 := by
  rcases (lib_sum_le h j).lt_or_eq with hlt | heq
  · have := ((h.2.2.2.1 j).2 hlt i hi).1; rw [hr] at this; exact absurd this (lt_irrefl 0)
  · exact heq
end eq

end AutobidInapprox.Instance

namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] {I : Instance N S}

theorem lib_price_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.price m i j :=
  le_trans (I.lib_highestOther_nonneg m i j) (le_max_right _ _)

/-- A bidder that values an item at `0` pays nothing for it in equilibrium (when its multiplier is
nonnegative). -/
theorem lib_pay_zero_of_val_zero {m : N → ℝ} {x : N → S → ℝ} (heq : I.IsEquilibrium m x)
    {i : N} {j : S} (hv : I.val i j = 0) : x i j * I.price m i j = 0 := by
  rcases (lib_x_nonneg heq i j).lt_or_eq with hx | hx
  · have htop := lib_top_of_pos heq hx
    have hres := lib_res_of_pos heq hx
    have hb0 : I.bid m i j = 0 := by simp [Instance.bid, hv]
    have hp : I.price m i j ≤ 0 := by
      apply max_le (by rw [← hb0]; exact hres)
      apply I.lib_highestOther_le m i j le_rfl
      intro i' _; rw [← hb0]; exact htop i'
    have := lib_price_nonneg (I := I) m i j
    rw [le_antisymm hp this, mul_zero]
  · rw [← hx, zero_mul]

end AutobidInapprox.Instance


namespace AutobidInapprox.Instance
variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

/-- The safe multiplier lies strictly below a dominating multiplier. -/
theorem l48_dom (μ : ℝ) (hμ : 0 < μ) (i : N) (h1 : 1 ≤ I.msafe μ i) :
    ∃ m', I.msafe μ i < m' ∧ m' ≤ I.M ∧
    ∀ mo : N → ℝ, (∀ i', i' ≠ i → 1 ≤ mo i' ∧ mo i' ≤ I.M) → ∀ j,
      (∀ i', i' ≠ i → mo i' * I.val i' j ≤ m' * I.val i j) →
      ∀ i', i' ≠ i → mo i' * I.val i' j < I.val i j := by
  set A := {mi | 1 ≤ mi ∧ I.PacingDominated i mi} with hA
  have hms : I.msafe μ i = (1 - μ) * sSup A := rfl
  have hne : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hms, hne, Real.sSup_empty] at h1; linarith
  have hbdd : BddAbove A := by
    refine ⟨I.M, ?_⟩
    rintro mi ⟨_, m', hm', hmM, _⟩; linarith
  obtain ⟨a, haA⟩ := hne
  have hsup : a ≤ sSup A := le_csSup hbdd haA
  have hsup1 : 0 < sSup A := by linarith [haA.1]
  have hlt : I.msafe μ i < sSup A := by rw [hms]; nlinarith
  obtain ⟨b, hbA, hbl⟩ := exists_lt_of_lt_csSup ⟨a, haA⟩ hlt
  obtain ⟨_, m', hm', hmM, hP⟩ := hbA
  exact ⟨m', by linarith, hmM, hP⟩

/-- A round played at a multiplier at most a dominating one has nonnegative surplus. -/
theorem l48_safe_round (i : N) (m' : ℝ) (hm' : 0 ≤ m')
    (hP : ∀ mo : N → ℝ, (∀ i', i' ≠ i → 1 ≤ mo i' ∧ mo i' ≤ I.M) → ∀ j,
      (∀ i', i' ≠ i → mo i' * I.val i' j ≤ m' * I.val i j) →
      ∀ i', i' ≠ i → mo i' * I.val i' j < I.val i j)
    (hI : I.Valid) (mt : N → ℝ) (xt : N → S → ℝ)
    (hmb : ∀ i, 1 ≤ mt i ∧ mt i ≤ I.M) (hx : ∀ i j, 0 ≤ xt i j ∧ xt i j ≤ 1)
    (htop : ∀ i j, 0 < xt i j → I.IsTopBid mt i j) (hle : mt i ≤ m') :
    ∑ j, xt i j * I.highestOther mt i j ≤ ∑ j, xt i j * I.val i j := by
  apply Finset.sum_le_sum
  intro j _
  rcases (hx i j).1.lt_or_eq with hpos | hz
  · apply mul_le_mul_of_nonneg_left _ (hx i j).1
    apply I.lib_highestOther_le mt i j (hI.1 i j)
    intro i' hi'
    have hlt := hP mt (fun i'' _ => hmb i'') j (fun i'' hi'' => by
      have := htop i j hpos i''
      unfold bid at this
      have := mul_le_mul_of_nonneg_right hle (hI.1 i j)
      linarith) i' hi'
    unfold bid; linarith
  · rw [← hz]; simp

theorem l48_round_lb (hI : I.Valid) (mt : N → ℝ) (xt : N → S → ℝ)
    (hmb : ∀ i, 1 ≤ mt i ∧ mt i ≤ I.M) (hx : ∀ i j, 0 ≤ xt i j ∧ xt i j ≤ 1) (i : N) :
    ∑ j, xt i j * I.highestOther mt i j - I.M * ∑ j, ∑ i', I.val i' j ≤
      ∑ j, xt i j * I.val i j := by
  have h1 : ∑ j, xt i j * I.highestOther mt i j ≤ I.M * ∑ j, ∑ i', I.val i' j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hb : I.highestOther mt i j ≤ I.M * ∑ i', I.val i' j := by
      apply I.lib_highestOther_le mt i j
      · exact mul_nonneg (by linarith [hI.2.1]) (Finset.sum_nonneg fun i' _ => hI.1 i' j)
      · intro i' _
        unfold bid
        have hv : I.val i' j ≤ ∑ i'', I.val i'' j :=
          Finset.single_le_sum (fun i'' _ => hI.1 i'' j) (Finset.mem_univ i')
        have := mul_le_mul_of_nonneg_right (hmb i').2 (hI.1 i' j)
        have := mul_le_mul_of_nonneg_left hv (by linarith [hI.2.1] : 0 ≤ I.M)
        linarith
    have h0 := I.lib_highestOther_nonneg mt i j
    calc xt i j * I.highestOther mt i j ≤ 1 * I.highestOther mt i j :=
          mul_le_mul_of_nonneg_right (hx i j).2 h0
      _ ≤ _ := by linarith
  have h2 : 0 ≤ ∑ j, xt i j * I.val i j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hx i j).1 (hI.1 i j)
  linarith

end AutobidInapprox.Instance

open AutobidInapprox AutobidInapprox.Instance in
theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (hI : I.Valid) :
    ∃ C : ℝ, ∀ μ : ℝ, 0 < μ → ∀ c : ℝ, 0 < c → ∀ ψ : N → ℝ≥0∞ → ℝ,
      (∀ i, IsSafeUpdate I.M (I.msafe μ i) c (ψ i)) →
      ∀ T : ℕ, 1 ≤ T → ∀ (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ),
        I.IsAuctionSeq T m x →
        (∀ i, I.msafe μ i ≤ m 1 i) →
        (∀ t, 1 ≤ t → t < T → ∀ i, m (t + 1) i = ψ i (I.ratio m x i t)) →
        I.IsResponsive T 0 (C / T) μ m x := by
  set C := I.M * ∑ j, ∑ i', I.val i' j with hC
  have hC0 : 0 ≤ C := mul_nonneg (by linarith [hI.2.1])
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i' _ => hI.1 i' j)
  refine ⟨C, ?_⟩
  intro μ hμ c hc ψ hψ T hT m x hseq hm1 hupd
  -- the safe multiplier is ≥ 1
  have hms1 : ∀ i, 1 ≤ I.msafe μ i := by
    intro i
    have := (hψ i).2.2.1 0 (by simp)
    have h := ((hψ i).2.1 0).1
    linarith
  -- multipliers stay above the safe multiplier
  have hmsafe : ∀ i, ∀ t ∈ Finset.Icc 1 T, I.msafe μ i ≤ m t i := by
    intro i t ht
    rw [Finset.mem_Icc] at ht
    rcases Nat.lt_or_ge t 2 with h | h
    · have : t = 1 := by omega
      subst this; exact hm1 i
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [hupd t' (by omega) (by omega) i]
      rw [← (hψ i).2.2.1 0 (by simp)]
      exact (hψ i).1 (zero_le)
  have hround : ∀ t ∈ Finset.Icc 1 T, ∀ i,
      ∑ j, x t i j * I.highestOther (m t) i j - C ≤ ∑ j, x t i j * I.val i j := by
    intro t ht i
    obtain ⟨hmb, hx, _, _⟩ := hseq t ht
    exact I.l48_round_lb hI (m t) (x t) hmb hx i
  have hsafe : ∀ t ∈ Finset.Icc 1 T, ∀ i, m t i = I.msafe μ i →
      ∑ j, x t i j * I.highestOther (m t) i j ≤ ∑ j, x t i j * I.val i j := by
    intro t ht i hmi
    obtain ⟨hmb, hx, htop, _⟩ := hseq t ht
    obtain ⟨m', hlt, _, hP⟩ := I.l48_dom μ hμ i (hms1 i)
    exact I.l48_safe_round i m' (by linarith [hms1 i]) hP hI (m t) (x t) hmb hx htop
      (by rw [hmi]; exact hlt.le)
  -- cumulative surplus
  have hD : ∀ i, ∀ t, t ≤ T →
      I.cumPayment m x i t - C ≤ I.cumValue x i t := by
    intro i t
    induction t with
    | zero => intro _; simp [cumPayment, cumValue]; linarith
    | succ t ih =>
      intro htT
      have ih := ih (by omega)
      have hmem : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, htT⟩
      have eV : I.cumValue x i (t + 1) = I.cumValue x i t + ∑ j, x (t+1) i j * I.val i j := by
        unfold cumValue; rw [Finset.sum_Icc_succ_top (by omega)]
      have eP : I.cumPayment m x i (t + 1) =
          I.cumPayment m x i t + ∑ j, x (t+1) i j * I.highestOther (m (t+1)) i j := by
        unfold cumPayment; rw [Finset.sum_Icc_succ_top (by omega)]
      rw [eV, eP]
      have hr := hround (t+1) hmem i
      by_cases ht0 : t = 0
      · subst ht0
        have : I.cumValue x i 0 = 0 := by simp [cumValue]
        have : I.cumPayment m x i 0 = 0 := by simp [cumPayment]
        linarith
      by_cases hrat : I.ratio m x i t < 1
      · have hm := hupd t (by omega) (by omega) i
        rw [(hψ i).2.2.1 _ hrat] at hm
        have := hsafe (t+1) hmem i hm
        linarith
      · -- ratio ≥ 1 ⇒ value ≥ payment
        have hV0 : 0 ≤ I.cumValue x i t := by
          unfold cumValue
          refine Finset.sum_nonneg fun τ hτ => Finset.sum_nonneg fun j _ => ?_
          have hτ' : τ ∈ Finset.Icc 1 T := by
            rw [Finset.mem_Icc] at hτ ⊢; omega
          exact mul_nonneg ((hseq τ hτ').2.1 i j).1 (hI.1 i j)
        have hVP : I.cumPayment m x i t ≤ I.cumValue x i t := by
          by_cases hP0 : I.cumPayment m x i t ≤ 0
          · linarith
          · push Not at hP0 hrat
            unfold ratio at hrat
            rw [ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hP0))
              (Or.inl ENNReal.ofReal_ne_top), one_mul] at hrat
            exact (ENNReal.ofReal_le_ofReal_iff hV0).1 hrat
        linarith
  refine ⟨⟨hT, hseq, ?_⟩, hmsafe, c, hc, ?_⟩
  · intro i
    have h := hD i T le_rfl
    unfold cumPayment cumValue at h
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    rw [ge_iff_le, div_eq_mul_one_div C]
    have : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j
        - C * (1 / T) =
        (1 / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j - C) := by
      ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  · intro s hs i t₁ ht₁ t₂ ht₂ hlen hrat
    rw [Finset.mem_Icc] at ht₁ ht₂
    have hlt : t₁ < t₂ := by
      have : ((t₁ : ℕ) : ℝ) < t₂ := by linarith
      exact_mod_cast this
    set b := min I.M ((1 + c * s) * I.msafe μ i)
    have hterm : ∀ τ ∈ Finset.Icc (t₁ + 1) t₂, b ≤ m τ i := by
      intro τ hτ
      rw [Finset.mem_Icc] at hτ
      obtain ⟨τ', rfl⟩ : ∃ τ', τ = τ' + 1 := ⟨τ - 1, by omega⟩
      rw [hupd τ' (by omega) (by omega) i]
      have := hrat τ' (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      exact le_trans ((hψ i).2.2.2 s hs) ((hψ i).1 this)
    have hsum := Finset.card_nsmul_le_sum _ _ _ hterm
    rw [Nat.card_Icc, nsmul_eq_mul] at hsum
    have hcast : ((t₂ + 1 - (t₁ + 1) : ℕ) : ℝ) = (t₂ : ℝ) - t₁ := by
      rw [show t₂ + 1 - (t₁ + 1) = t₂ - t₁ by omega, Nat.cast_sub hlt.le]
    rw [hcast] at hsum
    have hpos : (0 : ℝ) < (t₂ : ℝ) - t₁ := by
      have : ((t₁ : ℕ) : ℝ) < t₂ := by exact_mod_cast hlt
      linarith
    rw [one_div_mul_eq_div, le_div_iff₀ hpos]
    linarith
