-- Prove2me | solution 1 for AutobidInapprox.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:28:00.597629+00:00
-- url     : https://prove2.me/submissions/0f44e4e5-27b7-4bb4-9b86-231b71dfc9d9

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets

noncomputable section
open Classical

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


namespace AutobidInapprox

theorem lab_val_some {L : Type} (η M K : ℝ) (σ σ' : L) :
    (labelGadget L η M K).val σ (some σ') = η * (if σ = σ' then M else 1) := rfl
theorem lab_val_none {L : Type} (η M K : ℝ) (σ : L) :
    (labelGadget L η M K).val σ none = η * K := rfl
theorem lab_res {L : Type} [Fintype L] (η M K : ℝ) (σ : L) (j : Option L) :
    (labelGadget L η M K).effReserve σ j = 0 := by
  simp [Instance.effReserve, labelGadget]

end AutobidInapprox

open AutobidInapprox AutobidInapprox.Instance in
theorem solution {L : Type} [Fintype L] (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K) :
    (∀ σ : L, ∃ x : L → Option L → ℝ,
      (labelGadget L η M K).IsEquilibrium (fun σ' => if σ' = σ then M else 1) x) ∧
    ∀ (m : L → ℝ) (x : L → Option L → ℝ), (labelGadget L η M K).IsEquilibrium m x →
      (∀ σ, m σ ≤ (M * Fintype.card L + K) / (Fintype.card L + K)) ∨
      (∃ σ, m σ = M ∧ ∀ σ', σ' ≠ σ → m σ' ≤ 1 + (M + Fintype.card L) / K) := by
  set I := labelGadget L η M K with hIdef
  have hb : ∀ (m : L → ℝ) σ j, I.bid m σ j = m σ * I.val σ j := fun _ _ _ => rfl
  have hvs : ∀ σ σ', I.val σ (some σ') = η * (if σ = σ' then M else 1) := fun _ _ => rfl
  have hvn : ∀ σ, I.val σ none = η * K := fun _ => rfl
  have hres : ∀ σ j, I.effReserve σ j = 0 := lab_res η M K
  have hpr : ∀ (m : L → ℝ) σ j, I.price m σ j = I.highestOther m σ j := fun m σ j =>
    I.lib_price_eq_of_zero m σ j (hres σ j)
  have hIM : I.M = M := rfl
  constructor
  · -- existence
    intro σ
    set m : L → ℝ := fun σ' => if σ' = σ then M else 1 with hm
    set X : L → Option L → ℝ := fun σ' j => j.elim (if σ' = σ then 1 else 0)
      (fun σ'' => if σ' = σ'' then 1 else 0) with hX
    refine ⟨X, ?_⟩
    have hXn : ∀ σ', X σ' none = if σ' = σ then 1 else 0 := fun _ => rfl
    have hXs : ∀ σ' σ'', X σ' (some σ'') = if σ' = σ'' then 1 else 0 := fun _ _ => rfl
    have hxsum : ∀ σ' (g : Option L → ℝ), ∑ j, X σ' j * g j =
        (if σ' = σ then g none else 0) + g (some σ') := by
      intro σ' g; rw [Fintype.sum_option, hXn]
      simp only [hXs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hmge : ∀ σ', 1 ≤ m σ' := by intro σ'; simp only [hm]; split_ifs <;> linarith
    have hmle : ∀ σ', m σ' ≤ M := by intro σ'; simp only [hm]; split_ifs <;> linarith
    have hmσ : m σ = M := by simp [hm]
    have hmo : ∀ σ', σ' ≠ σ → m σ' = 1 := by intro σ' h; simp [hm, h]
    have hbid_nonneg : ∀ σ' j, 0 ≤ I.bid m σ' j := by
      intro σ' j; rw [hb]; apply mul_nonneg (by linarith [hmge σ'])
      cases j with
      | none => rw [hvn]; positivity
      | some σ'' => rw [hvs]; split_ifs <;> positivity
    -- prices of the intended allocation
    have hp_other : ∀ σ', σ' ≠ σ → I.price m σ' (some σ') = η * M := by
      intro σ' hne; rw [hpr]
      have hbs : I.bid m σ (some σ') = η * M := by
        rw [hb, hvs, hmσ, if_neg (Ne.symm hne)]; ring
      rw [← hbs]
      apply I.lib_highestOther_eq m σ' σ (Ne.symm hne) _ (hbid_nonneg _ _)
      intro i'' hi''
      rw [hbs, hb, hvs, if_neg hi'']
      by_cases h1 : i'' = σ
      · rw [h1, hmσ]; linarith
      · rw [hmo i'' h1]; nlinarith
    have hp_own : I.price m σ (some σ) ≤ η := by
      rw [hpr]; apply I.lib_highestOther_le m σ _ hη.le
      intro i'' hi''; rw [hb, hvs, hmo i'' hi'', if_neg hi'']; linarith
    have hp_none : I.price m σ none ≤ η * K := by
      rw [hpr]; apply I.lib_highestOther_le m σ _ (by positivity)
      intro i'' hi''; rw [hb, hvn, hmo i'' hi'']; linarith
    refine ⟨fun σ' => ⟨hmge σ', hmle σ'⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro σ' j; cases j with
      | none => rw [hXn]; split_ifs <;> norm_num
      | some σ'' => rw [hXs]; split_ifs <;> norm_num
    · intro σ' j hx
      refine ⟨?_, by rw [hres]; exact hbid_nonneg _ _⟩
      intro i''
      cases j with
      | none =>
        rw [hXn] at hx; split_ifs at hx with h
        · rw [hb, hb, hvn, hvn, h, hmσ]
          exact mul_le_mul_of_nonneg_right (hmle i'') (by positivity)
        · norm_num at hx
      | some σ'' =>
        rw [hXs] at hx; split_ifs at hx with h
        · rw [← h, hb, hb, hvs, hvs, if_pos rfl]
          by_cases h2 : i'' = σ'
          · rw [h2]; simp
          · rw [if_neg h2]
            have hMM : 1 ≤ M * M := by nlinarith
            by_cases h3 : σ' = σ
            · rw [h3, hmσ, hmo i'' (h3 ▸ h2)]; nlinarith [mul_le_mul_of_nonneg_left hMM hη.le]
            · rw [hmo σ' h3]
              by_cases h4 : i'' = σ
              · rw [h4, hmσ]; linarith
              · rw [hmo i'' h4]; nlinarith
        · norm_num at hx
    · intro j
      have hs : ∑ i, X i j = 1 := by
        cases j with
        | none => simp only [hXn, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        | some σ'' => simp only [hXs, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine ⟨hs.le, fun h => absurd h (by rw [hs]; exact lt_irrefl 1)⟩
    · intro σ'
      rw [hxsum, hxsum]
      by_cases h : σ' = σ
      · rw [if_pos h, if_pos h, h, hvn, hvs, if_pos rfl]
        nlinarith [hp_own, hp_none]
      · rw [if_neg h, if_neg h, hp_other σ' h, hvs, if_pos rfl]
    · intro σ' hne
      have h : σ' ≠ σ := by intro h; apply hne; rw [h, hmσ, hIM]
      rw [hxsum, hxsum, if_neg h, if_neg h, hp_other σ' h, hvs, if_pos rfl]
  · -- every equilibrium
    intro m x heq
    have hmge := lib_m_ge heq
    have hmle := lib_m_le heq
    have hxn := lib_x_nonneg heq
    by_cases hM1 : M = 1
    · left; intro σ
      have : m σ = 1 := le_antisymm (by rw [← hM1]; exact hmle σ) (hmge σ)
      rw [this, hM1, one_mul, div_self (ne_of_gt (by positivity))]
    by_cases hall : ∀ σ, m σ < M
    · left
      -- every bidder wins its own item entirely
      have hown : ∀ σ, x σ (some σ) = 1 ∧ ∀ σ', σ' ≠ σ → x σ' (some σ) = 0 := by
        intro σ
        have hlt : ∀ σ', σ' ≠ σ → I.bid m σ' (some σ) < I.bid m σ (some σ) := by
          intro σ' hne; rw [hb, hb, hvs, hvs, if_neg hne, if_pos rfl]
          have a : m σ' * η < M * η := mul_lt_mul_of_pos_right (hall σ') hη
          have b := mul_le_mul_of_nonneg_right (hmge σ) (by positivity : 0 ≤ η * M)
          linarith
        have h0 : ∀ σ', σ' ≠ σ → x σ' (some σ) = 0 := fun σ' hne => lib_x_zero_of_lt heq (hlt σ' hne)
        have htop : I.IsTopBid m σ (some σ) := by
          intro σ'; by_cases h : σ' = σ
          · rw [h]
          · exact (hlt σ' h).le
        have hs := lib_sum_eq_one heq (some σ) σ htop (hres _ _)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ), Finset.sum_eq_zero] at hs
        · exact ⟨by linarith, h0⟩
        · intro σ' hσ'; exact h0 σ' (Finset.ne_of_mem_erase hσ')
      rcases isEmpty_or_nonempty L with hemp | hne
      · intro σ; exact (hemp.false σ).elim
      obtain ⟨σmax, -, hσmax⟩ := Finset.exists_max_image Finset.univ m Finset.univ_nonempty
      set μ := m σmax
      -- payments: pacing equation for each bidder
      have hpac : ∀ σ, I.val σ (some σ) + x σ none * I.val σ none =
          I.price m σ (some σ) + x σ none * I.price m σ none := by
        intro σ
        have h := lib_pacing heq σ (by rw [hIM]; exact (hall σ).ne)
        rw [Fintype.sum_option, Fintype.sum_option,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ σ),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)] at h
        rw [Finset.sum_eq_zero, Finset.sum_eq_zero] at h
        · rw [(hown σ).1] at h; linarith
        all_goals intro σ' hσ'; rw [((hown σ').2 σ (Ne.symm (Finset.ne_of_mem_erase hσ')))]; ring
      -- all multipliers are equal to μ
      have hpown_le : ∀ σ, I.price m σ (some σ) ≤ η * μ := by
        intro σ; rw [hpr]; apply I.lib_highestOther_le m σ _ (mul_nonneg hη.le (by linarith [hmge σmax]))
        intro σ' hσ'; rw [hb, hvs, if_neg hσ', mul_one, mul_comm]
        exact mul_le_mul_of_nonneg_left (hσmax σ' (Finset.mem_univ _)) hη.le
      have hall_eq : ∀ σ, m σ = μ := by
        intro σ
        by_contra hneq
        have hlt : m σ < μ := lt_of_le_of_ne (hσmax σ (Finset.mem_univ _)) hneq
        have hxn0 : x σ none = 0 := lib_x_zero_of_lt heq (i' := σmax) (by
          rw [hb, hb, hvn, hvn]; exact mul_lt_mul_of_pos_right hlt (by positivity))
        have h := hpac σ
        rw [hxn0, hvs, if_pos rfl] at h; simp only [zero_mul, add_zero] at h
        have := hpown_le σ
        have := mul_lt_mul_of_pos_left (hall σmax) hη
        linarith
      by_cases hcard : Fintype.card L = 1
      · -- a single bidder pays nothing
        exfalso
        have h := hpac σmax
        have hsub : ∀ σ, σ = σmax := by
          intro σ; exact Fintype.card_le_one_iff.1 hcard.le σ σmax
        have hp0 : ∀ j, I.price m σmax j = 0 := by
          intro j; rw [hpr]; apply le_antisymm _ (I.lib_highestOther_nonneg _ _ _)
          apply I.lib_highestOther_le m σmax j le_rfl
          intro σ' hσ'; exact absurd (hsub σ') hσ'
        rw [hp0, hp0, hvs, hvn, if_pos rfl] at h
        have := mul_nonneg (hxn σmax none) (mul_nonneg hη.le hK.le)
        have := mul_pos hη (lt_of_lt_of_le zero_lt_one hM)
        linarith
      · have h2 : 2 ≤ Fintype.card L := by
          have : 0 < Fintype.card L := Fintype.card_pos
          omega
        have hother : ∀ σ : L, ∃ σ' : L, σ' ≠ σ := by
          intro σ
          by_contra hcon; push Not at hcon
          have : Fintype.card L ≤ 1 := Fintype.card_le_one_iff.2 (fun a b => (hcon a).trans (hcon b).symm)
          omega
        have hpown : ∀ σ, I.price m σ (some σ) = η * μ := by
          intro σ; obtain ⟨σ', hσ'⟩ := hother σ
          rw [hpr, I.lib_highestOther_eq m σ σ' hσ' _ (by rw [hb, hvs]; simp [hσ']; nlinarith [hmge σ'])]
          · rw [hb, hvs]; simp [hσ', hall_eq σ']; ring
          · intro i'' hi''; rw [hb, hb, hvs, hvs]; simp [hσ', hi'', hall_eq]
        have hpnone : ∀ σ, I.price m σ none = η * K * μ := by
          intro σ; obtain ⟨σ', hσ'⟩ := hother σ
          rw [hpr, I.lib_highestOther_eq m σ σ' hσ' _ (by rw [hb, hvn]; exact mul_nonneg (by linarith [hmge σ']) (by positivity))]
          · rw [hb, hvn, hall_eq σ']; ring
          · intro i'' hi''; rw [hb, hb, hvn, hvn, hall_eq, hall_eq]
        -- sum of the pacing equations
        have hsumx : ∑ σ, x σ none = 1 := by
          obtain ⟨i, hi⟩ := I.lib_exists_top m none
          exact lib_sum_eq_one heq none i hi (hres _ _)
        have htot : ∑ σ, (I.val σ (some σ) + x σ none * I.val σ none) =
            ∑ σ, (I.price m σ (some σ) + x σ none * I.price m σ none) :=
          Finset.sum_congr rfl (fun σ _ => hpac σ)
        simp only [hvs, hvn, hpown, hpnone, if_true, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, hsumx] at htot
        have hμ : μ = (M * Fintype.card L + K) / (Fintype.card L + K) := by
          rw [eq_div_iff (by positivity)]
          have : η * (μ * (Fintype.card L + K)) = η * (M * Fintype.card L + K) := by linarith
          exact (mul_left_cancel₀ hη.ne' this)
        intro σ; rw [hall_eq σ, hμ]
    · right
      push Not at hall
      obtain ⟨σ0, hσ0⟩ := hall
      have hm0 : m σ0 = M := le_antisymm (hmle σ0) hσ0
      haveI : Nonempty L := ⟨σ0⟩
      have hM1' : 1 < M := lt_of_le_of_ne hM (Ne.symm hM1)
      -- a winner of the K item
      have hsumx : ∑ σ, x σ none = 1 := by
        obtain ⟨i, hi⟩ := I.lib_exists_top m none
        exact lib_sum_eq_one heq none i hi (hres _ _)
      obtain ⟨w, -, hw⟩ : ∃ w ∈ Finset.univ, 0 < x w none := by
        by_contra hcon; push Not at hcon
        have : ∑ σ, x σ none ≤ 0 := Finset.sum_nonpos (fun σ _ => hcon σ (Finset.mem_univ _))
        linarith
      have hwtop := lib_top_of_pos heq hw
      have hwM : m w = M := by
        have h1 := hwtop σ0
        rw [hb, hb, hvn, hvn, hm0] at h1
        exact le_antisymm (hmle w) (le_of_mul_le_mul_right h1 (by positivity))
      -- the RoS constraint of w
      have hros := lib_ros heq w
      rw [Fintype.sum_option, Fintype.sum_option] at hros
      have hvalw : ∑ σ, x w (some σ) * I.val w (some σ) ≤ η * M + η * (Fintype.card L - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
        have h1 : x w (some w) * I.val w (some w) ≤ η * M := by
          rw [hvs]; simp only [if_true]
          have := mul_le_mul_of_nonneg_right (lib_x_le_one heq w (some w)) (by positivity : 0 ≤ η * M)
          linarith
        have h2 : ∑ σ ∈ Finset.univ.erase w, x w (some σ) * I.val w (some σ) ≤
            ∑ σ ∈ Finset.univ.erase w, η := by
          apply Finset.sum_le_sum; intro σ hσ
          rw [hvs]; simp only [Ne.symm (Finset.ne_of_mem_erase hσ), if_false, mul_one]
          have := lib_x_le_one heq w (some σ); nlinarith
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          nsmul_eq_mul] at h2
        rw [Nat.cast_sub Fintype.card_pos] at h2
        push_cast at h2
        linarith
      have hpay_nonneg : 0 ≤ ∑ σ, x w (some σ) * I.price m w (some σ) :=
        Finset.sum_nonneg (fun σ _ => mul_nonneg (hxn _ _)
          (by rw [hpr]; exact I.lib_highestOther_nonneg _ _ _))
      -- uniqueness of the winner: x w none = 1
      have hxw1 : x w none = 1 := by
        by_contra hne
        have hlt1 : x w none < 1 := lt_of_le_of_ne (lib_x_le_one heq w none) hne
        -- another winner
        obtain ⟨w2, hw2mem, hw2⟩ : ∃ w2 ∈ Finset.univ.erase w, 0 < x w2 none := by
          by_contra hcon; push Not at hcon
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)] at hsumx
          have : ∑ σ ∈ Finset.univ.erase w, x σ none ≤ 0 := Finset.sum_nonpos hcon
          linarith
        have hw2ne := Finset.ne_of_mem_erase hw2mem
        have hw2M : m w2 = M := by
          have h1 := (lib_top_of_pos heq hw2) σ0
          rw [hb, hb, hvn, hvn, hm0] at h1
          exact le_antisymm (hmle w2) (le_of_mul_le_mul_right h1 (by positivity))
        -- every item costs w at least its value, and the K item strictly more
        have hcost : ∀ j, x w j * I.price m w j ≥ x w j * I.val w j := by
          intro j
          apply mul_le_mul_of_nonneg_left _ (hxn w j)
          cases j with
          | none =>
            rw [hpr, hvn]
            have := I.lib_bid_le_highestOther m hw2ne none
            rw [hb, hvn, hw2M] at this
            have : η * K ≤ M * (η * K) := le_mul_of_one_le_left (by positivity) hM
            linarith
          | some σ =>
            rw [hpr, hvs]
            by_cases hσ : w = σ
            · subst hσ
              have := I.lib_bid_le_highestOther m hw2ne (some w)
              rw [hb, hvs, hw2M] at this; simp only [hw2ne, if_false] at this; simp; linarith
            · simp only [hσ, if_false, mul_one]
              have := I.lib_bid_le_highestOther m (Ne.symm hσ) (some σ)
              rw [hb, hvs, if_pos rfl] at this
              have h1 := mul_le_mul (hmge σ) (le_mul_of_one_le_right hη.le hM : η ≤ η * M) hη.le
                (by linarith [hmge σ])
              linarith
        have hstrict : x w none * I.price m w none > x w none * I.val w none := by
          apply mul_lt_mul_of_pos_left _ hw
          rw [hpr, hvn]
          have := I.lib_bid_le_highestOther m hw2ne none
          rw [hb, hvn, hw2M] at this
          have : η * K < M * (η * K) := by nlinarith [mul_pos hη hK]
          linarith
        have hsum2 : ∑ σ, x w (some σ) * I.val w (some σ) ≤ ∑ σ, x w (some σ) * I.price m w (some σ) :=
          Finset.sum_le_sum (fun σ _ => hcost (some σ))
        linarith
      refine ⟨w, hwM, fun σ' hσ' => ?_⟩
      have hpn : m σ' * (η * K) ≤ I.price m w none := by
        rw [hpr]; have := I.lib_bid_le_highestOther m hσ' none; rwa [hb, hvn] at this
      rw [hxw1, hvn] at hros
      have hkey : m σ' * (η * K) ≤ η * M + η * (Fintype.card L - 1) + η * K := by linarith
      have hkey' : m σ' * K ≤ M + (Fintype.card L - 1) + K := by
        have : η * (m σ' * K) ≤ η * (M + (Fintype.card L - 1) + K) := by nlinarith
        exact le_of_mul_le_mul_left this hη
      have hrw : 1 + (M + Fintype.card L) / K = (K + M + Fintype.card L) / K := by
        field_simp; ring
      rw [hrw, le_div_iff₀ hK]; linarith
