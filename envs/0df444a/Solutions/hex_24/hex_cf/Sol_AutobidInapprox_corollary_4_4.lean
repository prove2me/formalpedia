-- Prove2me | solution 1 for AutobidInapprox.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:54:27.853593+00:00
-- url     : https://prove2.me/submissions/c34db85b-ff29-4c92-bb30-972dfdd71b8a

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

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

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace AutobidInapprox

theorem lab_sh_mul_le {L : Type} [Fintype L] (m : L → ℝ) (σ : L) (c h : ℝ) (hc : 0 < c)
    (hh : 0 ≤ h) (hle : ∀ σ', σ' ≠ σ → m σ' * c ≤ h) : secondHighest m * c ≤ h := by
  have : secondHighest m ≤ h / c := by
    unfold secondHighest
    refine (Finset.fold_max_le _).2 ⟨div_nonneg hh hc.le, ?_⟩
    intro p hp
    rw [Finset.mem_offDiag] at hp
    rw [le_div_iff₀ hc]
    by_cases h1 : p.1 = σ
    · have h2 : p.2 ≠ σ := by intro h2; exact hp.2.2 (h1.trans h2.symm)
      have := hle p.2 h2
      have := mul_le_mul_of_nonneg_right (min_le_right (m p.1) (m p.2)) hc.le
      linarith
    · have := hle p.1 h1
      have := mul_le_mul_of_nonneg_right (min_le_left (m p.1) (m p.2)) hc.le
      linarith
  have := mul_le_mul_of_nonneg_right this hc.le
  rwa [div_mul_cancel₀ _ hc.ne'] at this

theorem lab_sh_ge_one {L : Type} [Fintype L] (m : L → ℝ) (σ1 σ2 : L) (h12 : σ1 ≠ σ2)
    (h1 : ∀ σ, 1 ≤ m σ) : 1 ≤ secondHighest m := by
  unfold secondHighest
  refine (Finset.le_fold_max _).2 (Or.inr ⟨(σ1, σ2), ?_, ?_⟩)
  · simp [Finset.mem_offDiag, h12]
  · exact le_min (h1 σ1) (h1 σ2)

theorem lab_sh_nonneg {L : Type} [Fintype L] (m : L → ℝ) : 0 ≤ secondHighest m := by
  unfold secondHighest
  exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem lab_sh_zero {L : Type} [Fintype L] (m : L → ℝ) (h : ∀ σ1 σ2 : L, σ1 = σ2) :
    secondHighest m = 0 := by
  unfold secondHighest
  have : (Finset.univ : Finset L).offDiag = ∅ := by
    ext p; simp [Finset.mem_offDiag, h p.1 p.2]
  rw [this]; rfl

/-- Counting: rounds with large `g` are few. -/
theorem lab_count (T : ℕ) (g : ℕ → ℝ) (a lam : ℝ) (ha : 0 < a) (hlam : 1 < lam)
    (h1 : ∀ t ∈ Finset.Icc 1 T, 1 ≤ g t)
    (hs : ∑ t ∈ Finset.Icc 1 T, g t ≤ T * (1 + 2 * a)) :
    (((Finset.Icc 1 T).filter (fun t => ¬ g t ≤ lam * a + 1)).card : ℝ) * lam ≤ 2 * T := by
  have hcard0 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 T)
    (fun t => g t ≤ lam * a + 1)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard0
  set G := (Finset.Icc 1 T).filter (fun t => g t ≤ lam * a + 1)
  set B := (Finset.Icc 1 T).filter (fun t => ¬ g t ≤ lam * a + 1)
  have hcard : (G.card : ℝ) + B.card = T := by exact_mod_cast hcard0
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 T)
    (fun t => g t ≤ lam * a + 1) g
  have hG : (G.card : ℝ) * 1 ≤ ∑ t ∈ G, g t := by
    have := Finset.card_nsmul_le_sum G g 1 (fun t ht => h1 t (Finset.mem_filter.1 ht).1)
    rw [nsmul_eq_mul] at this; exact this
  have hB : (B.card : ℝ) * (lam * a + 1) ≤ ∑ t ∈ B, g t := by
    have := Finset.card_nsmul_le_sum B g (lam * a + 1)
      (fun t ht => le_of_lt (not_le.1 (Finset.mem_filter.1 ht).2))
    rw [nsmul_eq_mul] at this; exact this
  have : (B.card : ℝ) * lam * a ≤ 2 * T * a := by nlinarith
  have hB0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  by_contra hc
  push Not at hc
  have := mul_lt_mul_of_pos_right hc ha
  linarith

/-- Multiply a time-average RoS constraint through by `T`. -/
theorem lab_ros_mul (T : ℕ) (hT : 1 ≤ T) (β A B : ℝ)
    (h : (1 / (T : ℝ)) * A ≥ (1 / (T : ℝ)) * B - β) : B - T * β ≤ A := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have := mul_le_mul_of_nonneg_left h hT0.le
  rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hT0.ne', one_mul, one_mul] at this
  linarith

end AutobidInapprox


namespace AutobidInapprox

theorem l44_sum_bound {L : Type} [Fintype L] (d : ℕ) (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M)
    (hK : 0 < K) (T : ℕ) (β : ℝ) (m : ℕ → Fin d × L → ℝ) (x : ℕ → Fin d × L → Fin d × Option L → ℝ)
    (hseq : (labelGadgets d L η M K).IsSecondPriceSeq T β m x) (hβ : β ≤ η * M)
    (σ0 : L) (i : Fin d) :
    ∑ t ∈ Finset.Icc 1 T, secondHighest (fun σ => m t (i, σ)) ≤
      T * (1 + 2 * (M * Fintype.card L / K)) := by
  set G := labelGadgets d L η M K with hG
  obtain ⟨hT, hA, hR⟩ := hseq
  have hηK : 0 < η * K := mul_pos hη hK
  have hvalii : ∀ σ o, G.val (i, σ) (i, o) = (labelGadget L η M K).val σ o := by
    intro σ o; simp [hG, labelGadgets]
  have hval0 : ∀ σ i' o, i' ≠ i → G.val (i, σ) (i', o) = 0 := by
    intro σ i' o h; simp [hG, labelGadgets, Ne.symm h]
  -- items of gadget i are allocated mostly to gadget i
  have hle1 : ∀ t ∈ Finset.Icc 1 T, ∀ o, ∑ σ, x t (i, σ) (i, o) ≤ 1 := by
    intro t ht o
    obtain ⟨_, hx, _, hsum⟩ := hA t ht
    rw [← hsum (i, o), Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun i' => ∑ σ, x t (i', σ) (i, o))
      (fun i' _ => Finset.sum_nonneg fun σ _ => (hx _ _).1) (Finset.mem_univ i)
  have heq1 : ∀ t ∈ Finset.Icc 1 T, ∑ σ, x t (i, σ) (i, none) = 1 := by
    intro t ht
    obtain ⟨hmb, hx, htop, hsum⟩ := hA t ht
    rw [← hsum (i, none), Fintype.sum_prod_type, Finset.sum_eq_single i]
    · intro i' _ hi'
      apply Finset.sum_eq_zero
      intro σ _
      rcases (hx (i', σ) (i, none)).1.lt_or_eq with hpos | hz
      · exfalso
        have h := htop _ _ hpos (i, σ0)
        have h0 : G.val (i', σ) (i, none) = 0 := by simp [hG, labelGadgets, hi']
        have h1 : G.val (i, σ0) (i, none) = η * K := by simp [hG, labelGadgets, labelGadget]
        unfold Instance.bid at h; rw [h0, h1, mul_zero] at h
        have := (hmb (i, σ0)).1
        have : 0 < m t (i, σ0) * (η * K) := mul_pos (by linarith) hηK
        linarith
      · exact hz.symm
    · intro h; exact absurd (Finset.mem_univ i) h
  -- value per round
  have hV : ∀ t ∈ Finset.Icc 1 T,
      ∑ σ, ∑ q, x t (i, σ) q * G.val (i, σ) q ≤ Fintype.card L * (η * M) + η * K := by
    intro t ht
    obtain ⟨_, hx, _, _⟩ := hA t ht
    have hred : ∀ σ, ∑ q, x t (i, σ) q * G.val (i, σ) q =
        ∑ o, x t (i, σ) (i, o) * (labelGadget L η M K).val σ o := by
      intro σ
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [hvalii]
      · intro i' _ hi'
        apply Finset.sum_eq_zero; intro o _; rw [hval0 σ i' o hi', mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp only [hred]
    rw [Finset.sum_comm, Fintype.sum_option]
    have hnone : ∑ σ, x t (i, σ) (i, none) * (labelGadget L η M K).val σ none ≤ η * K := by
      simp only [labelGadget, Option.elim_none]
      rw [← Finset.sum_mul]
      have := hle1 t ht none
      nlinarith
    have hsome : ∀ σ', ∑ σ, x t (i, σ) (i, some σ') * (labelGadget L η M K).val σ (some σ')
        ≤ η * M := by
      intro σ'
      calc ∑ σ, x t (i, σ) (i, some σ') * (labelGadget L η M K).val σ (some σ')
          ≤ ∑ σ, x t (i, σ) (i, some σ') * (η * M) := by
            apply Finset.sum_le_sum; intro σ _
            apply mul_le_mul_of_nonneg_left _ (hx _ _).1
            simp only [labelGadget, Option.elim_some]
            apply mul_le_mul_of_nonneg_left _ hη.le
            split_ifs <;> linarith
        _ ≤ η * M := by
            rw [← Finset.sum_mul]
            have := hle1 t ht (some σ')
            have : 0 < η * M := mul_pos hη (by linarith)
            nlinarith
    have := Finset.sum_le_sum (fun σ' (_ : σ' ∈ Finset.univ) => hsome σ')
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    linarith
  -- payment per round
  have hP : ∀ t ∈ Finset.Icc 1 T, η * K * secondHighest (fun σ => m t (i, σ)) ≤
      ∑ σ, ∑ q, x t (i, σ) q * G.highestOther (m t) (i, σ) q := by
    intro t ht
    obtain ⟨hmb, hx, _, _⟩ := hA t ht
    have h1 : ∀ σ, x t (i, σ) (i, none) * (η * K * secondHighest (fun σ => m t (i, σ))) ≤
        ∑ q, x t (i, σ) q * G.highestOther (m t) (i, σ) q := by
      intro σ
      have hsingle := Finset.single_le_sum
        (f := fun q => x t (i, σ) q * G.highestOther (m t) (i, σ) q)
        (fun q _ => mul_nonneg (hx _ _).1 (G.lib_highestOther_nonneg _ _ _))
        (Finset.mem_univ (i, none))
      have hb : η * K * secondHighest (fun σ => m t (i, σ)) ≤
          G.highestOther (m t) (i, σ) (i, none) := by
        rw [mul_comm]
        apply lab_sh_mul_le (fun σ => m t (i, σ)) σ (η * K) _ hηK
          (G.lib_highestOther_nonneg _ _ _)
        intro σ' hσ'
        have hne : (i, σ') ≠ (i, σ) := by
          intro h; exact hσ' (Prod.ext_iff.1 h).2
        have := G.lib_bid_le_highestOther (m t) hne (i, none)
        simpa [Instance.bid, hvalii, labelGadget] using this
      have := mul_le_mul_of_nonneg_left hb (hx (i, σ) (i, none)).1
      linarith
    have := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => h1 σ)
    rw [← Finset.sum_mul, heq1 t ht, one_mul] at this
    exact this
  have hRos : ∀ σ, ∑ t ∈ Finset.Icc 1 T, ∑ q, x t (i, σ) q * G.highestOther (m t) (i, σ) q
      - T * β ≤ ∑ t ∈ Finset.Icc 1 T, ∑ q, x t (i, σ) q * G.val (i, σ) q :=
    fun σ => lab_ros_mul T hT β _ _ (hR (i, σ))
  have hsumR := Finset.sum_le_sum (fun σ (_ : σ ∈ Finset.univ) => hRos σ)
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsumR
  rw [Finset.sum_comm (f := fun σ t => ∑ q, x t (i, σ) q * G.val (i, σ) q)] at hsumR
  have hVs := Finset.sum_le_sum hV
  have hPs := Finset.sum_le_sum hP
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ← Finset.mul_sum] at *
  have hcast : ((T + 1 - 1 : ℕ) : ℝ) = T := by simp
  rw [hcast] at hVs
  have hLβ : (Fintype.card L : ℝ) * (T * β) ≤ Fintype.card L * (T * (η * M)) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left hβ (Nat.cast_nonneg _)
  have key : η * K * ∑ t ∈ Finset.Icc 1 T, secondHighest (fun σ => m t (i, σ)) ≤
      η * K * (T * (1 + 2 * (M * Fintype.card L / K))) := by
    have e : η * K * (T * (1 + 2 * (M * Fintype.card L / K))) =
        T * (Fintype.card L * (η * M) + η * K) + Fintype.card L * (T * (η * M)) := by
      field_simp; ring
    rw [e]; linarith
  exact le_of_mul_le_mul_left key hηK

end AutobidInapprox

open AutobidInapprox in
theorem solution {L : Type} [Fintype L] (d : ℕ) (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M)
    (hK : 0 < K) (T : ℕ) (β : ℝ) (m : ℕ → Fin d × L → ℝ) (x : ℕ → Fin d × L → Fin d × Option L → ℝ)
    (hseq : (labelGadgets d L η M K).IsSecondPriceSeq T β m x) (lam : ℝ) (hlam : 1 < lam)
    (hβ : β ≤ η * M) :
    (T : ℝ) * (1 - 2 * d / lam) ≤
      (((Finset.Icc 1 T).filter (fun t => ∀ i : Fin d,
        secondHighest (fun σ => m t (i, σ)) ≤ lam * M * Fintype.card L / K + 1)).card : ℝ) := by
  have hlam0 : 0 < lam := by linarith
  set θ := lam * M * Fintype.card L / K + 1
  have hcard0 := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 T)
    (fun t => ∀ i : Fin d, secondHighest (fun σ => m t (i, σ)) ≤ θ)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard0
  have hcard : (((Finset.Icc 1 T).filter
      (fun t => ∀ i : Fin d, secondHighest (fun σ => m t (i, σ)) ≤ θ)).card : ℝ) +
      ((Finset.Icc 1 T).filter
      (fun t => ¬ ∀ i : Fin d, secondHighest (fun σ => m t (i, σ)) ≤ θ)).card = T := by
    exact_mod_cast hcard0
  have hbad : (((Finset.Icc 1 T).filter
      (fun t => ¬ ∀ i : Fin d, secondHighest (fun σ => m t (i, σ)) ≤ θ)).card : ℝ) * lam
      ≤ 2 * d * T := by
    by_cases hL : ∃ σ1 σ2 : L, σ1 ≠ σ2
    · obtain ⟨σ1, σ2, h12⟩ := hL
      have hcL : (2 : ℝ) ≤ Fintype.card L := by
        have : 2 ≤ Fintype.card L := Fintype.one_lt_card_iff.2 ⟨σ1, σ2, h12⟩
        exact_mod_cast this
      have ha : 0 < M * Fintype.card L / K := by
        apply div_pos _ hK; nlinarith
      have hθ : θ = lam * (M * Fintype.card L / K) + 1 := by
        simp only [θ]; ring
      have hi : ∀ i : Fin d, (((Finset.Icc 1 T).filter
          (fun t => ¬ secondHighest (fun σ => m t (i, σ)) ≤ θ)).card : ℝ) * lam ≤ 2 * T := by
        intro i
        rw [hθ]
        apply lab_count T _ _ lam ha hlam _
          (l44_sum_bound d η M K hη hM hK T β m x hseq hβ σ1 i)
        intro t ht
        exact lab_sh_ge_one _ σ1 σ2 h12 (fun σ => ((hseq.2.1 t ht).1 (i, σ)).1)
      have hsub : (Finset.Icc 1 T).filter
          (fun t => ¬ ∀ i : Fin d, secondHighest (fun σ => m t (i, σ)) ≤ θ) ⊆
          Finset.univ.biUnion (fun i : Fin d => (Finset.Icc 1 T).filter
            (fun t => ¬ secondHighest (fun σ => m t (i, σ)) ≤ θ)) := by
        intro t ht
        rw [Finset.mem_filter] at ht
        push Not at ht
        obtain ⟨i, hi'⟩ := ht.2
        rw [Finset.mem_biUnion]
        exact ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨ht.1, not_le.2 hi'⟩⟩
      have hc1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have hc2 : (((Finset.Icc 1 T).filter
          (fun t => ¬ ∀ i : Fin d, secondHighest (fun σ => m t (i, σ)) ≤ θ)).card : ℝ) ≤
          ∑ i : Fin d, (((Finset.Icc 1 T).filter
            (fun t => ¬ secondHighest (fun σ => m t (i, σ)) ≤ θ)).card : ℝ) := by
        exact_mod_cast hc1
      have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hi i)
      rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hs
      have := mul_le_mul_of_nonneg_right hc2 hlam0.le
      linarith
    · push Not at hL
      have : (Finset.Icc 1 T).filter
          (fun t => ¬ ∀ i : Fin d, secondHighest (fun σ => m t (i, σ)) ≤ θ) = ∅ := by
        apply Finset.filter_false_of_mem
        intro t _
        rw [not_not]
        intro i
        rw [lab_sh_zero _ hL]
        have : 0 ≤ lam * M * Fintype.card L / K := by
          apply div_nonneg _ hK.le
          exact mul_nonneg (mul_nonneg hlam0.le (by linarith)) (Nat.cast_nonneg _)
        simp only [θ]; linarith
      rw [this]; simp; positivity
  have e : (T : ℝ) * (1 - 2 * d / lam) = T - 2 * d * T / lam := by ring
  rw [e]
  have : 2 * d * T / lam ≥ (((Finset.Icc 1 T).filter
      (fun t => ¬ ∀ i : Fin d, secondHighest (fun σ => m t (i, σ)) ≤ θ)).card : ℝ) := by
    rw [ge_iff_le, le_div_iff₀ hlam0]; exact hbad
  linarith
