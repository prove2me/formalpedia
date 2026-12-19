-- Prove2me | solution 1 for AutobidInapprox.responsive_welfare_near_opt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:28:21.983998+00:00
-- url     : https://prove2.me/submissions/c55f8ecc-51fb-468d-9948-0203f2327703

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

set_option linter.unusedSectionVars false

namespace RWAO

variable {N S : Type} [Fintype N] [Fintype S]

/-! ### Basic facts about `highestOther` -/

theorem hO_nonneg (I : Instance N S) (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.highestOther m i j := by
  unfold Instance.highestOther
  exact Finset.le_fold_max _ |>.2 (Or.inl le_rfl)

theorem hO_le (I : Instance N S) (m : N → ℝ) (i : N) (j : S) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ o, o ≠ i → I.bid m o j ≤ a) : I.highestOther m i j ≤ a := by
  unfold Instance.highestOther
  refine (Finset.fold_max_le _).2 ⟨ha, fun o ho => h o (Finset.ne_of_mem_erase ho)⟩

theorem le_hO (I : Instance N S) (m : N → ℝ) (i o : N) (j : S) (ho : o ≠ i) :
    I.bid m o j ≤ I.highestOther m i j := by
  unfold Instance.highestOther
  exact (Finset.le_fold_max _).2 (Or.inr ⟨o, Finset.mem_erase.2 ⟨ho, Finset.mem_univ _⟩, le_rfl⟩)

theorem exists_of_hO_pos (I : Instance N S) (m : N → ℝ) (i : N) (j : S)
    (h : 0 < I.highestOther m i j) : ∃ o, o ≠ i ∧ 0 < I.bid m o j := by
  by_contra hc
  push_neg at hc
  have := hO_le I m i j 0 le_rfl hc
  linarith

theorem hO_mono (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m m' : N → ℝ) (i : N) (j : S)
    (h : ∀ o, o ≠ i → m o ≤ m' o) : I.highestOther m i j ≤ I.highestOther m' i j := by
  refine hO_le I m i j _ (hO_nonneg I m' i j) fun o ho => ?_
  refine le_trans ?_ (le_hO I m' i o j ho)
  unfold Instance.bid
  exact mul_le_mul_of_nonneg_right (h o ho) (hv o j)

/-! ### The floor multipliers -/

/-- the floor multiplier `max(1, (1 + μ/2) m_safe)` -/
def fl (I : Instance N S) (μ : ℝ) (i : N) : ℝ := max 1 ((1 + μ / 2) * I.msafe μ i)

theorem sSup_D_le (I : Instance N S) (hM : 1 ≤ I.M) (i : N) :
    0 ≤ sSup {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi} ∧
      sSup {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi} ≤ I.M := by
  refine ⟨Real.sSup_nonneg fun y hy => by linarith [hy.1], Real.sSup_le (fun y hy => by
    obtain ⟨m', hlt, hle, _⟩ := hy.2
    linarith) (by linarith)⟩

theorem msafe_nonneg (I : Instance N S) (hM : 1 ≤ I.M) (μ : ℝ) (hμ1 : μ < 1) (i : N) :
    0 ≤ I.msafe μ i :=
  mul_nonneg (by linarith) (sSup_D_le I hM i).1

theorem fl_props (I : Instance N S) (hM : 1 ≤ I.M) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (i : N) :
    1 ≤ fl I μ i ∧ fl I μ i ≤ I.M ∧ I.msafe μ i ≤ fl I μ i ∧
      (1 + μ / 2) * I.msafe μ i ≤ fl I μ i ∧ (1 + μ / 2) * I.msafe μ i ≤ I.M := by
  have h0 := msafe_nonneg I hM μ hμ1 i
  obtain ⟨hs0, hsM⟩ := sSup_D_le I hM i
  have hms : I.msafe μ i = (1 - μ) * sSup {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi} := rfl
  have hfm : (1 + μ / 2) * I.msafe μ i ≤ I.M := by
    rw [hms]
    have : (1 + μ / 2) * (1 - μ) ≤ 1 := by nlinarith
    calc (1 + μ / 2) * ((1 - μ) * sSup {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi})
        = ((1 + μ / 2) * (1 - μ)) * sSup {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi} := by ring
      _ ≤ 1 * I.M := mul_le_mul this hsM hs0 zero_le_one
      _ = I.M := one_mul _
  refine ⟨le_max_left _ _, max_le hM hfm, ?_, le_max_right _ _, hfm⟩
  refine le_trans ?_ (le_max_right _ _)
  nlinarith

/-- A winner at its floor multiplier: every competing bid is at most its value. -/
theorem fl_dom (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (m : N → ℝ) (hm : ∀ o, 1 ≤ m o ∧ m o ≤ I.M) (i : N) (j : S)
    (hi : m i = fl I μ i) (htop : I.IsTopBid m i j) : ∀ o, o ≠ i → m o * I.val o j ≤ I.val i j := by
  intro o ho
  by_cases hcase : (1 + μ / 2) * I.msafe μ i ≤ 1
  · have hf : fl I μ i = 1 := max_eq_left hcase
    have := htop o
    unfold Instance.bid at this
    rw [hi, hf, one_mul] at this
    exact this
  · push_neg at hcase
    have hf : fl I μ i = (1 + μ / 2) * I.msafe μ i := max_eq_right hcase.le
    set D := {mi : ℝ | 1 ≤ mi ∧ I.PacingDominated i mi} with hD
    have hms : I.msafe μ i = (1 - μ) * sSup D := rfl
    obtain ⟨hs0, hsM⟩ := sSup_D_le I hM i
    have hspos : 0 < sSup D := by
      by_contra hc
      have : sSup D = 0 := le_antisymm (not_lt.1 hc) hs0
      rw [hms, this] at hcase
      simp at hcase
      linarith
    have hne : D.Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, Real.sSup_empty] at hspos
      exact lt_irrefl _ hspos
    have hlt : fl I μ i < sSup D := by
      rw [hf, hms]
      have : (1 + μ / 2) * (1 - μ) < 1 := by nlinarith
      nlinarith
    obtain ⟨mi, hmiD, hmi⟩ := exists_lt_of_lt_csSup hne hlt
    obtain ⟨m', hm'lt, hm'M, hdom⟩ := hmiD.2
    have key := hdom m (fun o' _ => hm o') j (fun o' ho' => by
      have h1 := htop o'
      unfold Instance.bid at h1
      rw [hi] at h1
      calc m o' * I.val o' j ≤ fl I μ i * I.val i j := h1
        _ ≤ m' * I.val i j := mul_le_mul_of_nonneg_right (by linarith) (hv i j)) o ho
    exact key.le

/-- Consequences: the winner pays at most its value and has a highest value. -/
theorem fl_win (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (m : N → ℝ) (hm : ∀ o, 1 ≤ m o ∧ m o ≤ I.M) (i : N) (j : S)
    (hi : m i = fl I μ i) (htop : I.IsTopBid m i j) :
    I.highestOther m i j ≤ I.val i j ∧ ∀ o, I.val o j ≤ I.val i j := by
  have hd := fl_dom I hv hM μ hμ0 hμ1 m hm i j hi htop
  refine ⟨hO_le I m i j _ (hv i j) fun o ho => hd o ho, fun o => ?_⟩
  by_cases ho : o = i
  · rw [ho]
  · have := hd o ho
    have h1 : I.val o j ≤ m o * I.val o j := le_mul_of_one_le_left (hv o j) (hm o).1
    linarith


/-! ### The construction -/

variable [Nonempty N]

/-- the round-1 (all floors) winner of item `j` -/
def w0 (I : Instance N S) (μ : ℝ) (j : S) : N :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => fl I μ i * I.val i j)
    Finset.univ_nonempty)

theorem w0_spec (I : Instance N S) (μ : ℝ) (j : S) (i : N) :
    fl I μ i * I.val i j ≤ fl I μ (w0 I μ j) * I.val (w0 I μ j) j :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun i => fl I μ i * I.val i j)
    Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def val0 (I : Instance N S) (μ : ℝ) (i : N) : ℝ :=
  ∑ j, if w0 I μ j = i then I.val i j else 0

def pay0 (I : Instance N S) (μ : ℝ) (i : N) : ℝ :=
  ∑ j, if w0 I μ j = i then I.highestOther (fl I μ) i j else 0

/-- zero-payment bidders with a positive safe multiplier -/
def Z0 (I : Instance N S) (μ : ℝ) : Finset N :=
  Finset.univ.filter (fun i => 0 < I.msafe μ i ∧ 0 < val0 I μ i ∧ pay0 I μ i = 0)

def up (I : Instance N S) (μ : ℝ) (i : N) : N → ℝ := Function.update (fl I μ) i I.M

/-- zero-payers that never win a priced item at `M` alone -/
def U (I : Instance N S) (μ : ℝ) : Finset N :=
  (Z0 I μ).filter (fun i => ∀ j, I.IsTopBid (up I μ i) i j → I.highestOther (up I μ i) i j = 0)

def V (I : Instance N S) (μ : ℝ) : Finset N := (Z0 I μ).filter (fun i => i ∉ U I μ)

/-- the bidder probed in round `t` (rounds `2, …, |V| + 1`) -/
def pr (I : Instance N S) (μ : ℝ) (t : ℕ) : Option N :=
  if h : 2 ≤ t ∧ t - 2 < (V I μ).card then
    some (((V I μ).equivFin.symm ⟨t - 2, h.2⟩ : V I μ) : N)
  else none

def atM (I : Instance N S) (μ : ℝ) (t : ℕ) (i : N) : Prop :=
  (i ∈ U I μ ∧ 2 ≤ t) ∨ pr I μ t = some i

def mm (I : Instance N S) (μ : ℝ) (t : ℕ) (i : N) : ℝ := if atM I μ t i then I.M else fl I μ i

def A (I : Instance N S) (μ : ℝ) (t : ℕ) (j : S) : N :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => mm I μ t i * I.val i j)
    Finset.univ_nonempty)

theorem A_top (I : Instance N S) (μ : ℝ) (t : ℕ) (j : S) : I.IsTopBid (mm I μ t) (A I μ t j) j :=
  fun i => (Classical.choose_spec (Finset.exists_max_image Finset.univ
    (fun i => mm I μ t i * I.val i j) Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def W' (I : Instance N S) (μ : ℝ) (t : ℕ) (j : S) : N :=
  if I.IsTopBid (mm I μ t) (w0 I μ j) j then w0 I μ j else A I μ t j

def W (I : Instance N S) (μ : ℝ) (t : ℕ) (j : S) : N :=
  match pr I μ t with
  | some p => if I.IsTopBid (mm I μ t) p j then p else W' I μ t j
  | none => W' I μ t j

def xx (I : Instance N S) (μ : ℝ) (t : ℕ) (i : N) (j : S) : ℝ := if i = W I μ t j then 1 else 0

theorem W'_top (I : Instance N S) (μ : ℝ) (t : ℕ) (j : S) : I.IsTopBid (mm I μ t) (W' I μ t j) j := by
  unfold W'; split_ifs with h
  · exact h
  · exact A_top I μ t j

theorem W_top (I : Instance N S) (μ : ℝ) (t : ℕ) (j : S) : I.IsTopBid (mm I μ t) (W I μ t j) j := by
  unfold W
  cases pr I μ t with
  | none => exact W'_top I μ t j
  | some p =>
    simp only
    split_ifs with h
    · exact h
    · exact W'_top I μ t j

theorem W_probe (I : Instance N S) (μ : ℝ) (t : ℕ) (j : S) (p : N) (hp : pr I μ t = some p)
    (htop : I.IsTopBid (mm I μ t) p j) : W I μ t j = p := by
  unfold W; rw [hp]; simp [htop]

theorem mm_props (I : Instance N S) (hM : 1 ≤ I.M) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℕ)
    (i : N) : fl I μ i ≤ mm I μ t i ∧ mm I μ t i ≤ I.M ∧ 1 ≤ mm I μ t i := by
  have hf := fl_props I hM μ hμ0 hμ1 i
  unfold mm; split_ifs
  · exact ⟨hf.2.1, le_rfl, hM⟩
  · exact ⟨le_rfl, hf.2.1, hf.1⟩

theorem mm_not (I : Instance N S) (μ : ℝ) (t : ℕ) (i : N) (h : ¬ atM I μ t i) :
    mm I μ t i = fl I μ i := by unfold mm; simp [h]

theorem mm_at (I : Instance N S) (μ : ℝ) (t : ℕ) (i : N) (h : atM I μ t i) :
    mm I μ t i = I.M := by unfold mm; simp [h]

theorem pr_mem (I : Instance N S) (μ : ℝ) (t : ℕ) (p : N) (h : pr I μ t = some p) :
    p ∈ V I μ ∧ 2 ≤ t ∧ t ≤ (V I μ).card + 1 := by
  unfold pr at h
  split_ifs at h with hc
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨Subtype.prop _, hc.1, by omega⟩

theorem pr_of_mem (I : Instance N S) (μ : ℝ) (p : N) (hp : p ∈ V I μ) :
    ∃ t, pr I μ t = some p ∧ 2 ≤ t ∧ t ≤ (V I μ).card + 1 := by
  set e := (V I μ).equivFin
  refine ⟨(e ⟨p, hp⟩ : ℕ) + 2, ?_, by omega, by have := (e ⟨p, hp⟩).2; omega⟩
  unfold pr
  have hlt : (e ⟨p, hp⟩ : ℕ) + 2 - 2 < (V I μ).card := by simp
  rw [dif_pos ⟨by omega, hlt⟩]
  congr 1
  have : (⟨(e ⟨p, hp⟩ : ℕ) + 2 - 2, hlt⟩ : Fin (V I μ).card) = e ⟨p, hp⟩ := by
    ext; simp
  rw [this, Equiv.symm_apply_apply]

theorem pr_inj (I : Instance N S) (μ : ℝ) (t t' : ℕ) (p : N) (h : pr I μ t = some p)
    (h' : pr I μ t' = some p) : t = t' := by
  unfold pr at h h'
  split_ifs at h h' with hc hc'
  simp only [Option.some.injEq] at h h'
  rw [← h'] at h
  have := Subtype.ext h
  have := (V I μ).equivFin.symm.injective this
  simp only [Fin.mk.injEq] at this
  omega


theorem up_self (I : Instance N S) (μ : ℝ) (i : N) : up I μ i i = I.M := by
  unfold up; simp

theorem up_ne (I : Instance N S) (μ : ℝ) (i o : N) (h : o ≠ i) : up I μ i o = fl I μ o := by
  unfold up; simp [h]

/-- L4: a member of `U` never wins an item with a positive price. -/
theorem U_top_zero (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (i : N) (hi : i ∈ U I μ) (m : N → ℝ)
    (hm : ∀ o, fl I μ o ≤ m o ∧ m o ≤ I.M) (j : S) (htop : I.IsTopBid m i j) :
    I.highestOther m i j = 0 := by
  have hU := (Finset.mem_filter.1 hi).2
  have htop' : I.IsTopBid (up I μ i) i j := by
    intro o
    unfold Instance.bid
    rw [up_self]
    by_cases ho : o = i
    · rw [ho, up_self]
    · rw [up_ne I μ i o ho]
      have h1 := htop o
      unfold Instance.bid at h1
      calc fl I μ o * I.val o j ≤ m o * I.val o j :=
            mul_le_mul_of_nonneg_right (hm o).1 (hv o j)
        _ ≤ m i * I.val i j := h1
        _ ≤ I.M * I.val i j := mul_le_mul_of_nonneg_right (hm i).2 (hv i j)
  have h0 := hU j htop'
  by_contra hne
  have hpos : 0 < I.highestOther m i j := lt_of_le_of_ne (hO_nonneg I m i j) (Ne.symm hne)
  obtain ⟨o, ho, hbo⟩ := exists_of_hO_pos I m i j hpos
  unfold Instance.bid at hbo
  have hvo : 0 < I.val o j := by
    by_contra hc
    have : I.val o j = 0 := le_antisymm (not_lt.1 hc) (hv o j)
    rw [this, mul_zero] at hbo; exact lt_irrefl _ hbo
  have h2 := le_hO I (up I μ i) i o j ho
  unfold Instance.bid at h2
  rw [up_ne I μ i o ho] at h2
  have hf := (fl_props I hM μ hμ0 hμ1 o).1
  have : 0 < fl I μ o * I.val o j := mul_pos (by linarith) hvo
  linarith

/-- L5: in its probe round, a member of `V` wins an item with a positive price. -/
theorem probe_win (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℕ) (p : N) (hp : pr I μ t = some p) :
    ∃ j, W I μ t j = p ∧ 0 < I.highestOther (mm I μ t) p j := by
  have hpV := (pr_mem I μ t p hp).1
  have hpZ := (Finset.mem_filter.1 hpV).1
  have hpU := (Finset.mem_filter.1 hpV).2
  have : ¬ ∀ j, I.IsTopBid (up I μ p) p j → I.highestOther (up I μ p) p j = 0 := by
    intro hall; exact hpU (Finset.mem_filter.2 ⟨hpZ, hall⟩)
  push_neg at this
  obtain ⟨j, htop, hne⟩ := this
  have hpos : 0 < I.highestOther (up I μ p) p j := lt_of_le_of_ne (hO_nonneg _ _ _ _) (Ne.symm hne)
  -- the value of `p` on `j` is positive
  have hvp : 0 < I.val p j := by
    obtain ⟨q, hq, hbq⟩ := exists_of_hO_pos I _ p j hpos
    have := htop q
    unfold Instance.bid at this hbq
    rw [up_self] at this
    by_contra hc
    have h0 : I.val p j = 0 := le_antisymm (not_lt.1 hc) (hv p j)
    rw [h0, mul_zero] at this; linarith
  have hatp : atM I μ t p := Or.inr hp
  have htop2 : I.IsTopBid (mm I μ t) p j := by
    intro q
    unfold Instance.bid
    rw [mm_at I μ t p hatp]
    by_cases hqp : q = p
    · rw [hqp, mm_at I μ t p hatp]
    by_cases hqU : q ∈ U I μ ∧ 2 ≤ t
    · rw [mm_at I μ t q (Or.inl hqU)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      by_contra hlt
      push_neg at hlt
      -- `q` alone at `M` would win `j` at a positive price
      have hqtop : I.IsTopBid (up I μ q) q j := by
        intro r
        unfold Instance.bid
        rw [up_self]
        by_cases hrq : r = q
        · rw [hrq, up_self]
        rw [up_ne I μ q r hrq]
        by_cases hrp : r = p
        · rw [hrp]
          have := (fl_props I hM μ hμ0 hμ1 p).2.1
          calc fl I μ p * I.val p j ≤ I.M * I.val p j := mul_le_mul_of_nonneg_right this (hv p j)
            _ ≤ I.M * I.val q j := mul_le_mul_of_nonneg_left hlt.le (by linarith)
        · have h1 := htop r
          unfold Instance.bid at h1
          rw [up_ne I μ p r hrp, up_self] at h1
          calc fl I μ r * I.val r j ≤ I.M * I.val p j := h1
            _ ≤ I.M * I.val q j := mul_le_mul_of_nonneg_left hlt.le (by linarith)
      have hz := U_top_zero I hv hM μ hμ0 hμ1 q hqU.1 (up I μ q) (fun o => by
        by_cases ho : o = q
        · rw [ho, up_self]; exact ⟨(fl_props I hM μ hμ0 hμ1 q).2.1, le_rfl⟩
        · rw [up_ne I μ q o ho]; exact ⟨le_rfl, (fl_props I hM μ hμ0 hμ1 o).2.1⟩) j hqtop
      have hpq : p ≠ q := fun h => hqp h.symm
      have h2 := le_hO I (up I μ q) q p j hpq
      unfold Instance.bid at h2
      rw [up_ne I μ q p hpq] at h2
      have hf := (fl_props I hM μ hμ0 hμ1 p).1
      have : 0 < fl I μ p * I.val p j := mul_pos (by linarith) hvp
      linarith
    · have hnat : ¬ atM I μ t q := by
        rintro (h | h)
        · exact hqU h
        · rw [hp] at h; exact hqp (Option.some.inj h).symm
      rw [mm_not I μ t q hnat]
      have h1 := htop q
      unfold Instance.bid at h1
      rwa [up_ne I μ p q hqp, up_self] at h1
  refine ⟨j, W_probe I μ t j p hp htop2, lt_of_lt_of_le hpos (hO_mono I hv _ _ p j fun o ho => ?_)⟩
  rw [up_ne I μ p o ho]
  exact (mm_props I hM μ hμ0 hμ1 t o).1


theorem xx_eq (I : Instance N S) (μ : ℝ) (t : ℕ) (i : N) (j : S) :
    xx I μ t i j = if i = W I μ t j then 1 else 0 := rfl

theorem pr_one (I : Instance N S) (μ : ℝ) : pr I μ 1 = none := by
  unfold pr; rw [dif_neg (by omega)]

theorem not_atM_one (I : Instance N S) (μ : ℝ) (i : N) : ¬ atM I μ 1 i := by
  rintro (h | h)
  · omega
  · rw [pr_one] at h; cases h

theorem W_one (I : Instance N S) (μ : ℝ) (j : S) : W I μ 1 j = w0 I μ j := by
  have hmm : mm I μ 1 = fl I μ := funext fun i => mm_not I μ 1 i (not_atM_one I μ i)
  unfold W; rw [pr_one]
  simp only
  unfold W'
  rw [if_pos]
  intro i
  unfold Instance.bid; rw [hmm]; exact w0_spec I μ j i

theorem sum_single_le {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (a : ι)
    (ha : a ∈ s) : f a ≤ ∑ b ∈ s, f b := Finset.single_le_sum hf ha

theorem pay_nonneg (I : Instance N S) (μ : ℝ) (t : ℕ) (i : N) :
    0 ≤ ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by rw [xx_eq]; split_ifs <;> norm_num) (hO_nonneg _ _ _ _)

theorem cumPay_nonneg (I : Instance N S) (μ : ℝ) (i : N) (τ : ℕ) :
    0 ≤ I.cumPayment (mm I μ) (xx I μ) i τ :=
  Finset.sum_nonneg fun t _ => pay_nonneg I μ t i

theorem cumVal_nonneg (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (μ : ℝ) (i : N) (τ : ℕ) :
    0 ≤ I.cumValue (xx I μ) i τ :=
  Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (by rw [xx_eq]; split_ifs <;> norm_num) (hv i j)

theorem cumPay_ge (I : Instance N S) (μ : ℝ) (i : N) (τ t : ℕ) (ht : t ∈ Finset.Icc 1 τ) :
    ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j ≤ I.cumPayment (mm I μ) (xx I μ) i τ :=
  Finset.single_le_sum (f := fun t => ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j)
    (fun t _ => pay_nonneg I μ t i) ht

/-- L7: after the probe rounds, a bidder outside `U` with a positive safe multiplier that has
received value has paid something. -/
theorem pay_pos (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (i : N) (τ : ℕ) (hτ : (V I μ).card + 1 ≤ τ)
    (hms : 0 < I.msafe μ i) (hiU : i ∉ U I μ) (hcv : 0 < I.cumValue (xx I μ) i τ) :
    0 < I.cumPayment (mm I μ) (xx I μ) i τ := by
  by_cases hiV : i ∈ V I μ
  · obtain ⟨t0, ht0, h2, hle⟩ := pr_of_mem I μ i hiV
    obtain ⟨j, hW, hpos⟩ := probe_win I hv hM μ hμ0 hμ1 t0 i ht0
    have hx : xx I μ t0 i j = 1 := by rw [xx_eq, if_pos hW.symm]
    have h1 : I.highestOther (mm I μ t0) i j ≤ ∑ j, xx I μ t0 i j * I.highestOther (mm I μ t0) i j := by
      have := Finset.single_le_sum (f := fun j => xx I μ t0 i j * I.highestOther (mm I μ t0) i j)
        (fun j _ => mul_nonneg (by rw [xx_eq]; split_ifs <;> norm_num) (hO_nonneg _ _ _ _))
        (Finset.mem_univ j)
      simpa [hx] using this
    have h2' := cumPay_ge I μ i τ t0 (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    linarith
  · have hiZ : i ∉ Z0 I μ := fun h => hiV (Finset.mem_filter.2 ⟨h, hiU⟩)
    have hnot : ¬ (0 < I.msafe μ i ∧ 0 < val0 I μ i ∧ pay0 I μ i = 0) := fun h =>
      hiZ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    by_cases hp0 : pay0 I μ i = 0
    · -- `i` received no value in round 1: any value comes with a positive price
      have hval0 : val0 I μ i ≤ 0 := by
        by_contra hc; exact hnot ⟨hms, lt_of_not_ge hc, hp0⟩
      by_contra hcp
      have hcp0 : I.cumPayment (mm I μ) (xx I μ) i τ = 0 :=
        le_antisymm (not_lt.1 hcp) (cumPay_nonneg I μ i τ)
      -- find a round and item with positive value
      have : ∃ t ∈ Finset.Icc 1 τ, ∃ j, 0 < xx I μ t i j * I.val i j := by
        by_contra hc
        push_neg at hc
        have : I.cumValue (xx I μ) i τ ≤ 0 :=
          Finset.sum_nonpos fun t ht => Finset.sum_nonpos fun j _ => hc t ht j
        linarith
      obtain ⟨t, ht, j, hpos⟩ := this
      have hWi : W I μ t j = i := by
        by_contra hc; rw [xx_eq, if_neg (Ne.symm hc)] at hpos; simp at hpos
      have hx : xx I μ t i j = 1 := by rw [xx_eq, if_pos hWi.symm]
      have hvij : 0 < I.val i j := by rw [hx, one_mul] at hpos; exact hpos
      have hpay_t : ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j = 0 :=
        le_antisymm (hcp0 ▸ cumPay_ge I μ i τ t ht) (pay_nonneg I μ t i)
      have hO0 : I.highestOther (mm I μ t) i j = 0 := by
        have := Finset.single_le_sum (f := fun j => xx I μ t i j * I.highestOther (mm I μ t) i j)
          (fun j _ => mul_nonneg (by rw [xx_eq]; split_ifs <;> norm_num) (hO_nonneg _ _ _ _))
          (Finset.mem_univ j)
        simp only [hx, one_mul] at this
        exact le_antisymm (hpay_t ▸ this) (hO_nonneg _ _ _ _)
      -- all competitors value `j` at zero, so `i` is the round-1 winner of `j`
      have hothers : ∀ o, o ≠ i → I.val o j = 0 := by
        intro o ho
        have h1 := le_hO I (mm I μ t) i o j ho
        rw [hO0] at h1
        unfold Instance.bid at h1
        have hm1 := (mm_props I hM μ hμ0 hμ1 t o).2.2
        by_contra hne
        have : 0 < I.val o j := lt_of_le_of_ne (hv o j) (Ne.symm hne)
        have : 0 < mm I μ t o * I.val o j := mul_pos (by linarith) this
        linarith
      have hw0 : w0 I μ j = i := by
        by_contra hne
        have h1 := w0_spec I μ j i
        rw [hothers _ hne, mul_zero] at h1
        have hf := (fl_props I hM μ hμ0 hμ1 i).1
        have : 0 < fl I μ i * I.val i j := mul_pos (by linarith) hvij
        linarith
      have : I.val i j ≤ val0 I μ i := by
        have := Finset.single_le_sum (f := fun j => if w0 I μ j = i then I.val i j else 0)
          (fun j _ => by split_ifs <;> [exact hv i j; exact le_rfl]) (Finset.mem_univ j)
        simpa [val0, hw0] using this
      linarith
    · have hp1 : pay0 I μ i ≤ ∑ j, xx I μ 1 i j * I.highestOther (mm I μ 1) i j := by
        have hmm : mm I μ 1 = fl I μ := funext fun i => mm_not I μ 1 i (not_atM_one I μ i)
        unfold pay0
        rw [hmm]
        refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
        rw [xx_eq, W_one]
        by_cases h : w0 I μ j = i
        · simp [h]
        · simp [h, Ne.symm h]
      have hp0' : 0 < pay0 I μ i := by
        have : 0 ≤ pay0 I μ i := Finset.sum_nonneg fun j _ => by
          split_ifs <;> [exact hO_nonneg _ _ _ _; exact le_rfl]
        exact lt_of_le_of_ne this (Ne.symm hp0)
      have := cumPay_ge I μ i τ 1 (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩)
      linarith


/-! ### Efficiency, welfare, and the RoS constraint -/

def vwin (I : Instance N S) (j : S) : N :=
  Classical.choose (Finset.exists_max_image Finset.univ (fun i => I.val i j) Finset.univ_nonempty)

theorem vwin_spec (I : Instance N S) (j : S) (i : N) : I.val i j ≤ I.val (vwin I j) j :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ (fun i => I.val i j)
    Finset.univ_nonempty)).2 i (Finset.mem_univ _)

def xo (I : Instance N S) : N → S → ℝ := fun i j => if i = vwin I j then 1 else 0

theorem xo_alloc (I : Instance N S) : IsAllocation (xo I) := by
  refine ⟨fun i j => ?_, fun j => ?_⟩
  · unfold xo; split_ifs <;> norm_num
  · unfold xo; simp [Finset.sum_ite_eq']

theorem welfare_xo (I : Instance N S) : I.welfare (xo I) = ∑ j, I.val (vwin I j) j := by
  unfold Instance.welfare xo
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul, Finset.sum_ite_eq']

theorem welfare_le (I : Instance N S) (y : N → S → ℝ) (hy : IsAllocation y) :
    I.welfare y ≤ ∑ j, I.val (vwin I j) j := by
  unfold Instance.welfare
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * I.val (vwin I j) j :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (vwin_spec I j i) (hy.1 i j).1
    _ = I.val (vwin I j) j := by rw [← Finset.sum_mul, hy.2 j, one_mul]

theorem opt_eq (I : Instance N S) : I.optAllocWelfare = ∑ j, I.val (vwin I j) j := by
  unfold Instance.optAllocWelfare
  refine IsGreatest.csSup_eq ⟨⟨xo I, xo_alloc I, (welfare_xo I).symm⟩, ?_⟩
  rintro w ⟨y, hy, rfl⟩
  exact welfare_le I y hy

theorem mm_box (I : Instance N S) (hM : 1 ≤ I.M) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℕ) :
    ∀ o, 1 ≤ mm I μ t o ∧ mm I μ t o ≤ I.M := fun o =>
  ⟨(mm_props I hM μ hμ0 hμ1 t o).2.2, (mm_props I hM μ hμ0 hμ1 t o).2.1⟩

theorem mm_box' (I : Instance N S) (hM : 1 ≤ I.M) (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℕ) :
    ∀ o, fl I μ o ≤ mm I μ t o ∧ mm I μ t o ≤ I.M := fun o =>
  ⟨(mm_props I hM μ hμ0 hμ1 t o).1, (mm_props I hM μ hμ0 hμ1 t o).2.1⟩

/-- A top bidder that is not the probe of the round pays at most its value and has a highest
value for the item. -/
theorem nonprobe_win (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℕ) (i : N) (j : S) (hp : pr I μ t ≠ some i)
    (htop : I.IsTopBid (mm I μ t) i j) :
    I.highestOther (mm I μ t) i j ≤ I.val i j ∧ ∀ o, I.val o j ≤ I.val i j := by
  by_cases ha : atM I μ t i
  · have hU : i ∈ U I μ := by
      rcases ha with h | h
      · exact h.1
      · exact absurd h hp
    have h0 := U_top_zero I hv hM μ hμ0 hμ1 i hU (mm I μ t) (mm_box' I hM μ hμ0 hμ1 t) j htop
    refine ⟨h0 ▸ hv i j, fun o => ?_⟩
    by_cases ho : o = i
    · rw [ho]
    · have h1 := le_hO I (mm I μ t) i o j ho
      rw [h0] at h1
      unfold Instance.bid at h1
      have hm1 := (mm_props I hM μ hμ0 hμ1 t o).2.2
      have : I.val o j ≤ 0 := by
        by_contra hc
        have : 0 < mm I μ t o * I.val o j := mul_pos (by linarith) (lt_of_not_ge hc)
        linarith
      linarith [hv i j]
  · exact fl_win I hv hM μ hμ0 hμ1 (mm I μ t) (mm_box I hM μ hμ0 hμ1 t) i j
      (mm_not I μ t i ha) htop

theorem round_welfare (I : Instance N S) (μ : ℝ) (t : ℕ) :
    ∑ i, ∑ j, xx I μ t i j * I.val i j = ∑ j, I.val (W I μ t j) j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [xx_eq, ite_mul, Finset.sum_ite_eq']

theorem round_welfare_nonneg (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (μ : ℝ) (t : ℕ) :
    0 ≤ ∑ i, ∑ j, xx I μ t i j * I.val i j := by
  rw [round_welfare]; exact Finset.sum_nonneg fun j _ => hv _ j

theorem round_welfare_opt (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℕ) (hp : pr I μ t = none) :
    ∑ i, ∑ j, xx I μ t i j * I.val i j = I.optAllocWelfare := by
  rw [round_welfare, opt_eq]
  refine Finset.sum_congr rfl fun j _ => le_antisymm (vwin_spec I j _) ?_
  have := (nonprobe_win I hv hM μ hμ0 hμ1 t (W I μ t j) j (by rw [hp]; simp)
    (W_top I μ t j)).2 (vwin I j)
  exact this

/-- the payment bound `B = M Σ_j Σ_o v_{oj}` -/
def Bnd (I : Instance N S) : ℝ := I.M * ∑ j, ∑ o, I.val o j

theorem round_surplus (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (t : ℕ) (i : N) :
    -Bnd I ≤ ∑ j, xx I μ t i j * I.val i j - ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j ∧
    (pr I μ t ≠ some i →
      0 ≤ ∑ j, xx I μ t i j * I.val i j - ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j) := by
  rw [← Finset.sum_sub_distrib]
  constructor
  · unfold Bnd
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hb : I.highestOther (mm I μ t) i j ≤ I.M * ∑ o, I.val o j := by
      refine hO_le I _ i j _ (mul_nonneg (by linarith) (Finset.sum_nonneg fun o _ => hv o j))
        fun o _ => ?_
      unfold Instance.bid
      calc mm I μ t o * I.val o j ≤ I.M * I.val o j :=
            mul_le_mul_of_nonneg_right (mm_props I hM μ hμ0 hμ1 t o).2.1 (hv o j)
        _ ≤ I.M * ∑ o, I.val o j := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun o _ => hv o j) (Finset.mem_univ o)) (by linarith)
    rw [xx_eq]; split_ifs
    · have := hv i j; linarith
    · simp; exact mul_nonneg (by linarith) (Finset.sum_nonneg fun o _ => hv o j)
  · intro hp
    refine Finset.sum_nonneg fun j _ => ?_
    rw [xx_eq]; split_ifs with h
    · have := (nonprobe_win I hv hM μ hμ0 hμ1 t i j hp (h ▸ W_top I μ t j)).1
      linarith
    · simp

theorem total_surplus (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (T : ℕ) (i : N) :
    -Bnd I ≤ ∑ t ∈ Finset.Icc 1 T, ∑ j, xx I μ t i j * I.val i j -
      ∑ t ∈ Finset.Icc 1 T, ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j := by
  rw [← Finset.sum_sub_distrib]
  set f : ℕ → ℝ := fun t => ∑ j, xx I μ t i j * I.val i j -
    ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j with hf
  change -Bnd I ≤ ∑ t ∈ Finset.Icc 1 T, f t
  by_cases hex : ∃ t0 ∈ Finset.Icc 1 T, pr I μ t0 = some i
  · obtain ⟨t0, ht0, hp0⟩ := hex
    rw [← Finset.add_sum_erase _ _ ht0]
    have h1 := (round_surplus I hv hM μ hμ0 hμ1 t0 i).1
    have h2 : 0 ≤ ∑ t ∈ (Finset.Icc 1 T).erase t0, f t := Finset.sum_nonneg fun t ht => by
      refine (round_surplus I hv hM μ hμ0 hμ1 t i).2 fun hp => ?_
      exact (Finset.mem_erase.1 ht).1 (pr_inj I μ t t0 i hp hp0)
    change -Bnd I ≤ f t0 + _
    linarith
  · push_neg at hex
    have hB : 0 ≤ Bnd I := by
      unfold Bnd
      exact mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun o _ => hv o j)
    have : 0 ≤ ∑ t ∈ Finset.Icc 1 T, f t := Finset.sum_nonneg fun t ht =>
      (round_surplus I hv hM μ hμ0 hμ1 t i).2 (hex t ht)
    linarith


/-! ### Item 3 and the main theorem -/

omit [Fintype N] [Fintype S] [Nonempty N] in
theorem avg_ge (f : ℕ → ℝ) (L : ℝ) (t1 t2 : ℕ) (h12 : t1 < t2)
    (h : ∀ τ ∈ Finset.Icc (t1 + 1) t2, L ≤ f τ) :
    L ≤ (1 / ((t2 : ℝ) - t1)) * ∑ τ ∈ Finset.Icc (t1 + 1) t2, f τ := by
  have hcard : ((Finset.Icc (t1 + 1) t2).card : ℝ) = (t2 : ℝ) - t1 := by
    rw [Nat.card_Icc, show t2 + 1 - (t1 + 1) = t2 - t1 by omega, Nat.cast_sub h12.le]
  have hsum : ((Finset.Icc (t1 + 1) t2).card : ℝ) * L ≤ ∑ τ ∈ Finset.Icc (t1 + 1) t2, f τ := by
    have := Finset.card_nsmul_le_sum (Finset.Icc (t1 + 1) t2) f L h
    simpa [nsmul_eq_mul] using this
  rw [hcard] at hsum
  have hd : (0 : ℝ) < (t2 : ℝ) - t1 := by
    have : (t1 : ℝ) < t2 := by exact_mod_cast h12
    linarith
  rw [one_div, le_inv_mul_iff₀ hd]
  linarith

/-- the ratio bound `R = 1 + Σ_i Σ_τ cv/cp` -/
def Rb (I : Instance N S) (μ : ℝ) (T : ℕ) : ℝ :=
  1 + ∑ i, ∑ τ ∈ Finset.Icc 1 T, I.cumValue (xx I μ) i τ / I.cumPayment (mm I μ) (xx I μ) i τ

theorem Rb_pos (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (μ : ℝ) (T : ℕ) : 0 < Rb I μ T := by
  unfold Rb
  have : 0 ≤ ∑ i, ∑ τ ∈ Finset.Icc 1 T,
      I.cumValue (xx I μ) i τ / I.cumPayment (mm I μ) (xx I μ) i τ :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun τ _ =>
      div_nonneg (cumVal_nonneg I hv μ i τ) (cumPay_nonneg I μ i τ)
  linarith

theorem ratio_le_Rb (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (μ : ℝ) (T : ℕ) (i : N)
    (τ : ℕ) (hτ : τ ∈ Finset.Icc 1 T) :
    I.cumValue (xx I μ) i τ / I.cumPayment (mm I μ) (xx I μ) i τ < Rb I μ T := by
  unfold Rb
  have h1 := Finset.single_le_sum
    (f := fun τ => I.cumValue (xx I μ) i τ / I.cumPayment (mm I μ) (xx I μ) i τ)
    (fun τ _ => div_nonneg (cumVal_nonneg I hv μ i τ) (cumPay_nonneg I μ i τ)) hτ
  have h2 := Finset.single_le_sum
    (f := fun i => ∑ τ ∈ Finset.Icc 1 T,
      I.cumValue (xx I μ) i τ / I.cumPayment (mm I μ) (xx I μ) i τ)
    (fun i _ => Finset.sum_nonneg fun τ _ =>
      div_nonneg (cumVal_nonneg I hv μ i τ) (cumPay_nonneg I μ i τ)) (Finset.mem_univ i)
  linarith

theorem item3 (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (α : ℝ) (T : ℕ)
    (hαT : (Fintype.card N : ℝ) + 1 < α * T) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 < s → ∀ i, ∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T,
      α * (T : ℝ) < (t₂ : ℝ) - t₁ →
      (∀ τ ∈ Finset.Icc t₁ (t₂ - 1), ENNReal.ofReal (1 + s) ≤ I.ratio (mm I μ) (xx I μ) i τ) →
      min I.M ((1 + c * s) * I.msafe μ i) ≤
        (1 / ((t₂ : ℝ) - t₁)) * ∑ τ ∈ Finset.Icc (t₁ + 1) t₂, mm I μ τ i := by
  have hR := Rb_pos I hv μ T
  refine ⟨(μ / 2) / Rb I μ T, div_pos (by linarith) hR, ?_⟩
  intro s hs i t1 ht1 t2 ht2 hα hrat
  obtain ⟨ht1a, ht1b⟩ := Finset.mem_Icc.1 ht1
  obtain ⟨ht2a, ht2b⟩ := Finset.mem_Icc.1 ht2
  have hd : (Fintype.card N : ℝ) + 1 < (t2 : ℝ) - t1 := by linarith
  have hd' : Fintype.card N + 1 < t2 - t1 := by
    have h : ((Fintype.card N + 1 : ℕ) : ℝ) < (t2 : ℝ) - t1 := by push_cast; linarith
    have h12 : t1 ≤ t2 := by
      by_contra hc
      have : (t2 : ℝ) < t1 := by exact_mod_cast (lt_of_not_ge hc)
      have : (0 : ℝ) ≤ Fintype.card N := Nat.cast_nonneg _
      linarith
    rw [← Nat.cast_sub h12] at h
    exact_mod_cast h
  have h12 : t1 < t2 := by omega
  have hVc : (V I μ).card ≤ Fintype.card N := Finset.card_le_univ _
  have hc0 : 0 < (μ / 2) / Rb I μ T := div_pos (by linarith) hR
  have hms0 := msafe_nonneg I hM μ hμ1 i
  apply avg_ge _ _ t1 t2 h12
  intro τ hτ
  obtain ⟨hτa, hτb⟩ := Finset.mem_Icc.1 hτ
  by_cases hiU : i ∈ U I μ
  · rw [mm_at I μ τ i (Or.inl ⟨hiU, by omega⟩)]
    exact min_le_left _ _
  by_cases hms : I.msafe μ i ≤ 0
  · have : I.msafe μ i = 0 := le_antisymm hms hms0
    rw [this, mul_zero]
    exact (min_le_right _ _).trans (by linarith [(mm_props I hM μ hμ0 hμ1 τ i).2.2])
  push_neg at hms
  -- the multiplier stays at least the floor `(1 + μ/2) msafe`, so it suffices that `cs ≤ μ/2`
  suffices hcs : (μ / 2) / Rb I μ T * s ≤ μ / 2 by
    refine (min_le_right _ _).trans ?_
    calc (1 + (μ / 2) / Rb I μ T * s) * I.msafe μ i ≤ (1 + μ / 2) * I.msafe μ i :=
          mul_le_mul_of_nonneg_right (by linarith) hms0
      _ ≤ fl I μ i := (fl_props I hM μ hμ0 hμ1 i).2.2.2.1
      _ ≤ mm I μ τ i := (mm_props I hM μ hμ0 hμ1 τ i).1
  set τ0 := t2 - 1 with hτ0
  have hτ0m : τ0 ∈ Finset.Icc t1 (t2 - 1) := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  have hr := hrat τ0 hτ0m
  have hτ0T : τ0 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  unfold Instance.ratio at hr
  have hpos1 : (0 : ENNReal) < ENNReal.ofReal (1 + s) := ENNReal.ofReal_pos.2 (by linarith)
  by_cases hcv : I.cumValue (xx I μ) i τ0 ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hcv, ENNReal.zero_div] at hr
    exact absurd (lt_of_lt_of_le hpos1 hr) (lt_irrefl _)
  push_neg at hcv
  have hcp := pay_pos I hv hM μ hμ0 hμ1 i τ0 (by omega) hms hiU hcv
  rw [← ENNReal.ofReal_div_of_pos hcp,
    ENNReal.ofReal_le_ofReal_iff (div_nonneg hcv.le hcp.le)] at hr
  have hlt := ratio_le_Rb I hv μ T i τ0 hτ0T
  have hsR : s ≤ Rb I μ T := by linarith
  calc (μ / 2) / Rb I μ T * s ≤ (μ / 2) / Rb I μ T * Rb I μ T :=
        mul_le_mul_of_nonneg_left hsR hc0.le
    _ = μ / 2 := div_mul_cancel₀ _ hR.ne'


theorem opt_nonneg (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) : 0 ≤ I.optAllocWelfare := by
  rw [opt_eq]; exact Finset.sum_nonneg fun j _ => hv _ j

theorem welfare_bound (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (T : ℕ) (hT : 1 ≤ T) :
    (1 - (Fintype.card N : ℝ) / T) * I.optAllocWelfare ≤ I.seqWelfare T (xx I μ) := by
  unfold Instance.seqWelfare
  set G := (Finset.Icc 1 T).filter (fun t => pr I μ t = none) with hG
  have hO := opt_nonneg I hv
  have hsum : (G.card : ℝ) * I.optAllocWelfare ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, xx I μ t i j * I.val i j := by
    calc (G.card : ℝ) * I.optAllocWelfare = ∑ t ∈ G, ∑ i, ∑ j, xx I μ t i j * I.val i j := by
          rw [Finset.sum_congr rfl fun t ht =>
            round_welfare_opt I hv hM μ hμ0 hμ1 t (Finset.mem_filter.1 ht).2]
          simp [hG]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun t _ _ => round_welfare_nonneg I hv μ t
  have hcard : (T : ℝ) - Fintype.card N ≤ G.card := by
    have h1 : G.card + ((Finset.Icc 1 T).filter (fun t => ¬ pr I μ t = none)).card =
        (Finset.Icc 1 T).card := Finset.card_filter_add_card_filter_not _
    have h2 : ((Finset.Icc 1 T).filter (fun t => ¬ pr I μ t = none)).card ≤ Fintype.card N := by
      calc _ ≤ (Finset.Icc 2 ((V I μ).card + 1)).card := by
            refine Finset.card_le_card fun t ht => ?_
            obtain ⟨-, hne⟩ := Finset.mem_filter.1 ht
            obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hne
            obtain ⟨-, h2, h3⟩ := pr_mem I μ t p hp
            exact Finset.mem_Icc.2 ⟨h2, h3⟩
        _ = (V I μ).card := by rw [Nat.card_Icc]; omega
        _ ≤ Fintype.card N := Finset.card_le_univ _
    rw [Nat.card_Icc] at h1
    have : T ≤ G.card + Fintype.card N := by omega
    have : (T : ℝ) ≤ G.card + Fintype.card N := by exact_mod_cast this
    linarith
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have e : (1 - (Fintype.card N : ℝ) / T) * I.optAllocWelfare =
      (1 / (T : ℝ)) * (((T : ℝ) - Fintype.card N) * I.optAllocWelfare) := by
    field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ((T : ℝ) - Fintype.card N) * I.optAllocWelfare ≤ (G.card : ℝ) * I.optAllocWelfare :=
        mul_le_mul_of_nonneg_right hcard hO
    _ ≤ _ := hsum

theorem main (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ),
      I.IsResponsive T α β μ m x ∧
      (1 - (Fintype.card N : ℝ) / T) * I.optAllocWelfare ≤ I.seqWelfare T x := by
  refine ⟨⌈((Fintype.card N : ℝ) + 1) / α⌉₊ + ⌈Bnd I / β⌉₊ + 1, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by omega
  have hTr : ((⌈((Fintype.card N : ℝ) + 1) / α⌉₊ + ⌈Bnd I / β⌉₊ + 1 : ℕ) : ℝ) ≤ T := by
    exact_mod_cast hT
  push_cast at hTr
  have hc1 := Nat.le_ceil (((Fintype.card N : ℝ) + 1) / α)
  have hc2 := Nat.le_ceil (Bnd I / β)
  have hc1' : (0 : ℝ) ≤ ⌈((Fintype.card N : ℝ) + 1) / α⌉₊ := Nat.cast_nonneg _
  have hc2' : (0 : ℝ) ≤ ⌈Bnd I / β⌉₊ := Nat.cast_nonneg _
  have hαT : (Fintype.card N : ℝ) + 1 < α * T := by
    have : ((Fintype.card N : ℝ) + 1) / α < T := by linarith
    rwa [div_lt_iff₀ hα, mul_comm] at this
  have hβT : Bnd I ≤ β * T := by
    have : Bnd I / β ≤ T := by linarith
    rwa [div_le_iff₀ hβ, mul_comm] at this
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT1
  refine ⟨mm I μ, xx I μ, ⟨⟨hT1, fun t _ => ⟨mm_box I hM μ hμ0 hμ1 t, fun i j => ?_,
    fun i j hx => ?_, fun j => ?_⟩, fun i => ?_⟩, fun i t _ => ?_,
    item3 I hv hM μ hμ0 hμ1 α T hαT⟩, welfare_bound I hv hM μ hμ0 hμ1 T hT1⟩
  · rw [xx_eq]; split_ifs <;> norm_num
  · rw [xx_eq] at hx; split_ifs at hx with h
    · rw [h]; exact W_top I μ t j
    · norm_num at hx
  · simp [xx_eq, Finset.sum_ite_eq']
  · have h := total_surplus I hv hM μ hμ0 hμ1 T i
    have e : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, xx I μ t i j * I.val i j -
        ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j
          - β) = (1 / (T : ℝ)) * ((∑ t ∈ Finset.Icc 1 T, ∑ j, xx I μ t i j * I.val i j -
          ∑ t ∈ Finset.Icc 1 T, ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j) + β * T) := by
      field_simp; ring
    have : 0 ≤ (1 / (T : ℝ)) * ((∑ t ∈ Finset.Icc 1 T, ∑ j, xx I μ t i j * I.val i j -
          ∑ t ∈ Finset.Icc 1 T, ∑ j, xx I μ t i j * I.highestOther (mm I μ t) i j) + β * T) :=
      mul_nonneg (by positivity) (by linarith)
    rw [← e] at this
    linarith
  · exact (fl_props I hM μ hμ0 hμ1 i).2.2.1.trans (mm_props I hM μ hμ0 hμ1 t i).1

end RWAO

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ),
      I.IsResponsive T α β μ m x ∧
      (1 - (Fintype.card N : ℝ) / T) * I.optAllocWelfare ≤ I.seqWelfare T x :=
  RWAO.main I hv hM μ hμ0 hμ1 α β hα hβ
