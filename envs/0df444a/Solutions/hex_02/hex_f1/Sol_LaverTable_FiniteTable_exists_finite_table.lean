-- Prove2me | solution 1 for LaverTable.FiniteTable.exists_finite_table
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T16:46:05.265173+00:00
-- url     : https://prove2.me/submissions/7c0d72dd-313a-47fd-a54f-2d0a54bd8b75

import Definitions.hex_16.hex_57.Def_LaverTable_Period

set_option autoImplicit false

open LaverTable LaverTable.FiniteTable

namespace BinaryLaverConstruction

/-- Build a row in increasing column order. After a nonzero entry, the next
entry is read from a strictly higher row. A zero entry restarts the row. -/
private def entry {s : Nat} (a : Nat) (ha : a < s) (b : Nat) :
    {v : Nat // v < s ∧ (v = 0 ∨ a < v)} :=
  if h : a = 0 then
    ⟨b % s, Nat.mod_lt _ (by omega), by omega⟩
  else
    match b with
    | 0 => ⟨0, by omega, Or.inl rfl⟩
    | j + 1 =>
      let x := entry a ha j
      if hx : x.val = 0 then
        ⟨(a + 1) % s, Nat.mod_lt _ (by omega), by
          by_cases ht : a + 1 = s
          · simp [ht]
          · rw [Nat.mod_eq_of_lt (by omega : a + 1 < s)]
            omega⟩
      else
        let hx' := x.property.2.resolve_left hx
        let y := entry x.val x.property.1 (a + 1)
        ⟨y.val, y.property.1, y.property.2.imp_right (Nat.lt_trans hx')⟩
termination_by (s - a, b)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · apply Prod.Lex.left
    have hlt := x.property.2.resolve_left hx
    have hbound := x.property.1
    dsimp [x] at hlt hbound ⊢
    omega

private abbrev value {s a : Nat} (ha : a < s) (b : Nat) : Nat := (entry a ha b).val

private theorem at_row_zero {s : Nat} (hs : 0 < s) (b : Nat) :
    value hs b = b % s := by
  unfold value
  rw [entry.eq_def, dif_pos rfl]

private theorem at_column_zero {s a : Nat} (ha : a < s) : value ha 0 = 0 := by
  by_cases h : a = 0
  · subst a
    rw [at_row_zero ha, Nat.zero_mod]
  · unfold value
    rw [entry.eq_def, dif_neg h]

private theorem at_column_one {s a : Nat} (ha : a < s) : value ha 1 = (a + 1) % s := by
  by_cases h : a = 0
  · subst a
    exact at_row_zero ha 1
  · have hzero : (entry a ha 0).val = 0 := at_column_zero ha
    unfold value
    rw [entry.eq_def, dif_neg h]
    dsimp only
    rw [dif_pos hzero]

private theorem same_row {s a b : Nat} (ha : a < s) (hb : b < s) (h : a = b) (c : Nat) :
    value ha c = value hb c := by
  subst b
  rfl

private theorem step {s a : Nat} (ha : a < s) (b : Nat) :
    value ha (b + 1) = value (entry a ha b).property.1 (a + 1) := by
  by_cases ha0 : a = 0
  · subst a
    rw [at_column_one (entry 0 ha b).property.1, at_row_zero ha]
    change (b + 1) % s = (value ha b + 1) % s
    rw [at_row_zero ha, Nat.mod_add_mod]
  · have unfold_next : value ha (b + 1) =
        if hz : (entry a ha b).val = 0 then (a + 1) % s
        else value (entry a ha b).property.1 (a + 1) := by
      unfold value
      rw [entry.eq_def, dif_neg ha0]
      dsimp only
      split <;> simp_all
    rw [unfold_next]
    split
    · rename_i hz
      exact (at_row_zero (by omega : 0 < s) (a + 1)).symm.trans
        (same_row _ _ hz.symm _)
    · rfl

private theorem dec_rows {s : Nat} (P : Nat → Prop) (zero : P 0)
    (higher : ∀ a, a < s → a ≠ 0 →
      (∀ x, x < s → (x = 0 ∨ a < x) → P x) → P a) :
    ∀ a, a < s → P a := by
  intro a ha
  suffices ∀ k a, a < s → s - a = k → P a from this (s - a) a ha rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro a ha hk
    by_cases hz : a = 0
    · simpa [hz] using zero
    · apply higher a ha hz
      rintro x hx (rfl | hg)
      · exact zero
      · exact ih (s - x) (by omega) x hx rfl

/-- Reduction modulo the old size commutes with the raw recurrence. -/
private theorem project {s a : Nat} (T : FiniteTable s) (ha : a < s * 2) (b : Nat) :
    value ha b % s = T.mul a b := by
  refine dec_rows (s := s * 2) (fun a => ∀ ha : a < s * 2, ∀ b,
    value ha b % s = T.mul a b) ?_ ?_ a ha ha b
  · intro ha b
    rw [at_row_zero ha, T.zero_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)]
  · intro a ha _ ih _ b
    induction b with
    | zero => rw [at_column_zero ha, T.mul_zero, Nat.zero_mod]
    | succ b hb =>
      rw [step ha b, ih _ (entry a ha b).property.1 (entry a ha b).property.2
        (entry a ha b).property.1 (a + 1), T.row_recurrence a b, ← hb]
      exact (T.mul_mod_left _ _).symm

private theorem repeat_row {s a : Nat} (ha : a < s) {p : Nat} (hp : value ha p = 0)
    (b : Nat) : value ha (p + b) = value ha b := by
  induction b with
  | zero => simpa [at_column_zero ha] using hp
  | succ b ih =>
    rw [Nat.add_succ, step ha (p + b), step ha b]
    exact same_row _ _ ih _

private theorem remainder {s a : Nat} (ha : a < s) {p : Nat} (hp : value ha p = 0)
    (b : Nat) : value ha b = value ha (b % p) := by
  have h (q r : Nat) : value ha (p * q + r) = value ha r := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, show p * q + p + r = p + (p * q + r) by omega, repeat_row ha hp, ih]
  simpa only [Nat.div_add_mod] using h (b / p) (b % p)

/-- A first zero in the smaller table lifts to a reset within twice its period. -/
private theorem wraps {s a : Nat} (T : FiniteTable s) (ha : a < s * 2) :
    value ha (s * 2) = 0 := by
  obtain ⟨p, hp⟩ := T.exists_firstZero a
  have hp0 := hp.1
  have hd := T.firstZero_dvd_size hp
  have reset {q : Nat} (hq : q ∣ s * 2) (h0 : value ha q = 0) : value ha (s * 2) = 0 := by
    rw [remainder ha h0, Nat.mod_eq_zero_of_dvd hq, at_column_zero ha]
  have small_zero (b : Nat) (h0 : T.mul a b = 0) : value ha b = 0 ∨ value ha b = s :=
    multiple_below_twice (entry a ha b).property.1 ((project T ha b).trans h0)
  rcases small_zero p hp.2.1 with hz | hs
  · exact reset (Nat.dvd_trans hd (Nat.dvd_mul_right _ _)) hz
  have hh : T.mul a (p + p) = 0 := (T.periodic_of_zero hp.2.1 p).trans hp.2.1
  rcases small_zero (p + p) hh with hz | he
  · apply reset _ hz
    simpa [Nat.mul_two] using Nat.mul_dvd_mul_right hd 2
  have nonzero (j : Nat) (hj : j < p) : value ha (p + (j + 1)) ≠ 0 := by
    intro hz
    by_cases hend : j + 1 = p
    · rw [hend, he] at hz
      exact (Nat.ne_of_gt T.positive) hz
    · have h := project T ha (p + (j + 1))
      rw [hz, Nat.zero_mod, T.periodic_of_zero hp.2.1] at h
      exact hp.2.2 (j + 1) (by omega) (by omega) h.symm
  have rise : ∀ j, j ≤ p → s + j ≤ value ha (p + j) := by
    intro j
    induction j with
    | zero => simp [hs]
    | succ j ih =>
      intro hj
      have lower := ih (by omega)
      let hrow := (entry a ha (p + j)).property.1
      have next : value hrow (a + 1) = 0 ∨ value ha (p + j) < value hrow (a + 1) :=
        (entry _ hrow (a + 1)).property.2
      rw [← step ha (p + j), show p + j + 1 = p + (j + 1) by omega] at next
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt lower (next.resolve_left (nonzero j (by omega))))
  have bad := rise p (Nat.le_refl _)
  rw [he] at bad
  omega

/-- The recurrence closes under left self-distributivity once each row wraps. -/
private theorem distributive {s : Nat}
    (return_zero : ∀ a, ∀ ha : a < s, value ha s = 0)
    {a b : Nat} (ha : a < s) (hb : b < s) (c : Nat) :
    value ha (value hb c) = value (entry a ha b).property.1 (value ha c) := by
  let P (a : Nat) := ∀ (ha : a < s) b (hb : b < s) c,
    value ha (value hb c) = value (entry a ha b).property.1 (value ha c)
  suffices ∀ a, a < s → P a from this a ha ha b hb c
  apply dec_rows P
  · intro ha b hb c
    change value ha (value hb c) = value (entry 0 ha b).property.1 (value ha c)
    calc
      value ha (value hb c) = value hb c := by
        rw [at_row_zero ha, Nat.mod_eq_of_lt (entry b hb c).property.1]
      _ = value hb (c % s) := remainder hb (return_zero b hb) c
      _ = value hb (value ha c) := by rw [at_row_zero ha]
      _ = value (entry 0 ha b).property.1 (value ha c) :=
        same_row _ _ (by
          change b = value ha b
          rw [at_row_zero ha, Nat.mod_eq_of_lt hb]) _
  · intro a ha _ ih ha'
    let Q (b : Nat) := ∀ (hb : b < s) c,
      value ha (value hb c) = value (entry a ha b).property.1 (value ha c)
    intro b hb c
    have all : ∀ b, b < s → Q b := by
      apply dec_rows Q
      · intro h0 c
        change value ha (value h0 c) = value (entry a ha 0).property.1 (value ha c)
        calc
          value ha (value h0 c) = value ha c := by
            rw [at_row_zero h0, ← remainder ha (return_zero a ha) c]
          _ = value h0 (value ha c) := by
            rw [at_row_zero h0, Nat.mod_eq_of_lt (entry a ha c).property.1]
          _ = value (entry a ha 0).property.1 (value ha c) :=
            same_row _ _ (at_column_zero ha).symm _
      · intro b hb _ later hb' c
        induction c with
        | zero =>
          change value ha (value hb' 0) = value (entry a ha b).property.1 (value ha 0)
          simp only [at_column_zero]
        | succ c hc =>
          have hu := (entry b hb' c).property
          have hv := (entry a ha b).property
          have hw := (entry a ha c).property
          change value ha (value hb' (c + 1)) = value hv.1 (value ha (c + 1))
          calc
            _ = value ha (value hu.1 (b + 1)) := by rw [step hb' c]
            _ = value (entry a ha (value hb' c)).property.1 (value ha (b + 1)) :=
              later _ hu.1 hu.2 hu.1 (b + 1)
            _ = value (entry (value ha b) hv.1 (value ha c)).property.1 (value ha (b + 1)) :=
              same_row _ _ hc _
            _ = value (entry (value ha b) hv.1 (value ha c)).property.1 (value hv.1 (a + 1)) :=
              congrArg (value _) (step ha b)
            _ = value hv.1 (value hw.1 (a + 1)) := (ih _ hv.1 hv.2 hv.1 _ hw.1 (a + 1)).symm
            _ = value hv.1 (value ha (c + 1)) := congrArg (value hv.1) (step ha c).symm
    exact all b hb hb c

private def singleton : FiniteTable 1 where
  positive := by decide
  op _ _ := 0
  left_distrib _ _ _ := rfl
  right_one _ := Fin.ext (by simp)

private def twice {s : Nat} (T : FiniteTable s) : FiniteTable (s * 2) where
  positive := by have := T.positive; omega
  op a b := ⟨value a.isLt b.val, (entry _ a.isLt _).property.1⟩
  left_distrib a b c := Fin.ext
    (distributive (fun _ h => wraps T h) a.isLt b.isLt c.val)
  right_one a := by
    apply Fin.ext
    change value a.isLt (1 % (s * 2)) = (a.val + 1) % (s * 2)
    have := T.positive
    rw [Nat.mod_eq_of_lt (by omega : 1 < s * 2), at_column_one a.isLt]

end BinaryLaverConstruction

open BinaryLaverConstruction

theorem solution (n : Nat) : Nonempty (FiniteTable (2 ^ n)) := by
  induction n with
  | zero => exact ⟨singleton⟩
  | succ n ih =>
    obtain ⟨T⟩ := ih
    exact ⟨twice T⟩
