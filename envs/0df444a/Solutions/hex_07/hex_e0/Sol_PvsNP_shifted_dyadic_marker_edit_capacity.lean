-- Prove2me | solution 1 for PvsNP.shifted_dyadic_marker_edit_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:16:27.934771+00:00
-- url     : https://prove2.me/submissions/6cc0a20f-dc5d-4a43-9f53-0d6301ff04ec

import Mathlib

set_option autoImplicit false

namespace PvsNP.ShiftedDyadicMarkerEdits

def marker (width n : ℕ) : Bool := n % (width + 1) == 0

def start (width phase n : ℕ) : ℕ :=
  phase + width * ((n * (width + 1) - phase) / width)

def corner (width phase n : ℕ) : ℕ :=
  (n * (width + 1) - phase) % width

theorem start_corner (width phase n : ℕ) (below : phase ≤ n * (width + 1)) :
    start width phase n + corner width phase n = n * (width + 1) := by
  unfold start corner
  have division := Nat.mod_add_div (n * (width + 1) - phase) width
  omega

theorem corner_lt (width phase n : ℕ) (positive : 0 < width) :
    corner width phase n < width :=
  Nat.mod_lt _ positive

theorem marker_at_corner (width phase n : ℕ) (below : phase ≤ n * (width + 1)) :
    marker width (start width phase n + corner width phase n) = true := by
  rw [start_corner width phase n below]
  simp [marker]

theorem block_marker_unique (width phase n : ℕ)
    (below : phase ≤ n * (width + 1)) (positive : 0 < width)
    {offset : ℕ} (valid : offset < width)
    (marked : marker width (start width phase n + offset) = true) :
    offset = corner width phase n := by
  let location := start width phase n + offset
  let target := n * (width + 1)
  have tgt : start width phase n + corner width phase n = target := start_corner width phase n below
  have residue : location % (width + 1) = 0 := by simpa [marker, location] using marked
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero residue
  have location_eq : location = m * (width + 1) := by simpa [Nat.mul_comm] using hm
  have c_lt := corner_lt width phase n positive
  have lo : target < location + (width + 1) := by omega
  have hi : location < target + (width + 1) := by omega
  have same : n = m := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h | h
    · have bound := Nat.mul_le_mul_right (width + 1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at bound
      omega
    · have bound := Nat.mul_le_mul_right (width + 1) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at bound
      omega
  rw [← same] at location_eq
  omega

theorem corners_injective {width phase n m : ℕ}
    (n_lt : n < width) (m_lt : m < width)
    (n_above : phase ≤ n * (width + 1)) (m_above : phase ≤ m * (width + 1))
    (same : corner width phase n = corner width phase m) :
    n = m := by
  have norm (v : ℕ) (h : phase ≤ v * (width + 1)) :
      ((phase + corner width phase v) % width) = v % width := by
    have h' := congrArg (· % width) (start_corner width phase v h)
    have left :
        (start width phase v + corner width phase v) % width =
          (phase + corner width phase v) % width := by
      unfold start
      rw [Nat.add_right_comm phase]
      simp
    rw [left] at h'
    simpa [Nat.mul_add] using h'
  have eq := (norm n n_above).symm.trans ((congrArg (fun r => (phase + r) % width) same).trans (norm m m_above))
  simpa [Nat.mod_eq_of_lt n_lt, Nat.mod_eq_of_lt m_lt] using eq

theorem full_interior_block {width phase n : ℕ}
    (phase_lt : phase < width) (low : 1 ≤ n) (high : n + 2 ≤ width) :
    phase ≤ start width phase n ∧ start width phase n + width ≤ width * width := by
  have above : phase ≤ n * (width + 1) := by
    have bound := Nat.mul_le_mul_right (width + 1) low
    simp only [Nat.one_mul] at bound
    omega
  have marker_at := start_corner width phase n above
  have bound := Nat.mul_le_mul_right (width + 1) high
  rw [Nat.add_mul, Nat.mul_add width] at bound
  constructor
  · simp [start]
  · omega

/-- Distinct full interior blocks for a shifted dyadic grid remain distinct
unless at least one of them is changed. An arbitrary sparse set of edits
can pay for at most one of these blocks per edited position. -/
theorem shifted_block_capacity {Rule : Type*} [Fintype Rule]
    (width phase : ℕ) (phase_lt : phase < width)
    (contents : ℕ → Bool) (edits : Finset ℕ)
    (unchanged : ∀ p ∉ edits, contents p = marker width p)
    (blockRule : Fin (width - 2) → Rule) (letter : Rule → Fin width → Bool)
    (reads : ∀ j i, letter (blockRule j) i = contents (start width phase (j.val + 1) + i.val)) :
    width - 2 ≤ Fintype.card Rule + edits.card := by
  classical
  let spot (j : Fin (width - 2)) (i : Fin width) : ℕ :=
    start width phase (j.val + 1) + i.val
  let clean (j : Fin (width - 2)) : Prop := ∀ i : Fin width, spot j i ∉ edits
  have above (j : Fin (width - 2)) : phase ≤ (j.val + 1) * (width + 1) := by
    rw [Nat.succ_mul]
    omega
  have mark_slot (j : Fin (width - 2)) : corner width phase (j.val + 1) < width :=
    corner_lt width phase _ (by omega)
  have slot_n (j : Fin (width - 2)) : j.val + 1 < width := by
    have := j.isLt
    omega
  have shared (j k : Fin (width - 2)) (i i' : Fin width) (same : spot j i = spot k i') :
      j = k := by
    have start_eq : start width phase (j.val + 1) = start width phase (k.val + 1) := by
      unfold spot at same
      unfold start at same ⊢
      by_contra diff
      have qne : ((j.val + 1) * (width + 1) - phase) / width ≠
          ((k.val + 1) * (width + 1) - phase) / width := fun eq => diff (by rw [eq])
      rcases lt_or_gt_of_ne qne with qlt | qgt
      · have bound := Nat.mul_le_mul_left width (Nat.succ_le_of_lt qlt)
        rw [Nat.mul_succ] at bound
        omega
      · have bound := Nat.mul_le_mul_left width (Nat.succ_le_of_lt qgt)
        rw [Nat.mul_succ] at bound
        omega
    let off := corner width phase (j.val + 1)
    have hmark := marker_at_corner width phase (j.val + 1) (above j)
    rw [start_eq] at hmark
    have sameCorner := block_marker_unique width phase (k.val + 1) (above k)
      (by omega) (mark_slot j) hmark
    have sameIdx := corners_injective (slot_n j) (slot_n k) (above j) (above k) sameCorner
    apply Fin.ext
    omega
  have sameRule (j k : Fin (width - 2)) (hj : clean j) (hk : clean k)
      (equal : blockRule j = blockRule k) : j = k := by
    let off : Fin width := ⟨corner width phase (j.val + 1), mark_slot j⟩
    have sim : contents (spot j off) = contents (spot k off) := by
      change contents (start width phase (j.val + 1) + off.val) =
        contents (start width phase (k.val + 1) + off.val)
      rw [← reads, ← reads, equal]
    rw [unchanged _ (hj off), unchanged _ (hk off)] at sim
    have hmark : marker width (spot j off) = true :=
      marker_at_corner width phase (j.val + 1) (above j)
    have sameCorner := block_marker_unique width phase (k.val + 1) (above k)
      (by omega) (mark_slot j) (sim.symm.trans hmark)
    have sameIdx := corners_injective (slot_n j) (slot_n k) (above j) (above k) sameCorner
    apply Fin.ext
    omega
  have notClean : ∀ j, ¬ clean j → ∃ i : Fin width, spot j i ∈ edits := by
    intro j dirty
    change ¬ ∀ i : Fin width, spot j i ∉ edits at dirty
    push Not at dirty
    exact dirty
  let badIndex (j : Fin (width - 2)) (h : ¬ clean j) : Fin width := Classical.choose (notClean j h)
  let record (j : Fin (width - 2)) : Rule ⊕ (↥edits) :=
    if h : clean j then Sum.inl (blockRule j)
    else Sum.inr ⟨spot j (badIndex j h), Classical.choose_spec (notClean j h)⟩
  have record_injective : Function.Injective record := by
    intro j k eq
    by_cases hj : clean j <;> by_cases hk : clean k <;> simp [record, hj, hk] at eq
    · exact sameRule j k hj hk eq
    · exact shared j k _ _ eq
  simpa using Fintype.card_le_of_injective record record_injective

end PvsNP.ShiftedDyadicMarkerEdits

theorem solution {Rule : Type} [Fintype Rule] (width phase : ℕ) (phase_lt : phase < width)
    (contents : ℕ → Bool) (edits : Finset ℕ)
    (unchanged : ∀ p ∉ edits, contents p = (p % (width + 1) == 0))
    (blockRule : Fin (width - 2) → Rule) (letter : Rule → Fin width → Bool)
    (reads : ∀ j i, letter (blockRule j) i =
      contents (phase + width * (((j.val + 1) * (width + 1) - phase) / width) + i.val)) :
    width - 2 ≤ Fintype.card Rule + edits.card := by
  exact PvsNP.ShiftedDyadicMarkerEdits.shifted_block_capacity width phase phase_lt contents edits unchanged blockRule letter reads
