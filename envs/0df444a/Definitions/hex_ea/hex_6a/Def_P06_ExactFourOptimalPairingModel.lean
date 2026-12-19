-- Prove2me | Definitions.hex_ea.hex_6a.Def_P06_ExactFourOptimalPairingModel
-- name    : P06_ExactFourOptimalPairingModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:42:37.437996+00:00
-- url     : https://prove2.me/theorems/ea6a7b64-95c2-5c3d-be58-4e3b4615ad31
-- title:
--   Exact-four indexed old-stub pairing model
-- statement:
--   Finite deficit profiles, original-index-labelled old stubs, positional and indexed pairing witness contract, plus the source's proved arithmetic and slot-count helpers.
-- source:
--   P06 exact-four optimal old-stub pairing candidate; repackaged from its standalone Model and Result proof sources.

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/- A concrete instance contradicting the record's claim that L is even.
   It also shows why the stated consecutive cyclic-stream construction does
   not suffice when L = 1. -/

def deficitData : List Nat := [4, 4, 4, 4, 4, 3]

def D : Nat := deficitData.sum

def d : Nat := 4

def M : Nat := min (D / 2) (D - d)

def H : Nat := 2 * D - 3 * M

def F : Nat := 4

def L : Nat := (4 * F - H) / 3

def cyclicStream : List Nat := [0, 1, 2, 3, 0, 1, 2, 3, 0, 1, 2, 3, 0]

def freshOnlyClause : List Nat := [1, 2, 3]

theorem deficit_profile :
    deficitData = [4, 4, 4, 4, 4, 3] ∧ deficitData.sum = 23 := by
  decide

theorem exact_four_counterexample_values :
    D = 23 ∧ d = 4 ∧ M = 11 ∧ H = 13 ∧
    4 * F ≥ H ∧ (F + D) % 3 = 0 ∧ L = 1 ∧ L % 2 = 1 := by
  decide

theorem cyclic_stream_occurrences :
    cyclicStream.count 0 = 4 ∧ cyclicStream.count 1 = 3 ∧
    cyclicStream.count 2 = 3 ∧ cyclicStream.count 3 = 3 := by
  decide

theorem one_bucket_completion :
    cyclicStream.count 0 + freshOnlyClause.count 0 = 4 ∧
    cyclicStream.count 1 + freshOnlyClause.count 1 = 4 ∧
    cyclicStream.count 2 + freshOnlyClause.count 2 = 4 ∧
    cyclicStream.count 3 + freshOnlyClause.count 3 = 4 ∧
    freshOnlyClause.Nodup := by
  decide

#print axioms deficit_profile
#print axioms exact_four_counterexample_values
#print axioms cyclic_stream_occurrences
#print axioms one_bucket_completion
/-- If `H + 3L = 4F`, with at least three fresh variables, then the total
residual capacity is exactly `3L`, and no residual count exceeds `L`. -/
theorem residual_bound_and_total
    (F H L : Nat) (hF : 3 ≤ F) (hL : 1 ≤ L)
    (hSlots : H + 3 * L = 4 * F) :
    max (4 - H / F) 0 ≤ L ∧ 4 * F - H = 3 * L := by
  have hFpos : 0 < F := by omega
  have hH : H ≤ 4 * F := by omega
  have htotal : 4 * F - H = 3 * L := by omega
  constructor
  · by_cases hLarge : 4 ≤ L
    · have hBound : max (4 - H / F) 0 ≤ 4 := by
        apply Nat.max_le.mpr
        constructor
        · exact Nat.sub_le _ _
        · exact Nat.zero_le _
      omega
    · have hSmall : L ≤ 3 := by omega
      have hsplit : (4 - L) * F + L * F = 4 * F := by
        calc
          (4 - L) * F + L * F = ((4 - L) + L) * F := by rw [Nat.add_mul]
          _ = 4 * F := by congr 1 <;> omega
      have hmul := Nat.mul_le_mul_left L hF
      have hLF : 3 * L ≤ L * F := by
        have hmul' : 3 * L ≤ F * L := by
          simpa [Nat.mul_comm] using hmul
        simpa [Nat.mul_comm] using hmul'
      have hprod : (4 - L) * F ≤ H := by omega
      have hdiv : 4 - L ≤ H / F :=
        (Nat.le_div_iff_mul_le hFpos).2 hprod
      have hmax : max (4 - H / F) 0 = 4 - H / F := by
        simp
      rw [hmax]
      omega
  · exact htotal

#print axioms residual_bound_and_total
theorem range_constant_sum (n c : Nat) :
    ((List.range n).map (fun _ => c)).sum = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    rw [ih, Nat.succ_mul]
theorem sum_map_add (l : List Nat) (f g : Nat → Nat) :
    (l.map (fun x => f x + g x)).sum =
      (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem sum_range_indicator_lt (F r : Nat) (hr : r ≤ F) :
    ((List.range F).map (fun i => if i < r then 1 else 0)).sum = r := by
  induction F generalizing r with
  | zero =>
      have : r = 0 := by omega
      subst r
      simp
  | succ F ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_singleton, List.sum_singleton]
      by_cases h : r ≤ F
      · have hih := ih r h
        have hlast : ¬ F < r := by omega
        simp [hlast, hih]
      · have hrEq : r = F + 1 := by omega
        subst r
        have hmap : (List.range F).map (fun i => if i < F + 1 then 1 else 0) =
            (List.range F).map (fun _ => 1) := by
          apply List.map_congr_left
          intro i hi
          have hiRange : i < F := List.mem_range.mp hi
          have hi' : i < F + 1 := by omega
          simp [hi']
        rw [hmap, range_constant_sum]
        simp


#print axioms sum_range_indicator_lt

/-- A finite cyclic stream consists of complete cycles followed by its prefix. -/
def cyclicMixedStream (F H : Nat) : List Nat :=
  (List.range (H / F)).flatMap (fun _ => List.range F) ++ List.range (H % F)

theorem cyclic_mixed_stream_count (F H i : Nat) :
    (cyclicMixedStream F H).count i =
      (H / F) * (if i < F then 1 else 0) +
        (if i < H % F then 1 else 0) := by
  simp only [cyclicMixedStream, List.count_append, List.count_flatMap]
  have hRange : (List.range F).count i = if i < F then 1 else 0 := by
    simp [List.count_range]
  change ((List.range (H / F)).map
    (fun _ => (List.range F).count i)).sum +
      (List.range (H % F)).count i = _
  rw [hRange, range_constant_sum]
  simp [List.count_range]

theorem consecutive_mod_positions_distinct (F t : Nat) (hF : 2 ≤ F) :
    t % F ≠ (t + 1) % F := by
  have hnext : (t + 1) % F = (t % F + 1) % F := by
    rw [← Nat.mod_add_mod t F 1]
  have hrange : t % F < F := Nat.mod_lt t (by omega)
  by_cases hwrap : t % F + 1 < F
  · rw [hnext, Nat.mod_eq_of_lt hwrap]
    omega
  · have htop : t % F + 1 = F := by omega
    rw [hnext, htop, Nat.mod_self]
    have hpositive : 0 < t % F := by omega
    omega

#print axioms cyclic_mixed_stream_count
theorem cyclic_mixed_stream_total_count (F H : Nat) (hF : 0 < F) :
    ((List.range F).map (fun i => (cyclicMixedStream F H).count i)).sum = H := by
  have hr : H % F ≤ F := Nat.le_of_lt (Nat.mod_lt H hF)
  have hcountEq :
      (List.range F).map (fun i => (cyclicMixedStream F H).count i) =
        (List.range F).map (fun i =>
          H / F * (if i < F then 1 else 0) +
            (if i < H % F then 1 else 0)) := by
    apply List.map_congr_left
    intro i hi
    rw [cyclic_mixed_stream_count]
  rw [hcountEq, sum_map_add]
  have hfull :
      ((List.range F).map (fun i => H / F * (if i < F then 1 else 0))).sum =
        F * (H / F) := by
    have heq :
        (List.range F).map (fun i => H / F * (if i < F then 1 else 0)) =
          (List.range F).map (fun _ => H / F) := by
      apply List.map_congr_left
      intro i hi
      simp [List.mem_range.mp hi]
    rw [heq, range_constant_sum]
  have hrem := sum_range_indicator_lt F (H % F) hr
  have hdiv := Nat.mod_add_div H F
  omega

#print axioms cyclic_mixed_stream_total_count
def cyclicResidualCounts (F H : Nat) : List Nat :=
  (List.range F).map (fun v => 4 - (cyclicMixedStream F H).count v)

theorem cyclic_mixed_stream_at_most_four (F H i : Nat)
    (hF : 0 < F) (hH : H ≤ 4 * F) :
    (cyclicMixedStream F H).count i ≤ 4 := by
  rw [cyclic_mixed_stream_count]
  have hdecomp : H % F + F * (H / F) = H := Nat.mod_add_div H F
  have hq4 : H / F ≤ 4 := by
    by_cases hq : H / F ≤ 4
    · exact hq
    · have hfive : 5 ≤ H / F := by omega
      have hmul := Nat.mul_le_mul_right F hfive
      have hmul' : 5 * F ≤ F * (H / F) := by
        simpa [Nat.mul_comm] using hmul
      omega
  by_cases hrem : i < H % F
  · have hirem : i < F := Nat.lt_trans hrem (Nat.mod_lt H hF)
    have hq3 : H / F ≤ 3 := by
      by_cases hq : H / F ≤ 3
      · exact hq
      · have hfour : 4 ≤ H / F := by omega
        have hmul := Nat.mul_le_mul_right F hfour
        have hmul' : 4 * F ≤ F * (H / F) := by
          simpa [Nat.mul_comm] using hmul
        omega
    simp [hrem, hirem]
    omega
  · by_cases hi : i < F
    · simp [hrem, hi]
      omega
    · simp [hrem, hi]

#print axioms cyclic_mixed_stream_at_most_four
theorem cyclic_residual_counts_sum (F H L : Nat)
    (hF : 0 < F) (hL : 0 ≤ L)
    (hSlots : H + 3 * L = 4 * F) :
    (cyclicResidualCounts F H).sum = 3 * L := by
  have hH : H ≤ 4 * F := by omega
  have hCounts := cyclic_mixed_stream_total_count F H hF
  have hCancel :
      (List.range F).map (fun v =>
        (4 - (cyclicMixedStream F H).count v) +
          (cyclicMixedStream F H).count v) =
        (List.range F).map (fun _ => 4) := by
    apply List.map_congr_left
    intro v hv
    have hc := cyclic_mixed_stream_at_most_four F H v hF hH
    exact Nat.sub_add_cancel hc
  have hRel :
      (cyclicResidualCounts F H).sum +
          ((List.range F).map (fun v => (cyclicMixedStream F H).count v)).sum =
        4 * F := by
    unfold cyclicResidualCounts
    calc
      _ = ((List.range F).map (fun v =>
          (4 - (cyclicMixedStream F H).count v) +
            (cyclicMixedStream F H).count v)).sum := by
        rw [sum_map_add]
      _ = ((List.range F).map (fun _ => 4)).sum := by rw [hCancel]
      _ = 4 * F := by rw [range_constant_sum]; omega
  omega

theorem cyclic_residual_count_le (F H L v : Nat)
    (hF : 3 ≤ F) (hL : 0 ≤ L)
    (hSlots : H + 3 * L = 4 * F) (hv : v < F) :
    4 - (cyclicMixedStream F H).count v ≤ L := by
  have hFpos : 0 < F := by omega
  have hH : H ≤ 4 * F := by omega
  have hCountBound := cyclic_mixed_stream_at_most_four F H v hFpos hH
  have hLower : H / F ≤ (cyclicMixedStream F H).count v := by
    rw [cyclic_mixed_stream_count]
    simp [hv]
  by_cases hZero : L = 0
  · subst L
    have hEq : H = 4 * F := by omega
    have hDiv : H / F = 4 := by
      rw [hEq]
      simpa [Nat.mul_comm] using Nat.mul_div_cancel_left 4 hFpos
    omega
  · have hPositive : 1 ≤ L := by omega
    have hResidual := residual_bound_and_total F H L hF hPositive hSlots
    omega

#print axioms cyclic_residual_counts_sum
#print axioms cyclic_residual_count_le
#print axioms consecutive_mod_positions_distinct
/-- F=1 count equations: no single-old or all-fresh clauses are available. -/
theorem one_fresh_count_classification (D M : Nat) (hM : M ≤ 4) :
    (∃ P S Q : Nat,
      D = 2 * P + S ∧ 4 = P + 2 * S + 3 * Q ∧
      S = 0 ∧ Q = 0 ∧ P ≤ M) ↔ D = 8 ∧ M = 4 := by
  constructor
  · rintro ⟨P, S, Q, hD, hSlots, hS, hQ, hP⟩
    constructor <;> omega
  · rintro ⟨hD, hM4⟩
    refine ⟨4, 0, 0, ?_, ?_, rfl, rfl, ?_⟩ <;> omega

/-- F=2 count equations: no all-fresh clause is available. -/
theorem two_fresh_count_classification (D M : Nat)
    (hM : 2 * M ≤ D) :
    (∃ P S Q : Nat,
      D = 2 * P + S ∧ 8 = P + 2 * S + 3 * Q ∧
      Q = 0 ∧ P ≤ M) ↔
    ∃ P : Nat, 3 * P + 8 = 2 * D ∧ P ≤ M := by
  constructor
  · rintro ⟨P, S, Q, hD, hSlots, hQ, hP⟩
    refine ⟨P, ?_, hP⟩
    omega
  · rintro ⟨P, hEquation, hP⟩
    refine ⟨P, D - 2 * P, 0, ?_, ?_, rfl, hP⟩ <;> omega

#print axioms one_fresh_count_classification
theorem zero_fresh_count_classification (D : Nat) :
    (∃ P S Q : Nat,
      D = 2 * P + S ∧ 0 = P + 2 * S + 3 * Q) ↔ D = 0 := by
  constructor
  · rintro ⟨P, S, Q, hD, hSlots⟩
    omega
  · rintro rfl
    exact ⟨0, 0, 0, by omega, by omega⟩

theorem two_fresh_pair_even_split (D P : Nat)
    (hEquation : 3 * P + 8 = 2 * D) (hOldStubs : 2 * P ≤ D) :
    P % 2 = 0 ∧ (D - 2 * P) + P / 2 = 4 := by
  have hEven : P % 2 = 0 := by omega
  have hDiv : 2 * (P / 2) = P := by
    have h := Nat.mod_add_div P 2
    omega
  constructor
  · exact hEven
  · omega

#print axioms zero_fresh_count_classification
#print axioms two_fresh_pair_even_split
#print axioms one_fresh_count_classification
#print axioms two_fresh_count_classification

def bucketPositions (L b : Nat) : List Nat := [b, b + L, b + 2 * L]

theorem bucket_positions_three_and_in_bounds (L b : Nat)
    (hL : 0 < L) (hb : b < L) :
    (bucketPositions L b).length = 3 ∧
    b < 3 * L ∧ b + L < 3 * L ∧ b + 2 * L < 3 * L ∧
    b ≠ b + L ∧ b ≠ b + 2 * L ∧ b + L ≠ b + 2 * L := by
  constructor
  · rfl
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  · omega

/-- Three positions in one round-robin bucket cannot belong to the same
contiguous variable block of length at most L. -/
theorem round_robin_no_repeat_in_block
    (L b x y s n t u : Nat)
    (hxy : x ≠ y)
    (hn : n ≤ L)
    (ht : t = b + x * L) (hu : u = b + y * L)
    (htStart : s ≤ t) (huStart : s ≤ u)
    (htEnd : t < s + n) (huEnd : u < s + n) : False := by
  have hlt : x < y ∨ y < x := by omega
  rcases hlt with h | h
  · have hmul : (x + 1) * L ≤ y * L :=
      Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr h)
    have hgap : x * L + L ≤ y * L := by
      simpa [Nat.add_mul] using hmul
    have hpositions : t + L ≤ u := by omega
    omega
  · have hmul : (y + 1) * L ≤ x * L :=
      Nat.mul_le_mul_right L (Nat.succ_le_iff.mpr h)
    have hgap : y * L + L ≤ x * L := by
      simpa [Nat.add_mul] using hmul
    have hpositions : u + L ≤ t := by omega
    omega

#print axioms bucket_positions_three_and_in_bounds
/-- Every residual position among `3L` slots has a unique bucket and one
of its three round-robin row numbers. -/
theorem round_robin_position_decomposition (L t : Nat)
    (hL : 0 < L) (ht : t < 3 * L) :
    t % L < L ∧ t / L < 3 ∧ t = t % L + (t / L) * L := by
  have hmod : t % L < L := Nat.mod_lt t hL
  have hdiv : t / L * L ≤ t := Nat.div_mul_le_self t L
  have hrow : t / L < 3 := by
    by_cases hrow : t / L < 3
    · exact hrow
    · have hthree : 3 ≤ t / L := by omega
      have hmul := Nat.mul_le_mul_right L hthree
      have hmul' : 3 * L ≤ t / L * L := by
        simpa [Nat.mul_comm] using hmul
      omega
  have hdecomp : t % L + (t / L) * L = t := by
    simpa [Nat.mul_comm] using Nat.mod_add_div t L
  exact ⟨hmod, hrow, hdecomp.symm⟩

#print axioms round_robin_position_decomposition
theorem round_robin_bucket_positions (L b : Nat)
    (hb : b < L) :
    (bucketPositions L b).map (fun t => t % L) = [b, b, b] := by
  simp [bucketPositions, Nat.add_mod, Nat.mod_eq_of_lt hb,
    Nat.mul_mod_left]

#print axioms round_robin_bucket_positions
theorem round_robin_position_mem_bucket (L t : Nat)
    (hL : 0 < L) (ht : t < 3 * L) :
    t ∈ bucketPositions L (t % L) := by
  have hrow : t / L < 3 :=
    (round_robin_position_decomposition L t hL ht).2.1
  have hdecomp : t = t % L + (t / L) * L :=
    (round_robin_position_decomposition L t hL ht).2.2
  cases hq : t / L with
  | zero =>
      have heq : t = t % L := by simpa [hq] using hdecomp
      rw [heq]
      simp [bucketPositions]
  | succ q =>
    cases q with
    | zero =>
        have heq : t = t % L + L := by simpa [hq] using hdecomp
        rw [heq]
        simp [bucketPositions]
    | succ q =>
      cases q with
      | zero =>
          have heq : t = t % L + 2 * L := by simpa [hq] using hdecomp
          rw [heq]
          simp [bucketPositions]
      | succ q =>
          have hfalse : False := by
            rw [hq] at hrow
            omega
          exact hfalse.elim
           
#print axioms round_robin_position_mem_bucket
#print axioms round_robin_no_repeat_in_block

structure OldStubBlock where
  varId : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def oldStubBlocksFrom : List Nat → Nat → Nat → List OldStubBlock
  | [], _, _ => []
  | deficit :: deficits, start, varId =>
      ⟨varId, start, deficit⟩ :: oldStubBlocksFrom deficits (start + deficit) (varId + 1)

def oldStubBlocks (deficits : List Nat) : List OldStubBlock :=
  oldStubBlocksFrom deficits 0 0

def stubsOfBlock (b : OldStubBlock) : List (Nat × Nat) :=
  (List.range b.size).map (fun k => (b.varId, b.start + k))

def oldStubsByBlock (deficits : List Nat) : List (Nat × Nat) :=
  (oldStubBlocks deficits).flatMap stubsOfBlock

theorem old_stub_blocks_from_length (deficits : List Nat) (start varId : Nat) :
    (oldStubBlocksFrom deficits start varId).length = deficits.length := by
  induction deficits generalizing start varId with
  | nil => rfl
  | cons d ds ih => simp [oldStubBlocksFrom, ih]

theorem old_stub_blocks_length (deficits : List Nat) :
    (oldStubBlocks deficits).length = deficits.length := by
  exact old_stub_blocks_from_length deficits 0 0
theorem old_stub_blocks_cover_interval (deficits : List Nat)
    (start varId p : Nat) (hStart : start ≤ p)
    (hEnd : p < start + deficits.sum) :
    ∃ b, b ∈ oldStubBlocksFrom deficits start varId ∧
      ∃ k, k < b.size ∧ p = b.start + k := by
  induction deficits generalizing start varId p with
  | nil =>
      simp at hEnd
      omega
  | cons d ds ih =>
      simp only [List.sum_cons] at hEnd
      by_cases hHead : p < start + d
      · refine ⟨⟨varId, start, d⟩, ?_, p - start, ?_, ?_⟩
        · simp [oldStubBlocksFrom]
        · change p - start < d
          exact (Nat.sub_lt_iff_lt_add hStart).2 (by omega)
        · calc
            p = (p - start) + start := (Nat.sub_add_cancel hStart).symm
            _ = start + (p - start) := Nat.add_comm _ _
      · have hTailStart : start + d ≤ p := by omega
        have hTailEnd : p < (start + d) + ds.sum := by omega
        obtain ⟨b, hb, k, hk, hpos⟩ :=
          ih (start + d) (varId + 1) p hTailStart hTailEnd
        refine ⟨b, ?_, k, hk, hpos⟩
        simp [oldStubBlocksFrom, hb]

#print axioms old_stub_blocks_cover_interval
theorem old_stubs_by_block_length_from (deficits : List Nat)
    (start varId : Nat) :
    ((oldStubBlocksFrom deficits start varId).flatMap stubsOfBlock).length =
      deficits.sum := by
  induction deficits generalizing start varId with
  | nil => rfl
  | cons d ds ih =>
      simp [oldStubBlocksFrom, stubsOfBlock, ih]

theorem old_stubs_by_block_length (deficits : List Nat) :
    (oldStubsByBlock deficits).length = deficits.sum := by
  exact old_stubs_by_block_length_from deficits 0 0

theorem stubs_of_block_length (b : OldStubBlock) :
    (stubsOfBlock b).length = b.size := by
  simp [stubsOfBlock]

theorem stub_block_membership (b : OldStubBlock) (v p : Nat) :
    (v, p) ∈ stubsOfBlock b ↔
      v = b.varId ∧ ∃ k, k < b.size ∧ p = b.start + k := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨k, hk, heq⟩
    have hk' : k < b.size := List.mem_range.mp hk
    simp only [Prod.mk.injEq] at heq
    exact ⟨heq.1.symm, k, hk', heq.2.symm⟩
  · rintro ⟨rfl, k, hk, rfl⟩
    apply List.mem_map.mpr
    exact ⟨k, List.mem_range.mpr hk, rfl⟩

theorem old_stubs_by_block_cover (deficits : List Nat) (p : Nat)
    (hp : p < deficits.sum) :
    ∃ varId, (varId, p) ∈ oldStubsByBlock deficits := by
  obtain ⟨b, hb, k, hk, hpos⟩ :=
    old_stub_blocks_cover_interval deficits 0 0 p (by omega) (by simpa using hp)
  have hstub : (b.varId, p) ∈ stubsOfBlock b :=
    (stub_block_membership b b.varId p).2 ⟨rfl, k, hk, hpos⟩
  exact ⟨b.varId, List.mem_flatMap.mpr ⟨b, hb, hstub⟩⟩

#print axioms old_stubs_by_block_cover
theorem old_block_varId_ge (deficits : List Nat) (start varId : Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocksFrom deficits start varId) :
    varId ≤ b.varId := by
  induction deficits generalizing start varId b with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hmem : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      rcases hmem with hhead | htail
      · subst b
        exact Nat.le_refl _
      · have h := ih (start + d) (varId + 1) b htail
        omega

theorem old_block_varId_unique (deficits : List Nat) (start varId : Nat)
    (b c : OldStubBlock)
    (hb : b ∈ oldStubBlocksFrom deficits start varId)
    (hc : c ∈ oldStubBlocksFrom deficits start varId)
    (hvar : b.varId = c.varId) : b = c := by
  induction deficits generalizing start varId b c with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hbCases : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      have hcCases : c = ⟨varId, start, d⟩ ∨
          c ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hc
      rcases hbCases with hbHead | hbTail
      · rcases hcCases with hcHead | hcTail
        · rw [hbHead, hcHead]
        · subst b
          have hge := old_block_varId_ge ds (start + d) (varId + 1) c hcTail
          have hvar' : varId = c.varId := by simpa using hvar
          omega
      · rcases hcCases with hcHead | hcTail
        · subst c
          have hge := old_block_varId_ge ds (start + d) (varId + 1) b hbTail
          have hvar' : b.varId = varId := by simpa using hvar
          omega
        · exact ih (start + d) (varId + 1) b c hbTail hcTail hvar

#print axioms old_block_varId_ge
#print axioms old_block_varId_unique
theorem old_stub_block_start_ge (deficits : List Nat) (start varId : Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocksFrom deficits start varId) :
    start ≤ b.start := by
  induction deficits generalizing start varId b with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hmem : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      rcases hmem with hhead | htail
      · subst b
        exact Nat.le_refl _
      · have h := ih (start + d) (varId + 1) b htail
        omega

theorem old_stub_blocks_overlap_same (deficits : List Nat)
    (start varId : Nat) (b c : OldStubBlock) (p : Nat)
    (hb : b ∈ oldStubBlocksFrom deficits start varId)
    (hc : c ∈ oldStubBlocksFrom deficits start varId)
    (hbp : b.start ≤ p ∧ p < b.start + b.size)
    (hcp : c.start ≤ p ∧ p < c.start + c.size) :
    b = c := by
  induction deficits generalizing start varId b c p with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hbCases : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      have hcCases : c = ⟨varId, start, d⟩ ∨
          c ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hc
      rcases hbCases with hbHead | hbTail
      · rcases hcCases with hcHead | hcTail
        · rw [hbHead, hcHead]
        · subst b
          change start ≤ p ∧ p < start + d at hbp
          have hstart := old_stub_block_start_ge ds (start + d) (varId + 1) c hcTail
          omega
      · rcases hcCases with hcHead | hcTail
        · subst c
          change start ≤ p ∧ p < start + d at hcp
          have hstart := old_stub_block_start_ge ds (start + d) (varId + 1) b hbTail
          omega
        · exact ih (start + d) (varId + 1) b c p hbTail hcTail hbp hcp

theorem old_stub_owner_unique (deficits : List Nat) (v w p : Nat)
    (hv : (v, p) ∈ oldStubsByBlock deficits)
    (hw : (w, p) ∈ oldStubsByBlock deficits) : v = w := by
  change (v, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hv
  change (w, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hw
  rcases List.mem_flatMap.mp hv with ⟨b, hb, hvp⟩
  rcases List.mem_flatMap.mp hw with ⟨c, hc, hwp⟩
  rcases (stub_block_membership b v p).1 hvp with ⟨hvb, kb, hkb, hposb⟩
  rcases (stub_block_membership c w p).1 hwp with ⟨hwc, kc, hkc, hposc⟩
  have hbe : b.start ≤ p ∧ p < b.start + b.size := by omega
  have hce : c.start ≤ p ∧ p < c.start + c.size := by omega
  have hbc : b = c :=
    old_stub_blocks_overlap_same deficits 0 0 b c p hb hc hbe hce
  subst c
  exact hvb.trans hwc.symm

#print axioms old_stub_block_start_ge
#print axioms old_stub_blocks_overlap_same
#print axioms old_stub_owner_unique
theorem same_old_variable_stubs_share_block (deficits : List Nat)
    (varId p q : Nat)
    (hp : (varId, p) ∈ oldStubsByBlock deficits)
    (hq : (varId, q) ∈ oldStubsByBlock deficits) :
    ∃ b, b ∈ oldStubBlocks deficits ∧
      ∃ kp kq, kp < b.size ∧ kq < b.size ∧
        p = b.start + kp ∧ q = b.start + kq := by
  change (varId, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hp
  change (varId, q) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hq
  rcases List.mem_flatMap.mp hp with ⟨b, hb, hbp⟩
  rcases List.mem_flatMap.mp hq with ⟨c, hc, hcq⟩
  rcases (stub_block_membership b varId p).1 hbp with ⟨hvb, kp, hkp, hposp⟩
  rcases (stub_block_membership c varId q).1 hcq with ⟨hvc, kq, hkq, hposq⟩
  have hbc : b.varId = c.varId := by
    exact hvb.symm.trans hvc
  have hEq : b = c :=
    old_block_varId_unique deficits 0 0 b c hb hc hbc
  subst c
  exact ⟨b, hb, kp, kq, hkp, hkq, hposp, hposq⟩

theorem separated_stub_positions_have_different_variables
    (deficits : List Nat) (d left right offset : Nat)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ d)
    (hSep : left + offset ≤ right) (hOffset : d ≤ offset) :
    ∀ varId, ¬ ((varId, left) ∈ oldStubsByBlock deficits ∧
      (varId, right) ∈ oldStubsByBlock deficits) := by
  intro varId hSame
  obtain ⟨b, hb, kleft, kright, hkleft, hkr, hleft, hright⟩ :=
    same_old_variable_stubs_share_block deficits varId left right hSame.1 hSame.2
  have hlen : b.size ≤ offset := Nat.le_trans (hMax b hb) hOffset
  have hleftStart : b.start ≤ left := by omega
  have hleftEnd : left < b.start + b.size := by omega
  have hrightStart : b.start ≤ right := by omega
  have hrightEnd : right < b.start + b.size := by omega
  omega

#print axioms same_old_variable_stubs_share_block
#print axioms separated_stub_positions_have_different_variables

def oldStubPositions (D : Nat) : List Nat := List.range D

def balancedPairRight (D i : Nat) : Nat := i + (D + 1) / 2

def balancedPairList (D P : Nat) : List (Nat × Nat) :=
  (List.range P).map (fun i => (i, balancedPairRight D i))

def dominantPairList (d P : Nat) : List (Nat × Nat) :=
  (List.range P).map (fun i => (i, d + i))

def optimalOldPairList (D d P : Nat) : List (Nat × Nat) :=
  if d ≤ (D + 1) / 2 then balancedPairList D P else dominantPairList d P


theorem balanced_pair_list_length (D P : Nat) :
    (balancedPairList D P).length = P := by
  simp [balancedPairList]

theorem dominant_pair_list_length (d P : Nat) :
    (dominantPairList d P).length = P := by
  simp [dominantPairList]
theorem optimal_old_pair_list_length (D d P : Nat) :
    (optimalOldPairList D d P).length = P := by
  by_cases hbal : d ≤ (D + 1) / 2
  · simp [optimalOldPairList, hbal, balancedPairList]
  · simp [optimalOldPairList, hbal, dominantPairList]
theorem old_stub_positions_length (D : Nat) :
    (oldStubPositions D).length = D := by
  simp [oldStubPositions]

theorem ceil_half_bounds (D : Nat) :
    D / 2 ≤ (D + 1) / 2 ∧ (D + 1) / 2 ≤ D - D / 2 := by
  omega

theorem pair_count_upper_bound (D d P : Nat)
    (hTwoSlots : 2 * P ≤ D) (hNonDominant : P ≤ D - d) :
    P ≤ min (D / 2) (D - d) := by
  apply Nat.le_min.mpr
  constructor
  · omega
  · exact hNonDominant
theorem matching_usage_upper_bound (D d P dominantUsed otherUsed : Nat)
    (hSlots : 2 * P = dominantUsed + otherUsed)
    (hDominantAtMostOnePerPair : dominantUsed ≤ P)
    (hDominantCapacity : dominantUsed ≤ d)
    (hOtherCapacity : otherUsed ≤ D - d) :
    P ≤ min (D / 2) (D - d) := by
  apply Nat.le_min.mpr
  constructor
  · omega
  · omega


theorem balanced_matching_capacity (D d : Nat)
    (hBalance : d ≤ (D + 1) / 2) :
    min (D / 2) (D - d) = D / 2 := by
  apply Nat.min_eq_left
  have hceil := ceil_half_bounds D
  omega

theorem dominant_matching_capacity (D d : Nat)
    (hDominant : (D + 1) / 2 < d) :
    min (D / 2) (D - d) = D - d := by
  apply Nat.min_eq_right
  omega

theorem pair_scheme_cases (D d P : Nat)
    (hP : P ≤ min (D / 2) (D - d)) :
    (d ≤ (D + 1) / 2 ∧ P ≤ D / 2) ∨
    ((D + 1) / 2 < d ∧ P ≤ D - d) := by
  have hmins := Nat.le_min.mp hP
  by_cases hbal : d ≤ (D + 1) / 2
  · exact Or.inl ⟨hbal, hmins.1⟩
  · exact Or.inr ⟨by omega, hmins.2⟩

theorem balanced_pair_indices_in_range (D K P i : Nat)
    (hP : P ≤ D / 2) (hKlo : D / 2 ≤ K)
    (hKhi : K ≤ D - D / 2) (hi : i < P) :
    i < D ∧ i + K < D ∧ i < i + K := by
  have hiHalf : i < D / 2 := Nat.lt_of_lt_of_le hi hP
  have hDK : D / 2 + K ≤ D := by omega
  constructor <;> omega

theorem balanced_pair_indices_disjoint (D K P i j : Nat)
    (hP : P ≤ D / 2) (hKlo : D / 2 ≤ K)
    (hi : i < P) (hj : j < P) (hij : i ≠ j) :
    i ≠ j ∧ i ≠ j + K ∧ i + K ≠ j ∧ i + K ≠ j + K := by
  have hiHalf : i < D / 2 := Nat.lt_of_lt_of_le hi hP
  have hjHalf : j < D / 2 := Nat.lt_of_lt_of_le hj hP
  have hleftRight : i < j + K := by omega
  have hrightLeft : j < i + K := by omega
  exact ⟨hij, by omega, by omega, by omega⟩

def balancedSingletonPositions (D P : Nat) : List Nat :=
  let K := (D + 1) / 2
  (List.range (K - P)).map (fun j => P + j) ++
    (List.range (D - (K + P))).map (fun j => K + P + j)

def balancedPairedStubPositions (D P : Nat) : List Nat :=
  List.range P ++
    (List.range P).map (fun i => i + (D + 1) / 2)

theorem balanced_pair_endpoint_injections_and_disjoint (D P i j : Nat)
    (hP : P ≤ D / 2) (hi : i < P) (hj : j < P) (hij : i ≠ j) :
    i ≠ j ∧
    i + (D + 1) / 2 ≠ j + (D + 1) / 2 ∧
    i ≠ j + (D + 1) / 2 ∧
    i + (D + 1) / 2 ≠ j := by
  have hceil := ceil_half_bounds D
  have h := balanced_pair_indices_disjoint D ((D + 1) / 2) P i j
    hP hceil.1 hi hj hij
  exact ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩

theorem balanced_paired_stub_positions_length (D P : Nat) :
    (balancedPairedStubPositions D P).length = 2 * P := by
  simp [balancedPairedStubPositions]
  omega

theorem balanced_singleton_positions_length (D P : Nat)
    (hP : P ≤ D / 2) :
    (balancedSingletonPositions D P).length = D - 2 * P := by
  have hceil := ceil_half_bounds D
  simp [balancedSingletonPositions]
  omega
theorem balanced_singleton_position_lt (D P p : Nat)
    (hP : P ≤ D / 2) (hp : p ∈ balancedSingletonPositions D P) :
    p < D := by
  have hceil := ceil_half_bounds D
  have hK : P ≤ (D + 1) / 2 := by omega
  have hKP : (D + 1) / 2 + P ≤ D := by omega
  rcases List.mem_append.mp hp with hLeft | hRight
  · rcases List.mem_map.mp hLeft with ⟨j, hj, rfl⟩
    have hj' := List.mem_range.mp hj
    omega
  · rcases List.mem_map.mp hRight with ⟨j, hj, rfl⟩
    have hj' := List.mem_range.mp hj
    omega

#print axioms balanced_singleton_position_lt

theorem balanced_old_stub_position_partition (D P p : Nat)
    (hP : P ≤ D / 2) (hp : p < D) :
    p < P ∨
      ((D + 1) / 2 ≤ p ∧ p < (D + 1) / 2 + P) ∨
      (P ≤ p ∧ p < (D + 1) / 2) ∨
      ( (D + 1) / 2 + P ≤ p) := by
  have hceil := ceil_half_bounds D
  omega

theorem mixed_fresh_slot_count_identity (D P : Nat)
    (hP : 2 * P ≤ D) :
    P + 2 * (D - 2 * P) = 2 * D - 3 * P := by
  omega

def dominantSingletonPositions (D d P : Nat) : List Nat :=
  (List.range (d - P)).map (fun j => P + j) ++
    (List.range (D - (d + P))).map (fun j => d + P + j)

def dominantPairedStubPositions (d P : Nat) : List Nat :=
  List.range P ++ (List.range P).map (fun i => d + i)

theorem dominant_pair_endpoint_injections_and_disjoint
    (D d P i j : Nat) (hDom : (D + 1) / 2 < d)
    (hP : P ≤ D - d) (hi : i < P) (hj : j < P) (hij : i ≠ j) :
    i ≠ j ∧ d + i ≠ d + j ∧ i ≠ d + j ∧ d + i ≠ j := by
  have hdom : D - d < d := by omega
  have hiD : i < d := by omega
  have hjD : j < d := by omega
  exact ⟨hij, by omega, by omega, by omega⟩

theorem dominant_paired_stub_positions_length (d P : Nat) :
    (dominantPairedStubPositions d P).length = 2 * P := by
  simp [dominantPairedStubPositions]
  omega

theorem dominant_singleton_positions_length (D d P : Nat)
    (hDom : (D + 1) / 2 < d) (hD : d ≤ D) (hP : P ≤ D - d) :
    (dominantSingletonPositions D d P).length = D - 2 * P := by
  have hceil := ceil_half_bounds D
  have hhalf : D / 2 < d := by omega
  have hdom : D - d < d := by omega
  have hPd : P ≤ d := by omega
  have hsum : d + P ≤ D := by omega
  have hcancel1 : d - P + P = d := Nat.sub_add_cancel hPd
  have hcancel2 : D - (d + P) + (d + P) = D := Nat.sub_add_cancel hsum
  simp [dominantSingletonPositions]
  omega

theorem dominant_old_stub_position_partition (D d P p : Nat)
    (hDom : (D + 1) / 2 < d) (hD : d ≤ D) (hP : P ≤ D - d) (hp : p < D) :
    p < P ∨
      (d ≤ p ∧ p < d + P) ∨
      (P ≤ p ∧ p < d) ∨
      (d + P ≤ p) := by
  have hdom : D - d < d := by omega
  omega

#print axioms dominant_pair_endpoint_injections_and_disjoint
#print axioms dominant_paired_stub_positions_length
#print axioms dominant_singleton_positions_length
#print axioms dominant_old_stub_position_partition
theorem dominant_singleton_position_lt (D d P p : Nat)
    (hDom : (D + 1) / 2 < d) (hD : d ≤ D)
    (hP : P ≤ D - d)
    (hp : p ∈ dominantSingletonPositions D d P) : p < D := by
  have hdom : D - d < d := by omega
  have hPd : P ≤ d := by omega
  have hsum : d + P ≤ D := by omega
  rcases List.mem_append.mp hp with hLeft | hRight
  · rcases List.mem_map.mp hLeft with ⟨j, hj, rfl⟩
    have hj' := List.mem_range.mp hj
    omega
  · rcases List.mem_map.mp hRight with ⟨j, hj, rfl⟩
    have hj' := List.mem_range.mp hj
    omega

#print axioms dominant_singleton_position_lt

#print axioms balanced_pair_endpoint_injections_and_disjoint
#print axioms balanced_paired_stub_positions_length
#print axioms balanced_singleton_positions_length
#print axioms balanced_old_stub_position_partition
#print axioms mixed_fresh_slot_count_identity
theorem balanced_pair_list_vertices_disjoint (D P i j : Nat)
    (hP : P ≤ D / 2) (hi : i < P) (hj : j < P) (hij : i ≠ j) :
    i ≠ j ∧ i ≠ balancedPairRight D j ∧
    balancedPairRight D i ≠ j ∧
    balancedPairRight D i ≠ balancedPairRight D j := by
  have hceil := ceil_half_bounds D
  simpa [balancedPairRight] using
    balanced_pair_indices_disjoint D ((D + 1) / 2) P i j
      hP hceil.1 hi hj hij


theorem dominant_pair_list_vertices_disjoint (D d P i j : Nat)
    (hDom : (D + 1) / 2 < d) (hP : P ≤ D - d)
    (hi : i < P) (hj : j < P) (hij : i ≠ j) :
    i ≠ j ∧ i ≠ d + j ∧ d + i ≠ j ∧ d + i ≠ d + j := by
  have hhalf : D - d < d := by omega
  have hiSmall : i < d := by omega
  have hjSmall : j < d := by omega
  exact ⟨hij, by omega, by omega, by omega⟩

theorem dominant_pair_indices_in_range (D d P i : Nat)
    (hDom : (D + 1) / 2 < d) (hD : d ≤ D)
    (hP : P ≤ D - d) (hi : i < P) :
    i < D ∧ d + i < D ∧ i < d + i := by
  have hhalf : D - d < d := by omega
  have hPsmall : P ≤ d := by omega
  omega
theorem balanced_pair_vertices_are_stubs (D P i : Nat)
    (hP : P ≤ D / 2) (hi : i < P) :
    i ∈ oldStubPositions D ∧
    balancedPairRight D i ∈ oldStubPositions D := by
  have hceil := ceil_half_bounds D
  obtain ⟨hli, hri, _⟩ :=
    balanced_pair_indices_in_range D ((D + 1) / 2) P i
      hP hceil.1 hceil.2 hi
  exact ⟨List.mem_range.mpr hli, List.mem_range.mpr hri⟩

theorem dominant_pair_vertices_are_stubs (D d P i : Nat)
    (hDom : (D + 1) / 2 < d) (hD : d ≤ D)
    (hP : P ≤ D - d) (hi : i < P) :
    i ∈ oldStubPositions D ∧ d + i ∈ oldStubPositions D := by
  obtain ⟨hli, hri, _⟩ := dominant_pair_indices_in_range D d P i hDom
    hD hP hi
  exact ⟨List.mem_range.mpr hli, List.mem_range.mpr hri⟩

theorem balanced_pair_list_has_stubs (D P i : Nat)
    (hP : P ≤ D / 2) (hi : i < P) :
    (i, balancedPairRight D i) ∈ balancedPairList D P ∧
    i ∈ oldStubPositions D ∧
    balancedPairRight D i ∈ oldStubPositions D := by
  constructor
  · apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr hi, rfl⟩
  · exact balanced_pair_vertices_are_stubs D P i hP hi

theorem dominant_pair_list_has_stubs (D d P i : Nat)
    (hDom : (D + 1) / 2 < d) (hD : d ≤ D)
    (hP : P ≤ D - d) (hi : i < P) :
    (i, d + i) ∈ dominantPairList d P ∧
    i ∈ oldStubPositions D ∧ d + i ∈ oldStubPositions D := by
  constructor
  · apply List.mem_map.mpr
    exact ⟨i, List.mem_range.mpr hi, rfl⟩
  · exact dominant_pair_vertices_are_stubs D d P i hDom hD hP hi

theorem one_block_cannot_contain_separated_stubs
    (start len offset left right : Nat)
    (hlen : len ≤ offset)
    (hleft : start ≤ left) (hleftEnd : left < start + len)
    (hright : start ≤ right) (hrightEnd : right < start + len)
    (hsep : left + offset ≤ right) : False := by
  omega

theorem balanced_pair_crosses_blocks (d K i start len : Nat)
    (hBalance : d ≤ K) (hlen : len ≤ d)
    (hleft : start ≤ i) (hleftEnd : i < start + len)
    (hright : start ≤ i + K) (hrightEnd : i + K < start + len) : False := by
  apply one_block_cannot_contain_separated_stubs start len K i (i + K)
  · omega
  · exact hleft
  · exact hleftEnd
  · exact hright
  · exact hrightEnd
  · omega

theorem dominant_pair_crosses_blocks (d i start len : Nat)
    (hlen : len ≤ d)
    (hleft : start ≤ i) (hleftEnd : i < start + len)
    (hright : start ≤ d + i) (hrightEnd : d + i < start + len) : False := by
  apply one_block_cannot_contain_separated_stubs start len d i (d + i)
  · exact hlen
  · exact hleft
  · exact hleftEnd
  · exact hright
  · exact hrightEnd
  · omega

#print axioms old_stub_positions_length
#print axioms old_stub_blocks_length
#print axioms stubs_of_block_length
#print axioms stub_block_membership
#print axioms balanced_pair_list_length
#print axioms dominant_pair_list_length
#print axioms balanced_pair_vertices_are_stubs
#print axioms dominant_pair_vertices_are_stubs
#print axioms ceil_half_bounds
#print axioms pair_count_upper_bound
#print axioms matching_usage_upper_bound
#print axioms pair_scheme_cases
#print axioms balanced_pair_indices_in_range
#print axioms balanced_pair_indices_disjoint
#print axioms balanced_pair_list_vertices_disjoint
#print axioms dominant_pair_list_vertices_disjoint
#print axioms dominant_pair_indices_in_range
#print axioms balanced_pair_crosses_blocks
#print axioms dominant_pair_crosses_blocks
#print axioms one_block_cannot_contain_separated_stubs
theorem balanced_pair_has_distinct_old_variables
    (deficits : List Nat) (D P i : Nat) (hD : D = deficits.sum)
    (hP : P ≤ D / 2) (hi : i < P)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ (D + 1) / 2) :
    ∃ vLeft vRight,
      (i, balancedPairRight D i) ∈ balancedPairList D P ∧
      (vLeft, i) ∈ oldStubsByBlock deficits ∧
      (vRight, balancedPairRight D i) ∈ oldStubsByBlock deficits ∧
      vLeft ≠ vRight := by
  obtain ⟨hpair, hleftOld, hrightOld⟩ :=
    balanced_pair_list_has_stubs D P i hP hi
  change i ∈ List.range D at hleftOld
  change balancedPairRight D i ∈ List.range D at hrightOld
  have hleft : i < deficits.sum := by
    simpa [hD] using (List.mem_range.mp hleftOld)
  have hright : balancedPairRight D i < deficits.sum := by
    simpa [hD] using (List.mem_range.mp hrightOld)
  obtain ⟨vLeft, hvLeft⟩ := old_stubs_by_block_cover deficits i hleft
  obtain ⟨vRight, hvRight⟩ :=
    old_stubs_by_block_cover deficits (balancedPairRight D i) hright
  have hsep : i + (D + 1) / 2 ≤ balancedPairRight D i := by
    simp [balancedPairRight]
  have hne := separated_stub_positions_have_different_variables deficits
    ((D + 1) / 2) i (balancedPairRight D i) ((D + 1) / 2)
    hMax hsep (Nat.le_refl _) vLeft
  have hneq : vLeft ≠ vRight := by
    intro heq
    subst vRight
    exact hne ⟨hvLeft, hvRight⟩
  exact ⟨vLeft, vRight, hpair, hvLeft, hvRight, hneq⟩

theorem dominant_pair_has_distinct_old_variables
    (deficits : List Nat) (D d P i : Nat) (hD : D = deficits.sum)
    (hDom : (D + 1) / 2 < d) (hDmax : d ≤ D)
    (hP : P ≤ D - d) (hi : i < P)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ d) :
    ∃ vLeft vRight,
      (i, d + i) ∈ dominantPairList d P ∧
      (vLeft, i) ∈ oldStubsByBlock deficits ∧
      (vRight, d + i) ∈ oldStubsByBlock deficits ∧
      vLeft ≠ vRight := by
  obtain ⟨hpair, hleftOld, hrightOld⟩ :=
    dominant_pair_list_has_stubs D d P i hDom hDmax hP hi
  change i ∈ List.range D at hleftOld
  change d + i ∈ List.range D at hrightOld
  have hleft : i < deficits.sum := by
    simpa [hD] using (List.mem_range.mp hleftOld)
  have hright : d + i < deficits.sum := by
    simpa [hD] using (List.mem_range.mp hrightOld)
  obtain ⟨vLeft, hvLeft⟩ := old_stubs_by_block_cover deficits i hleft
  obtain ⟨vRight, hvRight⟩ :=
    old_stubs_by_block_cover deficits (d + i) hright
  have hsep : i + d ≤ d + i := by omega
  have hne := separated_stub_positions_have_different_variables deficits d
    i (d + i) d hMax hsep (Nat.le_refl _) vLeft
  have hneq : vLeft ≠ vRight := by
    intro heq
    subst vRight
    exact hne ⟨hvLeft, hvRight⟩
  exact ⟨vLeft, vRight, hpair, hvLeft, hvRight, hneq⟩

#print axioms balanced_pair_has_distinct_old_variables
#print axioms dominant_pair_has_distinct_old_variables
noncomputable def oldStubOwner (deficits : List Nat) (p : Nat) : Nat :=
  if hp : p < deficits.sum then
    Classical.choose (old_stubs_by_block_cover deficits p hp)
  else 0

theorem old_stub_owner_mem (deficits : List Nat) (p : Nat)
    (hp : p < deficits.sum) :
    (oldStubOwner deficits p, p) ∈ oldStubsByBlock deficits := by
  simp only [oldStubOwner, dif_pos hp]
  exact Classical.choose_spec (old_stubs_by_block_cover deficits p hp)

noncomputable def balancedMixedPairClauses
    (deficits : List Nat) (D P F : Nat) : List (List (Sum Nat Nat)) :=
  (List.range P).map (fun i =>
    [Sum.inl (oldStubOwner deficits i),
      Sum.inl (oldStubOwner deficits (balancedPairRight D i)),
      Sum.inr (i % F)])

theorem balanced_mixed_pair_clause_nodup
    (deficits : List Nat) (D P F i : Nat) (hD : D = deficits.sum)
    (hF : 3 ≤ F) (hP : P ≤ D / 2) (hi : i < P)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ (D + 1) / 2) :
    ( [Sum.inl (oldStubOwner deficits i),
        Sum.inl (oldStubOwner deficits (balancedPairRight D i)),
        Sum.inr (i % F)] : List (Sum Nat Nat)).Nodup := by
  obtain ⟨vLeft, vRight, _, hLeft, hRight, hDifferent⟩ :=
    balanced_pair_has_distinct_old_variables deficits D P i hD hP hi hMax
  have hstub := balanced_pair_list_has_stubs D P i hP hi
  have hleftMem : i ∈ List.range D := hstub.2.1
  have hrightMem : balancedPairRight D i ∈ List.range D := hstub.2.2
  have hleftRange : i < deficits.sum := by
    simpa [hD] using (List.mem_range.mp hleftMem)
  have hleftOwner := old_stub_owner_mem deficits i hleftRange
  have hrightRange : balancedPairRight D i < deficits.sum := by
    simpa [hD] using (List.mem_range.mp hrightMem)
  have hrightOwner :=
    old_stub_owner_mem deficits (balancedPairRight D i) hrightRange
  have hleftEq : oldStubOwner deficits i = vLeft :=
    old_stub_owner_unique deficits _ _ i hleftOwner hLeft
  have hrightEq : oldStubOwner deficits (balancedPairRight D i) = vRight :=
    old_stub_owner_unique deficits _ _ _ hrightOwner hRight
  have hOwnerDifferent :
      oldStubOwner deficits i ≠
        oldStubOwner deficits (balancedPairRight D i) := by
    intro heq
    apply hDifferent
    rw [← hleftEq, ← hrightEq]
    exact heq
  simp [hOwnerDifferent]

#print axioms old_stub_owner_mem
#print axioms balanced_mixed_pair_clause_nodup

noncomputable def dominantMixedPairClauses
    (deficits : List Nat) (d P F : Nat) : List (List (Sum Nat Nat)) :=
  (List.range P).map (fun i =>
    [Sum.inl (oldStubOwner deficits i),
      Sum.inl (oldStubOwner deficits (d + i)),
      Sum.inr (i % F)])

theorem dominant_mixed_pair_clause_nodup
    (deficits : List Nat) (D d P F i : Nat) (hD : D = deficits.sum)
    (hDom : (D + 1) / 2 < d) (hDmax : d ≤ D)
    (hP : P ≤ D - d) (hi : i < P)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ d) :
    ( [Sum.inl (oldStubOwner deficits i),
        Sum.inl (oldStubOwner deficits (d + i)),
        Sum.inr (i % F)] : List (Sum Nat Nat)).Nodup := by
  obtain ⟨vLeft, vRight, _, hLeft, hRight, hDifferent⟩ :=
    dominant_pair_has_distinct_old_variables deficits D d P i hD hDom
      hDmax hP hi hMax
  have hstub := dominant_pair_list_has_stubs D d P i hDom hDmax hP hi
  have hleftMem : i ∈ List.range D := hstub.2.1
  have hrightMem : d + i ∈ List.range D := hstub.2.2
  have hleftRange : i < deficits.sum := by
    simpa [hD] using (List.mem_range.mp hleftMem)
  have hrightRange : d + i < deficits.sum := by
    simpa [hD] using (List.mem_range.mp hrightMem)
  have hleftOwner := old_stub_owner_mem deficits i hleftRange
  have hrightOwner := old_stub_owner_mem deficits (d + i) hrightRange
  have hleftEq : oldStubOwner deficits i = vLeft :=
    old_stub_owner_unique deficits _ _ i hleftOwner hLeft
  have hrightEq : oldStubOwner deficits (d + i) = vRight :=
    old_stub_owner_unique deficits _ _ _ hrightOwner hRight
  have hOwnerDifferent :
      oldStubOwner deficits i ≠ oldStubOwner deficits (d + i) := by
    intro heq
    apply hDifferent
    rw [← hleftEq, ← hrightEq]
    exact heq
  simp [hOwnerDifferent]

theorem one_old_two_fresh_clause_nodup
    (deficits : List Nat) (p F t : Nat)
    (hp : p < deficits.sum) (hF : 2 ≤ F) :
    ([Sum.inl (oldStubOwner deficits p), Sum.inr (t % F),
      Sum.inr ((t + 1) % F)] : List (Sum Nat Nat)).Nodup := by
  have hnext := consecutive_mod_positions_distinct F t hF
  simp [hnext]

#print axioms dominant_mixed_pair_clause_nodup
#print axioms one_old_two_fresh_clause_nodup

noncomputable def balancedMixedSingletonClauses
    (deficits : List Nat) (D P F : Nat) : List (List (Sum Nat Nat)) :=
  ((balancedSingletonPositions D P).zipIdx).map (fun (p, j) =>
    [Sum.inl (oldStubOwner deficits p),
      Sum.inr ((P + 2 * j) % F),
      Sum.inr ((P + 2 * j + 1) % F)])

theorem balanced_mixed_singleton_clauses_nodup
    (deficits : List Nat) (D P F : Nat) (hD : D = deficits.sum)
    (hP : P ≤ D / 2) (hF : 2 ≤ F)
    (clause : List (Sum Nat Nat))
    (hc : clause ∈ balancedMixedSingletonClauses deficits D P F) :
    clause.Nodup := by
  rcases List.mem_map.mp hc with ⟨⟨p, j⟩, hzip, rfl⟩
  have hz := List.mem_zipIdx hzip
  have hpList : p ∈ balancedSingletonPositions D P := by
    have hj : j < (balancedSingletonPositions D P).length := by omega
    have hget := List.getElem_mem hj
    simpa [hz.2.2] using hget
  have hpD := balanced_singleton_position_lt D P p hP hpList
  have hpSum : p < deficits.sum := by simpa [hD] using hpD
  exact one_old_two_fresh_clause_nodup deficits p F (P + 2 * j) hpSum hF

#print axioms balanced_mixed_singleton_clauses_nodup

noncomputable def balancedMixedClauseFamily
    (deficits : List Nat) (D P F : Nat) : List (List (Sum Nat Nat)) :=
  balancedMixedPairClauses deficits D P F ++
    balancedMixedSingletonClauses deficits D P F

theorem balanced_mixed_clause_family_length
    (deficits : List Nat) (D P F : Nat) (hD : D = deficits.sum)
    (hP : P ≤ D / 2) :
    (balancedMixedClauseFamily deficits D P F).length = P + (D - 2 * P) := by
  simp [balancedMixedClauseFamily, balancedMixedPairClauses,
    balancedMixedSingletonClauses, balanced_paired_stub_positions_length,
    balanced_singleton_positions_length D P hP]

theorem balanced_mixed_clause_family_nodup
    (deficits : List Nat) (D P F : Nat) (hD : D = deficits.sum)
    (hP : P ≤ D / 2) (hF : 3 ≤ F)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ (D + 1) / 2)
    (clause : List (Sum Nat Nat))
    (hc : clause ∈ balancedMixedClauseFamily deficits D P F) :
    clause.Nodup := by
  rcases List.mem_append.mp hc with hpairs | hsingles
  · rcases List.mem_map.mp hpairs with ⟨i, hi, hEq⟩
    rw [← hEq]
    exact balanced_mixed_pair_clause_nodup deficits D P F i hD hF hP
      (List.mem_range.mp hi) hMax
  · exact balanced_mixed_singleton_clauses_nodup deficits D P F hD hP
      (by omega) clause hsingles

#print axioms balanced_mixed_clause_family_length
#print axioms balanced_mixed_clause_family_nodup

noncomputable def dominantMixedSingletonClauses
    (deficits : List Nat) (D d P F : Nat) : List (List (Sum Nat Nat)) :=
  ((dominantSingletonPositions D d P).zipIdx).map (fun (p, j) =>
    [Sum.inl (oldStubOwner deficits p),
      Sum.inr ((P + 2 * j) % F),
      Sum.inr ((P + 2 * j + 1) % F)])

theorem dominant_mixed_singleton_clauses_nodup
    (deficits : List Nat) (D d P F : Nat) (hD : D = deficits.sum)
    (hDom : (D + 1) / 2 < d) (hDmax : d ≤ D)
    (hP : P ≤ D - d) (hF : 2 ≤ F)
    (clause : List (Sum Nat Nat))
    (hc : clause ∈ dominantMixedSingletonClauses deficits D d P F) :
    clause.Nodup := by
  rcases List.mem_map.mp hc with ⟨⟨p, j⟩, hzip, rfl⟩
  have hz := List.mem_zipIdx hzip
  have hpList : p ∈ dominantSingletonPositions D d P := by
    have hj : j < (dominantSingletonPositions D d P).length := by omega
    have hget := List.getElem_mem hj
    simpa [hz.2.2] using hget
  have hpD := dominant_singleton_position_lt D d P p hDom hDmax hP hpList
  have hpSum : p < deficits.sum := by simpa [hD] using hpD
  exact one_old_two_fresh_clause_nodup deficits p F (P + 2 * j) hpSum hF

noncomputable def dominantMixedClauseFamily
    (deficits : List Nat) (D d P F : Nat) : List (List (Sum Nat Nat)) :=
  dominantMixedPairClauses deficits d P F ++
    dominantMixedSingletonClauses deficits D d P F

theorem dominant_mixed_clause_family_length
    (deficits : List Nat) (D d P F : Nat) (hDom : (D + 1) / 2 < d)
    (hDmax : d ≤ D) (hP : P ≤ D - d) :
    (dominantMixedClauseFamily deficits D d P F).length =
      P + (D - 2 * P) := by
  simp [dominantMixedClauseFamily, dominantMixedPairClauses,
    dominantMixedSingletonClauses,
    dominant_singleton_positions_length D d P hDom hDmax hP]

theorem dominant_mixed_clause_family_nodup
    (deficits : List Nat) (D d P F : Nat) (hD : D = deficits.sum)
    (hDom : (D + 1) / 2 < d) (hDmax : d ≤ D)
    (hP : P ≤ D - d) (hF : 3 ≤ F)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ d)
    (clause : List (Sum Nat Nat))
    (hc : clause ∈ dominantMixedClauseFamily deficits D d P F) :
    clause.Nodup := by
  rcases List.mem_append.mp hc with hpairs | hsingles
  · rcases List.mem_map.mp hpairs with ⟨i, hi, hEq⟩
    rw [← hEq]
    exact dominant_mixed_pair_clause_nodup deficits D d P F i hD hDom
      hDmax hP (List.mem_range.mp hi) hMax
  · exact dominant_mixed_singleton_clauses_nodup deficits D d P F hD
      hDom hDmax hP (by omega) clause hsingles

#print axioms dominant_mixed_singleton_clauses_nodup
#print axioms dominant_mixed_clause_family_length
#print axioms dominant_mixed_clause_family_nodup
theorem old_stub_block_size_mem (deficits : List Nat)
    (start varId : Nat) (b : OldStubBlock)
    (hb : b ∈ oldStubBlocksFrom deficits start varId) :
    b.size ∈ deficits := by
  induction deficits generalizing start varId b with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hmem : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      rcases hmem with hhead | htail
      · subst b
        exact List.mem_cons.mpr (Or.inl rfl)
      · exact List.mem_cons.mpr (Or.inr (ih (start + d) (varId + 1) b htail))

theorem old_stub_blocks_size_le (deficits : List Nat) (L : Nat)
    (hSize : ∀ n, n ∈ deficits → n ≤ L) :
    ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ L := by
  intro b hb
  exact hSize b.size (old_stub_block_size_mem deficits 0 0 b hb)

theorem old_stub_blocks_profile_from (deficits : List Nat)
    (start varId : Nat) :
    (oldStubBlocksFrom deficits start varId).map
      (fun b => (b.varId, b.size)) =
      (deficits.zipIdx varId).map (fun (d, i) => (i, d)) := by
  induction deficits generalizing start varId with
  | nil => rfl
  | cons d ds ih =>
      simp only [oldStubBlocksFrom, List.map_cons, List.zipIdx_cons, List.map_cons]
      congr 1
      exact ih (start + d) (varId + 1)

theorem old_stub_block_size_eq_indexed_deficit (deficits : List Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocks deficits) :
    ∃ h : b.varId < deficits.length, deficits[b.varId] = b.size := by
  have hprofile := old_stub_blocks_profile_from deficits 0 0
  have hmem : (b.varId, b.size) ∈
      (deficits.zipIdx 0).map (fun (d, i) => (i, d)) := by
    rw [← hprofile]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  rcases List.mem_map.mp hmem with ⟨⟨d, i⟩, hzip, heq⟩
  have hindex := List.mem_zipIdx hzip
  have hpair : i = b.varId ∧ d = b.size := by
    simpa using heq
  rcases hpair with ⟨hi, hd⟩
  subst i
  subst d
  have hlt : b.varId < deficits.length := by omega
  have hget : deficits[b.varId] = b.size := by
    simpa using hindex.2.2.symm
  exact ⟨hlt, hget⟩

theorem old_stub_occurrence_indexed_deficit (deficits : List Nat)
    (v p : Nat) (hmem : (v, p) ∈ oldStubsByBlock deficits) :
    ∃ h : v < deficits.length, ∃ b, b ∈ oldStubBlocks deficits ∧
      b.varId = v ∧ deficits[v] = b.size := by
  rcases List.mem_flatMap.mp hmem with ⟨b, hb, hstub⟩
  rcases List.mem_map.mp hstub with ⟨k, hk, hpair⟩
  have hvar : b.varId = v := by
    have hfst := congrArg Prod.fst hpair
    simpa using hfst
  obtain ⟨hbvar, hsize⟩ := old_stub_block_size_eq_indexed_deficit deficits b hb
  subst v
  exact ⟨hbvar, b, hb, rfl, hsize⟩

theorem old_stub_owner_indexed_deficit (deficits : List Nat) (p : Nat)
    (hp : p < deficits.sum) :
    ∃ h : oldStubOwner deficits p < deficits.length, ∃ b,
      b ∈ oldStubBlocks deficits ∧
      b.varId = oldStubOwner deficits p ∧
      deficits[oldStubOwner deficits p] = b.size := by
  exact old_stub_occurrence_indexed_deficit deficits
    (oldStubOwner deficits p) p (old_stub_owner_mem deficits p hp)
theorem old_stub_owner_separated_positions_distinct
    (deficits : List Nat) (d left right offset : Nat)
    (hMax : ∀ b, b ∈ oldStubBlocks deficits → b.size ≤ d)
    (hSep : left + offset ≤ right) (hOffset : d ≤ offset)
    (hLeft : left < deficits.sum) (hRight : right < deficits.sum) :
    oldStubOwner deficits left ≠ oldStubOwner deficits right := by
  have hleftMem := old_stub_owner_mem deficits left hLeft
  have hrightMem := old_stub_owner_mem deficits right hRight
  intro heq
  have hright' : (oldStubOwner deficits left, right) ∈ oldStubsByBlock deficits := by
    rw [heq]
    exact hrightMem
  exact separated_stub_positions_have_different_variables deficits d left right
    offset hMax hSep hOffset (oldStubOwner deficits left)
    ⟨hleftMem, hright'⟩

theorem residual_fresh_only_clause_nodup (F H L b : Nat)
    (hF : 3 ≤ F) (hL : 1 ≤ L) (hSlots : H + 3 * L = 4 * F)
    (hb : b < L) :
    ([ Sum.inr (oldStubOwner (cyclicResidualCounts F H) b),
       Sum.inr (oldStubOwner (cyclicResidualCounts F H) (b + L)),
       Sum.inr (oldStubOwner (cyclicResidualCounts F H) (b + 2 * L))] :
      List (Sum Nat Nat)).Nodup := by
  have hsum := cyclic_residual_counts_sum F H L (by omega) (Nat.zero_le L) hSlots
  have hPositions := bucket_positions_three_and_in_bounds L b (by omega) hb
  have hleft : b < (cyclicResidualCounts F H).sum := by omega
  have hmiddle : b + L < (cyclicResidualCounts F H).sum := by omega
  have hright : b + 2 * L < (cyclicResidualCounts F H).sum := by omega
  have hDeficit : ∀ n, n ∈ cyclicResidualCounts F H → n ≤ L := by
    intro n hn
    rcases List.mem_map.mp hn with ⟨v, hv, rfl⟩
    exact cyclic_residual_count_le F H L v hF (Nat.zero_le L) hSlots
      (List.mem_range.mp hv)
  have hMax := old_stub_blocks_size_le (cyclicResidualCounts F H) L hDeficit
  have h01 := old_stub_owner_separated_positions_distinct
    (cyclicResidualCounts F H) L b (b + L) L hMax (by omega) (Nat.le_refl _) hleft hmiddle
  have h02 := old_stub_owner_separated_positions_distinct
    (cyclicResidualCounts F H) L b (b + 2 * L) (2 * L) hMax (by omega)
      (by omega) hleft hright
  have h12 := old_stub_owner_separated_positions_distinct
    (cyclicResidualCounts F H) L (b + L) (b + 2 * L) L hMax (by omega)
      (Nat.le_refl _) hmiddle hright
  simp [h01, h02, h12]

noncomputable def residualFreshOnlyClauseFamily
    (F H L : Nat) : List (List (Sum Nat Nat)) :=
  (List.range L).map (fun b =>
    [ Sum.inr (oldStubOwner (cyclicResidualCounts F H) b),
      Sum.inr (oldStubOwner (cyclicResidualCounts F H) (b + L)),
      Sum.inr (oldStubOwner (cyclicResidualCounts F H) (b + 2 * L)) ])

theorem residual_fresh_only_clause_family_length (F H L : Nat) :
    (residualFreshOnlyClauseFamily F H L).length = L := by
  simp [residualFreshOnlyClauseFamily]

theorem residual_fresh_only_clause_family_nodup
    (F H L : Nat) (hF : 3 ≤ F) (hL : 1 ≤ L)
    (hSlots : H + 3 * L = 4 * F)
    (clause : List (Sum Nat Nat))
    (hc : clause ∈ residualFreshOnlyClauseFamily F H L) :
    clause.Nodup := by
  rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
  exact residual_fresh_only_clause_nodup F H L b hF hL hSlots
    (List.mem_range.mp hb)

#print axioms old_stub_blocks_size_le
#print axioms old_stub_owner_separated_positions_distinct
#print axioms residual_fresh_only_clause_nodup
#print axioms residual_fresh_only_clause_family_length
#print axioms residual_fresh_only_clause_family_nodup

theorem cyclic_fresh_ledger_degree_four (F H L v : Nat)
    (hF : 3 ≤ F) (hv : v < F)
    (hSlots : H + 3 * L = 4 * F) :
    (cyclicMixedStream F H).count v +
      4 - (cyclicMixedStream F H).count v = 4 := by
  have hH : H ≤ 4 * F := by omega
  have hc := cyclic_mixed_stream_at_most_four F H v (by omega) hH
  omega

theorem odd_regression_old_owner_eq_div (p : Nat) (hp : p < 9) :
    oldStubOwner [3, 3, 3] p = p / 3 := by
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨
      p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 0 (by decide)
    have ht : (0, 0) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 0 _ 0 ht ho).symm
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 1 (by decide)
    have ht : (0, 1) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 0 _ 1 ht ho).symm
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 2 (by decide)
    have ht : (0, 2) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 0 _ 2 ht ho).symm
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 3 (by decide)
    have ht : (1, 3) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 1 _ 3 ht ho).symm
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 4 (by decide)
    have ht : (1, 4) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 1 _ 4 ht ho).symm
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 5 (by decide)
    have ht : (1, 5) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 1 _ 5 ht ho).symm
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 6 (by decide)
    have ht : (2, 6) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 2 _ 6 ht ho).symm
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 7 (by decide)
    have ht : (2, 7) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 2 _ 7 ht ho).symm
  · subst p
    have ho := old_stub_owner_mem [3, 3, 3] 8 (by decide)
    have ht : (2, 8) ∈ oldStubsByBlock [3, 3, 3] := by decide
    exact (old_stub_owner_unique [3, 3, 3] 2 _ 8 ht ho).symm

theorem odd_regression_mixed_family_count (j : Nat) (hj : j < 3) :
    (dominantMixedClauseFamily [3, 3] 6 3 3 3).flatten.count
      (Sum.inr j) = 1 := by
  have hfamily :
      dominantMixedClauseFamily [3, 3] 6 3 3 3 =
        [ [Sum.inl (oldStubOwner [3, 3] 0), Sum.inl (oldStubOwner [3, 3] 3), Sum.inr 0],
          [Sum.inl (oldStubOwner [3, 3] 1), Sum.inl (oldStubOwner [3, 3] 4), Sum.inr 1],
          [Sum.inl (oldStubOwner [3, 3] 2), Sum.inl (oldStubOwner [3, 3] 5), Sum.inr 2] ] := by
    simp [dominantMixedClauseFamily, dominantMixedPairClauses,
      dominantMixedSingletonClauses, dominantSingletonPositions,
      dominantPairList, List.range_succ]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hcases with h | h | h <;> subst j
  all_goals decide

theorem odd_regression_pure_family_count (j : Nat) (hj : j < 3) :
    (residualFreshOnlyClauseFamily 3 3 3).flatten.count
      (Sum.inr j) = 3 := by
  have h0 := odd_regression_old_owner_eq_div 0 (by omega)
  have h1 := odd_regression_old_owner_eq_div 1 (by omega)
  have h2 := odd_regression_old_owner_eq_div 2 (by omega)
  have h3 := odd_regression_old_owner_eq_div 3 (by omega)
  have h4 := odd_regression_old_owner_eq_div 4 (by omega)
  have h5 := odd_regression_old_owner_eq_div 5 (by omega)
  have h6 := odd_regression_old_owner_eq_div 6 (by omega)
  have h7 := odd_regression_old_owner_eq_div 7 (by omega)
  have h8 := odd_regression_old_owner_eq_div 8 (by omega)
  have hcres : cyclicResidualCounts 3 3 = [3, 3, 3] := by decide
  simp at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have hfamily : residualFreshOnlyClauseFamily 3 3 3 =
      [ [Sum.inr 0, Sum.inr 1, Sum.inr 2],
        [Sum.inr 0, Sum.inr 1, Sum.inr 2],
        [Sum.inr 0, Sum.inr 1, Sum.inr 2] ] := by
    simp [residualFreshOnlyClauseFamily, hcres,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, List.range_succ]
  rw [hfamily]
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hcases with h | h | h <;> subst j
  all_goals decide

theorem odd_regression_fresh_degree_four (j : Nat) (hj : j < 3) :
    (dominantMixedClauseFamily [3, 3] 6 3 3 3).flatten.count
        (Sum.inr j) +
      (residualFreshOnlyClauseFamily 3 3 3).flatten.count (Sum.inr j) = 4 := by
  rw [odd_regression_mixed_family_count j hj,
    odd_regression_pure_family_count j hj]

theorem odd_regression_mixed_matches_stream (j : Nat) (hj : j < 3) :
    (dominantMixedClauseFamily [3, 3] 6 3 3 3).flatten.count
        (Sum.inr j) =
      (cyclicMixedStream 3 3).count j := by
  rw [odd_regression_mixed_family_count j hj]
  simp [cyclicMixedStream, hj]

#print axioms odd_regression_fresh_degree_four
#print axioms odd_regression_mixed_matches_stream
#print axioms old_stub_blocks_profile_from
#print axioms old_stub_block_size_eq_indexed_deficit
#print axioms old_stub_owner_indexed_deficit
#print axioms cyclic_fresh_ledger_degree_four
#print axioms odd_regression_old_owner_eq_div

def freshPart : List (Sum Nat Nat) → List Nat
  | [] => []
  | Sum.inl _ :: rest => freshPart rest
  | Sum.inr v :: rest => v :: freshPart rest

def freshOccurrenceStream
    (clauses : List (List (Sum Nat Nat))) : List Nat :=
  clauses.flatMap freshPart

theorem fresh_part_count (clause : List (Sum Nat Nat)) (v : Nat) :
    (freshPart clause).count v = clause.count (Sum.inr v) := by
  induction clause with
  | nil => rfl
  | cons lit rest ih =>
      cases lit with
      | inl old =>
          have hcross :
              ((Sum.inl old : Sum Nat Nat) == (Sum.inr v : Sum Nat Nat)) = false := rfl
          simp [freshPart, List.count_cons, ih, hcross]
      | inr fresh =>
          have hsame :
              ((Sum.inr fresh : Sum Nat Nat) == (Sum.inr v : Sum Nat Nat)) =
                (fresh == v) := by
            change Sum.instBEq.beq
              (Sum.inr fresh : Sum Nat Nat) (Sum.inr v : Sum Nat Nat) = (fresh == v)
            rfl
          simp [freshPart, List.count_cons, ih, hsame]

theorem flatten_fresh_count_eq_projected_count
    (clauses : List (List (Sum Nat Nat))) (v : Nat) :
    clauses.flatten.count (Sum.inr v) =
      (freshOccurrenceStream clauses).count v := by
  rw [List.flatten_eq_flatMap, List.count_flatMap]
  rw [freshOccurrenceStream, List.count_flatMap]
  have hmap :
      clauses.map (fun c => List.count (Sum.inr v) c) =
        clauses.map (fun c => List.count v (freshPart c)) := by
    apply List.map_congr_left
    intro c hc
    exact (fresh_part_count c v).symm
  exact congrArg List.sum hmap

#print axioms fresh_part_count
#print axioms flatten_fresh_count_eq_projected_count
abbrev IndexedOldStub (profile : List Nat) :=
  Σ v : Fin profile.length, Fin (profile.get v)

/-- The two-branch pairing contract: balanced schedules retain positional coordinates; dominant schedules use original-index-labelled stubs. -/
def maxDeficitPairingStatement
    (profile : List Nat) (a : Fin profile.length) (P : Nat) : Prop :=
    ((∀ i, i < P →
      i < profile.sum ∧ i + (profile.sum + 1) / 2 < profile.sum ∧
      oldStubOwner profile i ≠
        oldStubOwner profile (i + (profile.sum + 1) / 2)) ∧
    (∀ i j, i < P → j < P → i ≠ j →
      i ≠ j + (profile.sum + 1) / 2 ∧
        i + (profile.sum + 1) / 2 ≠ j) ∧
    (∀ i j, i < P → j < P →
      ((i, i + (profile.sum + 1) / 2) =
        (j, j + (profile.sum + 1) / 2) ↔ i = j))) ∨
    (∃ pair : Fin P →
        ({s : IndexedOldStub profile // s.1 ≠ a} × Fin (profile.get a)),
      Function.Injective pair ∧
      (∀ i, (pair i).1.1.1 ≠ a))


