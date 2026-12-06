-- Prove2me | solution 1 for PvsNP.signed_marker_quotient_counts_subset_sums
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T23:20:34.233808+00:00
-- url     : https://prove2.me/submissions/7d3272e9-3b76-40ac-a648-a9e9b807c843

import Mathlib

set_option autoImplicit false

set_option autoImplicit false

namespace PvsNP.StationaryMarkerSubsets

/-- Keep the pre-step positions of stationary moves. -/
def stationaryPositions (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | d :: ds => (if d = 0 then [x] else []) ++ stationaryPositions (x+d) ds

theorem stationaryPositions_append (x : ℤ) (u v : List ℤ) :
    stationaryPositions x (u ++ v) =
      stationaryPositions x u ++ stationaryPositions (x+u.sum) v := by
  induction u generalizing x with
  | nil => simp [stationaryPositions]
  | cons d ds ih => simp [stationaryPositions, ih, List.append_assoc, add_assoc]

private theorem stationaryPositions_replicate (x d : ℤ) (n : ℕ) :
    stationaryPositions x (List.replicate n d) = if d = 0 then List.replicate n x else [] := by
  induction n generalizing x with
  | zero => simp [stationaryPositions]
  | succ n ih =>
    by_cases fixed : d = 0
    · subst d
      simp [stationaryPositions, List.replicate_succ, ih]
    · simp [stationaryPositions, List.replicate_succ, fixed, ih]

/-- A shared excursion makes one copy of the smaller calculation at
each of the two positions, without changing its entry height overall. -/
def excursion (dwell : ℕ) : List ℕ → List ℤ
  | [] => List.replicate dwell 0
  | w :: ws =>
    let rest := excursion dwell ws
    rest ++ List.replicate w 1 ++ rest ++ List.replicate w (-1)

theorem excursion_returns (dwell : ℕ) (weights : List ℕ) :
    (excursion dwell weights).sum = 0 := by
  induction weights with
  | nil => simp [excursion]
  | cons w ws ih =>
    simp [excursion, List.sum_append, ih]

/-- The list counts subsets with their multiplicities, including repeated
weights and distinct subsets with the same sum. -/
def subsetSums : List ℕ → List ℤ
  | [] => [0]
  | w :: ws =>
    let rest := subsetSums ws
    rest ++ rest.map (fun s => (w : ℤ)+s)

/-- Every stationary run belongs to one subset and starts at its sum
translated by the initial height. -/
theorem stationaryPositions_excursion (dwell : ℕ) (weights : List ℕ) (x : ℤ) :
    stationaryPositions x (excursion dwell weights) =
      (subsetSums weights).flatMap (fun s => List.replicate dwell (x+s)) := by
  induction weights generalizing x with
  | nil => simp [excursion, subsetSums, stationaryPositions_replicate]
  | cons w ws ih =>
    simp only [excursion, subsetSums, stationaryPositions_append, List.sum_append,
      excursion_returns, List.sum_replicate_int, zero_add, add_zero, mul_one,
      stationaryPositions_replicate, one_ne_zero, show (-1 : ℤ) ≠ 0 by decide,
      ↓reduceIte, List.append_nil, ih, List.flatMap_append, List.flatMap_map, add_assoc]

/-- The exact number of marker reads during stationary moves preserves
all subset-sum multiplicities, scaled only by the explicit dwell. -/
theorem stationaryMarkerCount (dwell : ℕ) (weights : List ℕ) (target : ℕ) :
    (stationaryPositions 0 (List.replicate target (-1) ++
      excursion dwell weights)).count 0 =
      dwell * (subsetSums weights).count (target : ℤ) := by
  rw [stationaryPositions_append, stationaryPositions_replicate, stationaryPositions_excursion]
  simp only [show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, List.nil_append,
    List.sum_replicate_int, mul_neg, mul_one, zero_add]
  generalize (target : ℤ) = t
  induction (subsetSums weights) with
  | nil => simp
  | cons x rest ih =>
    rw [List.flatMap_cons, List.count_append, ih]
    by_cases found : t = x
    · subst x
      simp [Nat.mul_succ, Nat.add_comm]
    · have difference : -t+x ≠ 0 := by omega
      simp [List.count_replicate, Ne.symm found, difference]

private def positions (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | d :: ds => x :: positions (x+d) ds

private def movingPositions (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | d :: ds => (if d = 0 then [] else [x]) ++ movingPositions (x+d) ds

private theorem count_partition (x target : ℤ) (moves : List ℤ) :
    (positions x moves).count target = (stationaryPositions x moves).count target +
      (movingPositions x moves).count target := by
  induction moves generalizing x with
  | nil => simp [positions, stationaryPositions, movingPositions]
  | cons d ds ih =>
    by_cases fixed : d = 0
    · simp [positions, stationaryPositions, movingPositions, fixed, ih, List.count_cons,
        Nat.add_right_comm]
    · simp [positions, stationaryPositions, movingPositions, fixed, ih, List.count_cons,
        Nat.add_assoc]

private def nonstationary (moves : List ℤ) : ℕ :=
  (moves.filter (fun d => decide (d ≠ 0))).length

private theorem nonstationary_append (u v : List ℤ) :
    nonstationary (u ++ v) = nonstationary u + nonstationary v := by
  simp [nonstationary]

private theorem nonstationary_replicate (d : ℤ) (n : ℕ) (moving : d ≠ 0) :
    nonstationary (List.replicate n d) = n := by
  simp [nonstationary, moving]

private theorem movingPositions_length (x : ℤ) (moves : List ℤ) :
    (movingPositions x moves).length = nonstationary moves := by
  induction moves generalizing x with
  | nil => rfl
  | cons d ds ih =>
    by_cases fixed : d = 0
    · simp [movingPositions, nonstationary, fixed, ih]
    · simp [movingPositions, nonstationary, fixed, ih]

/-- This size bound does not charge any of the dwell ticks. -/
def travel : List ℕ → ℕ
  | [] => 0
  | w :: ws => travel ws + w + travel ws + w

private theorem excursion_nonstationary (dwell : ℕ) (weights : List ℕ) :
    nonstationary (excursion dwell weights) = travel weights := by
  induction weights with
  | nil => simp [nonstationary, excursion, travel]
  | cons w ws ih =>
    simp only [excursion, travel, nonstationary_append, ih,
      nonstationary_replicate 1 w (by decide), nonstationary_replicate (-1) w (by decide)]

/-- With a dwell longer than all travel, the quotient of the total count
of zero reads recovers the exact subset count. -/
theorem totalMarkerCount_div_dwell (dwell : ℕ) (weights : List ℕ) (target : ℕ)
    (enough : target + travel weights < dwell) :
    (positions 0 (List.replicate target (-1) ++
      excursion dwell weights)).count 0 / dwell =
      (subsetSums weights).count (target : ℤ) := by
  let moves := List.replicate target (-1 : ℤ) ++ excursion dwell weights
  have travelBound : nonstationary moves = target + travel weights := by
    simp only [moves, nonstationary_append, nonstationary_replicate (-1) target (by decide),
      excursion_nonstationary]
  have errorBound : (movingPositions 0 moves).count 0 < dwell := by
    apply lt_of_le_of_lt List.count_le_length
    rwa [movingPositions_length, travelBound]
  change (positions 0 moves).count 0 / dwell = _
  rw [count_partition, stationaryMarkerCount]
  rw [Nat.mul_add_div (by omega : 0 < dwell), Nat.div_eq_of_lt errorBound, Nat.add_zero]

end PvsNP.StationaryMarkerSubsets

namespace PvsNP.StationaryMarkerSubsets

theorem travel_eq_foldr (weights : List ℕ) :
    travel weights = weights.foldr (fun w acc => acc + w + acc + w) 0 := by
  induction weights <;> simp_all [travel]

theorem excursion_eq_foldr (dwell : ℕ) (weights : List ℕ) :
    excursion dwell weights = weights.foldr
      (fun w (rest : List ℤ) => rest ++ List.replicate w 1 ++ rest ++ List.replicate w (-1))
      (List.replicate dwell 0) := by
  induction weights <;> simp_all [excursion]

theorem subsetSums_eq_foldr (weights : List ℕ) :
    subsetSums weights = weights.foldr
      (fun (w : ℕ) (rest : List ℤ) => rest ++ rest.map (fun s => (w : ℤ) + s)) [0] := by
  induction weights <;> simp_all [subsetSums]

private theorem positions_eq_scanl (x : ℤ) (moves : List ℤ) :
    positions x moves = (moves.scanl (· + ·) x).dropLast := by
  induction moves generalizing x with
  | nil => rfl
  | cons d moves ih =>
    rw [positions, List.scanl_cons, List.dropLast_cons_of_ne_nil]
    · rw [ih]
    · simp [List.scanl_ne_nil]

end PvsNP.StationaryMarkerSubsets

theorem solution (dwell : ℕ) (weights : List ℕ) (target : ℕ) :
    let travel := weights.foldr (fun w moves => moves + w + moves + w) 0
    let walk := weights.foldr
      (fun w (rest : List ℤ) => rest ++ List.replicate w 1 ++ rest ++ List.replicate w (-1))
      (List.replicate dwell 0)
    let sums := weights.foldr
      (fun (w : ℕ) (rest : List ℤ) => rest ++ rest.map (fun s => (w : ℤ) + s)) [0]
    let moves := List.replicate target (-1) ++ walk
    target + travel < dwell →
      ((moves.scanl (· + ·) 0).dropLast).count 0 / dwell = sums.count (target : ℤ) := by
  dsimp
  rw [← PvsNP.StationaryMarkerSubsets.travel_eq_foldr weights,
    ← PvsNP.StationaryMarkerSubsets.excursion_eq_foldr dwell weights,
    ← PvsNP.StationaryMarkerSubsets.subsetSums_eq_foldr weights,
    ← PvsNP.StationaryMarkerSubsets.positions_eq_scanl]
  exact PvsNP.StationaryMarkerSubsets.totalMarkerCount_div_dwell dwell weights target
