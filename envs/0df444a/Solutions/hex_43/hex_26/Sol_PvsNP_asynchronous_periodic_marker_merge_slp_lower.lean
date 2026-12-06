-- Prove2me | solution 1 for PvsNP.asynchronous_periodic_marker_merge_slp_lower
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T17:39:32.295393+00:00
-- url     : https://prove2.me/submissions/eb33362f-1770-4e92-ba74-faaa2224115f

import Mathlib

set_option autoImplicit false

namespace PvsNP.MarkedGrammarGaps

/-- The positions of the marked symbols in a finite word. -/
def markedPositions {α : Type} (marked : α → Bool) : List α → List ℕ
  | [] => []
  | a :: tail => (if marked a then [0] else []) ++ (markedPositions marked tail).map Nat.succ

/-- Separations between consecutive marked positions. -/
def gaps : List ℕ → List ℕ
  | a :: b :: rest => (b - a) :: gaps (b :: rest)
  | _ => []

private theorem markedPositions_append {α : Type} (marked : α → Bool) (left right : List α) :
    markedPositions marked (left ++ right) = markedPositions marked left ++
      (markedPositions marked right).map (fun i => i + left.length) := by
  induction left with
  | nil => simp [markedPositions]
  | cons a rest ih =>
    simp only [List.cons_append, markedPositions, ih, List.map_append, List.map_map,
      List.length_cons, List.append_assoc]
    congr 2

private theorem gaps_shift (start : ℕ) (positions : List ℕ) :
    gaps (positions.map (fun i => i + start)) = gaps positions := by
  induction positions with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have shifted : b + start - (a + start) = b - a := by omega
      change gaps ((b + start) :: tail.map (fun j => j + start)) = gaps (b :: tail) at ih
      simp only [List.map_cons, gaps, shifted]
      rw [ih]

private theorem gap_append_cases (left right : List ℕ) {k : ℕ} (hk : k ∈ gaps (left ++ right)) :
    k ∈ gaps left ∨ k ∈ gaps right ∨ k = right.headD 0 - left.getLastD 0 := by
  induction left with
  | nil => exact Or.inr (Or.inl hk)
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases right with
      | nil => simp [gaps] at hk
      | cons b tail =>
        rcases List.mem_cons.mp hk with same | inRight
        · exact Or.inr (Or.inr same)
        · exact Or.inr (Or.inl inRight)
    | cons b tail =>
      rcases List.mem_cons.mp hk with same | later
      · exact Or.inl (List.mem_cons.mpr (Or.inl same))
      · rcases ih later with inLeft | inRight | boundary
        · exact Or.inl (List.mem_cons.mpr (Or.inr inLeft))
        · exact Or.inr (Or.inl inRight)
        · exact Or.inr (Or.inr (by simpa using boundary))

private def boundaryGap {α : Type} (marked : α → Bool) (left right : List α) : ℕ :=
  ((markedPositions marked right).map (fun i => i + left.length)).headD 0 -
    (markedPositions marked left).getLastD 0

private theorem markedGap_append_cases {α : Type} (marked : α → Bool) (left right : List α)
    {k : ℕ} (hk : k ∈ gaps (markedPositions marked (left ++ right))) :
    k ∈ gaps (markedPositions marked left) ∨ k ∈ gaps (markedPositions marked right) ∨
      k = boundaryGap marked left right := by
  rw [markedPositions_append] at hk
  simpa [boundaryGap, gaps_shift] using gap_append_cases _ _ hk

/-- Each concatenation, regardless of how often its production is used,
can contribute at most one new separation between consecutive marks. -/
theorem distinct_marked_gaps_le_rule_count {α : Type} (marked : α → Bool) (g : ℕ)
    (expand : Fin g → List α) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i)) (root : Fin g)
    (separations : Finset ℕ) (occurs : ∀ k ∈ separations,
      k ∈ gaps (markedPositions marked (expand root))) : separations.card ≤ g := by
  let candidates : Finset ℕ := Finset.univ.image (fun i : Fin g =>
    boundaryGap marked (expand (leftChild i)) (expand (rightChild i)))
  have stored (k : ℕ) (i : Fin g) (has : k ∈ gaps (markedPositions marked (expand i))) :
      k ∈ candidates := by
    generalize num : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      rcases rules i with terminal | ⟨ll, rr, expanded⟩
      · cases eq : expand i with
        | nil => simp [eq, markedPositions, gaps] at has
        | cons a tail =>
          have small : tail.length + 1 ≤ 1 := by
            simpa only [eq, List.length_cons] using terminal
          have tailNil : tail = [] := List.length_eq_zero_iff.mp (by omega)
          subst tail
          by_cases mark : marked a <;> simp [eq, markedPositions, gaps, mark] at has
      · rw [expanded] at has
        rcases markedGap_append_cases marked _ _ has with inLeft | inRight | atJoin
        · exact ih (leftChild i).val (num ▸ ll) (leftChild i) inLeft rfl
        · exact ih (rightChild i).val (num ▸ rr) (rightChild i) inRight rfl
        · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, atJoin.symm⟩
  calc
    separations.card ≤ candidates.card := Finset.card_le_card (fun k hk => stored k root (occurs k hk))
    _ ≤ (Finset.univ : Finset (Fin g)).card := Finset.card_image_le
    _ = g := by simp

end PvsNP.MarkedGrammarGaps

set_option autoImplicit false

namespace PvsNP.AsynchronousMarkedMerge

open PvsNP.MarkedGrammarGaps

inductive Action where
  | stall
  | tickPlain
  | tickMark
  deriving DecidableEq

def landmark : Action → Bool
  | .stall | .tickMark => true
  | .tickPlain => false

/-- On a true tick at relative position y, there have been x full blocks
with C−1 previous ticks and y−1 previous ticks in the current block. -/
def tickRank (C x y : ℕ) : ℕ := x * (C - 1) + y - 1

def sourcePosition (C x y : ℕ) : ℕ := x * (C - 1) + (y - 1)

theorem rank_is_source_position {C x y : ℕ} (tick : 0 < y) :
    tickRank C x y = sourcePosition C x y := by
  unfold tickRank sourcePosition
  omega

/-- One native move, including the last step of a drive block. Only
the first relative position is a stall. -/
theorem source_position_step {C : ℕ} (x : ℕ) (y : Fin C) :
    sourcePosition C (if y.val + 1 = C then x + 1 else x)
        (if y.val + 1 = C then 0 else y.val + 1) =
      sourcePosition C x y.val + (if y.val = 0 then 0 else 1) := by
  by_cases finish : y.val + 1 = C
  · simp only [if_pos finish, sourcePosition, Nat.zero_sub, Nat.add_zero, Nat.succ_mul]
    by_cases start : y.val = 0
    · rw [if_pos start]
      omega
    · rw [if_neg start]
      omega
  · simp only [if_neg finish, sourcePosition, Nat.add_sub_cancel]
    by_cases start : y.val = 0
    · rw [if_pos start]
      omega
    · rw [if_neg start]
      omega

private theorem mul_prev_add_self (x C : ℕ) (positive : 0 < C) :
    x * (C - 1) + x = x * C := by
  have base : C - 1 + 1 = C := by omega
  calc
    _ = x * (C - 1) + x * 1 := by simp
    _ = x * (C - 1 + 1) := (Nat.mul_add _ _ _).symm
    _ = _ := by rw [base]

/-- In absolute time x*C+y, the source head is on the dyadic-rational
affine floor schedule with slope (C−1)/C. -/
theorem source_position_floor {C x y : ℕ} (within : y < C) :
    sourcePosition C x y = ((x * C + y) * (C - 1)) / C := by
  have pos := Nat.zero_lt_of_lt within
  have split : (x * C + y) * (C - 1) = C * (x * (C - 1)) + y * (C - 1) := by ring
  rw [split, Nat.mul_add_div pos]
  unfold sourcePosition
  cases y with
  | zero => simp
  | succ y =>
    have rem : (y + 1) * (C - 1) = C * y + (C - (y + 1)) := by
      have distribute := mul_prev_add_self y C pos
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm C y]
      omega
    rw [rem, Nat.mul_add_div pos, Nat.div_eq_of_lt (by omega : C - (y + 1) < C)]
    simp

theorem marked_rank_iff {C x y : ℕ} (within : x < C) (positive : 0 < y) (limit : y < C) :
    tickRank C x y % C = 0 ↔ y = x + 1 := by
  have cancel : tickRank C x y + (x + 1) = x * C + y := by
    have distribute := mul_prev_add_self x C (Nat.zero_lt_of_lt limit)
    unfold tickRank
    omega
  constructor
  · intro h
    have equal := congrArg (· % C) cancel
    rw [Nat.add_mod (tickRank C x y), h, Nat.zero_add, Nat.mod_mod,
      Nat.mul_comm x C, Nat.mul_add_mod, Nat.mod_eq_of_lt limit] at equal
    have bounded : x + 1 ≤ C := by omega
    rcases lt_or_eq_of_le bounded with lt | eq
    · rwa [Nat.mod_eq_of_lt lt, eq_comm] at equal
    · rw [eq, Nat.mod_self] at equal
      omega
  · intro h
    subst y
    have rank : tickRank C x (x + 1) = x * C := by omega
    rw [rank]
    simp

def actionAt (C x y : ℕ) : Action :=
  if y = 0 then .stall
  else if tickRank C x y % C = 0 then .tickMark
  else .tickPlain

def blockWord (C x : ℕ) : List Action :=
  List.ofFn (fun y : Fin C => actionAt C x y.val)

def jointWord (C : ℕ) : List Action :=
  (List.range C).flatMap (blockWord C)

/-- Every block except the last first stalls, then executes x plain ticks
before the marked tick. -/
theorem block_normal_form {C x : ℕ} (fits : x + 1 < C) :
    blockWord C x =
      .stall :: (List.replicate x .tickPlain ++ .tickMark :: List.replicate (C - x - 2) .tickPlain) := by
  apply List.ext_getElem
  · simp only [blockWord, List.length_ofFn, List.length_cons, List.length_append, List.length_replicate]
    omega
  · intro n hleft hright
    have limit : n < C := by simpa only [blockWord, List.length_ofFn] using hleft
    simp only [blockWord, List.getElem_ofFn]
    cases n with
    | zero => simp [actionAt]
    | succ n =>
      simp only [List.getElem_cons_succ]
      have mark := marked_rank_iff (C := C) (x := x) (y := n + 1) (by omega) (by omega) limit
      simp only [actionAt, Nat.succ_ne_zero, if_false, mark]
      by_cases lt : n < x
      · rw [List.getElem_append_left (by simpa using lt), List.getElem_replicate]
        simp [show n ≠ x by omega]
      · have le : (List.replicate x Action.tickPlain).length ≤ n := by
          simpa using Nat.le_of_not_gt lt
        simp only [List.getElem_append_right le, List.length_replicate]
        by_cases same : n = x
        · simp [same]
        · have after : x < n := by omega
          have available : n - x - 1 < C - x - 2 := by omega
          have diff : n - x = (n - x - 1) + 1 := by omega
          have readPlain :
              (.tickMark :: List.replicate (C - x - 2) Action.tickPlain)[n-x]? =
                some .tickPlain := by
            rw [diff, List.getElem?_cons_succ, List.getElem?_replicate_of_lt available]
          have place :
              n-x < (.tickMark :: List.replicate (C - x - 2) Action.tickPlain).length := by
            simp only [List.length_cons, List.length_replicate]
            omega
          rw [List.getElem?_eq_getElem place, Option.some.injEq] at readPlain
          simpa [same] using readPlain.symm

private theorem positions_join {A : Type} (mark : A → Bool) (l r : List A) :
    markedPositions mark (l ++ r) = markedPositions mark l ++
      (markedPositions mark r).map (fun j => j + l.length) := by
  induction l with
  | nil => simp [markedPositions]
  | cons a tail ih =>
    simp only [List.cons_append, markedPositions, ih, List.map_append, List.map_map,
      List.length_cons, List.append_assoc]
    congr 2

private theorem plain_has_no_landmarks (n : ℕ) :
    markedPositions landmark (List.replicate n .tickPlain) = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, markedPositions, landmark, ih]

private theorem block_positions {C x : ℕ} (fits : x + 1 < C) :
    markedPositions landmark (blockWord C x) = [0, x + 1] := by
  rw [block_normal_form fits]
  simp only [markedPositions, landmark, if_true, positions_join, plain_has_no_landmarks,
    List.nil_append, List.length_replicate, List.map_cons, List.map_nil, Nat.zero_add,
    List.cons_append, Nat.succ_eq_add_one, List.append_nil]

private theorem gap_prepend {k : ℕ} {xs : List ℕ} (h : k ∈ gaps xs) (pre : List ℕ) :
    k ∈ gaps (pre ++ xs) := by
  induction pre with
  | nil => exact h
  | cons a l ih =>
    cases hlist : l ++ xs with
    | nil => simp [hlist, gaps] at ih
    | cons b rest =>
      simpa only [List.cons_append, hlist, gaps] using
        (List.mem_cons_of_mem (b - a) (by simpa only [hlist] using ih) :
          k ∈ (b - a) :: gaps (b :: rest))

private theorem factor_gap {A : Type} (mark : A → Bool)
    (pre factor post : List A) {a b : ℕ}
    (locations : markedPositions mark factor = [a, b]) :
    b - a ∈ gaps (markedPositions mark (pre ++ factor ++ post)) := by
  rw [List.append_assoc, positions_join, positions_join, locations]
  apply gap_prepend
  simp only [List.cons_append, List.nil_append, List.map_cons, gaps]
  have equal : b - a = b + pre.length - (a + pre.length) := by omega
  rw [equal]
  exact List.mem_cons_self

/-- All the separations from 1 to C−1 occur, even though the timing and
ordinal-letter inputs separately have small perfectly dyadic grammars. -/
theorem merge_has_distinct_gaps {C d : ℕ} (positive : 0 < d) (within : d < C) :
    d ∈ gaps (markedPositions landmark (jointWord C)) := by
  let x := d - 1
  have next : x + 1 = d := by omega
  have hx : x < C := by omega
  obtain ⟨pre, post, atBlock⟩ := List.append_of_mem (List.mem_range.mpr hx)
  rw [jointWord, atBlock, List.flatMap_append, List.flatMap_cons, ← List.append_assoc, ← next]
  simpa only [Nat.sub_zero] using
    factor_gap landmark (pre.flatMap (blockWord C)) (blockWord C x)
      (post.flatMap (blockWord C)) (block_positions (by omega : x + 1 < C))

theorem merged_ordinary_slp_lower (C g : ℕ)
    (expand : Fin g → List Action) (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i)) (root : Fin g)
    (correct : expand root = jointWord C) :
    C - 1 ≤ g := by
  have all := distinct_marked_gaps_le_rule_count landmark g expand leftChild rightChild
    rules root (Finset.Ico 1 C) (fun k hk => by
      rw [correct]
      exact merge_has_distinct_gaps (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)
  simpa only [Nat.card_Ico] using all

end PvsNP.AsynchronousMarkedMerge

theorem solution (C g : ℕ) (expand : Fin g → List (Fin 3))
    (leftChild rightChild : Fin g → Fin g)
    (rules : ∀ i, (expand i).length ≤ 1 ∨
      (leftChild i).val < i.val ∧ (rightChild i).val < i.val ∧
        expand i = expand (leftChild i) ++ expand (rightChild i)) (root : Fin g)
    (correct : expand root = (List.range C).flatMap (fun x =>
      List.ofFn (fun y : Fin C =>
        if y.val = 0 then 0
        else if (x * (C - 1) + y.val - 1) % C = 0 then 2 else 1))) :
    C - 1 ≤ g := by
  let decode : Fin 3 → PvsNP.AsynchronousMarkedMerge.Action := fun n =>
    if n = 0 then .stall else if n = 2 then .tickMark else .tickPlain
  refine PvsNP.AsynchronousMarkedMerge.merged_ordinary_slp_lower C g
    (fun i => (expand i).map decode) leftChild rightChild ?_ root ?_
  · intro i
    rcases rules i with h | ⟨l, r, h⟩
    · exact Or.inl (by simpa using h)
    · exact Or.inr ⟨l, r, by rw [h, List.map_append]⟩
  · simp only [correct, List.map_flatMap, PvsNP.AsynchronousMarkedMerge.jointWord]
    congr 1
    funext x
    rw [PvsNP.AsynchronousMarkedMerge.blockWord, List.map_ofFn]
    congr 1
    funext y
    change decode (if y.val = 0 then 0
      else if (x * (C - 1) + y.val - 1) % C = 0 then 2 else 1) =
      (if y.val = 0 then .stall
      else if (x * (C - 1) + y.val - 1) % C = 0 then .tickMark else .tickPlain)
    split_ifs <;> decide
