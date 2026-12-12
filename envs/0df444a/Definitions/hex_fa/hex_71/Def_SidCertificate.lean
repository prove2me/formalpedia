-- Prove2me | Definitions.hex_fa.hex_71.Def_SidCertificate
-- name    : SidCertificate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T16:05:39.191535+00:00
-- url     : https://prove2.me/theorems/fa71ba94-9507-53ca-a4ab-e74a9b4f4f62
-- title:
--   Sidorenko residual module Certificate
-- statement:
--   Module `Certificate` of the Sidorenko residual certificate (35-vertex example, rank budget and ordering), published as supporting definitions for the placed-residual theorems. Source mvp593/math sidorenko, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math sidorenko/Sidorenko/Certificate.lean (Apache-2.0).

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Definitions.hex_27.hex_9c.Def_SidGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sidorenko

/-- Use the same pair order for the certificate and for placing vectors. -/
abbrev searchOrder : List Pair := allowed

theorem searchOrder_perm : searchOrder.Perm allowed := List.Perm.refl _

def value (e : Pair) : Nat := 2 * degree e.1 + 2 * degree e.2 - 2

def bestValue (edgeValue : Pair → Nat) : List Pair → Nat
  | [] => 0
  | e :: es => max (edgeValue e) (bestValue edgeValue es)

abbrev Loads := Point → Nat

def bump (load : Loads) (e : Pair) (m : Nat) : Loads :=
  fun a => load a + if touches a e then m else 0

/-- Increase in the v6 objective when inserting `m` double-defect vectors:
linear score minus the increments of the two vertex binomials and the pair penalty.
For m = 2 the three triangular terms are all 1; otherwise they are 0. -/
def gain (edgeValue : Pair → Nat) (load : Loads) (e : Pair) (m : Nat) : Int :=
  (m : Int) * edgeValue e - m * (load e.1 + load e.2 : Nat) - (if m = 2 then 3 else 0)

inductive Profile : List Pair → List Nat → Prop
  | nil : Profile [] []
  | cons {e es m ms} : m ≤ 2 → Profile es ms → Profile (e :: es) (m :: ms)

def score (edgeValue : Pair → Nat) (load : Loads) : List Pair → List Nat → Int
  | e :: es, m :: ms => gain edgeValue load e m + score edgeValue (bump load e m) es ms
  | _, _ => 0

theorem gain_le (edgeValue : Pair → Nat) (load : Loads) (e : Pair) (m : Nat) :
    gain edgeValue load e m ≤ (m : Int) * edgeValue e := by
  unfold gain
  have h : (0 : Int) ≤ m * (load e.1 + load e.2 : Nat) := by positivity
  split <;> omega

theorem gain_le_pair_penalty (load : Loads) (e : Pair) (m : Nat) :
    gain value load e m ≤ (m : Int) * value e - (if m = 2 then 3 else 0) := by
  unfold gain
  have h : (0 : Int) ≤ m * (load e.1 + load e.2 : Nat) := by positivity
  split <;> omega

def profileGross (edgeValue : Pair → Nat) : List Pair → List Nat → Int
  | e :: es, m :: ms => (m : Int) * edgeValue e + profileGross edgeValue es ms
  | _, _ => 0

def doubleMultiplicityCount (ms : List Nat) : Nat :=
  ms.countP (fun m => m == 2)

def profileEndpointLoadPenalty : Loads → List Pair → List Nat → Nat
  | _, [], _ => 0
  | _, _, [] => 0
  | load, e :: es, m :: ms =>
      m * (load e.1 + load e.2) +
        profileEndpointLoadPenalty (bump load e m) es ms

def profileOverlap (e f : Pair) : Nat :=
  (if touches f.1 e then 1 else 0) + (if touches f.2 e then 1 else 0)

theorem profileOverlap_symm {e f : Pair} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) :
    profileOverlap e f = profileOverlap f e := by
  by_cases h11 : e.1 = f.1 <;> by_cases h12 : e.1 = f.2 <;>
    by_cases h21 : e.2 = f.1 <;> by_cases h22 : e.2 = f.2 <;>
    simp_all [profileOverlap, touches, h11, h12, h21, h22, beq_iff_eq, he, hf] <;> aesop

def profileInitialInteraction : Loads → List Pair → List Nat → Nat
  | _, [], _ => 0
  | _, _, [] => 0
  | load, e :: es, m :: ms =>
      m * (load e.1 + load e.2) + profileInitialInteraction load es ms

def profilePairRow (x : Pair × Nat) (xs : List (Pair × Nat)) : Nat :=
  (xs.map fun y => x.2 * y.2 * profileOverlap x.1 y.1).sum

def profilePairPenalty : List (Pair × Nat) → Nat
  | [] => 0
  | x :: xs => profilePairRow x xs + profilePairPenalty xs

theorem profilePairRow_perm (x : Pair × Nat) {xs ys : List (Pair × Nat)}
    (h : List.Perm xs ys) : profilePairRow x xs = profilePairRow x ys := by
  unfold profilePairRow
  exact (h.map fun y => x.2 * y.2 * profileOverlap x.1 y.1).sum_nat

theorem profilePairPenalty_perm {xs ys : List (Pair × Nat)} (h : List.Perm xs ys)
    (hs : ∀ x ∈ xs, x.1.1 ≠ x.1.2) : profilePairPenalty xs = profilePairPenalty ys := by
  induction h with
  | nil => rfl
  | cons x h ih =>
      simp only [profilePairPenalty]
      rw [profilePairRow_perm x h]
      congr 1
      apply ih
      intro z hz
      exact hs z (by simp [hz])
  | swap x y rest =>
      have hx : x.1.1 ≠ x.1.2 := hs x (by simp)
      have hy : y.1.1 ≠ y.1.2 := hs y (by simp)
      simp [profilePairPenalty, profilePairRow, profileOverlap_symm hx hy]
      ring
  | trans h₁ h₂ ih₁ ih₂ =>
      exact (ih₁ hs).trans (ih₂ (fun z hz => hs z (h₁.mem_iff.mpr hz)))

theorem profileInitialInteraction_add (load₁ load₂ : Loads)
    (es : List Pair) (ms : List Nat) :
    profileInitialInteraction (fun a => load₁ a + load₂ a) es ms =
      profileInitialInteraction load₁ es ms + profileInitialInteraction load₂ es ms := by
  induction es generalizing ms with
  | nil => cases ms <;> simp [profileInitialInteraction]
  | cons e es ih =>
    cases ms with
    | nil => simp [profileInitialInteraction]
    | cons m ms =>
      simp only [profileInitialInteraction]
      rw [ih]
      ring

theorem profileInitialInteraction_bump (load : Loads) (e : Pair) (m : Nat)
    (es : List Pair) (ms : List Nat) :
    profileInitialInteraction (bump load e m) es ms =
      profileInitialInteraction load es ms +
        profileInitialInteraction (bump (fun _ => 0) e m) es ms := by
  have hfun : bump load e m =
      fun a => load a + bump (fun _ => 0) e m a := by
    funext a
    simp [bump]
  rw [hfun, profileInitialInteraction_add]

theorem profileEndpointLoadPenalty_eq_zero_add_initial
    (load : Loads) (es : List Pair) (ms : List Nat) :
    profileEndpointLoadPenalty load es ms =
      profileEndpointLoadPenalty (fun _ => 0) es ms +
        profileInitialInteraction load es ms := by
  induction es generalizing ms load with
  | nil => cases ms <;> simp [profileEndpointLoadPenalty, profileInitialInteraction]
  | cons e es ih =>
    cases ms with
    | nil => simp [profileEndpointLoadPenalty, profileInitialInteraction]
    | cons m ms =>
      simp only [profileEndpointLoadPenalty, profileInitialInteraction, zero_add]
      rw [ih (ms := ms) (load := bump load e m)]
      rw [ih (ms := ms) (load := bump (fun _ => 0) e m)]
      rw [profileInitialInteraction_bump]
      omega

theorem profileInitialInteraction_bump_eq_pairRow (e : Pair) (m : Nat)
    (es : List Pair) (count : Pair → Nat) :
    profileInitialInteraction (bump (fun _ => 0) e m) es (es.map count) =
      (es.map fun f => m * count f * profileOverlap e f).sum := by
  induction es with
  | nil => simp [profileInitialInteraction]
  | cons f es ih =>
      simp only [List.map_cons, profileInitialInteraction]
      rw [ih]
      by_cases h1 : touches f.1 e <;> by_cases h2 : touches f.2 e <;>
        simp [bump, profileOverlap, h1, h2] <;> ring

theorem profileEndpointLoadPenalty_zero_eq_pairPenalty
    (es : List Pair) (count : Pair → Nat) :
    profileEndpointLoadPenalty (fun _ => 0) es (es.map count) =
      profilePairPenalty (es.map fun e => (e, count e)) := by
  induction es with
  | nil => simp [profileEndpointLoadPenalty, profilePairPenalty]
  | cons e es ih =>
      simp only [List.map_cons, profileEndpointLoadPenalty, Nat.zero_add, Nat.mul_zero]
      have hdecomp := profileEndpointLoadPenalty_eq_zero_add_initial
        (bump (fun _ => 0) e (count e)) es (es.map count)
      rw [hdecomp, ih, profileInitialInteraction_bump_eq_pairRow]
      have hrow : profilePairRow (e, count e)
          (es.map fun f => (f, count f)) =
          (es.map fun f => count e * count f * profileOverlap e f).sum := by
        unfold profilePairRow
        rw [List.map_map]
        congr 1
      simp only [profilePairPenalty]
      rw [hrow]
      omega

theorem profileEndpointLoadPenalty_searchOrder_eq_reverse_allowed
    (count : Pair → Nat) :
    profileEndpointLoadPenalty (fun _ => 0) searchOrder (searchOrder.map count) =
      profileEndpointLoadPenalty (fun _ => 0) allowed.reverse
        (allowed.reverse.map count) := by
  rw [profileEndpointLoadPenalty_zero_eq_pairPenalty,
    profileEndpointLoadPenalty_zero_eq_pairPenalty]
  apply profilePairPenalty_perm
    ((searchOrder_perm.trans (List.reverse_perm allowed).symm).map
      (fun e => (e, count e)))
  intro x hx
  rcases List.mem_map.mp hx with ⟨edge, hedge, rfl⟩
  change edge.1 ≠ edge.2
  exact Fin.ne_of_lt (allowed_member_sorted edge (searchOrder_perm.mem_iff.mp hedge))

theorem score_eq_profileGross_sub_load_and_pair_penalty
    (edgeValue : Pair → Nat)
    {es : List Pair} {ms : List Nat} (h : Profile es ms) (load : Loads) :
    score edgeValue load es ms = profileGross edgeValue es ms -
      (profileEndpointLoadPenalty load es ms : Int) -
      3 * (doubleMultiplicityCount ms : Int) := by
  induction h generalizing load with
  | nil => simp [score, profileGross, profileEndpointLoadPenalty, doubleMultiplicityCount]
  | @cons e es m ms hm hp ih =>
    simp only [score, profileGross, profileEndpointLoadPenalty,
      doubleMultiplicityCount, List.countP_cons]
    rw [ih]
    by_cases hm2 : m = 2
    · subst m
      simp [gain, doubleMultiplicityCount]
      omega
    · have hbool : (m == 2) = false := by
        cases h : (m == 2) with
        | false => rfl
        | true => exact False.elim (hm2 (beq_iff_eq.mp h))
      simp [gain, doubleMultiplicityCount, hbool]
      omega

theorem score_le_profileGross_pairPenalty {es : List Pair} {ms : List Nat}
    (h : Profile es ms) (load : Loads) :
    score value load es ms ≤ profileGross value es ms - 3 * (doubleMultiplicityCount ms : Int) := by
  induction h generalizing load with
  | nil => simp [score, profileGross, doubleMultiplicityCount]
  | @cons e es m ms hm hp ih =>
    have hg := gain_le_pair_penalty load e m
    have ht := ih (bump load e m)
    simp [doubleMultiplicityCount] at ht
    by_cases hm2 : m = 2
    · subst m
      simp [score, profileGross, doubleMultiplicityCount, List.countP_cons]
      omega
    · have hbeq : (m == 2) = false := by
        cases h : (m == 2) with
        | false => rfl
        | true => exact False.elim (hm2 (beq_iff_eq.mp h))
      simp [score, profileGross, doubleMultiplicityCount,
        List.countP_cons, hbeq]
      omega

/-- A bound on every completion of the subtree, before testing any descendants. -/
theorem score_le (edgeValue : Pair → Nat) {es : List Pair} {ms : List Nat}
    (h : Profile es ms) (load : Loads) :
    score edgeValue load es ms ≤ (ms.sum : Int) * bestValue edgeValue es := by
  induction h generalizing load with
  | nil => simp [score]
  | @cons e es m ms hm hp ih =>
    let cap := max (edgeValue e) (bestValue edgeValue es)
    have he : (edgeValue e : Int) ≤ cap := by exact_mod_cast le_max_left ..
    have hes : (bestValue edgeValue es : Int) ≤ cap := by exact_mod_cast le_max_right ..
    have h₁ := (gain_le edgeValue load e m).trans
      (Int.mul_le_mul_of_nonneg_left he (by omega))
    have h₂ := (ih (bump load e m)).trans
      (Int.mul_le_mul_of_nonneg_left hes (by omega))
    change _ ≤ (m : Int) * cap at h₁
    change _ ≤ (ms.sum : Int) * cap at h₂
    change _ ≤ ((List.sum (m :: ms) : Nat) : Int) * (cap : Int)
    simp only [score, bestValue, List.sum_cons, Nat.cast_add, add_mul]
    omega

/-- All feasible completions satisfy the same remaining budget. Both score and
budget are in doubled units, so this is an exact rational certificate. -/
def check (edgeValue : Pair → Nat) : List Pair → Loads → Nat → Int → Bool
  | [], _, n, budget => n != 0 || decide (0 ≤ budget)
  | e :: es, load, n, budget =>
    if 2 * (n : Int) * bestValue edgeValue (e :: es) ≤ budget then true
    else ([0,1,2] : List Nat).all fun m => m > n ||
        check edgeValue es (bump load e m) (n - m) (budget - 2 * gain edgeValue load e m)

theorem check_sound (edgeValue : Pair → Nat) {es : List Pair} {ms : List Nat} (h : Profile es ms)
    (load : Loads) (budget : Int) (hc : check edgeValue es load ms.sum budget = true) :
    2 * score edgeValue load es ms ≤ budget := by
  induction h generalizing load budget with
  | nil => simpa [check, score] using hc
  | @cons e es m ms hm hp ih =>
    simp only [check] at hc
    split at hc
    next hb =>
      have hs := score_le edgeValue (Profile.cons (e := e) hm hp) load
      rw [mul_assoc] at hb
      omega
    next hb =>
      have hm' : m ∈ ([0,1,2] : List Nat) := by
        have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hc' := List.all_eq_true.mp hc m hm'
      simp at hc'
      have := ih (bump load e m) (budget - 2 * gain edgeValue load e m) hc'
      simp only [score]
      omega

def budget (n : Nat) : Int := 131 * n + 56 - 2 * (n : Int) * (56 - (n : Int))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate : ((List.range 9).all fun n =>
    check value searchOrder (fun _ => 0) (n + 1) (budget (n + 1))) = true := by decide

/-- R ≤ (131/4) d when d = 2n. No partition restriction on the 28 pairs. -/
theorem double_stratum {ms : List Nat} (h : Profile searchOrder ms) (hn : 0 < ms.sum) :
    2 * (-28 + score value (fun _ => 0) searchOrder ms + (ms.sum : Int) * (56 - (ms.sum : Int)))
      ≤ 131 * ms.sum := by
  let n := ms.sum
  change 2 * (-28 + _ + (n : Int) * (56 - (n : Int))) ≤ 131 * n
  by_cases hs : n ≤ 9
  · have hmem : n - 1 ∈ List.range 9 := List.mem_range.mpr (by omega)
    have hcheck := List.all_eq_true.mp certificate (n - 1) hmem
    have heq : n - 1 + 1 = n := by omega
    rw [heq] at hcheck
    have hbudget := check_sound value h (fun _ => 0) (budget n) hcheck
    unfold budget at hbudget
    rw [mul_assoc] at hbudget
    omega
  · have hbest : bestValue value searchOrder = 22 := by decide
    have hscore := score_le value h (fun _ => 0)
    rw [hbest] at hscore
    change _ ≤ (n : Int) * 22 at hscore
    have hnonneg : 0 ≤ ((n : Int) - 10) * (2 * (n : Int) - 5) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hscore, hnonneg]

/-- The relaxation has a witness at exactly 131/4, with multiplicities
1 on (1,3), 2 on (1,9), and 1 on (3,11). -/
theorem double_stratum_witness : ∃ ms, Profile searchOrder ms ∧ ms.sum = 4 ∧
    2 * (-28 + score value (fun _ => 0) searchOrder ms + (ms.sum : Int) * (56 - (ms.sum : Int))) =
      131 * ms.sum := by
  let ms := [1,2,1] ++ List.replicate 25 0
  refine ⟨ms, ?_, by decide, by decide⟩
  repeat' first | apply Profile.cons; decide | exact Profile.nil

theorem score_of_sum_zero (edgeValue : Pair → Nat) {es : List Pair} {ms : List Nat}
    (h : Profile es ms) (hn : ms.sum = 0) (load : Loads) : score edgeValue load es ms = 0 := by
  induction h generalizing load with
  | nil => rfl
  | @cons e es m ms hm h ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at hn
    obtain ⟨rfl, hzero⟩ := hn
    simp [score, gain, ih hzero]

/-- Arithmetic composition after the sequential-count bridge. The hypothesis
`hR` is the estimate that must be proved from the type sequence, not an axiom. -/
theorem mixed_arithmetic {ms : List Nat} (h : Profile searchOrder ms)
    (m n₁ : Nat) (hm : m ≤ 28) (R : Int)
    (hR : R ≤ -(m : Int) + score value (fun _ => 0) searchOrder ms +
      (ms.sum : Int) * (2 * (m : Int) - (n₁ : Int) - (ms.sum : Int)) + 23 * n₁) :
    R ≤ 33 * ((n₁ : Int) + 2 * (ms.sum : Int)) := by
  by_cases hzero : ms.sum = 0
  · rw [score_of_sum_zero value h hzero, hzero] at hR
    simp at hR
    omega
  · have hd := double_stratum h (by omega)
    have hp : 0 ≤ (28 - (m : Int)) * (2 * (ms.sum : Int) - 1) :=
      mul_nonneg (by omega) (by omega)
    have hq : 0 ≤ (ms.sum : Int) * (n₁ : Int) := by positivity
    nlinarith only [hd, hp, hq, hR, Int.natCast_nonneg n₁, Int.natCast_nonneg ms.sum]

theorem exponent_transfer (D d R : Int) (hD : 33 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 33 * d) : -D * d + R ≤ -D + 33 := by
  have h : 0 ≤ (D - 33) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

/-- The maximum number of slots on pairs placed before this pair. -/
def precedingSlots (e : Pair) : Nat := 2 * allowed.idxOf e

private def singlePositionalValue (a b : Point) (e : Pair) : Nat :=
  2 * degree a - 1 + min (2 * degree b - 1) (precedingSlots e + 1)

private theorem single_positional_caps : (allowed.all fun e =>
    singlePositionalValue e.1 e.2 e ≤ 18 && singlePositionalValue e.2 e.1 e ≤ 18) = true :=
  by decide

theorem single_positional_caps_of_mem {e : Pair} (he : e ∈ allowed) :
    2 * degree e.1 - 1 + min (2 * degree e.2 - 1) (precedingSlots e + 1) ≤ 18 ∧
    2 * degree e.2 - 1 + min (2 * degree e.1 - 1) (precedingSlots e + 1) ≤ 18 := by
  have h := List.all_eq_true.mp single_positional_caps e he
  rw [Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1, of_decide_eq_true h.2⟩

/-- Combine the charge bound from the reverse count, which uses `q`
nondefective slots, with the rank cap from the placement order. -/
def positionalValue (q : Nat) (e : Pair) : Nat :=
  min (value e) (value e + precedingSlots e - q)

theorem le_positionalValue_add (usePosition : Bool) (q : Nat) (e : Pair) (charge own : Nat)
    (hcharge : charge ≤ value e + q + own)
    (hposition : charge ≤ value e + precedingSlots e + own) :
    charge ≤ (if usePosition then positionalValue q else value) e + q + own := by
  cases usePosition
  · exact hcharge
  change charge ≤ positionalValue q e + q + own
  unfold positionalValue
  omega

private def positionalBudget (q n : Nat) : Int :=
  min (112 * (n : Int) - 2) (116 * (n : Int) - 18) - 2 * (q : Int) * (n : Int) +
    2 * (((q + n + 1) / 2 : Nat) : Int)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem positional_certificate : ((List.range 13).all fun i =>
    let q := 43 + i
    (List.range (56 - q)).all fun j =>
      check (positionalValue q) searchOrder (fun _ => 0) (j + 1)
        (positionalBudget q (j + 1))) = true := by decide

private theorem positional_small_q : ((List.range 43).all fun q =>
    q + bestValue (positionalValue q) searchOrder ≤ 56) = true := by decide

theorem positional_arithmetic {ms : List Nat} (h : Profile searchOrder ms)
    (m n₁ q : Nat) (hm : m ≤ 28) (hq : q + n₁ + ms.sum = 2 * m) (R : Int)
    (hR : R ≤ -(m : Int) + score (positionalValue q) (fun _ => 0)
        searchOrder ms + (ms.sum : Int) * q + 18 * n₁) :
    let d := (n₁ : Int) + 2 * (ms.sum : Int)
    2 * R ≤ 56 * d ∧ (1 ≤ d → R ≤ 28 * d - 1 ∧ R ≤ 29 * d - 9) := by
  let n := ms.sum
  by_cases hz : n = 0
  · rw [score_of_sum_zero (positionalValue q) h hz] at hR
    rw [show ms.sum = 0 from hz] at hR ⊢
    constructor <;> omega
  have hn0 : (0 : Int) ≤ n := by omega
  have hm0 : (0 : Int) ≤ m := by omega
  have hsingle : (0 : Int) ≤ n₁ := by omega
  let d := (n₁ : Int) + 2 * (n : Int)
  change 2 * R ≤ 56 * d ∧ (1 ≤ d → R ≤ 28 * d - 1 ∧ R ≤ 29 * d - 9)
  change R ≤ -(m : Int) + _ + (n : Int) * q + 18 * n₁ at hR
  by_cases hlo : q < 43
  · have hscore := score_le (positionalValue q) h (fun _ => 0)
    let v := bestValue (positionalValue q) searchOrder
    change _ ≤ (n : Int) * (v : Int) at hscore
    have hb := List.all_eq_true.mp positional_small_q q (List.mem_range.mpr hlo)
    have hcap : q + v ≤ 56 := of_decide_eq_true hb
    have hmul : (n : Int) * ((q : Int) + v) ≤ n * (56 : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hn0
    have hm1 : (1 : Int) ≤ m := by omega
    constructor
    · dsimp [d]
      linarith
    · intro _
      dsimp [d]
      constructor
      · linarith
      by_cases hqsmall : q < 13
      · have hcapValue : ∀ es, bestValue (positionalValue q) es ≤ bestValue value es := by
          intro es
          induction es with
          | nil => simp [bestValue]
          | cons e es ih =>
            exact max_le_max (min_le_left ..) ih
        have hv : v ≤ 22 := (hcapValue searchOrder).trans (by decide)
        have hstrong : (n : Int) * ((q : Int) + v) ≤ n * (34 : Int) :=
          mul_le_mul_of_nonneg_left (by omega) hn0
        have hn1 : (1 : Int) ≤ n := by omega
        linarith
      · have hm7 : (7 : Int) ≤ m := by omega
        have hn1 : (1 : Int) ≤ n := by omega
        linarith
  · have hi : q - 43 ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hqcheck := List.all_eq_true.mp positional_certificate (q - 43) hi
    rw [show 43 + (q - 43) = q by omega] at hqcheck
    have hj : n - 1 ∈ List.range (56 - q) := List.mem_range.mpr (by omega)
    have hcheck := List.all_eq_true.mp hqcheck (n - 1) hj
    rw [show n - 1 + 1 = n by omega] at hcheck
    have hbudget := check_sound (positionalValue q) h (fun _ => 0)
      (positionalBudget q n) hcheck
    have hactive : (((q + n + 1) / 2 : Nat) : Int) ≤ m := by omega
    unfold positionalBudget at hbudget
    have hratio : min (112 * (n : Int) - 2) (116 * (n : Int) - 18) ≤ 112 * (n : Int) - 2 :=
      min_le_left ..
    have hoffset : min (112 * (n : Int) - 2) (116 * (n : Int) - 18) ≤ 116 * (n : Int) - 18 :=
      min_le_right ..
    dsimp [d]
    constructor
    · nlinarith only [hR, hbudget, hactive, hsingle, hratio]
    · intro _
      constructor
      · nlinarith only [hR, hbudget, hactive, hsingle, hratio]
      · nlinarith only [hR, hbudget, hactive, hsingle, hoffset]

theorem profile_arithmetic (usePosition : Bool) {ms : List Nat} (h : Profile searchOrder ms)
    (m n₁ q : Nat) (hm : m ≤ 28) (hq : q + n₁ + ms.sum = 2 * m) (R : Int)
    (hR : R ≤ -(m : Int) + score (if usePosition then positionalValue q else value)
        (fun _ => 0) searchOrder ms + (ms.sum : Int) * q + 18 * n₁) :
    let d := (n₁ : Int) + 2 * (ms.sum : Int)
    2 * R ≤ (if usePosition then 56 else 66) * d ∧
      (usePosition = true → 1 ≤ d → R ≤ 28 * d - 1 ∧ R ≤ 29 * d - 9) := by
  cases usePosition
  · have hqInt : (q : Int) = 2 * (m : Int) - (n₁ : Int) - (ms.sum : Int) := by omega
    rw [hqInt] at hR
    have hR' : R ≤ -(m : Int) + score value (fun _ => 0) searchOrder ms +
        (ms.sum : Int) * (2 * (m : Int) - (n₁ : Int) - (ms.sum : Int)) + 23 * n₁ := by
      change R ≤ -(m : Int) + score value (fun _ => 0) searchOrder ms + _ + 18 * n₁ at hR
      omega
    have hold := mixed_arithmetic h m n₁ hm R hR'
    refine ⟨?_, fun hfalse => Bool.noConfusion hfalse⟩
    change 2 * R ≤ 66 * ((n₁ : Int) + 2 * (ms.sum : Int))
    omega
  · have hh := positional_arithmetic h m n₁ q hm hq R hR
    exact ⟨hh.1, fun _ => hh.2⟩

/-- Budget for the offset bound `R ≤ 30d - 13`: the budget is chosen so that
`2R ≤ -2m + B + 2nq + 36n₁ ≤ 60d - 26` whenever `⌈(q+n)/2⌉ ≤ m` and
`q + n₁ + n = 2m`. -/
private def positionalBudget30 (q n : Nat) : Int :=
  -26 + 96 * (n : Int) + 50 * (((q + n + 1) / 2 : Nat) : Int) - 24 * (q : Int) -
    2 * (q : Int) * (n : Int)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem positional_certificate30 : ((List.range 13).all fun i =>
    let q := 43 + i
    (List.range (56 - q)).all fun j =>
      check (positionalValue q) searchOrder (fun _ => 0) (j + 1)
        (positionalBudget30 q (j + 1))) = true := by decide

private theorem positional_small_q30 : ((List.range 43).all fun q =>
    (List.range 57).all fun n =>
      n == 0 || 56 < q + n ||
        n * (bestValue (positionalValue q) searchOrder + q) + 12 * q + 13 ≤
          25 * ((q + n + 1) / 2) + 48 * n) = true := by decide

/-- Offset refinement of `positional_arithmetic`: `R ≤ 30d - 13` for positive
defect. The single-defect stratum needs `13 ≤ 12n₁ + m`, and the small-`q`
stratum uses `positional_small_q30` at the smallest feasible `m`. -/
theorem positional_arithmetic30 {ms : List Nat} (h : Profile searchOrder ms)
    (m n₁ q : Nat) (hm : m ≤ 28) (hq : q + n₁ + ms.sum = 2 * m) (R : Int)
    (hR : R ≤ -(m : Int) + score (positionalValue q) (fun _ => 0)
        searchOrder ms + (ms.sum : Int) * q + 18 * n₁) :
    let d := (n₁ : Int) + 2 * (ms.sum : Int)
    1 ≤ d → R ≤ 30 * d - 13 := by
  let n := ms.sum
  show 1 ≤ (n₁ : Int) + 2 * (n : Int) → R ≤ 30 * ((n₁ : Int) + 2 * (n : Int)) - 13
  intro hd
  by_cases hz : n = 0
  · rw [score_of_sum_zero (positionalValue q) h hz] at hR
    rw [show ms.sum = 0 from hz] at hR
    have hm1 : 1 ≤ m := by omega
    have hn₁ : 1 ≤ n₁ := by omega
    omega
  have hn1 : (0 : Int) ≤ n := by omega
  have hn0 : 1 ≤ n := by omega
  change R ≤ 30 * ((n₁ : Int) + 2 * (n : Int)) - 13
  change R ≤ -(m : Int) + _ + (n : Int) * q + 18 * n₁ at hR
  by_cases hlo : q < 43
  · have hscore := score_le (positionalValue q) h (fun _ => 0)
    let v := bestValue (positionalValue q) searchOrder
    change _ ≤ (n : Int) * (v : Int) at hscore
    have hqmem : q ∈ List.range 43 := List.mem_range.mpr hlo
    have hfact := List.all_eq_true.mp positional_small_q30 q hqmem
    have hnmem : n ∈ List.range 57 := List.mem_range.mpr (by omega)
    have hfn := List.all_eq_true.mp hfact n hnmem
    have hle : q + n ≤ 56 := by omega
    have hfn' : n * (v + q) + 12 * q + 13 ≤ 25 * ((q + n + 1) / 2) + 48 * n := by
      have h1 : (n == 0) = false := by simp [show n ≠ 0 by omega]
      have h2 : decide (56 < q + n) = false := by simp [hle]
      simp [h1, h2] at hfn
      exact hfn
    have hceil : ((q + n + 1) / 2 : Nat) ≤ m := by omega
    have hqInt : (q : Int) + n₁ + n = 2 * m := by exact_mod_cast hq
    have hv : (0 : Int) ≤ v := by omega
    have hcast : ((n * (v + q) + 12 * q + 13 : Nat) : Int) ≤
        ((25 * ((q + n + 1) / 2) + 48 * n : Nat) : Int) := by exact_mod_cast hfn'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    linarith
  · have hi : q - 43 ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hqcheck := List.all_eq_true.mp positional_certificate30 (q - 43) hi
    rw [show 43 + (q - 43) = q by omega] at hqcheck
    have hj : n - 1 ∈ List.range (56 - q) := List.mem_range.mpr (by omega)
    have hcheck := List.all_eq_true.mp hqcheck (n - 1) hj
    rw [show n - 1 + 1 = n by omega] at hcheck
    have hbudget := check_sound (positionalValue q) h (fun _ => 0)
      (positionalBudget30 q n) hcheck
    have hactive : (((q + n + 1) / 2 : Nat) : Int) ≤ m := by omega
    unfold positionalBudget30 at hbudget
    have hqInt : (q : Int) + n₁ + n = 2 * m := by exact_mod_cast hq
    linarith


/-- Combined positional value: subtracts the cumulated double-defect count
on strictly earlier pairs (in placement order) from the positional cap. -/
def combinedValue (q p : Nat) (e : Pair) : Nat :=
  min (value e) (value e + precedingSlots e - p - q)

theorem le_combinedValue_add (q p : Nat) (e : Pair) (charge own : Nat)
    (hcharge : charge ≤ value e + q + own)
    (hposition : charge + p ≤ value e + precedingSlots e + own) :
    charge ≤ combinedValue q p e + q + own := by
  unfold combinedValue
  omega

theorem combinedValue_le_positionalValue (q p : Nat) (e : Pair) :
    combinedValue q p e ≤ positionalValue q e := by
  unfold combinedValue positionalValue
  omega

theorem combinedValue_mono (q : Nat) {p₁ p₂ : Nat} (h : p₁ ≤ p₂) (e : Pair) :
    combinedValue q p₂ e ≤ combinedValue q p₁ e := by
  unfold combinedValue; omega

def gainP (q : Nat) (load : Loads) (p : Nat) (e : Pair) (m : Nat) : Int :=
  (m : Int) * combinedValue q p e - m * (load e.1 + load e.2 : Nat) -
    (if m = 2 then 3 else 0)

def scoreP (q : Nat) (load : Loads) (p : Nat) : List Pair → List Nat → Int
  | e :: es, m :: ms => gainP q load p e m + scoreP q (bump load e m) (p + m) es ms
  | _, _ => 0

def bestValueP (q p : Nat) : List Pair → Nat
  | [] => 0
  | e :: es => max (combinedValue q p e) (bestValueP q p es)

theorem bestValueP_mono (q : Nat) {p₁ p₂ : Nat} (h : p₁ ≤ p₂) (es : List Pair) :
    bestValueP q p₂ es ≤ bestValueP q p₁ es := by
  induction es generalizing p₁ p₂ with
  | nil => simp [bestValueP]
  | cons e es ih =>
    simp only [bestValueP]
    exact max_le_max (combinedValue_mono q h e) (ih h)

theorem bestValueP_cons_le (q p : Nat) (e : Pair) (es : List Pair) :
    bestValueP q p (e :: es) = max (combinedValue q p e) (bestValueP q p es) := rfl

theorem scoreP_le (q : Nat) {es : List Pair} {ms : List Nat} (h : Profile es ms)
    (load : Loads) (p : Nat) :
    scoreP q load p es ms ≤ (ms.sum : Int) * bestValueP q p es := by
  induction h generalizing load p with
  | nil => simp [scoreP]
  | @cons e es m ms hm hp ih =>
    have htailmono : bestValueP q (p + m) es ≤ bestValueP q p es :=
      bestValueP_mono q (by omega) es
    have htaille : bestValueP q (p + m) es ≤ bestValueP q p (e :: es) := by
      simp only [bestValueP]
      exact htailmono.trans (le_max_right _ _)
    have hgain : gainP q load p e m ≤ (m : Int) * bestValueP q p (e :: es) := by
      unfold gainP
      have hh : (0 : Int) ≤ m * (load e.1 + load e.2 : Nat) := by positivity
      have hcv : combinedValue q p e ≤ bestValueP q p (e :: es) := by
        simp [bestValueP]
      have hmul : (m : Int) * (combinedValue q p e : Int) ≤
          (m : Int) * (bestValueP q p (e :: es) : Int) :=
        Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hcv) (by omega)
      split <;> omega
    have ht := ih (bump load e m) (p + m)
    have ht2 : scoreP q (bump load e m) (p + m) es ms ≤
        (ms.sum : Int) * (bestValueP q p (e :: es) : Int) := by
      refine ht.trans ?_
      exact Int.mul_le_mul_of_nonneg_left (by exact_mod_cast htaille) (by omega)
    simp only [scoreP, List.sum_cons, Nat.cast_add, add_mul]
    omega

def combinedGross (q : Nat) (p : Nat) : List Pair → List Nat → Int
  | e :: es, m :: ms =>
      (m : Int) * combinedValue q p e + combinedGross q (p + m) es ms
  | _, _ => 0

theorem scoreP_eq_combinedGross_sub (q : Nat) {es : List Pair} {ms : List Nat}
    (h : Profile es ms) (load : Loads) (p : Nat) :
    scoreP q load p es ms = combinedGross q p es ms -
      (profileEndpointLoadPenalty load es ms : Int) -
      3 * (doubleMultiplicityCount ms : Int) := by
  induction h generalizing load p with
  | nil => simp [scoreP, combinedGross, profileEndpointLoadPenalty, doubleMultiplicityCount]
  | @cons e es m ms hm hp ih =>
    simp only [scoreP, combinedGross, profileEndpointLoadPenalty,
      doubleMultiplicityCount, List.countP_cons]
    rw [ih]
    by_cases hm2 : m = 2
    · subst m
      simp [gainP, doubleMultiplicityCount]
      omega
    · have hbool : (m == 2) = false := by
        cases h : (m == 2) with
        | false => rfl
        | true => exact False.elim (hm2 (beq_iff_eq.mp h))
      simp [gainP, doubleMultiplicityCount, hbool]
      omega

def checkP (q : Nat) : List Pair → Loads → Nat → Nat → Int → Bool
  | [], _, _, n, budget => n != 0 || decide (0 ≤ budget)
  | e :: es, load, p, n, budget =>
    if 2 * (n : Int) * bestValueP q p (e :: es) ≤ budget then true
    else ([0,1,2] : List Nat).all fun m => m > n ||
        checkP q es (bump load e m) (p + m) (n - m) (budget - 2 * gainP q load p e m)

theorem checkP_sound (q : Nat) {es : List Pair} {ms : List Nat} (h : Profile es ms)
    (load : Loads) (p : Nat) (budget : Int)
    (hc : checkP q es load p ms.sum budget = true) :
    2 * scoreP q load p es ms ≤ budget := by
  induction h generalizing load p budget with
  | nil => simpa [checkP, scoreP] using hc
  | @cons e es m ms hm hp ih =>
    simp only [checkP] at hc
    split at hc
    next hb =>
      have hs := scoreP_le q (Profile.cons (e := e) hm hp) load p
      rw [mul_assoc] at hb
      omega
    next hb =>
      have hm' : m ∈ ([0,1,2] : List Nat) := by
        have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hc' := List.all_eq_true.mp hc m hm'
      simp at hc'
      have := ih (bump load e m) (p + m) (budget - 2 * gainP q load p e m) hc'
      simp only [scoreP]
      omega

theorem scoreP_of_sum_zero (q : Nat) {es : List Pair} {ms : List Nat}
    (h : Profile es ms) (hn : ms.sum = 0) (load : Loads) (p : Nat) :
    scoreP q load p es ms = 0 := by
  induction h generalizing load p with
  | nil => rfl
  | @cons e es m ms hm h ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at hn
    obtain ⟨rfl, hzero⟩ := hn
    simp [scoreP, gainP, ih hzero]

private def combinedBudget (q n : Nat) : Int :=
  min (112 * (n : Int) - 4) (116 * (n : Int) - 20) - 2 * (q : Int) * (n : Int) +
    2 * (((q + n + 1) / 2 : Nat) : Int) - 4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem combined_certificate30b : ((List.range 13).all fun i =>
    let q := 43 + i
    (List.range (56 - q)).all fun j =>
      checkP q searchOrder (fun _ => 0) 0 (j + 1)
        (positionalBudget30 q (j + 1))) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem combined_certificate : ((List.range 13).all fun i =>
    let q := 43 + i
    (List.range (56 - q)).all fun j =>
      checkP q searchOrder (fun _ => 0) 0 (j + 1)
        (combinedBudget q (j + 1))) = true := by decide

private theorem combined_small_q : ((List.range 43).all fun q =>
    (List.range 57).all fun n =>
      n == 0 || 56 < q + n ||
        n * (bestValue (positionalValue q) searchOrder + q) + 10 * q + 4 ≤
          21 * ((q + n + 1) / 2) + 46 * n) = true := by decide

private theorem combined_small_q29 : ((List.range 43).all fun q =>
    (List.range 57).all fun n =>
      n == 0 || 56 < q + n ||
        n * (bestValue (positionalValue q) searchOrder + q) + 11 * q + 12 ≤
          23 * ((q + n + 1) / 2) + 47 * n) = true := by decide

theorem positionalValue_le_bestValue {e : Pair} (he : e ∈ searchOrder) (q : Nat) :
    positionalValue q e ≤ bestValue (positionalValue q) searchOrder := by
  have aux : ∀ (es : List Pair), e ∈ es →
      positionalValue q e ≤ bestValue (positionalValue q) es := by
    intro es
    induction es with
    | nil => intro hmem; simp at hmem
    | cons f fs ih =>
      intro hmem
      show positionalValue q e ≤ max (positionalValue q f) (bestValue (positionalValue q) fs)
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)
  exact aux searchOrder he

theorem combinedValue_le_at (q p : Nat) {e : Pair} (he : e ∈ searchOrder) :
    combinedValue q p e ≤ bestValue (positionalValue q) searchOrder :=
  (combinedValue_le_positionalValue q p e).trans (positionalValue_le_bestValue he q)

theorem combined_arithmetic {ms : List Nat} (h : Profile searchOrder ms)
    (m n₁ q : Nat) (hm : m ≤ 28) (hq : q + n₁ + ms.sum = 2 * m) (R : Int)
    (hR : R ≤ -(m : Int) + scoreP q (fun _ => 0) 0 searchOrder ms + (ms.sum : Int) * q +
      18 * n₁) :
    let d := (n₁ : Int) + 2 * (ms.sum : Int)
    1 ≤ d → R ≤ 28 * d - 4 ∧ R ≤ 29 * d - 12 ∧ R ≤ 30 * d - 13 := by
  let n := ms.sum
  show 1 ≤ (n₁ : Int) + 2 * (n : Int) →
    R ≤ 28 * ((n₁ : Int) + 2 * (n : Int)) - 4 ∧
    R ≤ 29 * ((n₁ : Int) + 2 * (n : Int)) - 12 ∧
    R ≤ 30 * ((n₁ : Int) + 2 * (n : Int)) - 13
  intro hd
  by_cases hz : n = 0
  · rw [scoreP_of_sum_zero q h hz (fun _ => 0) 0] at hR
    rw [show ms.sum = 0 from hz] at hR
    have hm1 : 1 ≤ m := by omega
    have hn₁ : 1 ≤ n₁ := by omega
    simp only [Nat.cast_zero, mul_zero, add_zero] at hR ⊢
    refine ⟨by omega, by omega, by omega⟩
  have hn1 : (0 : Int) ≤ n := by omega
  have hn0 : 1 ≤ n := by omega
  change R ≤ -(m : Int) + _ + (n : Int) * q + 18 * n₁ at hR
  by_cases hlo : q < 43
  · have hv : ∀ e ∈ searchOrder, combinedValue q 0 e ≤
        bestValue (positionalValue q) searchOrder := fun e he =>
      combinedValue_le_at q 0 he
    have hscore : scoreP q (fun _ => 0) 0 searchOrder ms ≤
        (n : Int) * bestValue (positionalValue q) searchOrder := by
      have hs := scoreP_le q h (fun _ => 0) 0
      refine hs.trans ?_
      have hbest : bestValueP q 0 searchOrder ≤
          bestValue (positionalValue q) searchOrder := by
        have aux : ∀ es : List Pair,
            bestValueP q 0 es ≤ bestValue (positionalValue q) es := by
          intro es
          induction es with
          | nil => simp [bestValueP, bestValue]
          | cons e es ih =>
            show bestValueP q 0 (e :: es) ≤ bestValue (positionalValue q) (e :: es)
            simp only [bestValueP, bestValue]
            refine max_le_max ?_ ih
            exact combinedValue_le_positionalValue q 0 e
        exact aux searchOrder
      exact Int.mul_le_mul_of_nonneg_left (show (bestValueP q 0 searchOrder : Int) ≤ (bestValue (positionalValue q) searchOrder : Int) from by exact_mod_cast hbest) hn1
    set v := bestValue (positionalValue q) searchOrder with hvdef
    have hqmem : q ∈ List.range 43 := List.mem_range.mpr hlo
    have hfact := List.all_eq_true.mp combined_small_q q hqmem
    have hnmem : n ∈ List.range 57 := List.mem_range.mpr (by omega)
    have hfn := List.all_eq_true.mp hfact n hnmem
    have hle : q + n ≤ 56 := by omega
    have hfn' : n * (v + q) + 10 * q + 4 ≤ 21 * ((q + n + 1) / 2) + 46 * n := by
      have h1 : (n == 0) = false := by simp [show n ≠ 0 by omega]
      have h2 : decide (56 < q + n) = false := by simp [hle]
      simp [h1, h2] at hfn
      exact hfn
    have hceil : ((q + n + 1) / 2 : Nat) ≤ m := by omega
    have hqInt : (q : Int) + n₁ + n = 2 * m := by exact_mod_cast hq
    have hcast : ((n * (v + q) + 10 * q + 4 : Nat) : Int) ≤
        ((21 * ((q + n + 1) / 2) + 46 * n : Nat) : Int) := by exact_mod_cast hfn'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast
    have hfact29 := List.all_eq_true.mp combined_small_q29 q hqmem
    have hfn29 := List.all_eq_true.mp hfact29 n hnmem
    have hfn29' : n * (v + q) + 11 * q + 12 ≤ 23 * ((q + n + 1) / 2) + 47 * n := by
      have h1 : (n == 0) = false := by simp [show n ≠ 0 by omega]
      have h2 : decide (56 < q + n) = false := by simp [hle]
      simp [h1, h2] at hfn29
      exact hfn29
    have hcast29 : ((n * (v + q) + 11 * q + 12 : Nat) : Int) ≤
        ((23 * ((q + n + 1) / 2) + 47 * n : Nat) : Int) := by exact_mod_cast hfn29'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast29
    have hfact30 := List.all_eq_true.mp positional_small_q30 q hqmem
    have hfn30 := List.all_eq_true.mp hfact30 n hnmem
    have hfn30' : n * (v + q) + 12 * q + 13 ≤ 25 * ((q + n + 1) / 2) + 48 * n := by
      have h1 : (n == 0) = false := by simp [show n ≠ 0 by omega]
      have h2 : decide (56 < q + n) = false := by simp [hle]
      simp [h1, h2] at hfn30
      exact hfn30
    have hcast30 : ((n * (v + q) + 12 * q + 13 : Nat) : Int) ≤
        ((25 * ((q + n + 1) / 2) + 48 * n : Nat) : Int) := by exact_mod_cast hfn30'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcast30
    refine ⟨by linarith, by linarith, by linarith⟩
  · have hi : q - 43 ∈ List.range 13 := List.mem_range.mpr (by omega)
    have hqcheck := List.all_eq_true.mp combined_certificate (q - 43) hi
    rw [show 43 + (q - 43) = q by omega] at hqcheck
    have hj : n - 1 ∈ List.range (56 - q) := List.mem_range.mpr (by omega)
    have hcheck := List.all_eq_true.mp hqcheck (n - 1) hj
    rw [show n - 1 + 1 = n by omega] at hcheck
    have hbudget := checkP_sound q h (fun _ => 0) 0 (combinedBudget q n) hcheck
    have hactive : (((q + n + 1) / 2 : Nat) : Int) ≤ m := by omega
    unfold combinedBudget at hbudget
    have hqInt : (q : Int) + n₁ + n = 2 * m := by exact_mod_cast hq
    have hmin1 : min (112 * (n : Int) - 4) (116 * (n : Int) - 20) ≤
        112 * (n : Int) - 4 := min_le_left ..
    have hmin2 : min (112 * (n : Int) - 4) (116 * (n : Int) - 20) ≤
        116 * (n : Int) - 20 := min_le_right ..
    have hqcheck30 := List.all_eq_true.mp combined_certificate30b (q - 43) hi
    rw [show 43 + (q - 43) = q by omega] at hqcheck30
    have hcheck30 := List.all_eq_true.mp hqcheck30 (n - 1) hj
    rw [show n - 1 + 1 = n by omega] at hcheck30
    have hbudget30 := checkP_sound q h (fun _ => 0) 0 (positionalBudget30 q n) hcheck30
    unfold positionalBudget30 at hbudget30
    refine ⟨by linarith, by linarith, by linarith⟩

theorem exponent_transfer_26 (D d R : Int) (hD : 28 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 28 * d - 2) : -D * d + R ≤ -D + 26 := by
  have h : 0 ≤ (D - 28) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

theorem exponent_transfer_24 (D d R : Int) (hD : 28 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 28 * d - 4) : -D * d + R ≤ -D + 24 := by
  have h : 0 ≤ (D - 28) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]


theorem exponent_transfer_22 (D d R : Int) (hD : 29 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 29 * d - 7) : -D * d + R ≤ -D + 22 := by
  have h : 0 ≤ (D - 29) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

theorem exponent_transfer_20 (D d R : Int) (hD : 29 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 29 * d - 9) : -D * d + R ≤ -D + 20 := by
  have h : 0 ≤ (D - 29) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

theorem exponent_transfer_29_17 (D d R : Int) (hD : 29 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 29 * d - 12) : -D * d + R ≤ -D + 17 := by
  have h : 0 ≤ (D - 29) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

theorem exponent_transfer_27 (D d R : Int) (hD : 28 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 28 * d - 1) : -D * d + R ≤ -D + 27 := by
  have h : 0 ≤ (D - 28) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

theorem exponent_transfer_17 (D d R : Int) (hD : 30 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 30 * d - 13) : -D * d + R ≤ -D + 17 := by
  have h : 0 ≤ (D - 30) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

end Sidorenko
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


