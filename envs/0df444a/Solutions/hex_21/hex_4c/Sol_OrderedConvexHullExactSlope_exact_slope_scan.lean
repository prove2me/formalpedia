-- Prove2me | solution 1 for OrderedConvexHullExactSlope.exact_slope_scan
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T08:41:54.229941+00:00
-- url     : https://prove2.me/submissions/2f25d32f-9c4b-4ea8-902c-453db76f5a3d

import Definitions.hex_42.hex_11.Def_Def_OrderedConvexHullExactSlope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Source module: HullProof
namespace OrderedConvexHullExactSlope

/-- Each recursion level in a hull insertion charges one fixed block. -/
theorem addUpper_ops_bound (fuel : Nat) (entry : Entry) (hull : List Entry) :
    (addUpper fuel entry hull).2 ≤ 16 * (hull.length + 1) := by
  induction fuel generalizing hull with
  | zero => simp [addUpper]
  | succ fuel ih =>
      cases hull with
      | nil => simp [addUpper]
      | cons b rest =>
          cases rest with
          | nil => simp [addUpper]
          | cons a tail =>
              simp only [addUpper]
              split
              · rename_i hturn
                specialize ih (a :: tail)
                simp only [List.length_cons] at ih ⊢
                omega
              · simp

/-- The binary search performs at most one charged block per fuel level. -/
theorem minSlopeIndex_ops_bound (hull : Array Entry) (q : Point)
    (fuel lo hi : Nat) :
    (minSlopeIndex hull q fuel lo hi).2 ≤ 16 * (fuel + 1) := by
  induction fuel generalizing lo hi with
  | zero => simp [minSlopeIndex]
  | succ fuel ih =>
      simp only [minSlopeIndex]
      split
      · rename_i hlt
        split
        · rename_i hbranch
          specialize ih lo ((lo + hi) / 2)
          omega
        · rename_i hbranch
          specialize ih (((lo + hi) / 2) + 1) hi
          omega
      · omega

/-- Empty input is handled exactly by the scan fold. -/
theorem scan_empty_best : (scan #[]).best = none := by
  simp [scan]
/-- Every eligible pair has a strictly positive horizontal denominator. -/
theorem eligible_start_left_end_x (rows : Array Row)
    (hvalid : ValidRows rows) {i j : Nat} (helig : Eligible rows i j) :
    (rowAt rows i).p.x < (rowAt rows j).q.x := by
  rcases helig with ⟨hi, hj, hij, hreset⟩
  rcases hvalid with ⟨hown, hincreasing⟩
  by_cases heq : i = j
  · subst j
    exact hown i hi
  · have hstart := hincreasing i j (by omega) ⟨hi, hj, hij, hreset⟩
    have hend := hown j hj
    omega

/-- Adding a row to the allowed counts adds its contribution to every
prefix whose threshold lies strictly above that count. -/
theorem TBefore_cons (M w : Nat) (ws : List Nat) (a : Nat) :
    TBefore M (w :: ws) a =
      (if w < a then Nat.choose M w else 0) + TBefore M ws a := by
  by_cases h : w < a <;> simp [TBefore, List.filter_cons, h]

/-- Prefix mass strictly increases between two members of an increasing
allowed-count list. -/
theorem TBefore_lt_of_mem (M : Nat) (ws : List Nat) (a b : Nat)
    (hsorted : ws.Pairwise (· < ·)) (ha : a ∈ ws) (hb : b ∈ ws)
    (hab : a < b) (haM : a ≤ M) :
    TBefore M ws a < TBefore M ws b := by
  induction ws generalizing a b with
  | nil => simp at ha
  | cons w ws ih =>
      have hp := List.pairwise_cons.mp hsorted
      rcases List.mem_cons.mp ha with hEq | haTail
      · have hab' : w < b := by simpa [hEq] using hab
        have haM' : w ≤ M := by simpa [hEq] using haM
        rcases List.mem_cons.mp hb with hbEq | hbTail
        · have hfalse : w < w := by simpa [hbEq] using hab'
          omega
        · have hwb := hp.1 b hbTail
          have hfilter : ws.filter (fun v => decide (v < w)) = [] :=
            List.filter_eq_nil_iff.2 (by
              intro v hv
              have hwv := hp.1 v hv
              simp only [decide_eq_true_eq, not_lt]
              omega)
          have hzero : TBefore M ws w = 0 := by
            simp [TBefore, hfilter]
          rw [TBefore_cons, TBefore_cons]
          simp [hEq, hwb, hzero, Nat.choose_pos haM']
      · have hwa := hp.1 a haTail
        rcases List.mem_cons.mp hb with hbEq | hbTail
        · have hfalse : a < w := by simpa [hbEq] using hab
          omega
        · have hwb := hp.1 b hbTail
          have hrec := ih a b hp.2 haTail hbTail hab haM
          rw [TBefore_cons, TBefore_cons]
          simp only [if_pos hwa, if_pos hwb]
          exact Nat.add_lt_add_left hrec _
/-- Pairwise strict order controls every pair of indexed list elements. -/
theorem pairwise_getElem_lt (xs : List Nat) (hsorted : xs.Pairwise (· < ·))
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i < j) :
    xs[i]'hi < xs[j]'hj := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons w ws ih =>
      have hp := List.pairwise_cons.mp hsorted
      cases i with
      | zero =>
          cases j with
          | zero => omega
          | succ j =>
              have hj' : j < ws.length := by
                simp only [List.length_cons] at hj
                omega
              have hmem : ws[j]'hj' ∈ ws := List.getElem_mem hj'
              have hhead := hp.1 (ws[j]'hj') hmem
              simpa using hhead
      | succ i =>
          cases j with
          | zero => omega
          | succ j =>
              have hi' : i < ws.length := by
                simp only [List.length_cons] at hi
                omega
              have hj' : j < ws.length := by
                simp only [List.length_cons] at hj
                omega
              exact ih hp.2 hi' hj' (by omega)

/-- The generated array exposes the count-prefix start and end coordinates
at the same source-list index. -/
theorem countsRows_p_x (M q : Nat) (weights : List Nat) (j : Nat)
    (hj : j < weights.length) :
    (rowAt (countsRows M q weights) j).p.x =
      TBefore M weights (weights[j]'hj) := by
  simp [rowAt, countsRows, hj]

theorem countsRows_q_x (M q : Nat) (weights : List Nat) (j : Nat)
    (hj : j < weights.length) :
    (rowAt (countsRows M q weights) j).q.x =
      TBefore M weights (weights[j]'hj) + Nat.choose M (weights[j]'hj) := by
  simp [rowAt, countsRows, hj]

/-- The input-to-row construction satisfies both horizontal-order
requirements of `ValidRows`. -/
theorem countsRows_valid (M q : Nat) (weights : List Nat)
    (hinput : CountInputValid M q weights) :
    ValidRows (countsRows M q weights) := by
  rcases hinput with ⟨hqM, hsorted, hweightbound⟩
  have hsize : (countsRows M q weights).size = weights.length := by
    simp [countsRows]
  constructor
  · intro j hj
    have hj' : j < weights.length := by omega
    rw [countsRows_p_x M q weights j hj', countsRows_q_x M q weights j hj']
    have hmem : weights[j]'hj' ∈ weights := List.getElem_mem hj'
    have hpos := Nat.choose_pos (hweightbound _ hmem)
    omega
  · intro i j hij helig
    rcases helig with ⟨hi, hj, _, _⟩
    have hi' : i < weights.length := by omega
    have hj' : j < weights.length := by omega
    have horder := pairwise_getElem_lt weights hsorted hi' hj' hij
    have himem : weights[i]'hi' ∈ weights := List.getElem_mem hi'
    have hjmem : weights[j]'hj' ∈ weights := List.getElem_mem hj'
    have hmass := TBefore_lt_of_mem M weights (weights[i]'hi') (weights[j]'hj')
      hsorted himem hjmem horder (hweightbound _ himem)
    rw [countsRows_p_x M q weights i hi', countsRows_p_x M q weights j hj']
    omega

/-- In newest-first representation, insertion keeps the retained points in
strictly decreasing x order when the new point is to their right. -/
theorem addUpper_preserves_x_order (fuel : Nat) (entry : Entry)
    (hull : List Entry)
    (hordered : hull.Pairwise (fun e f => f.point.x < e.point.x))
    (hnew : ∀ e ∈ hull, e.point.x < entry.point.x) :
    (addUpper fuel entry hull).1.Pairwise
      (fun e f => f.point.x < e.point.x) := by
  induction fuel generalizing hull with
  | zero =>
      simp only [addUpper]
      apply List.Pairwise.cons
      · exact hnew
      · exact hordered
  | succ fuel ih =>
      cases hull with
      | nil => simp [addUpper]
      | cons b rest =>
          cases rest with
          | nil =>
              simp only [addUpper]
              apply List.Pairwise.cons
              · intro e he
                simp only [List.mem_singleton] at he
                subst e
                exact hnew b (by simp)
              · simp
          | cons a tail =>
              have hp := List.pairwise_cons.mp hordered
              simp only [addUpper]
              split
              · have hnewTail : ∀ e ∈ a :: tail, e.point.x < entry.point.x := by
                  intro e he
                  apply hnew e
                  simp only [List.mem_cons]
                  exact Or.inr (List.mem_cons.mp he)
                exact ih (a :: tail) hp.2 hnewTail
              · apply List.Pairwise.cons
                · exact hnew
                · exact hordered
/- `UpperTurns` records the exact local convexity condition needed for the
newest-first stack: every consecutive triple has negative orientation when
read in increasing-x order. -/
def UpperTurns : List Entry → Prop
  | [] => True
  | [_] => True
  | [_, _] => True
  | c :: b :: a :: tail =>
      orientation a.point b.point c.point < 0 ∧ UpperTurns (b :: a :: tail)

theorem upperTurns_tail {e : Entry} {hull : List Entry}
    (h : UpperTurns (e :: hull)) : UpperTurns hull := by
  cases hull with
  | nil => simp [UpperTurns]
  | cons b rest =>
      cases rest with
      | nil => simp [UpperTurns]
      | cons a tail =>
          exact h.2

/-- With enough fuel, insertion restores the strict upper-turn invariant
after each pop and when the final point is pushed. -/
theorem addUpper_preserves_upper_turns (fuel : Nat) (entry : Entry)
    (hull : List Entry) (hturns : UpperTurns hull)
    (hfuel : hull.length ≤ fuel) :
    UpperTurns (addUpper fuel entry hull).1 := by
  induction fuel generalizing hull with
  | zero =>
      have hempty : hull = [] := by
        cases hull with
        | nil => rfl
        | cons b rest => simp at hfuel
      subst hull
      simp [addUpper, UpperTurns]
  | succ fuel ih =>
      cases hull with
      | nil => simp [addUpper, UpperTurns]
      | cons b rest =>
          cases rest with
          | nil => simp [addUpper, UpperTurns]
          | cons a tail =>
              have htail : UpperTurns (a :: tail) := upperTurns_tail hturns
              have hlen : (a :: tail).length ≤ fuel := by
                simp only [List.length_cons] at hfuel ⊢
                omega
              simp only [addUpper]
              split
              · exact ih (a :: tail) htail hlen
              · have hturnneg : orientation a.point b.point entry.point < 0 := by
                  omega
                simpa only [UpperTurns] using And.intro hturnneg hturns

/-- If an intermediate point lies on or below the chord joining two
increasing-x points, then for every query to their right one endpoint has
slope no larger than the intermediate point. This is the local fact that
makes a popped hull point unnecessary for minimum-slope queries. -/
theorem orientation_middle_has_endpoint_slope_le
    (a b c q : Point)
    (hab : a.x < b.x) (hbc : b.x < c.x) (hcq : c.x < q.x)
    (hturn : 0 ≤ orientation a b c) :
    (q.y - a.y) * (q.x - b.x) ≤ (q.y - b.y) * (q.x - a.x) ∨
      (q.y - c.y) * (q.x - b.x) ≤ (q.y - b.y) * (q.x - c.x) := by
  let u : Int := b.x - a.x
  let v : Int := c.x - b.x
  let w : Int := q.x - c.x
  let A : Int := q.y - a.y
  let B : Int := q.y - b.y
  let C : Int := q.y - c.y
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hw : 0 < w := by dsimp [w]; omega
  have hturn' : v * A + u * C ≤ (u + v) * B := by
    have hid : (u + v) * B - (v * A + u * C) =
        orientation a b c := by
      dsimp [u, v, A, B, C]
      unfold orientation
      ring
    rw [← hid] at hturn
    linarith
  have hqa : q.x - a.x = u + v + w := by dsimp [u, v, w]; omega
  have hqb : q.x - b.x = v + w := by dsimp [v, w]; omega
  have hqc : q.x - c.x = w := by rfl
  have hya : q.y - a.y = A := by rfl
  have hyb : q.y - b.y = B := by rfl
  have hyc : q.y - c.y = C := by rfl
  by_cases hfirst : A * (v + w) ≤ B * (u + v + w)
  · left
    rw [hya, hqb, hyb, hqa]
    exact hfirst
  · by_cases hsecond : C * (v + w) ≤ B * w
    · right
      rw [hyc, hqb, hyb, hqc]
      exact hsecond
    · have hfirst' : B * (u + v + w) < A * (v + w) :=
        lt_of_not_ge hfirst
      have hsecond' : B * w < C * (v + w) :=
        lt_of_not_ge hsecond
      have hfirstMul := mul_lt_mul_of_pos_left hfirst' hv
      have hsecondMul := mul_lt_mul_of_pos_left hsecond' hu
      have hturnMul :=
        mul_le_mul_of_nonneg_right hturn' (le_of_lt (add_pos hv hw))
      nlinarith [hfirstMul, hsecondMul, hturnMul]
/-- The geometric domination lemma in the executable comparison's Boolean
form. -/
theorem orientation_middle_slopeLE
    (a b c q : Point)
    (hab : a.x < b.x) (hbc : b.x < c.x) (hcq : c.x < q.x)
    (hturn : 0 ≤ orientation a b c) :
    slopeLE a q b q = true ∨ slopeLE c q b q = true := by
  simpa [slopeLE] using
    orientation_middle_has_endpoint_slope_le a b c q hab hbc hcq hturn
/-- On a strictly upper-convex triple, a nondecreasing query-slope step
forces the next step to be nondecreasing as well. -/
theorem orientation_negative_slopeLE_step
    (a b c q : Point)
    (hab : a.x < b.x) (hbc : b.x < c.x) (hcq : c.x < q.x)
    (hturn : orientation a b c < 0)
    (hfirst : slopeLE a q b q = true) :
    slopeLE b q c q = true := by
  let u : Int := b.x - a.x
  let v : Int := c.x - b.x
  let w : Int := q.x - c.x
  let A : Int := q.y - a.y
  let B : Int := q.y - b.y
  let C : Int := q.y - c.y
  have hu : 0 < u := by dsimp [u]; omega
  have hv : 0 < v := by dsimp [v]; omega
  have hw : 0 < w := by dsimp [w]; omega
  have hturn' : (u + v) * B < v * A + u * C := by
    have hid : (u + v) * B - (v * A + u * C) =
        orientation a b c := by
      dsimp [u, v, A, B, C]
      unfold orientation
      ring
    rw [← hid] at hturn
    linarith
  have hqa : q.x - a.x = u + v + w := by dsimp [u, v, w]; omega
  have hqb : q.x - b.x = v + w := by dsimp [v, w]; omega
  have hqc : q.x - c.x = w := by rfl
  have hya : q.y - a.y = A := by rfl
  have hyb : q.y - b.y = B := by rfl
  have hyc : q.y - c.y = C := by rfl
  have hfirstRaw :
      (q.y - a.y) * (q.x - b.x) ≤ (q.y - b.y) * (q.x - a.x) := by
    simpa [slopeLE] using hfirst
  have hfirst' : A * (v + w) ≤ B * (u + v + w) := by
    rw [hya, hqb, hyb, hqa] at hfirstRaw
    exact hfirstRaw
  have hsecond' : B * w ≤ C * (v + w) := by
    by_contra hnot
    have hstrict : C * (v + w) < B * w := lt_of_not_ge hnot
    have hfirstMul := mul_le_mul_of_nonneg_left hfirst' (le_of_lt hv)
    have hsecondMul := mul_lt_mul_of_pos_left hstrict hu
    have hturnMul :=
      mul_lt_mul_of_pos_right hturn' (add_pos hv hw)
    nlinarith [hfirstMul, hsecondMul, hturnMul]
  have hsecondRaw :
      (q.y - b.y) * (q.x - c.x) ≤ (q.y - c.y) * (q.x - b.x) := by
    rw [hyb, hqc, hyc, hqb]
    exact hsecond'
  simpa [slopeLE] using hsecondRaw
/-- For an array whose consecutive triples form a strict upper hull and
whose query lies to the right, the adjacent-slope comparison bits are
monotone: once a step is nondecreasing, every following step is. -/
def arrayEntryAt (hull : Array Entry) (i : Nat) : Entry :=
  (hull[i]?).getD default

theorem array_slopeLE_step (hull : Array Entry) (q : Point)
    (hordered : ∀ i, i + 2 < hull.size →
      (arrayEntryAt hull i).point.x < (arrayEntryAt hull (i + 1)).point.x ∧
      (arrayEntryAt hull (i + 1)).point.x < (arrayEntryAt hull (i + 2)).point.x)
    (hturn : ∀ i, i + 2 < hull.size →
      orientation (arrayEntryAt hull i).point
        (arrayEntryAt hull (i + 1)).point (arrayEntryAt hull (i + 2)).point < 0)
    (hright : ∀ i, i < hull.size →
      (arrayEntryAt hull i).point.x < q.x) :
    ∀ i, i + 2 < hull.size →
      slopeLE (arrayEntryAt hull i).point q
        (arrayEntryAt hull (i + 1)).point q = true →
      slopeLE (arrayEntryAt hull (i + 1)).point q
        (arrayEntryAt hull (i + 2)).point q = true := by
  intro i hi hcmp
  obtain ⟨h01, h12⟩ := hordered i hi
  exact orientation_negative_slopeLE_step
    (arrayEntryAt hull i).point
    (arrayEntryAt hull (i + 1)).point
    (arrayEntryAt hull (i + 2)).point q
    h01 h12 (hright (i + 2) (by omega)) (hturn i hi) hcmp

def arrayRiseAt (hull : Array Entry) (q : Point) (i : Nat) : Prop :=
  slopeLE (arrayEntryAt hull i).point q
    (arrayEntryAt hull (i + 1)).point q = true

def FirstRiseSpec (hull : Array Entry) (q : Point) (lo hi pos : Nat) : Prop :=
  lo ≤ pos ∧ pos ≤ hi ∧
    (∀ k, lo ≤ k → k < pos → ¬ arrayRiseAt hull q k) ∧
    (pos < hi → arrayRiseAt hull q pos)

/-- Adjacent monotonicity propagates to every later comparison in range. -/
theorem arrayRiseAt_mono (hull : Array Entry) (q : Point)
    (hstep : ∀ i, i + 2 < hull.size →
      arrayRiseAt hull q i → arrayRiseAt hull q (i + 1))
    {i j : Nat} (hij : i ≤ j) (hj : j + 1 < hull.size)
    (hi : arrayRiseAt hull q i) : arrayRiseAt hull q j := by
  induction j generalizing i with
  | zero =>
      have hieq : i = 0 := by omega
      simpa [hieq] using hi
  | succ j ih =>
      by_cases hieq : i = j + 1
      · simpa [hieq] using hi
      · have hile : i ≤ j := by omega
        have hj' : j + 1 < hull.size := by omega
        have hprev := ih hile hj' hi
        exact hstep j (by omega) hprev

/-- The fuel-bounded binary search returns the first rising edge, or `hi`
when all edge comparisons in `[lo, hi)` are false. -/
theorem minSlopeIndex_firstRise
    (hull : Array Entry) (q : Point)
    (hstep : ∀ i, i + 2 < hull.size →
      arrayRiseAt hull q i → arrayRiseAt hull q (i + 1))
    (fuel lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < hull.size)
    (hfuel : hi - lo < 2 ^ fuel) :
    FirstRiseSpec hull q lo hi
      (minSlopeIndex hull q fuel lo hi).1 := by
  induction fuel generalizing lo hi with
  | zero =>
      have hlohi : lo = hi := by
        simp only [pow_zero] at hfuel
        omega
      subst hi
      simp only [minSlopeIndex]
      unfold FirstRiseSpec
      refine ⟨le_rfl, le_rfl, ?_, ?_⟩
      · intro k hkl hkp
        omega
      · intro hlt
        omega
  | succ fuel ih =>
      have hfuel' : hi - lo < 2 ^ fuel * 2 := by
        simpa [pow_succ] using hfuel
      by_cases hlt : lo < hi
      · let mid := (lo + hi) / 2
        have hmidEq : mid = lo + (hi - lo) / 2 := by
          dsimp [mid]
          omega
        have hmidlo : lo ≤ mid := by omega
        have hmidhi : mid < hi := by omega
        have hmidSize : mid < hull.size := by omega
        have hleftFuel : mid - lo < 2 ^ fuel := by
          rw [hmidEq]
          omega
        have hrightFuel : hi - (mid + 1) < 2 ^ fuel := by
          rw [hmidEq]
          omega
        by_cases hmid : arrayRiseAt hull q mid
        · have hrec := ih lo mid hmidlo hmidSize hleftFuel
          have hcmp : slopeLE (arrayEntryAt hull ((lo + hi) / 2)).point q
              (arrayEntryAt hull (((lo + hi) / 2) + 1)).point q = true := by
            simpa [arrayRiseAt, arrayEntryAt, mid] using hmid
          simp only [arrayEntryAt] at hcmp
          simp only [minSlopeIndex, if_pos hlt, hcmp, ↓reduceIte]
          unfold FirstRiseSpec at hrec ⊢
          rcases hrec with ⟨hloPos, hposMid, hno, hup⟩
          refine ⟨hloPos, le_trans hposMid (by omega), ?_, ?_⟩
          · exact hno
          · intro hposHi
            by_cases hposLt : (minSlopeIndex hull q fuel lo mid).1 < mid
            · exact hup hposLt
            · have hposEq : (minSlopeIndex hull q fuel lo mid).1 = mid := by
                omega
              change arrayRiseAt hull q (minSlopeIndex hull q fuel lo mid).1
              rw [hposEq]
              exact hmid
        · have hrec := ih (mid + 1) hi (by omega) hhi hrightFuel
          have hcmp : slopeLE (arrayEntryAt hull ((lo + hi) / 2)).point q
              (arrayEntryAt hull (((lo + hi) / 2) + 1)).point q = false := by
            cases hval : slopeLE (arrayEntryAt hull ((lo + hi) / 2)).point q
                (arrayEntryAt hull (((lo + hi) / 2) + 1)).point q with
            | false => rfl
            | true =>
                exact False.elim (hmid (by
                  simpa [arrayRiseAt, arrayEntryAt, mid] using hval))
          simp only [arrayEntryAt] at hcmp
          simp only [minSlopeIndex, if_pos hlt, hcmp, Bool.false_eq_true, ↓reduceIte]
          change FirstRiseSpec hull q lo hi
            (minSlopeIndex hull q fuel (mid + 1) hi).1
          unfold FirstRiseSpec at hrec ⊢
          rcases hrec with ⟨hloPos, hposHi, hno, hup⟩
          refine ⟨by omega, hposHi, ?_, ?_⟩
          · intro k hkl hkp
            by_cases hkmid : k ≤ mid
            · intro hrise
              have hriseMid := arrayRiseAt_mono hull q hstep
                (by omega) (by omega) hrise
              exact hmid hriseMid
            · exact hno k (by omega) hkp
          · exact hup
      · have hlohi : lo = hi := by omega
        subst hi
        simp only [minSlopeIndex, if_neg hlt]
        unfold FirstRiseSpec
        refine ⟨le_rfl, le_rfl, ?_, ?_⟩
        · intro k hkl hkp
          omega
        · intro hpos
          omega
/-- First-rise search specialized to consecutive upper-hull triples. -/
theorem minSlopeIndex_hull_firstRise
    (hull : Array Entry) (q : Point)
    (hordered : ∀ i, i + 2 < hull.size →
      (arrayEntryAt hull i).point.x < (arrayEntryAt hull (i + 1)).point.x ∧
      (arrayEntryAt hull (i + 1)).point.x < (arrayEntryAt hull (i + 2)).point.x)
    (hturn : ∀ i, i + 2 < hull.size →
      orientation (arrayEntryAt hull i).point
        (arrayEntryAt hull (i + 1)).point (arrayEntryAt hull (i + 2)).point < 0)
    (hright : ∀ i, i < hull.size →
      (arrayEntryAt hull i).point.x < q.x)
    (fuel lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < hull.size)
    (hfuel : hi - lo < 2 ^ fuel) :
    FirstRiseSpec hull q lo hi
      (minSlopeIndex hull q fuel lo hi).1 := by
  exact minSlopeIndex_firstRise hull q
    (array_slopeLE_step hull q hordered hturn hright)
    fuel lo hi hlo hhi hfuel

/-- The first rising edge is the local minimum vertex: its incoming edge
falls (unless it is the left boundary), and its outgoing edge rises (unless
it is the right boundary). -/
theorem minSlopeIndex_firstRise_localMin
    (hull : Array Entry) (q : Point) (lo hi pos : Nat)
    (hspec : FirstRiseSpec hull q lo hi pos) :
    (lo < pos →
      slopeLE (arrayEntryAt hull pos).point q
        (arrayEntryAt hull (pos - 1)).point q = true) ∧
    (pos < hi → arrayRiseAt hull q pos) := by
  rcases hspec with ⟨hlo, hpos, hno, hup⟩
  constructor
  · intro hloPos
    have hnot := hno (pos - 1) (by omega) (by omega)
    have hposEq : pos - 1 + 1 = pos := by omega
    have hfalse :
        ¬ ((q.y - (arrayEntryAt hull (pos - 1)).point.y) *
          (q.x - (arrayEntryAt hull pos).point.x) ≤
          (q.y - (arrayEntryAt hull pos).point.y) *
          (q.x - (arrayEntryAt hull (pos - 1)).point.x)) := by
      simpa [arrayRiseAt, slopeLE, hposEq] using hnot
    have hrev :
        (q.y - (arrayEntryAt hull pos).point.y) *
          (q.x - (arrayEntryAt hull (pos - 1)).point.x) ≤
        (q.y - (arrayEntryAt hull (pos - 1)).point.y) *
          (q.x - (arrayEntryAt hull pos).point.x) :=
      le_of_lt (lt_of_not_ge hfalse)
    simpa [slopeLE] using hrev
  · intro hlt
    exact hup (by omega)
theorem addUpper_entry_mem (fuel : Nat) (entry : Entry) (hull : List Entry) :
    entry ∈ (addUpper fuel entry hull).1 := by
  induction fuel generalizing hull with
  | zero => simp [addUpper]
  | succ fuel ih =>
      cases hull with
      | nil => simp [addUpper]
      | cons b rest =>
          cases rest with
          | nil => simp [addUpper]
          | cons a tail =>
              simp only [addUpper]
              split
              · exact ih (a :: tail)
              · simp

theorem minSlopeIndex_bounds (hull : Array Entry) (q : Point)
    (fuel lo hi : Nat) (hlo : lo ≤ hi) :
    lo ≤ (minSlopeIndex hull q fuel lo hi).1 ∧
      (minSlopeIndex hull q fuel lo hi).1 ≤ hi := by
  induction fuel generalizing lo hi with
  | zero =>
      simp only [minSlopeIndex]
      exact ⟨le_rfl, hlo⟩
  | succ fuel ih =>
      simp only [minSlopeIndex]
      split
      · rename_i hlt
        split
        · rename_i hcmp
          rcases ih lo ((lo + hi) / 2) (by omega) with ⟨hleft, hmid⟩
          exact ⟨hleft, by omega⟩
        · rename_i hcmp
          rcases ih (((lo + hi) / 2) + 1) hi (by omega) with ⟨hright, hhi⟩
          exact ⟨by omega, hhi⟩
      · rename_i hnot
        simp only [Prod.fst]
        exact ⟨le_rfl, hlo⟩
theorem addUpper_length_bound (fuel : Nat) (entry : Entry) (hull : List Entry) :
    (addUpper fuel entry hull).1.length ≤ hull.length + 1 := by
  induction fuel generalizing hull with
  | zero => simp [addUpper]
  | succ fuel ih =>
      cases hull with
      | nil => simp [addUpper]
      | cons b rest =>
          cases rest with
          | nil => simp [addUpper]
          | cons a tail =>
              simp only [addUpper]
              split
              · specialize ih (a :: tail)
                simp only [List.length_cons] at ih ⊢
                omega
              · simp only [List.length_cons]
                omega
/- If the next row does not reset the component, every start eligible
   through the current row remains eligible through the next row. -/
theorem eligible_extend (rows : Array Row) {i j : Nat}
    (hij : Eligible rows i j) (hnext : j + 1 < rows.size)
    (hreset : (rowAt rows (j + 1)).reset = false) :
    Eligible rows i (j + 1) := by
  rcases hij with ⟨hi, hj, hij, hresets⟩
  refine ⟨hi, by omega, by omega, ?_⟩
  intro k hik hk
  by_cases hkj : k ≤ j
  · exact hresets k hik hkj
  · have hkeq : k = j + 1 := by omega
    simpa [hkeq] using hreset

/- Insertion only retains old hull entries and adds the supplied entry.
   This is the membership component of the scan's component invariant. -/
theorem addUpper_members_subset (fuel : Nat) (entry : Entry)
    (hull : List Entry) :
    ∀ e ∈ (addUpper fuel entry hull).1, e = entry ∨ e ∈ hull := by
  induction fuel generalizing hull with
  | zero =>
      intro e he
      simp only [addUpper, List.mem_cons] at he
      rcases he with rfl | he
      · exact Or.inl rfl
      · exact Or.inr he
  | succ fuel ih =>
      cases hull with
      | nil =>
          intro e he
          simp only [addUpper, List.mem_cons, List.not_mem_nil, or_false] at he
          exact Or.inl he
      | cons b rest =>
          cases rest with
          | nil =>
              intro e he
              simp [addUpper] at he
              rcases he with hEq | hEq
              · subst e
                exact Or.inl rfl
              · exact Or.inr (by simp [hEq])
          | cons a tail =>
              simp only [addUpper]
              split
              · intro e he
                have hmem := ih (a :: tail) e he
                rcases hmem with hentry | htail
                · exact Or.inl hentry
                · exact Or.inr (by simp [htail])
              · intro e he
                simp only [List.mem_cons] at he
                rcases he with hEq | hrest
                · subst e
                  exact Or.inl rfl
                · rcases hrest with hEq | htail
                  · exact Or.inr (by simp [hEq])
                  · exact Or.inr (by simp only [List.mem_cons]; exact Or.inr htail)
/- One scan iteration preserves the candidate-start invariant: after row j
   is inserted, each retained point is an eligible start for component j. -/
theorem scan_hull_step_candidates (rows : Array Row) (j : Nat)
    (hvalid : j < rows.size) (hpositive : 0 < j) (hull : List Entry)
    (hprev : ∀ e ∈ hull,
      e.index < j ∧ e.point = (rowAt rows e.index).p ∧
        Eligible rows e.index (j - 1)) :
    ∀ e ∈ (addUpper (rows.size + 1) ⟨j, (rowAt rows j).p⟩
      (if (rowAt rows j).reset then [] else hull)).1,
      e.index ≤ j ∧ e.point = (rowAt rows e.index).p ∧
        Eligible rows e.index j := by
  intro e he
  have hsubset := addUpper_members_subset
    (rows.size + 1) ⟨j, (rowAt rows j).p⟩
    (if (rowAt rows j).reset then [] else hull) e he
  rcases hsubset with hnew | hold
  · subst e
    change j ≤ j ∧ (rowAt rows j).p = (rowAt rows j).p ∧
      Eligible rows j j
    refine ⟨le_rfl, rfl, ?_⟩
    refine ⟨hvalid, hvalid, le_rfl, ?_⟩
    intro k hik hkj
    omega
  · by_cases hreset : (rowAt rows j).reset = true
    · rw [if_pos hreset] at hold
      simp at hold
    · have hfalse : (rowAt rows j).reset = false := by
        cases hr : (rowAt rows j).reset <;> simp_all
      rw [if_neg hreset] at hold
      have hprior := hprev e hold
      rcases hprior with ⟨helt, hepoint, heeligible⟩
      have hidx : j - 1 + 1 = j := by omega
      have hextend := eligible_extend rows heeligible (by omega)
        (by simpa [hidx] using hfalse)
      rw [hidx] at hextend
      exact ⟨by omega, hepoint, hextend⟩

def scanHullStep (rows : Array Row) (hull : List Entry) (j : Nat) :
    List Entry :=
  (addUpper (rows.size + 1) ⟨j, (rowAt rows j).p⟩
    (if (rowAt rows j).reset then [] else hull)).1

def scanHullPrefix (rows : Array Row) : Nat → List Entry
  | 0 => []
  | n + 1 => scanHullStep rows (scanHullPrefix rows n) n

/-- Induction invariant for the full prefix scan of hull updates. -/
theorem scanHullPrefix_candidates (rows : Array Row) (n : Nat)
    (hn : n ≤ rows.size) :
    (n = 0 → scanHullPrefix rows n = []) ∧
    (0 < n → ∀ e ∈ scanHullPrefix rows n,
      e.index < n ∧ e.point = (rowAt rows e.index).p ∧
        Eligible rows e.index (n - 1)) := by
  induction n with
  | zero =>
      constructor
      · intro _
        rfl
      · omega
  | succ n ih =>
      have hn' : n ≤ rows.size := by omega
      have ih' := ih hn'
      constructor
      · intro hzero
        omega
      · intro hpositive e he
        by_cases hnzero : n = 0
        · subst n
          have hnil : scanHullPrefix rows 0 = [] := rfl
          simp [scanHullPrefix, scanHullStep, addUpper] at he
          subst e
          refine ⟨by simp, rfl, ?_⟩
          refine ⟨by simp; omega, by simp; omega, le_rfl, ?_⟩
          intro k hik hkj
          omega
        · have hnpositive : 0 < n := by omega
          have hprev := ih'.2 hnpositive
          have hstep := scan_hull_step_candidates rows n (by omega)
            hnpositive (scanHullPrefix rows n) hprev
          rcases hstep e (by simpa [scanHullPrefix, scanHullStep] using he) with
            ⟨hindex, hpoint, heligible⟩
          exact ⟨by omega, hpoint, by simpa using heligible⟩
def scanStateStep (rows : Array Row) (state : ScanState) (j : Nat) :
    ScanState :=
  let row := rowAt rows j
  let prior := if row.reset then [] else state.hull
  let (updated, pushOps) :=
    addUpper (rows.size + 1) ⟨j, row.p⟩ prior
  let sorted := updated.reverse.toArray
  let (pos, queryOps) := minSlopeIndex sorted row.q
    (Nat.log2 (rows.size + 1) + 1) 0 (sorted.size - 1)
  let first := ((sorted[pos]?).getD default).index
  let best := match state.best with
    | none => some (first, j)
    | some (iOld, jOld) =>
        let pOld := (rowAt rows iOld).p
        let qOld := (rowAt rows jOld).q
        if slopeLE (rowAt rows first).p row.q pOld qOld then
          some (first, j)
        else some (iOld, jOld)
  { hull := updated, best := best,
    integerOps := state.integerOps + pushOps + queryOps + 32 }

theorem scan_eq_state_fold (rows : Array Row) :
    scan rows = (List.range rows.size).foldl (scanStateStep rows)
      ⟨[], none, 0⟩ := by
  rfl

theorem foldl_hull_projection (rows : Array Row) (js : List Nat)
    (state : ScanState) :
    ((js.foldl (scanStateStep rows) state).hull) =
      js.foldl (fun hull j => scanHullStep rows hull j) state.hull := by
  induction js generalizing state with
  | nil => rfl
  | cons j js ih =>
      change ((js.foldl (scanStateStep rows) (scanStateStep rows state j)).hull) =
        js.foldl (fun hull j => scanHullStep rows hull j)
          (scanStateStep rows state j).hull
      rw [ih]

theorem scan_hull_is_hull_fold (rows : Array Row) :
    (scan rows).hull =
      (List.range rows.size).foldl
        (fun hull j => scanHullStep rows hull j) [] := by
  rw [scan_eq_state_fold, foldl_hull_projection]

theorem scanHullPrefix_eq_range_fold_of_le (rows : Array Row) :
    ∀ n, n ≤ rows.size →
      scanHullPrefix rows n =
        (List.range n).foldl
          (fun hull j => scanHullStep rows hull j) [] := by
  intro n
  induction n with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, scanHullPrefix]
      rw [ih (by omega)]

theorem scanHullPrefix_eq_range_fold (rows : Array Row) :
    scanHullPrefix rows rows.size =
      (List.range rows.size).foldl
        (fun hull j => scanHullStep rows hull j) [] :=
  scanHullPrefix_eq_range_fold_of_le rows rows.size le_rfl

theorem scan_hull_candidates (rows : Array Row) :
    (rows.size = 0 → (scan rows).hull = []) ∧
    (0 < rows.size → ∀ e ∈ (scan rows).hull,
      e.index < rows.size ∧ e.point = (rowAt rows e.index).p ∧
        Eligible rows e.index (rows.size - 1)) := by
  have heq := scan_hull_is_hull_fold rows
  rw [← scanHullPrefix_eq_range_fold rows] at heq
  rw [heq]
  constructor
  · intro hsize
    simp [hsize, scanHullPrefix]
  · intro hsize e he
    have hprefix := (scanHullPrefix_candidates rows rows.size
      (le_rfl)).2 hsize e he
    exact hprefix
theorem addUpper_push_potential (fuel : Nat) (entry : Entry)
    (hull : List Entry) (hfuel : hull.length ≤ fuel) :
    (addUpper fuel entry hull).2 +
        16 * (addUpper fuel entry hull).1.length ≤
      16 * hull.length + 32 := by
  induction fuel generalizing hull with
  | zero =>
      have hnil : hull = [] := by
        cases hull with
        | nil => rfl
        | cons b rest => simp at hfuel
      subst hull
      simp [addUpper]
  | succ fuel ih =>
      cases hull with
      | nil => simp [addUpper]
      | cons b rest =>
          cases rest with
          | nil => simp [addUpper]
          | cons a tail =>
              simp only [addUpper]
              split
              · have htail : (a :: tail).length ≤ fuel := by
                  simp only [List.length_cons] at hfuel ⊢
                  omega
                have hbound := ih (a :: tail) htail
                simp only [List.length_cons] at hbound ⊢
                omega
              · simp only [List.length_cons]
                omega
theorem scanHullStep_length (rows : Array Row) (hull : List Entry)
    (j : Nat) :
    (scanHullStep rows hull j).length ≤ hull.length + 1 := by
  unfold scanHullStep
  have hbound := addUpper_length_bound (rows.size + 1)
    ⟨j, (rowAt rows j).p⟩
    (if (rowAt rows j).reset then [] else hull)
  by_cases hreset : (rowAt rows j).reset
  · simp [hreset] at hbound ⊢
    omega
  · simp [hreset] at hbound ⊢
    omega

theorem scanHullPrefix_length (rows : Array Row) (n : Nat) :
    (scanHullPrefix rows n).length ≤ n := by
  induction n with
  | zero => simp [scanHullPrefix]
  | succ n ih =>
      simp only [scanHullPrefix]
      have hstep := scanHullStep_length rows (scanHullPrefix rows n) n
      omega

theorem scanHullStep_push_potential (rows : Array Row) (hull : List Entry)
    (j : Nat) (hhull : hull.length ≤ rows.size) :
    let prior := if (rowAt rows j).reset then [] else hull
    let updated := addUpper (rows.size + 1) ⟨j, (rowAt rows j).p⟩ prior
    updated.2 + 16 * updated.1.length ≤ 16 * prior.length + 32 := by
  dsimp
  apply addUpper_push_potential
  by_cases hreset : (rowAt rows j).reset
  · simp [hreset]
  · simp [hreset]
    omega
theorem scanHullPrefix_push_potential (rows : Array Row) (n : Nat)
    (hn : n < rows.size) :
    let old := scanHullPrefix rows n
    let prior := if (rowAt rows n).reset then [] else old
    let updated := addUpper (rows.size + 1) ⟨n, (rowAt rows n).p⟩ prior
    updated.2 + 16 * updated.1.length ≤ 16 * prior.length + 32 := by
  dsimp
  apply scanHullStep_push_potential rows (scanHullPrefix rows n) n
  have hlen := scanHullPrefix_length rows n
  omega
theorem slopeLE_trans (a b c q : Point)
    (hab : slopeLE a q b q = true)
    (hbc : slopeLE b q c q = true)
    (haq : a.x < q.x) (hbq : b.x < q.x) (hcq : c.x < q.x) :
    slopeLE a q c q = true := by
  have hd₁ : 0 < q.x - a.x := by omega
  have hd₂ : 0 < q.x - b.x := by omega
  have hd₃ : 0 < q.x - c.x := by omega
  have hab' : (q.y - a.y) * (q.x - b.x) ≤
      (q.y - b.y) * (q.x - a.x) := by
    simpa [slopeLE] using hab
  have hbc' : (q.y - b.y) * (q.x - c.x) ≤
      (q.y - c.y) * (q.x - b.x) := by
    simpa [slopeLE] using hbc
  have h1 := mul_le_mul_of_nonneg_right hab' (le_of_lt hd₃)
  have h2 := mul_le_mul_of_nonneg_right hbc' (le_of_lt hd₁)
  have hcross :
      (q.y - a.y) * (q.x - b.x) * (q.x - c.x) ≤
        (q.y - c.y) * (q.x - b.x) * (q.x - a.x) := by
    nlinarith [h1, h2]
  have hcancel :
      (q.y - a.y) * (q.x - c.x) ≤
        (q.y - c.y) * (q.x - a.x) := by
    by_contra hnot
    have hstrict :
        (q.y - c.y) * (q.x - a.x) <
          (q.y - a.y) * (q.x - c.x) := lt_of_not_ge hnot
    have hmul := mul_lt_mul_of_pos_right hstrict hd₂
    nlinarith [hcross, hmul]
  simpa [slopeLE] using hcancel

/-- Every old entry remains represented, in slope order, after insertion.
    A popped middle point is dominated by an endpoint; if that endpoint is
    popped later, transitivity carries the domination to a final entry. -/
theorem addUpper_slope_dominates (fuel : Nat) (entry : Entry)
    (hull : List Entry) (q : Point)
    (hordered : hull.Pairwise (fun e f => f.point.x < e.point.x))
    (hnew : ∀ e ∈ hull, e.point.x < entry.point.x)
    (hq : entry.point.x < q.x) :
    ∀ e ∈ hull, ∃ f ∈ (addUpper fuel entry hull).1,
      slopeLE f.point q e.point q = true := by
  induction fuel generalizing hull with
  | zero =>
      intro e he
      exact ⟨e, by simp [addUpper, he], by simp [slopeLE]⟩
  | succ fuel ih =>
      cases hull with
      | nil => intro e he; simp at he
      | cons b rest =>
          cases rest with
          | nil =>
              intro e he
              have heq : e = b := by simpa using he
              subst e
              exact ⟨b, by simp [addUpper], by simp [slopeLE]⟩
          | cons a tail =>
              have hp := List.pairwise_cons.mp hordered
              simp only [addUpper]
              split
              · rename_i hturn
                have hnewTail : ∀ e ∈ a :: tail, e.point.x < entry.point.x := by
                  intro e he
                  exact hnew e (by
                    simp only [List.mem_cons]
                    exact Or.inr (by simpa using he))
                have htailOrder := hp.2
                have htailDom : ∀ e ∈ a :: tail,
                    ∃ f ∈ (addUpper fuel entry (a :: tail)).1,
                      slopeLE f.point q e.point q = true :=
                  ih (a :: tail) htailOrder hnewTail
                intro e he
                rcases List.mem_cons.mp he with hEq | heTail
                · subst e
                  have hxab : a.point.x < b.point.x := hp.1 a (by simp)
                  have hxbc : b.point.x < entry.point.x := hnew b (by simp)
                  have hlocal := orientation_middle_slopeLE
                    a.point b.point entry.point q hxab hxbc hq hturn
                  rcases hlocal with hleft | hright
                  · obtain ⟨f, hf, hfa⟩ := htailDom a (by simp)
                    have hfq : f.point.x < q.x := by
                      have hmem := addUpper_members_subset fuel entry (a :: tail) f hf
                      rcases hmem with hnewEq | hold
                      · subst f
                        exact hq
                      · exact lt_trans
                          (hnew f (by
                            simp only [List.mem_cons]
                            exact Or.inr (by simpa using hold))) hq
                    have haq : a.point.x < q.x := by omega
                    have hbq : b.point.x < q.x := by omega
                    have hdom := slopeLE_trans f.point a.point b.point q
                      hfa hleft hfq haq hbq
                    exact ⟨f, hf, hdom⟩
                  · exact ⟨entry, addUpper_entry_mem fuel entry (a :: tail),
                      by simpa [slopeLE] using hright⟩
                · obtain ⟨f, hf, hfe⟩ := htailDom e heTail
                  exact ⟨f, hf, hfe⟩
              · intro e he
                exact ⟨e, by simp [he], by simp [slopeLE]⟩
theorem scanHullPrefix_geometry (rows : Array Row) (hvalid : ValidRows rows)
    (n : Nat) (hn : n ≤ rows.size) :
    (n = 0 → scanHullPrefix rows n = []) ∧
    (0 < n →
      (scanHullPrefix rows n).Pairwise
        (fun e f => f.point.x < e.point.x) ∧
      UpperTurns (scanHullPrefix rows n)) := by
  induction n with
  | zero =>
      constructor
      · intro _
        rfl
      · omega
  | succ n ih =>
      have hn' : n ≤ rows.size := by omega
      have ih' := ih hn'
      constructor
      · intro hzero
        omega
      · intro hpositive
        have hprevCand := (scanHullPrefix_candidates rows n hn').2
        have hprevOrder : (scanHullPrefix rows n).Pairwise
            (fun e f => f.point.x < e.point.x) := by
          by_cases hnzero : n = 0
          · simp [hnzero, scanHullPrefix]
          · exact (ih'.2 (by omega)).1
        have hprevTurns : UpperTurns (scanHullPrefix rows n) := by
          by_cases hnzero : n = 0
          · simp [hnzero, scanHullPrefix, UpperTurns]
          · exact (ih'.2 (by omega)).2
        let prior := if (rowAt rows n).reset then [] else scanHullPrefix rows n
        have hpriorOrder : prior.Pairwise
            (fun e f => f.point.x < e.point.x) := by
          by_cases hreset : (rowAt rows n).reset
          · simp [prior, hreset]
          · simp [prior, hreset]
            exact hprevOrder
        have hpriorTurns : UpperTurns prior := by
          by_cases hreset : (rowAt rows n).reset
          · simp [prior, hreset, UpperTurns]
          · simpa [prior, hreset] using hprevTurns
        have hnew : ∀ e ∈ prior, e.point.x < (rowAt rows n).p.x := by
          intro e he
          by_cases hreset : (rowAt rows n).reset
          · simp [prior, hreset] at he
          · have heold : e ∈ scanHullPrefix rows n := by
              simpa [prior, hreset] using he
            by_cases hnzero : n = 0
            · simp [hnzero, scanHullPrefix] at heold
            · have hmem := hprevCand (by omega) e heold
              rcases hmem with ⟨helt, hepoint, heeligible⟩
              have hfalse : (rowAt rows n).reset = false := by
                cases hr : (rowAt rows n).reset <;> simp_all
              have hidx : n - 1 + 1 = n := by omega
              have hextend := eligible_extend rows heeligible (by omega)
                (by simpa [hidx] using hfalse)
              rw [hidx] at hextend
              rcases hvalid with ⟨_, hinc⟩
              have hxy := hinc e.index n (by omega) hextend
              simpa [hepoint]
        have hlen : prior.length ≤ rows.size + 1 := by
          by_cases hreset : (rowAt rows n).reset
          · simp [prior, hreset]
          · simp [prior, hreset]
            have hplen := scanHullPrefix_length rows n
            omega
        have horderedOut := addUpper_preserves_x_order
          (rows.size + 1) ⟨n, (rowAt rows n).p⟩ prior hpriorOrder hnew
        have hturnsOut := addUpper_preserves_upper_turns
          (rows.size + 1) ⟨n, (rowAt rows n).p⟩ prior hpriorTurns hlen
        simpa [scanHullPrefix, scanHullStep, prior] using
          And.intro horderedOut hturnsOut
theorem scan_hull_geometry (rows : Array Row) (hvalid : ValidRows rows) :
    (scan rows).hull.Pairwise (fun e f => f.point.x < e.point.x) ∧
      UpperTurns (scan rows).hull := by
  have heq := scan_hull_is_hull_fold rows
  rw [← scanHullPrefix_eq_range_fold rows] at heq
  rw [heq]
  by_cases hsize : rows.size = 0
  · simp [hsize, scanHullPrefix, UpperTurns]
  · exact (scanHullPrefix_geometry rows hvalid rows.size le_rfl).2
      (by omega)
theorem scanHullPrefix_slope_coverage (rows : Array Row)
    (hvalid : ValidRows rows) (n : Nat) (hn : n ≤ rows.size) :
    ∀ q, (n = 0 ∨ (rowAt rows (n - 1)).p.x < q.x) →
      ∀ i, i < n → Eligible rows i (n - 1) →
        (rowAt rows i).p.x < q.x →
        ∃ e ∈ scanHullPrefix rows n,
          slopeLE e.point q (rowAt rows i).p q = true := by
  induction n with
  | zero =>
      intro q hq i hi
      omega
  | succ n ih =>
      have hn' : n ≤ rows.size := by omega
      intro q hq i hi helig hiq
      have hqCurrent : (rowAt rows n).p.x < q.x := by
        rcases hq with hz | hq'
        · omega
        · exact hq'
      by_cases hieq : i = n
      · subst i
        refine ⟨⟨n, (rowAt rows n).p⟩,
          ?_, by simp [slopeLE]⟩
        exact addUpper_entry_mem (rows.size + 1) ⟨n, (rowAt rows n).p⟩
          (if (rowAt rows n).reset then [] else scanHullPrefix rows n)
      · have hin : i < n := by omega
        by_cases hreset : (rowAt rows n).reset = true
        · rcases helig with ⟨hiSize, hnSize, hle, hresets⟩
          have hresetFalse := hresets n (by omega) (by omega)
          rw [hreset] at hresetFalse
          contradiction
        · have hfalse : (rowAt rows n).reset = false := by
            cases hr : (rowAt rows n).reset <;> simp_all
          have hprevEligible : Eligible rows i (n - 1) := by
            rcases helig with ⟨hiSize, hnSize, hle, hresets⟩
            refine ⟨hiSize, by omega, by omega, ?_⟩
            intro k hik hkn
            exact hresets k hik (by omega)
          have hlastEligible : Eligible rows (n - 1) n := by
            refine ⟨by omega, by omega, by omega, ?_⟩
            intro k hik hkn
            have hkeq : k = n := by omega
            simpa [hkeq] using hfalse
          have hrows := hvalid
          rcases hrows with ⟨_, hinc⟩
          have hlastX := hinc (n - 1) n (by omega) hlastEligible
          have hlastQ : (rowAt rows (n - 1)).p.x < q.x :=
            lt_trans hlastX hqCurrent
          obtain ⟨e, he, hstart⟩ :=
            ih hn' q (Or.inr hlastQ) i hin hprevEligible hiq
          have hgeom := (scanHullPrefix_geometry rows
            (by exact ⟨by omega, hinc⟩) n hn').2 (by omega)
          have hnew : ∀ e ∈ scanHullPrefix rows n,
              e.point.x < (rowAt rows n).p.x := by
            intro e he
            have hmem := (scanHullPrefix_candidates rows n hn').2
              (by omega) e he
            rcases hmem with ⟨helt, hepoint, heeligible⟩
            have hidx : n - 1 + 1 = n := by omega
            have hextend := eligible_extend rows heeligible (by omega)
              (by simpa [hidx] using hfalse)
            rw [hidx] at hextend
            have hxi := hinc e.index n (by omega) hextend
            simpa [hepoint] using hxi
          have hdom := addUpper_slope_dominates (rows.size + 1)
            ⟨n, (rowAt rows n).p⟩ (scanHullPrefix rows n) q
            hgeom.1 hnew hqCurrent e he
          obtain ⟨f, hf, hfe⟩ := hdom
          have hfq : f.point.x < q.x := by
            have hmem := addUpper_members_subset (rows.size + 1)
              ⟨n, (rowAt rows n).p⟩ (scanHullPrefix rows n) f hf
            rcases hmem with hnewEq | hold
            · subst f
              exact hqCurrent
            · exact lt_trans (hnew f hold) hqCurrent
          have heq : e.point.x < q.x :=
            lt_trans (hnew e he) hqCurrent
          exact ⟨f, by simpa [scanHullPrefix, scanHullStep, hfalse] using hf,
            slopeLE_trans f.point e.point (rowAt rows i).p q
              hfe hstart hfq heq hiq⟩
theorem slopeLE_reverse_of_false (a b q : Point)
    (hfalse : slopeLE a q b q = false) :
    slopeLE b q a q = true := by
  have hnot :
      ¬ ((q.y - a.y) * (q.x - b.x) ≤
        (q.y - b.y) * (q.x - a.x)) := by
    simpa [slopeLE] using hfalse
  have hrev :
      (q.y - b.y) * (q.x - a.x) ≤
        (q.y - a.y) * (q.x - b.x) :=
    le_of_lt (lt_of_not_ge hnot)
  simpa [slopeLE] using hrev

theorem array_slopeLE_chain_forward (hull : Array Entry) (q : Point)
    (hright : ∀ i, i < hull.size →
      (arrayEntryAt hull i).point.x < q.x)
    (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi < hull.size)
    (hbits : ∀ k, lo ≤ k → k < hi → arrayRiseAt hull q k) :
    slopeLE (arrayEntryAt hull lo).point q
      (arrayEntryAt hull hi).point q = true := by
  induction hi generalizing lo with
  | zero =>
      have heq : lo = 0 := by omega
      subst lo
      simp [slopeLE]
  | succ hi ih =>
      by_cases heq : lo = hi + 1
      · subst lo
        simp [slopeLE]
      · have hlohi : lo ≤ hi := by omega
        have hrest := ih lo hlohi (by omega)
          (by
            intro k hkl hkh
            exact hbits k hkl (by omega))
        have hlast := hbits hi (by omega) (by omega)
        exact slopeLE_trans (arrayEntryAt hull lo).point
          (arrayEntryAt hull hi).point
          (arrayEntryAt hull (hi + 1)).point q
          hrest (by simpa [arrayRiseAt] using hlast)
          (hright lo (by omega)) (hright hi (by omega))
          (hright (hi + 1) hhi)

theorem array_slopeLE_chain_backward (hull : Array Entry) (q : Point)
    (hright : ∀ i, i < hull.size →
      (arrayEntryAt hull i).point.x < q.x)
    (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi < hull.size)
    (hbits : ∀ k, lo ≤ k → k < hi → ¬ arrayRiseAt hull q k) :
    slopeLE (arrayEntryAt hull hi).point q
      (arrayEntryAt hull lo).point q = true := by
  induction hi generalizing lo with
  | zero =>
      have heq : lo = 0 := by omega
      subst lo
      simp [slopeLE]
  | succ hi ih =>
      by_cases heq : lo = hi + 1
      · subst lo
        simp [slopeLE]
      · have hlohi : lo ≤ hi := by omega
        have hrest := ih lo hlohi (by omega)
          (by
            intro k hkl hkh
            exact hbits k hkl (by omega))
        have hnot := hbits hi (by omega) (by omega)
        have hfalse : slopeLE (arrayEntryAt hull hi).point q
            (arrayEntryAt hull (hi + 1)).point q = false := by
          cases hv : slopeLE (arrayEntryAt hull hi).point q
              (arrayEntryAt hull (hi + 1)).point q with
          | false => rfl
          | true =>
              exact False.elim (hnot (by simpa [arrayRiseAt] using hv))
        have hstep := slopeLE_reverse_of_false
          (arrayEntryAt hull hi).point (arrayEntryAt hull (hi + 1)).point q hfalse
        exact slopeLE_trans (arrayEntryAt hull (hi + 1)).point
          (arrayEntryAt hull hi).point (arrayEntryAt hull lo).point q
          hstep hrest (hright (hi + 1) hhi)
          (hright hi (by omega)) (hright lo (by omega))

theorem FirstRiseSpec_global_minimum (hull : Array Entry) (q : Point)
    (hright : ∀ i, i < hull.size →
      (arrayEntryAt hull i).point.x < q.x)
    (hstep : ∀ i, i + 2 < hull.size →
      arrayRiseAt hull q i → arrayRiseAt hull q (i + 1))
    (lo hi pos : Nat) (hhi : hi < hull.size)
    (hspec : FirstRiseSpec hull q lo hi pos) :
    ∀ k, lo ≤ k → k ≤ hi →
      slopeLE (arrayEntryAt hull pos).point q
        (arrayEntryAt hull k).point q = true := by
  rcases hspec with ⟨hloPos, hposHi, hno, hup⟩
  intro k hloK hkHi
  by_cases hposK : pos ≤ k
  · by_cases heq : pos = k
    · subst k
      simp [slopeLE]
    · have hposLt : pos < hi := by omega
      have hrisePos : arrayRiseAt hull q pos := hup hposLt
      have hbits : ∀ r, pos ≤ r → r < k → arrayRiseAt hull q r := by
        intro r hpr hrk
        exact arrayRiseAt_mono hull q hstep hpr
          (by omega) hrisePos
      exact array_slopeLE_chain_forward hull q hright pos k hposK
        (by omega) hbits
  · have hkPos : k < pos := by omega
    have hbits : ∀ r, k ≤ r → r < pos → ¬ arrayRiseAt hull q r := by
      intro r hkr hrp
      exact hno r (by omega) hrp
    exact array_slopeLE_chain_backward hull q hright k pos
      (by omega) (by omega) hbits
theorem minSlopeIndex_hull_global_minimum (hull : Array Entry) (q : Point)
    (hordered : ∀ i, i + 2 < hull.size →
      (arrayEntryAt hull i).point.x < (arrayEntryAt hull (i + 1)).point.x ∧
      (arrayEntryAt hull (i + 1)).point.x < (arrayEntryAt hull (i + 2)).point.x)
    (hturn : ∀ i, i + 2 < hull.size →
      orientation (arrayEntryAt hull i).point
        (arrayEntryAt hull (i + 1)).point (arrayEntryAt hull (i + 2)).point < 0)
    (hright : ∀ i, i < hull.size →
      (arrayEntryAt hull i).point.x < q.x)
    (fuel lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi < hull.size)
    (hfuel : hi - lo < 2 ^ fuel) :
    ∀ k, lo ≤ k → k ≤ hi →
      slopeLE (arrayEntryAt hull (minSlopeIndex hull q fuel lo hi).1).point q
        (arrayEntryAt hull k).point q = true := by
  have hspec := minSlopeIndex_hull_firstRise hull q
    hordered hturn hright fuel lo hi hlo hhi hfuel
  exact FirstRiseSpec_global_minimum hull q hright
    (array_slopeLE_step hull q hordered hturn hright) lo hi
    (minSlopeIndex hull q fuel lo hi).1 hhi hspec
theorem reverseList_x_strict (hull : List Entry)
    (hordered : hull.Pairwise (fun e f => f.point.x < e.point.x)) :
    ∀ i j, i < j → j < hull.length →
      ((hull.reverse[i]?).getD default).point.x <
        ((hull.reverse[j]?).getD default).point.x := by
  have hrev : hull.reverse.Pairwise
      (fun e f => e.point.x < f.point.x) :=
    List.pairwise_reverse.mpr hordered
  intro i j hij hj
  have hi : i < hull.reverse.length := by simp; omega
  have hj' : j < hull.reverse.length := by simp; omega
  have hpair := (List.pairwise_iff_getElem.mp hrev) i j hi hj' hij
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj'] using hpair
end OrderedConvexHullExactSlope

-- Source module: HullIndexBridge
namespace OrderedConvexHullExactSlope

private theorem newestTurns_index (xs : List Entry) (hx : UpperTurns xs)
    (k : ℕ) (hk : k + 2 < xs.length) :
    orientation ((xs[k + 2]?).getD default).point ((xs[k + 1]?).getD default).point
      ((xs[k]?).getD default).point < 0 := by
  induction k generalizing xs with
  | zero =>
    rcases xs with _ | ⟨c, _ | ⟨b, _ | ⟨a, tail⟩⟩⟩
    all_goals simp only [List.length_nil, List.length_cons] at hk
    all_goals try omega
    exact hx.1
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons e l =>
      have hlt : k + 2 < l.length := by simp at hk; omega
      simpa only [Nat.succ_add, List.getElem?_cons_succ] using
        (ih l (upperTurns_tail hx) hlt)

private theorem reverse_entry_at {xs : List Entry} {k : ℕ} (hk : k < xs.length) :
    ((xs.reverse[k]?).getD default) = ((xs[xs.length - 1 - k]?).getD default) := by
  have hk' : k < xs.reverse.length := by simpa using hk
  rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (by omega : xs.length - 1 - k < xs.length),
    List.getElem_reverse]

/-- The binary-search result on a scanned row's increasing-x hull is an
eligible start and has minimum slope among every eligible start. -/
theorem query_at_row_optimal (rows : Array Row) (hvalid : ValidRows rows)
    (j : Nat) (hj : j < rows.size) :
    let hull := (scanHullPrefix rows (j + 1)).reverse.toArray
    let pos := (minSlopeIndex hull (rowAt rows j).q
      (Nat.log2 (rows.size + 1) + 1) 0 (hull.size - 1)).1
    let first := ((hull[pos]?).getD default).index
    Eligible rows first j ∧
      ∀ i, Eligible rows i j →
        slopeLE (rowAt rows first).p (rowAt rows j).q
          (rowAt rows i).p (rowAt rows j).q = true := by
  dsimp only
  let source := scanHullPrefix rows (j + 1)
  let hull := source.reverse.toArray
  let fuel := Nat.log2 (rows.size + 1) + 1
  let pos := (minSlopeIndex hull (rowAt rows j).q fuel 0 (hull.size - 1)).1
  let q := (rowAt rows j).q
  have hjle : j + 1 ≤ rows.size := by omega
  have hsourcepos := (scanHullPrefix_candidates rows (j + 1) hjle).2 (by omega)
  have hgeom := (scanHullPrefix_geometry rows hvalid (j + 1) hjle).2 (by omega)
  have hsize : hull.size = source.length := by simp [hull]
  have hget (k : ℕ) : arrayEntryAt hull k = (source.reverse[k]?).getD default := by
    rw [arrayEntryAt, List.getElem?_toArray]
  have hm (k : ℕ) (hk : k < hull.size) : arrayEntryAt hull k ∈ source := by
    have hk' : k < source.reverse.length := by simpa [hsize] using hk
    rw [hget, List.getElem?_eq_getElem hk', Option.getD_some]
    exact List.mem_reverse.mp (List.getElem_mem hk')
  have hstart : ⟨j, (rowAt rows j).p⟩ ∈ source := by
    exact addUpper_entry_mem (rows.size + 1) ⟨j, (rowAt rows j).p⟩
      (if (rowAt rows j).reset then [] else scanHullPrefix rows j)
  have hs : 0 < hull.size := hsize ▸ List.length_pos_of_mem hstart
  have hbound : hull.size ≤ rows.size := by
    rw [hsize]
    exact (scanHullPrefix_length rows (j + 1)).trans hjle
  have hright (k : ℕ) (hk : k < hull.size) : (arrayEntryAt hull k).point.x < q.x := by
    obtain ⟨_, he, helig⟩ := hsourcepos _ (hm k hk)
    rw [he]
    exact eligible_start_left_end_x rows hvalid (by simpa using helig)
  have hordered (k : ℕ) (hk : k + 2 < hull.size) :
      (arrayEntryAt hull k).point.x < (arrayEntryAt hull (k + 1)).point.x ∧
      (arrayEntryAt hull (k + 1)).point.x < (arrayEntryAt hull (k + 2)).point.x := by
    have hx := reverseList_x_strict source hgeom.1
    rw [hget, hget (k + 1), hget (k + 2)]
    exact ⟨hx k (k + 1) (by omega) (by omega), hx (k + 1) (k + 2) (by omega) (by omega)⟩
  have hturn (k : ℕ) (hk : k + 2 < hull.size) :
      orientation (arrayEntryAt hull k).point (arrayEntryAt hull (k + 1)).point
        (arrayEntryAt hull (k + 2)).point < 0 := by
    let a := source.length - 1 - (k + 2)
    have ha : a + 2 < source.length := by dsimp [a]; omega
    rw [hget, hget (k + 1), hget (k + 2), reverse_entry_at (by omega),
      reverse_entry_at (by omega), reverse_entry_at (by omega)]
    rw [show source.length - 1 - k = a + 2 by dsimp [a]; omega,
      show source.length - 1 - (k + 1) = a + 1 by dsimp [a]; omega]
    exact newestTurns_index source hgeom.2 a ha
  have hhi : hull.size - 1 < hull.size := by omega
  have hfuel : hull.size - 1 - 0 < 2 ^ fuel := by
    have hp := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (rows.size + 1)
    rw [← Nat.log2_eq_log_two] at hp
    exact lt_of_le_of_lt (by omega) hp
  have hpos : pos ≤ hull.size - 1 := (minSlopeIndex_bounds hull q fuel 0 _ (Nat.zero_le _)).2
  obtain ⟨_, hp, he⟩ := hsourcepos _ (hm pos (hpos.trans_lt hhi))
  change Eligible rows (arrayEntryAt hull pos).index j ∧
    ∀ i, Eligible rows i j →
      slopeLE (rowAt rows (arrayEntryAt hull pos).index).p q (rowAt rows i).p q = true
  refine ⟨by simpa using he, ?_⟩
  intro i hi
  have hiq := eligible_start_left_end_x rows hvalid hi
  obtain ⟨e, hem, heq⟩ := scanHullPrefix_slope_coverage rows hvalid (j + 1) hjle q
    (Or.inr (by simpa using hvalid.1 j hj)) i (by have := hi.2.2.1; omega)
    (by simpa using hi) hiq
  obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem (List.mem_reverse.mpr hem : e ∈ source.reverse)
  have hk' : k < hull.size := by simpa [hsize] using hk
  have he' : arrayEntryAt hull k = e := by
    rwa [hget, List.getElem?_eq_getElem hk, Option.getD_some]
  have hbinary := minSlopeIndex_hull_global_minimum hull q hordered hturn hright fuel 0 _
    (Nat.zero_le _) hhi hfuel k (Nat.zero_le _) (by omega)
  have hcomp := slopeLE_trans (arrayEntryAt hull pos).point (arrayEntryAt hull k).point
    (rowAt rows i).p q hbinary (by rwa [he']) (hright pos (by omega)) (hright k hk') hiq
  simpa only [hp] using hcomp

end OrderedConvexHullExactSlope

-- Source module: HullGlobal
namespace OrderedConvexHullExactSlope

private theorem slopeLE_chain (p₁ q₁ p₂ q₂ p₃ q₃ : Point)
    (h12 : slopeLE p₁ q₁ p₂ q₂ = true) (h23 : slopeLE p₂ q₂ p₃ q₃ = true)
    (h1 : p₁.x < q₁.x) (h2 : p₂.x < q₂.x) (h3 : p₃.x < q₃.x) :
    slopeLE p₁ q₁ p₃ q₃ = true := by
  simp only [slopeLE, decide_eq_true_eq] at h12 h23 ⊢
  have ha := mul_le_mul_of_nonneg_right h12 (show 0 ≤ q₃.x - p₃.x by omega)
  have hb := mul_le_mul_of_nonneg_right h23 (show 0 ≤ q₁.x - p₁.x by omega)
  have hcross : (q₁.y - p₁.y) * (q₃.x - p₃.x) * (q₂.x - p₂.x) ≤
      (q₃.y - p₃.y) * (q₁.x - p₁.x) * (q₂.x - p₂.x) := by
    nlinarith [ha, hb]
  exact le_of_mul_le_mul_right hcross (show 0 < q₂.x - p₂.x by omega)

private def comparePair (rows : Array Row) (i j a b : ℕ) : Bool :=
  slopeLE (rowAt rows i).p (rowAt rows j).q (rowAt rows a).p (rowAt rows b).q

private theorem comparePair_chain (rows : Array Row) (hValid : ValidRows rows)
    {i j a b c d : ℕ} (hij : Eligible rows i j) (hab : Eligible rows a b)
    (hcd : Eligible rows c d) (h₁ : comparePair rows i j a b = true)
    (h₂ : comparePair rows a b c d = true) : comparePair rows i j c d = true :=
  slopeLE_chain _ _ _ _ _ _ h₁ h₂ (eligible_start_left_end_x rows hValid hij)
    (eligible_start_left_end_x rows hValid hab) (eligible_start_left_end_x rows hValid hcd)

private theorem comparePair_reverse_of_not (rows : Array Row) (i j a b : ℕ)
    (h : ¬ comparePair rows i j a b = true) : comparePair rows a b i j = true := by
  simp only [comparePair, slopeLE, decide_eq_true_eq] at h ⊢
  exact le_of_lt (lt_of_not_ge h)

private def fullPrefix (rows : Array Row) (k : ℕ) : ScanState :=
  (List.range k).foldl (scanStateStep rows) ⟨[], none, 0⟩

private theorem fullPrefix_succ (rows : Array Row) (j : ℕ) :
    fullPrefix rows (j + 1) = scanStateStep rows (fullPrefix rows j) j := by
  simp [fullPrefix, List.range_succ, List.foldl_append]

private theorem fullPrefix_hull (rows : Array Row) (n : ℕ) (hn : n ≤ rows.size) :
    (fullPrefix rows n).hull = scanHullPrefix rows n := by
  unfold fullPrefix
  rw [foldl_hull_projection, scanHullPrefix_eq_range_fold_of_le rows n hn]

private def queryFirst (rows : Array Row) (j : ℕ) : ℕ :=
  let hull := (scanHullPrefix rows (j + 1)).reverse.toArray
  let pos := (minSlopeIndex hull (rowAt rows j).q
    (Nat.log2 (rows.size + 1) + 1) 0 (hull.size - 1)).1
  ((hull[pos]?).getD default).index

private theorem fullPrefix_best_succ (rows : Array Row) (j : ℕ) (hj : j ≤ rows.size) :
    (fullPrefix rows (j + 1)).best =
      match (fullPrefix rows j).best with
      | none => some (queryFirst rows j, j)
      | some (i, k) => if comparePair rows (queryFirst rows j) j i k then
          some (queryFirst rows j, j) else some (i, k) := by
  rw [fullPrefix_succ, scanStateStep]
  simp only [fullPrefix_hull rows j hj, queryFirst, scanHullPrefix, scanHullStep, comparePair]
  rcases (fullPrefix rows j).best with _ | ⟨i, k⟩ <;> rfl

private def BestAt (rows : Array Row) (n : ℕ) : Prop :=
  (n = 0 → (fullPrefix rows n).best = none) ∧
  (0 < n → ∃ i j, (fullPrefix rows n).best = some (i, j) ∧ j < n ∧
    Eligible rows i j ∧ ∀ a b, b < n → Eligible rows a b → comparePair rows i j a b = true)

private theorem fullPrefix_best (rows : Array Row) (hValid : ValidRows rows)
    (hQuery : ∀ j, j < rows.size → Eligible rows (queryFirst rows j) j ∧
      ∀ i, Eligible rows i j → comparePair rows (queryFirst rows j) j i j = true)
    (n : ℕ) (hn : n ≤ rows.size) : BestAt rows n := by
  induction n with
  | zero =>
    exact ⟨fun _ => rfl, fun h => (Nat.lt_irrefl 0 h).elim⟩
  | succ n ih =>
    have hs : n < rows.size := by omega
    have ih' := ih (Nat.le_of_lt hs)
    let first := queryFirst rows n
    have hQ := hQuery n hs
    have hstep := fullPrefix_best_succ rows n (Nat.le_of_lt hs)
    refine ⟨fun h => by omega, fun _ => ?_⟩
    by_cases hn0 : n = 0
    · refine ⟨first, n, ?_, by omega, hQ.1, ?_⟩
      · rw [hstep, ih'.1 hn0]
      · intro a b hb hE
        have hb0 : b = n := by omega
        subst b
        exact hQ.2 a hE
    · obtain ⟨i, j, hBest, hj, hE, hOld⟩ := ih'.2 (by omega)
      by_cases hNew : comparePair rows first n i j = true
      · refine ⟨first, n, ?_, by omega, hQ.1, ?_⟩
        · rw [hstep, hBest]
          simp [← show first = queryFirst rows n from rfl, hNew]
        · intro a b hb hAB
          by_cases hEq : b = n
          · subst b
            exact hQ.2 a hAB
          · exact comparePair_chain rows hValid hQ.1 hE hAB hNew (hOld a b (by omega) hAB)
      · refine ⟨i, j, ?_, by omega, hE, ?_⟩
        · rw [hstep, hBest]
          simp [← show first = queryFirst rows n from rfl, hNew]
        · intro a b hb hAB
          by_cases hEq : b = n
          · subst b
            exact comparePair_chain rows hValid hE hQ.1 hAB
              (comparePair_reverse_of_not rows first n i j hNew) (hQ.2 a hAB)
          · exact hOld a b (by omega) hAB

private def perRow (rows : Array Row) : ℕ := 16 * (Nat.log2 (rows.size + 1) + 2) + 64

/-- The hull length is a potential. A reset can only decrease it, and each
query uses no more than its charged binary-search fuel. -/
private theorem fullPrefix_budget (rows : Array Row) (n : ℕ) (hn : n ≤ rows.size) :
    (fullPrefix rows n).integerOps + 16 * (fullPrefix rows n).hull.length ≤ n * perRow rows := by
  induction n with
  | zero => simp [fullPrefix]
  | succ n ih =>
    have hs : n < rows.size := by omega
    let old := fullPrefix rows n
    let prior := if (rowAt rows n).reset then [] else old.hull
    let pair := addUpper (rows.size + 1) ⟨n, (rowAt rows n).p⟩ prior
    let sorted := pair.1.reverse.toArray
    let query := minSlopeIndex sorted (rowAt rows n).q
      (Nat.log2 (rows.size + 1) + 1) 0 (sorted.size - 1)
    have hprev := ih (Nat.le_of_lt hs)
    change old.integerOps + 16 * old.hull.length ≤ n * perRow rows at hprev
    have hp : pair.2 + 16 * pair.1.length ≤ 16 * prior.length + 32 := by
      exact scanHullStep_push_potential rows old.hull n (by
        change (fullPrefix rows n).hull.length ≤ rows.size
        rw [fullPrefix_hull rows n (Nat.le_of_lt hs)]
        exact (scanHullPrefix_length rows n).trans (Nat.le_of_lt hs))
    have hl : prior.length ≤ old.hull.length := by
      unfold prior
      split <;> simp
    have hq : query.2 ≤ 16 * (Nat.log2 (rows.size + 1) + 2) := minSlopeIndex_ops_bound _ _ _ _ _
    rw [fullPrefix_succ, Nat.add_mul n 1 (perRow rows), one_mul]
    change old.integerOps + pair.2 + query.2 + 32 + 16 * pair.1.length ≤ n * perRow rows + perRow rows
    unfold perRow at hprev ⊢
    omega

theorem scan_operations_bound (rows : Array Row) :
    (scan rows).integerOps ≤ 80 * (rows.size + 1) * (Nat.log2 (rows.size + 1) + 1) := by
  change (fullPrefix rows rows.size).integerOps ≤ _
  by_cases he : rows.size = 0
  · simp [he, fullPrefix]
  have hlog : 0 < Nat.log2 (rows.size + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_pos (by decide) (by omega)
  have hrow : perRow rows ≤ 80 * (Nat.log2 (rows.size + 1) + 1) := by
    unfold perRow; omega
  calc
    (fullPrefix rows rows.size).integerOps ≤
        (fullPrefix rows rows.size).integerOps + 16 * (fullPrefix rows rows.size).hull.length :=
      Nat.le_add_right _ _
    _ ≤ rows.size * perRow rows := fullPrefix_budget rows _ le_rfl
    _ ≤ (rows.size + 1) * (80 * (Nat.log2 (rows.size + 1) + 1)) :=
      Nat.mul_le_mul (Nat.le_succ _) hrow
    _ = _ := by ac_rfl

/-- The exact original claim follows from the specification of each query in
its actual hull, not from any alternate scan implementation. -/
theorem claim_of_row_query (hQuery : ∀ (rows : Array Row), ValidRows rows →
    ∀ j, j < rows.size →
      let hull := (scanHullPrefix rows (j + 1)).reverse.toArray
      let first := ((hull[(minSlopeIndex hull (rowAt rows j).q
        (Nat.log2 (rows.size + 1) + 1) 0 (hull.size - 1)).1]?).getD default).index
      Eligible rows first j ∧ ∀ i, Eligible rows i j →
        slopeLE (rowAt rows first).p (rowAt rows j).q (rowAt rows i).p (rowAt rows j).q = true) : Claim := by
  refine ⟨countsRows_valid, ?_⟩
  intro rows hv
  have hb := fullPrefix_best rows hv (hQuery rows hv) rows.size le_rfl
  refine ⟨hb.1, ?_, scan_operations_bound rows⟩
  intro hp
  obtain ⟨i, j, hij, _, hE, hmin⟩ := hb.2 hp
  exact ⟨i, j, hij, hE, fun a b h => hmin a b h.2.1 h⟩

end OrderedConvexHullExactSlope

theorem solution : OrderedConvexHullExactSlope.Claim :=
  OrderedConvexHullExactSlope.claim_of_row_query
    OrderedConvexHullExactSlope.query_at_row_optimal

#print axioms solution
