-- Prove2me | Definitions.hex_5e.hex_c2.Def_SetColoringErdosGyarfasSharpComplete_9XZARR
-- name    : SetColoringErdosGyarfasSharpComplete_9XZARR
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T14:32:39.360336+00:00
-- url     : https://prove2.me/theorems/5ec20522-6755-5758-bafa-1baffe952874
-- title:
--   Core Lean 4 Definitions for Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bound
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^(4) Families** (`ARR-2026-7XGSB2R0M69XZARR`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/SetColoringErdosGyarfasSharpComplete.lean` ([AIRR.SCIENCE record `ARR-2026-7XGSB2R0M69XZARR`](https://airr.science/papers/ARR-2026-7XGSB2R0M69XZARR/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Set-Coloring Erdős–Gyárfás Functions: Fractional LP Collapse, Turán Plateau, Moon–Moser Breakpoints, Divisor Chord Bounds, Prime-Power Periodicity, and Exact F^", AIRR.SCIENCE record ARR-2026-7XGSB2R0M69XZARR, https://airr.science/papers/ARR-2026-7XGSB2R0M69XZARR/ — lean/SetColoringErdosGyarfasSharpComplete.lean (definitions)

/-
  SetColoringErdosGyarfasSharpComplete.lean (OV-66, ARR-2026-7XGSB2R0M69XZARR v2)
  Upgrading arXiv:2612.01688 (Guantao Chen, Qiong Fan & Chunxiang Wang):
  "Set-coloring Erdos-Gyarfas functions"

  32 standalone, zero-import, zero-sorry, zero-custom-axiom Lean 4.36.0 theorems.
-/

namespace SetColoringErdosGyarfasSharp

-- ============================================================================
-- Core Constructive Primitives (Zero External Imports, Zero Classical.choice)
-- ============================================================================

def choose2 (n : Nat) : Nat := n * (n - 1) / 2
def choose3 (n : Nat) : Nat := n * (n - 1) * (n - 2) / 6

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def turanCompEdges (n parts : Nat) : Nat :=
  let q := n / parts
  let r := n % parts
  r * choose2 (q + 1) + (parts - r) * choose2 q

theorem ite_pos {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_neg {α : Type _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem dite_pos {α : Sort _} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := by
  split
  · rfl
  · contradiction

-- ============================================================================
-- SECTION 1: Exact Turan Plateau Phi(n, p, lambda) = lambda (Theorems 1-4)
-- ============================================================================

-- ============================================================================
-- SECTION 2: Constructive Cauchy-Schwarz & Exact Finite-n Moon-Moser (Theorems 5-10)
-- ============================================================================

-- ============================================================================
-- SECTION 3: Explicit Finite-Field Linear-Period Attainment (Theorems 11-14)
-- ============================================================================

-- Constructive Pigeonhole Principle on Fin q0 -> Fin (q0 + 1) (ZERO omega, ZERO Classical.choice!)
theorem fin_pigeonhole_aux : ∀ (q0 : Nat) (f : Nat → Nat),
    (∀ i, i < q0 + 1 → f i < q0) →
    ∃ i j, i < j ∧ j < q0 + 1 ∧ f i = f j
  | 0, f, hf =>
    False.elim (Nat.not_lt_zero _ (hf 0 (Nat.zero_lt_succ 0)))
  | q0 + 1, f, hf => by
    have hdec : ∀ m, (∃ i, i < m ∧ f i = f (q0 + 1)) ∨ (∀ i, i < m → f i < f (q0 + 1) ∨ f (q0 + 1) < f i) := by
      intro m
      induction m with
      | zero => exact Or.inr (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
      | succ r ihr =>
        rcases ihr with ⟨i, hi, heq⟩ | hall
        · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, heq⟩
        · rcases Nat.lt_trichotomy (f r) (f (q0 + 1)) with hlt | heq | hgt
          · exact Or.inr (fun i hi => by
              rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlti
              · exact Or.inl hlt
              · exact hall i hlti)
          · exact Or.inl ⟨r, Nat.lt_succ_self r, heq⟩
          · exact Or.inr (fun i hi => by
              rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlti
              · exact Or.inr hgt
              · exact hall i hlti)
    rcases hdec (q0 + 1) with ⟨i, hi, heq⟩ | hne_last
    · exact ⟨i, q0 + 1, hi, Nat.lt_succ_self (q0 + 1), heq⟩
    · let g : Nat → Nat := fun i => if f i < f (q0 + 1) then f i else f i - 1
      have hg : ∀ i, i < q0 + 1 → g i < q0 := by
        intro i hi
        have hlt := hf i (Nat.lt_succ_of_lt hi)
        have hlast := hf (q0 + 1) (Nat.lt_succ_self (q0 + 1))
        change (if f i < f (q0 + 1) then f i else f i - 1) < q0
        rcases hne_last i hi with hc | hc
        · rw [ite_pos hc]
          exact Nat.lt_of_lt_of_le hc (Nat.le_of_lt_succ hlast)
        · rw [ite_neg (Nat.not_lt_of_ge (Nat.le_of_lt hc))]
          have hpos : 1 ≤ f i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hc)
          exact Nat.sub_lt_right_of_lt_add hpos hlt
      rcases fin_pigeonhole_aux q0 g hg with ⟨i, j, hij, hj, hgeq⟩
      refine ⟨i, j, hij, Nat.lt_succ_of_lt hj, ?_⟩
      change (if f i < f (q0 + 1) then f i else f i - 1) =
             (if f j < f (q0 + 1) then f j else f j - 1) at hgeq
      rcases hne_last i (Nat.lt_trans hij hj) with hci | hci
      · rw [ite_pos hci] at hgeq
        rcases hne_last j hj with hcj | hcj
        · rw [ite_pos hcj] at hgeq; exact hgeq
        · rw [ite_neg (Nat.not_lt_of_ge (Nat.le_of_lt hcj))] at hgeq
          have hle : f (q0 + 1) ≤ f j - 1 := Nat.le_sub_one_of_lt hcj
          exact False.elim (Nat.not_lt_of_ge (hgeq ▸ hle) hci)
      · rw [ite_neg (Nat.not_lt_of_ge (Nat.le_of_lt hci))] at hgeq
        rcases hne_last j hj with hcj | hcj
        · rw [ite_pos hcj] at hgeq
          have hle : f (q0 + 1) ≤ f i - 1 := Nat.le_sub_one_of_lt hci
          exact False.elim (Nat.not_lt_of_ge (hgeq.symm ▸ hle) hcj)
        · rw [ite_neg (Nat.not_lt_of_ge (Nat.le_of_lt hcj))] at hgeq
          have hpi : 1 ≤ f i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hci)
          have hpj : 1 ≤ f j := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hcj)
          have := congrArg (· + 1) hgeq
          rwa [Nat.sub_add_cancel hpi, Nat.sub_add_cancel hpj] at this

/-- Theorem 12 (Constructive Pigeonhole for Full-Union K_p Coverage):
    For EVERY q0 >= 1 and EVERY functional ell taking values in {0, ..., q0 - 1} on a
    (q0 + 1)-clique, there exist two distinct vertices i < j with ell i = ell j,
    so EVERY functional belongs to the union of edge labels on EVERY K_{q0 + 1}! -/
theorem finite_field_pigeonhole_all_colors_on_Kp (q0 : Nat) (ell : Nat → Nat)
    (hell : ∀ i, i < q0 + 1 → ell i < q0) :
    ∃ i j, i < j ∧ j < q0 + 1 ∧ ell i = ell j :=
  fin_pigeonhole_aux q0 ell hell

-- Pure-Nat certificate for F_2^3 (K_8, p=3, s=4, r=8) and F_3^2 (K_9, p=4, s=3, r=9)
def dotF2 (a b : Nat) : Nat :=
  ((a % 2) * (b % 2) + ((a / 2) % 2) * ((b / 2) % 2) + ((a / 4) % 2) * ((b / 4) % 2)) % 2

def maskF2 (u v : Nat) : Nat :=
  (List.range 8).foldl (fun acc ell => if dotF2 ell u == dotF2 ell v then acc + (1 <<< ell) else acc) 0

def popcount8 (m : Nat) : Nat :=
  (List.range 8).foldl (fun acc b => acc + ((m >>> b) &&& 1)) 0

def checkF2Cube : Bool :=
  let edgesOk := (List.range 8).all (fun u =>
    (List.range 8).all (fun v => if u < v then popcount8 (maskF2 u v) == 4 else true))
  let trisOk := (List.range 8).all (fun a =>
    (List.range 8).all (fun b =>
      (List.range 8).all (fun c =>
        if a < b && b < c then
          (maskF2 a b ||| maskF2 a c ||| maskF2 b c) == 255
        else true)))
  edgesOk && trisOk

def dotF3 (a b : Nat) : Nat :=
  ((a % 3) * (b % 3) + (a / 3) * (b / 3)) % 3

def maskF3 (u v : Nat) : Nat :=
  (List.range 9).foldl (fun acc ell => if dotF3 ell u == dotF3 ell v then acc + (1 <<< ell) else acc) 0

def popcount9 (m : Nat) : Nat :=
  (List.range 9).foldl (fun acc b => acc + ((m >>> b) &&& 1)) 0

def checkF3Plane : Bool :=
  let edgesOk := (List.range 9).all (fun u =>
    (List.range 9).all (fun v => if u < v then popcount9 (maskF3 u v) == 3 else true))
  let k4Ok := (List.range 9).all (fun a =>
    (List.range 9).all (fun b =>
      (List.range 9).all (fun c =>
        (List.range 9).all (fun d =>
          if a < b && b < c && c < d then
            (maskF3 a b ||| maskF3 a c ||| maskF3 a d ||| maskF3 b c ||| maskF3 b d ||| maskF3 c d) == 511
          else true))))
  edgesOk && k4Ok

-- Pure-Nat certificate for K_6 strict integrality gap: f_2(6, 3, 4) = 4 = 2*Phi(6,3,2) < 2*f_1(6,3,2) = 6
def k6Codeword : Nat → Nat
  | 0 => 3   -- 0011
  | 1 => 5   -- 0101
  | 2 => 6   -- 0110
  | 3 => 9   -- 1001
  | 4 => 10  -- 1010
  | _ => 12  -- 1100

def k6EdgeLabel (u v : Nat) : Nat :=
  let diff := (k6Codeword u) ^^^ (k6Codeword v)
  let miss := ([0, 1, 2, 3].foldl (fun (st : Nat × Nat) b =>
    if st.1 < 2 && (((diff >>> b) &&& 1) == 1) then (st.1 + 1, st.2 + (1 <<< b))
    else st) (0, 0)).2
  15 ^^^ miss

def popcount4 (m : Nat) : Nat :=
  (List.range 4).foldl (fun acc b => acc + ((m >>> b) &&& 1)) 0

def checkK6Gap : Bool :=
  let edgesOk := (List.range 6).all (fun u =>
    (List.range 6).all (fun v => if u < v then popcount4 (k6EdgeLabel u v) == 2 else true))
  let trisOk := (List.range 6).all (fun a =>
    (List.range 6).all (fun b =>
      (List.range 6).all (fun c =>
        if a < b && b < c then
          (k6EdgeLabel a b ||| k6EdgeLabel a c ||| k6EdgeLabel b c) == 15
        else true)))
  edgesOk && trisOk

-- ============================================================================
-- SECTION 4: Exact Zero-Error Infinite Families Extending Theorem 1.4(i) (Theorems 15-20)
-- ============================================================================

-- Pure-Nat certificate for Chen-Fan-Wang's 7-vertex matching gadget {12,34},{13,56},{14,27},{23,57}
def gadgetEdges : List (Nat × Nat) :=
  [(1, 2), (3, 4), (1, 3), (5, 6), (1, 4), (2, 7), (2, 3), (5, 7)]

def gadgetPairsDistinct : Bool :=
  (List.range 8).all (fun i =>
    (List.range 8).all (fun j =>
      if i < j then gadgetEdges.getD i (0, 0) != gadgetEdges.getD j (0, 0) else true))

def gadgetUnionMask : Nat :=
  gadgetEdges.foldl (fun acc e => acc ||| (1 <<< e.1) ||| (1 <<< e.2)) 0

def gadgetIntraPairDisjoint : Bool :=
  (List.range 4).all (fun p =>
    let e1 := gadgetEdges.getD (2 * p) (0, 0)
    let e2 := gadgetEdges.getD (2 * p + 1) (0, 0)
    e1.1 < e1.2 && e2.1 < e2.2 &&
    e1.1 != e2.1 && e1.1 != e2.2 && e1.2 != e2.1 && e1.2 != e2.2)

-- ============================================================================
-- SECTION 5 (v2): Universal Combinatorial, Graph, Set-Coloring, LP-Envelope,
-- Periodicity, General Finite-Field, and Hypergraph Formalizations (Theorems 21-32)
-- ============================================================================

-- ---- 5.0 Core Nat Summation & Binomial Helpers ----

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun i => f i + g i) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ i, i < n → f i = g i) : sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_const (n c : Nat) : sumNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumNat]
  | succ k ih => simp only [sumNat, ih, Nat.add_mul, Nat.one_mul]

theorem sumNat_swap (a b : Nat) (f : Nat → Nat → Nat) :
    sumNat a (fun i => sumNat b (fun j => f i j)) =
      sumNat b (fun j => sumNat a (fun i => f i j)) := by
  induction a with
  | zero =>
    simp only [sumNat]
    induction b with
    | zero => rfl
    | succ r ihr => simp only [sumNat, ← ihr]
  | succ k ih =>
    simp only [sumNat, ih, ← sumNat_add]

theorem sumNat_indicator_eq (n k c : Nat) (hk : k < n) :
    sumNat n (fun i => if i = k then c else 0) = c := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with heq | hlt
    · subst heq
      have hzero : sumNat k (fun i => if i = k then c else 0) = 0 := by
        rw [sumNat_congr k _ (fun _ => 0) (fun i hi => ite_neg (by omega)), sumNat_const, Nat.mul_zero]
      rw [hzero, ite_pos rfl, Nat.zero_add]
    · rw [ih hlt, ite_neg (by omega), Nat.add_zero]

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  sumNat n (fun i => if h : i < n then f ⟨i, h⟩ else 0)

def countFin (n : Nat) (p : Fin n → Bool) : Nat :=
  sumFin (fun i : Fin n => if p i then 1 else 0)

-- ---- 5.1 Theorem 21: General Binomial Identity & Complement Double-Counting ----

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

-- ---- 5.2 Theorem 22: Lower Convex Envelope Monotonicity, Convexity & Equality Collapse ----

-- ---- 5.3 Theorems 23-24: Universal SimpleGraphFin n Double-Counting & Moon-Moser ----

structure SimpleGraphFin (n : Nat) where
  adj : Fin n → Fin n → Bool
  loopless : ∀ u : Fin n, adj u u = false
  symm : ∀ u v : Fin n, adj u v = adj v u

def degFin {n : Nat} (G : SimpleGraphFin n) (u : Fin n) : Nat :=
  sumFin (fun v : Fin n => if G.adj u v then 1 else 0)

def edgeCountFin {n : Nat} (G : SimpleGraphFin n) : Nat :=
  sumFin (fun u : Fin n => sumFin (fun v : Fin n => if u.val < v.val && G.adj u v then 1 else 0))

def commonDegFin {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) : Nat :=
  sumFin (fun w : Fin n => if G.adj u w && G.adj v w then 1 else 0)

def triCountFin {n : Nat} (G : SimpleGraphFin n) : Nat :=
  sumFin (fun u : Fin n => sumFin (fun v : Fin n => sumFin (fun w : Fin n =>
    if u.val < v.val && v.val < w.val && G.adj u v && G.adj u w && G.adj v w then 1 else 0)))

def complementFin {n : Nat} (G : SimpleGraphFin n) : SimpleGraphFin n where
  adj u v := (u.val != v.val) && !(G.adj u v)
  loopless u := by simp
  symm u v := by
    rw [G.symm u v]
    by_cases h : u.val = v.val
    · simp [h]
    · have h1 : (u.val != v.val) = true := bne_iff_ne.mpr h
      have h2 : (v.val != u.val) = true := bne_iff_ne.mpr (Ne.symm h)
      rw [h1, h2]

def hitTriCountFin {n : Nat} (F : SimpleGraphFin n) : Nat :=
  sumFin (fun u : Fin n => sumFin (fun v : Fin n => sumFin (fun w : Fin n =>
    if u.val < v.val && v.val < w.val && (F.adj u v || F.adj u w || F.adj v w) then 1 else 0)))

-- ---- 5.4 Theorems 25-26: Explicit SetColoring on Fin n, LP Feasibility & End-to-End Moon-Moser ----

structure SetColoring (n C s : Nat) where
  color : Fin n → Fin n → Fin C → Bool
  loopless : ∀ u c, color u u c = false
  symm : ∀ u v c, color u v c = color v u c
  edgeCard : ∀ u v : Fin n, u.val < v.val →
    sumFin (fun c : Fin C => if color u v c then 1 else 0) = s

def colorClass {n C s : Nat} (sc : SetColoring n C s) (c : Fin C) : SimpleGraphFin n where
  adj u v := sc.color u v c
  loopless u := sc.loopless u c
  symm u v := sc.symm u v c

def colorHitsClique {n C s p : Nat} (sc : SetColoring n C s) (v : Fin p → Fin n) (c : Fin C) : Bool :=
  (List.range p).any (fun i =>
    (List.range p).any (fun j =>
      if h : i < p ∧ j < p ∧ i < j then sc.color (v ⟨i, h.1⟩) (v ⟨j, h.2.1⟩) c else false))

def IsValidSetColoring {n C s : Nat} (sc : SetColoring n C s) (p q : Nat) : Prop :=
  ∀ (v : Fin p → Fin n), (∀ i j : Fin p, i.val < j.val → (v i).val < (v j).val) →
    q ≤ sumFin (fun c : Fin C => if colorHitsClique sc v c then 1 else 0)

def cliqueListHitCount {n C s p : Nat} (sc : SetColoring n C s)
    (cliques : List (Fin p → Fin n)) (c : Fin C) : Nat :=
  cliques.foldl (fun acc v => acc + if colorHitsClique sc v c then 1 else 0) 0

-- ---- 5.5 Theorem 27: Finite-n Convex-Interpolation Chord Upper Bound Between p=3 Divisor Breakpoints ----

-- ---- 5.6 Theorems 28-29: Constructive Bounded-Changes & Universal Eventual Periodicity ----

def strictRiseCount (d : Nat) (a : Nat → Nat) (N : Nat) : Nat :=
  sumNat N (fun s => if a s < a (s + d) then 1 else 0)

def strictDropCount (d : Nat) (g : Nat → Nat) (N : Nat) : Nat :=
  sumNat N (fun s => if g (s + d) < g s then 1 else 0)

theorem residue_prefix_le_grid (d K : Nat) (_hd : 1 ≤ d) (P : Nat → Nat) :
    sumNat (d * K) P = sumNat d (fun r => sumNat K (fun k => P (r + d * k))) := by
  induction K with
  | zero =>
    simp only [Nat.mul_zero, sumNat]
    rw [sumNat_const, Nat.mul_zero]
  | succ m ih =>
    have hmul : d * (m + 1) = d * m + d := by rw [Nat.mul_add, Nat.mul_one]
    rw [hmul]
    have hsplit : ∀ A B, sumNat (A + B) P = sumNat A P + sumNat B (fun r => P (A + r)) := by
      intro A B
      induction B with
      | zero => simp [sumNat]
      | succ j ihj =>
        have : A + (j + 1) = (A + j) + 1 := by omega
        rw [this, sumNat, sumNat, ihj]; omega
    rw [hsplit (d * m) d, ih]
    have hrhs : sumNat d (fun r => sumNat (m + 1) (fun k => P (r + d * k))) =
        sumNat d (fun r => sumNat m (fun k => P (r + d * k))) +
        sumNat d (fun r => P (r + d * m)) := by
      simp only [sumNat]; exact sumNat_add d _ _
    rw [hrhs]
    congr 1
    apply sumNat_congr; intro r _
    rw [Nat.add_comm]

-- ---- 5.7 Theorems 30-31: Universal Finite-Field Hyperplane Coloring (All Primes & F_4, All k >= 1) ----

structure FiniteFieldOps (q : Nat) where
  hq : 2 ≤ q
  add : Fin q → Fin q → Fin q
  neg : Fin q → Fin q
  mul : Fin q → Fin q → Fin q
  inv : Fin q → Fin q
  zero : Fin q
  one : Fin q
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

theorem ff_add_zero {q : Nat} (F : FiniteFieldOps q) (a : Fin q) :
    F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem ff_add_left_cancel {q : Nat} (F : FiniteFieldOps q) (a b c : Fin q)
    (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem ff_zero_mul {q : Nat} (F : FiniteFieldOps q) (a : Fin q) :
    F.mul F.zero a = F.zero := by
  have h : F.add (F.mul F.zero a) (F.mul F.zero a) = F.add (F.mul F.zero a) F.zero := by
    rw [F.mul_comm F.zero a, ← F.mul_add, F.zero_add, F.mul_comm a F.zero, ff_add_zero]
  exact ff_add_left_cancel F _ _ _ h

theorem ff_sub_eq_zero_iff {q : Nat} (F : FiniteFieldOps q) (a b : Fin q) :
    F.add a (F.neg b) = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => F.add x b) h
    rw [F.add_assoc, F.add_comm (F.neg b) b, F.add_neg, ff_add_zero, F.zero_add] at h1
    exact h1
  · intro h; subst h; exact F.add_neg a

theorem ff_linear_unique_sol {q : Nat} (F : FiniteFieldOps q) (c s t : Fin q) (hc : c ≠ F.zero) :
    ∀ x : Fin q, F.add (F.mul c x) s = t ↔ x = F.mul (F.inv c) (F.add t (F.neg s)) := by
  intro x
  constructor
  · intro h
    have h1 := congrArg (fun y => F.add y (F.neg s)) h
    rw [F.add_assoc, F.add_neg, ff_add_zero] at h1
    have h2 := congrArg (F.mul (F.inv c)) h1
    rw [← F.mul_assoc, F.mul_comm (F.inv c) c, F.mul_inv c hc, F.one_mul] at h2
    exact h2
  · intro h
    rw [h, ← F.mul_assoc, F.mul_inv c hc, F.one_mul, F.add_assoc,
        F.add_comm (F.neg s) s, F.add_neg, ff_add_zero]

def vecHead {q k : Nat} (v : Fin (k + 1) → Fin q) : Fin q := v ⟨0, Nat.zero_lt_succ k⟩

def vecTail {q k : Nat} (v : Fin (k + 1) → Fin q) : Fin k → Fin q :=
  fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

def vecCons {q k : Nat} (x : Fin q) (t : Fin k → Fin q) : Fin (k + 1) → Fin q :=
  fun i => if h : i.val = 0 then x else t ⟨i.val - 1, by omega⟩

theorem vecHead_cons {q k : Nat} (x : Fin q) (t : Fin k → Fin q) :
    vecHead (vecCons x t) = x := by
  simp [vecHead, vecCons]

theorem vecTail_cons {q k : Nat} (x : Fin q) (t : Fin k → Fin q) :
    vecTail (vecCons x t) = t := by
  funext i
  simp [vecTail, vecCons]

def dotFin {q : Nat} (F : FiniteFieldOps q) : {k : Nat} → (Fin k → Fin q) → (Fin k → Fin q) → Fin q
  | 0, _, _ => F.zero
  | _ + 1, a, b => F.add (F.mul (vecHead a) (vecHead b)) (dotFin F (vecTail a) (vecTail b))

def countTuples (q : Nat) : (k : Nat) → ((Fin k → Fin q) → Bool) → Nat
  | 0, P => if P Fin.elim0 then 1 else 0
  | k + 1, P => sumFin (fun x : Fin q => countTuples q k (fun tail => P (vecCons x tail)))

theorem countTuples_eq_sum_swap {q k : Nat} (f : (Fin k → Fin q) → Fin q) :
    sumFin (fun x : Fin q => countTuples q k (fun tail => decide (x = f tail))) = q ^ k := by
  induction k with
  | zero =>
    simp only [countTuples, sumFin]
    have h1 : sumNat q (fun i => if hi : i < q then if decide ((⟨i, hi⟩ : Fin q) = f Fin.elim0) = true then 1 else 0 else 0) =
        sumNat q (fun i => if i = (f Fin.elim0).val then 1 else 0) := by
      apply sumNat_congr; intro i hi; simp only [dite_pos hi]
      by_cases h : i = (f Fin.elim0).val
      · have hfin : (⟨i, hi⟩ : Fin q) = f Fin.elim0 := Fin.ext h
        rw [ite_pos h, hfin]; simp
      · have hfin : (⟨i, hi⟩ : Fin q) ≠ f Fin.elim0 := fun heq => h (congrArg Fin.val heq)
        simp [h, hfin]
    rw [h1, sumNat_indicator_eq q (f Fin.elim0).val 1 (f Fin.elim0).isLt]
    rfl
  | succ m ih =>
    simp only [countTuples]
    have hswap : sumFin (fun x : Fin q => sumFin (fun y : Fin q =>
        countTuples q m (fun t => decide (x = f (vecCons y t))))) =
        sumFin (fun y : Fin q => sumFin (fun x : Fin q =>
          countTuples q m (fun t => decide (x = f (vecCons y t))))) := by
      unfold sumFin
      have ha : sumNat q (fun x => if hx : x < q then sumNat q (fun y => if hy : y < q then
          countTuples q m (fun t => decide (⟨x, hx⟩ = f (vecCons ⟨y, hy⟩ t))) else 0) else 0) =
          sumNat q (fun x => sumNat q (fun y => if h : x < q ∧ y < q then
            countTuples q m (fun t => decide (⟨x, h.1⟩ = f (vecCons ⟨y, h.2⟩ t))) else 0)) := by
        apply sumNat_congr; intro x hx; simp only [dite_pos hx]
        apply sumNat_congr; intro y hy; simp only [dite_pos hy, dite_pos (And.intro hx hy)]
      rw [ha, sumNat_swap]
      apply sumNat_congr; intro y hy; simp only [dite_pos hy]
      apply sumNat_congr; intro x hx; simp only [dite_pos hx, dite_pos (And.intro hx hy)]
    rw [hswap]
    have hinner : ∀ y : Fin q, sumFin (fun x : Fin q =>
        countTuples q m (fun t => decide (x = f (vecCons y t)))) = q ^ m :=
      fun y => ih (fun t => f (vecCons y t))
    unfold sumFin
    rw [sumNat_congr q _ (fun _ => q ^ m) (fun y hy => by simp only [dite_pos hy]; exact hinner ⟨y, hy⟩),
        sumNat_const, Nat.pow_succ, Nat.mul_comm]

theorem countTuples_congr {q k : Nat} (P Q : (Fin k → Fin q) → Bool)
    (h : ∀ v, P v = Q v) : countTuples q k P = countTuples q k Q := by
  induction k with
  | zero => simp only [countTuples, h]
  | succ m ih =>
    simp only [countTuples, sumFin]
    apply sumNat_congr; intro x hx; simp only [dite_pos hx]
    exact ih _ _ (fun t => h (vecCons ⟨x, hx⟩ t))

theorem countSolutionsLinear {q : Nat} (F : FiniteFieldOps q) :
    ∀ (k : Nat) (c : Fin k → Fin q) (t : Fin q),
    (∃ j : Fin k, c j ≠ F.zero) →
    countTuples q k (fun ell => decide (dotFin F c ell = t)) = q ^ (k - 1)
  | 0, _, _, ⟨j, _⟩ => Fin.elim0 j
  | k + 1, c, t, ⟨j, hj⟩ => by
    simp only [countTuples]
    by_cases hc0 : vecHead c = F.zero
    · have hj_ne : j.val ≠ 0 := by
        intro h0
        have : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext h0
        rw [this] at hj
        exact hj hc0
      have htail_nz : ∃ j' : Fin k, vecTail c j' ≠ F.zero := by
        have hjlt : j.val - 1 < k := by have := j.isLt; omega
        refine ⟨⟨j.val - 1, hjlt⟩, ?_⟩
        have hidx : (⟨(j.val - 1) + 1, Nat.succ_lt_succ hjlt⟩ : Fin (k + 1)) = j := Fin.ext (by dsimp only; omega)
        change c ⟨(j.val - 1) + 1, Nat.succ_lt_succ hjlt⟩ ≠ F.zero
        rw [hidx]; exact hj
      have hk_pos : 1 ≤ k := by
        rcases htail_nz with ⟨j', _⟩
        omega
      have hih := countSolutionsLinear F k (vecTail c) t htail_nz
      have hconst : ∀ x : Fin q,
          countTuples q k (fun tail => decide (dotFin F c (vecCons x tail) = t)) = q ^ (k - 1) := by
        intro x
        rw [countTuples_congr _ (fun tail => decide (dotFin F (vecTail c) tail = t)) (fun tail => by
          simp only [dotFin, vecHead_cons, vecTail_cons, hc0, ff_zero_mul, F.zero_add])]
        exact hih
      unfold sumFin
      rw [sumNat_congr q _ (fun _ => q ^ (k - 1)) (fun x hx => by simp only [dite_pos hx]; exact hconst ⟨x, hx⟩),
          sumNat_const]
      have hpow : q * q ^ (k - 1) = q ^ k := by
        cases k with
        | zero => omega
        | succ k' =>
          have : k' + 1 - 1 = k' := rfl
          rw [this, Nat.pow_succ, Nat.mul_comm]
      exact hpow
    · have hcongr : ∀ x : Fin q,
          countTuples q k (fun tail => decide (dotFin F c (vecCons x tail) = t)) =
          countTuples q k (fun tail => decide (x = F.mul (F.inv (vecHead c)) (F.add t (F.neg (dotFin F (vecTail c) tail))))) := by
        intro x
        apply countTuples_congr; intro tail
        simp only [dotFin, vecHead_cons, vecTail_cons]
        have hiff := ff_linear_unique_sol F (vecHead c) (dotFin F (vecTail c) tail) t hc0 x
        by_cases hl : F.add (F.mul (vecHead c) x) (dotFin F (vecTail c) tail) = t
        · rw [decide_eq_true hl, decide_eq_true (hiff.mp hl)]
        · rw [decide_eq_false hl, decide_eq_false (fun hr => hl (hiff.mpr hr))]
      have hsum_eq : sumFin (fun x : Fin q => countTuples q k (fun tail => decide (dotFin F c (vecCons x tail) = t))) =
          sumFin (fun x : Fin q => countTuples q k (fun tail =>
            decide (x = F.mul (F.inv (vecHead c)) (F.add t (F.neg (dotFin F (vecTail c) tail)))))) := by
        unfold sumFin
        apply sumNat_congr; intro x hx; simp only [dite_pos hx]; exact hcongr ⟨x, hx⟩
      rw [hsum_eq]
      exact countTuples_eq_sum_swap (fun tail => F.mul (F.inv (vecHead c)) (F.add t (F.neg (dotFin F (vecTail c) tail))))

theorem dotFin_sub_eq_zero {q : Nat} (F : FiniteFieldOps q) :
    ∀ {k : Nat} (ell u v : Fin k → Fin q),
    dotFin F (fun j => F.add (u j) (F.neg (v j))) ell = F.zero ↔ dotFin F ell u = dotFin F ell v
  | 0, _, _, _ => by simp [dotFin]
  | k + 1, ell, u, v => by
    have hmul_neg : ∀ a b : Fin q, F.mul a (F.neg b) = F.neg (F.mul a b) := by
      intro a b
      have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
        rw [← F.mul_add, F.add_neg, F.mul_comm, ff_zero_mul, F.add_neg]
      exact ff_add_left_cancel F _ _ _ h
    have hadd_neg : ∀ a b : Fin q, F.add (F.neg a) (F.neg b) = F.neg (F.add a b) := by
      intro a b
      have h : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) = F.add (F.add a b) (F.neg (F.add a b)) := by
        rw [F.add_neg, F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
            F.add_assoc (F.neg a) b (F.neg b), F.add_neg, ff_add_zero, F.add_neg]
      exact ff_add_left_cancel F _ _ _ h
    have hlin : ∀ {m : Nat} (a b c : Fin m → Fin q),
        dotFin F (fun j => F.add (a j) (F.neg (b j))) c =
        F.add (dotFin F c a) (F.neg (dotFin F c b)) := by
      intro m
      induction m with
      | zero =>
        intro a b c
        simp only [dotFin]
        have hneg0 : F.neg F.zero = F.zero := by
          have := F.add_neg F.zero; rwa [F.zero_add] at this
        rw [hneg0, F.zero_add]
      | succ r ihr =>
        intro a b c
        simp only [dotFin]
        have hhead : F.mul (vecHead (fun j => F.add (a j) (F.neg (b j)))) (vecHead c) =
            F.add (F.mul (vecHead c) (vecHead a)) (F.neg (F.mul (vecHead c) (vecHead b))) := by
          change F.mul (F.add (vecHead a) (F.neg (vecHead b))) (vecHead c) = _
          rw [F.mul_comm, F.mul_add, hmul_neg]
        have htail := ihr (vecTail a) (vecTail b) (vecTail c)
        change F.add (F.mul (vecHead (fun j => F.add (a j) (F.neg (b j)))) (vecHead c))
          (dotFin F (fun j => F.add (vecTail a j) (F.neg (vecTail b j))) (vecTail c)) =
          F.add (F.add (F.mul (vecHead c) (vecHead a)) (dotFin F (vecTail c) (vecTail a)))
            (F.neg (F.add (F.mul (vecHead c) (vecHead b)) (dotFin F (vecTail c) (vecTail b))))
        rw [hhead, htail, ← hadd_neg]
        rw [F.add_assoc, ← F.add_assoc (F.neg (F.mul (vecHead c) (vecHead b))),
            F.add_comm (F.neg (F.mul (vecHead c) (vecHead b))) (dotFin F (vecTail c) (vecTail a)),
            F.add_assoc, ← F.add_assoc]
    rw [hlin u v ell, ff_sub_eq_zero_iff]

/-- Theorem 30 (Universal Arbitrary-Dimension Finite-Field Linear-Functional Set-Coloring):
    For EVERY finite field F of order q >= 2 and EVERY dimension k >= 1:
      (1) For EVERY distinct pair u != v in F^k, the number of functionals ell in (F^k)*
          with ell(u) = ell(v) is EXACTLY q^(k - 1).
      (2) For EVERY (q + 1)-clique v : Fin (q + 1) -> F^k and EVERY functional ell in (F^k)*,
          there exist distinct indices i < j < q + 1 with ell(v_i) = ell(v_j),
          so every (q + 1)-clique receives ALL q^k colors (equivalently, every missing-color
          graph is K_{q+1}-free)! -/
theorem finite_field_hyperplane_coloring_universal {q : Nat} (F : FiniteFieldOps q) (k : Nat) :
    (∀ u v : Fin k → Fin q, (∃ j : Fin k, u j ≠ v j) →
      countTuples q k (fun ell => decide (dotFin F ell u = dotFin F ell v)) = q ^ (k - 1)) ∧
    (∀ (ell : Fin k → Fin q) (v : Fin (q + 1) → (Fin k → Fin q)),
      ∃ i j : Fin (q + 1), i.val < j.val ∧ dotFin F ell (v i) = dotFin F ell (v j)) := by
  refine ⟨?_, ?_⟩
  · intro u v ⟨j, hj⟩
    let c : Fin k → Fin q := fun t => F.add (u t) (F.neg (v t))
    have hc_nz : c j ≠ F.zero := fun hz => hj ((ff_sub_eq_zero_iff F (u j) (v j)).mp hz)
    rw [countTuples_congr _ (fun ell => decide (dotFin F c ell = F.zero)) (fun ell => by
      have hiff := dotFin_sub_eq_zero F ell u v
      by_cases hl : dotFin F ell u = dotFin F ell v
      · rw [decide_eq_true hl, decide_eq_true (hiff.mpr hl)]
      · rw [decide_eq_false hl, decide_eq_false (fun hr => hl (hiff.mp hr))])]
    exact countSolutionsLinear F k c F.zero ⟨j, hc_nz⟩
  · intro ell v
    let g : Nat → Nat := fun i => if hi : i < q + 1 then (dotFin F ell (v ⟨i, hi⟩)).val else 0
    have hg : ∀ i, i < q + 1 → g i < q := by
      intro i hi; simp only [g, dite_pos hi]; exact (dotFin F ell (v ⟨i, hi⟩)).isLt
    rcases finite_field_pigeonhole_all_colors_on_Kp q g hg with ⟨i, j, hij, hj, heq⟩
    have hi : i < q + 1 := Nat.lt_trans hij hj
    simp only [g, dite_pos hi, dite_pos hj] at heq
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, hij, Fin.ext heq⟩

-- ---- Primality, Universal Prime Field Instance & Explicit F_4 Instance + K_{q^2} SetColoring ----

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

theorem prime_dvd_mul_aux (p b : Nat) (hp : IsPrimeNat p) :
    ∀ a, 0 < a → a < p → (a * b) % p = 0 → b % p = 0 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha hap hdiv
    rcases Nat.eq_or_lt_of_le ha with rfl | hgt1
    · simpa using hdiv
    · have hndvd : p % a ≠ 0 := hp.2 a hgt1 hap
      let r := p % a
      have hr_pos : 0 < r := by omega
      have hr_lt : r < a := Nat.mod_lt p ha
      have hpr : a * (p / a) + r = p := Nat.div_add_mod p a
      have hr_div : (r * b) % p = 0 := by
        have heq : (a * (p / a)) * b + r * b = p * b := by
          rw [← Nat.add_mul, hpr]
        have h1 : (a * (p / a)) * b = (p / a) * (a * b) := by
          rw [Nat.mul_comm a (p / a), Nat.mul_assoc]
        rw [h1] at heq
        have hpb : (p * b) % p = 0 := Nat.mul_mod_right p b
        have hab0 : ((p / a) * (a * b)) % p = 0 := by
          rw [Nat.mul_mod, hdiv, Nat.mul_zero, Nat.zero_mod]
        have hadd := congrArg (· % p) heq
        rw [Nat.add_mod, hab0, Nat.zero_add, Nat.mod_mod, hpb] at hadd
        exact hadd
      exact ih r hr_lt hr_pos (Nat.lt_trans hr_lt hap) hr_div

theorem fin_inj_surj (n : Nat) :
    ∀ (f : Nat → Nat), (∀ i, i < n → f i < n) →
    (∀ i j, i < n → j < n → f i = f j → i = j) →
    ∀ y, y < n → ∃ x, x < n ∧ f x = y := by
  intro f hf hinj y hy
  -- Constructive: suppose y is not hit by any x < n; then shifting above y maps n items into n - 1!
  have hdec : ∀ m, (∃ x, x < m ∧ f x = y) ∨ (∀ x, x < m → f x ≠ y) := by
    intro m
    induction m with
    | zero => exact Or.inr (fun _ hx => False.elim (Nat.not_lt_zero _ hx))
    | succ r ihr =>
      rcases ihr with ⟨x, hx, heq⟩ | hno
      · exact Or.inl ⟨x, Nat.lt_succ_of_lt hx, heq⟩
      · by_cases heq : f r = y
        · exact Or.inl ⟨r, Nat.lt_succ_self r, heq⟩
        · exact Or.inr (fun x hx => by
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | hlt
            · exact heq
            · exact hno x hlt)
  rcases hdec n with hex | hno
  · exact hex
  · cases n with
    | zero => omega
    | succ m =>
      let g : Nat → Nat := fun x => if f x < y then f x else f x - 1
      have hg : ∀ x, x < m + 1 → g x < m := by
        intro x hx
        have hfx := hf x hx
        have hne := hno x hx
        change (if f x < y then f x else f x - 1) < m
        by_cases hlt : f x < y
        · rw [ite_pos hlt]; omega
        · rw [ite_neg hlt]; omega
      rcases finite_field_pigeonhole_all_colors_on_Kp m g hg with ⟨i, j, hij, hj, hgeq⟩
      have hi : i < m + 1 := Nat.lt_trans hij hj
      change (if f i < y then f i else f i - 1) = (if f j < y then f j else f j - 1) at hgeq
      have hfi_ne := hno i hi
      have hfj_ne := hno j hj
      have hfeq : f i = f j := by
        by_cases h1 : f i < y
        · rw [ite_pos h1] at hgeq
          by_cases h2 : f j < y
          · rw [ite_pos h2] at hgeq; exact hgeq
          · rw [ite_neg h2] at hgeq; omega
        · rw [ite_neg h1] at hgeq
          by_cases h2 : f j < y
          · rw [ite_pos h2] at hgeq; omega
          · rw [ite_neg h2] at hgeq; omega
      have := hinj i j hi hj hfeq
      omega

def findInvMod (p a : Nat) : Nat :=
  let rec go : Nat → Nat
    | 0 => 0
    | k + 1 => if (a * k) % p == 1 then k else go k
  go p

theorem findInvMod_spec (p a : Nat) (hp : IsPrimeNat p) (ha0 : 0 < a) (hap : a < p) :
    findInvMod p a < p ∧ (a * findInvMod p a) % p = 1 := by
  have hex : ∃ x, x < p ∧ (a * x) % p = 1 := by
    refine fin_inj_surj p (fun x => (a * x) % p) (fun _ _ => Nat.mod_lt _ (by have := hp.1; omega)) ?_ 1 (by have := hp.1; omega)
    intro i j hi hj heq
    have hmod_cancel : ∀ x y, x < p → y < p → (x + y) % p = x → y = 0 := by
      intro x y hx hy hxy
      by_cases hsum : x + y < p
      · rw [Nat.mod_eq_of_lt hsum] at hxy; omega
      · have hsub : (x + y) % p = x + y - p := by
          have := Nat.mod_eq_sub_mod (by omega : p ≤ x + y)
          rw [this, Nat.mod_eq_of_lt (by omega)]
        omega
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · have hsub : (a * (j - i)) % p = 0 := by
        have h1 : a * i + a * (j - i) = a * j := by rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
        have h2 := congrArg (· % p) h1
        rw [Nat.add_mod, heq] at h2
        have hm1 : (a * j) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
        have hm2 : (a * (j - i)) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
        exact hmod_cancel ((a * j) % p) ((a * (j - i)) % p) hm1 hm2 h2
      have hji := prime_dvd_mul_aux p (j - i) hp a ha0 hap hsub
      have hmod : (j - i) % p = j - i := Nat.mod_eq_of_lt (by omega)
      omega
    · rfl
    · have hsub : (a * (i - j)) % p = 0 := by
        have h1 : a * j + a * (i - j) = a * i := by rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hgt)]
        have h2 := congrArg (· % p) h1
        rw [Nat.add_mod, ← heq] at h2
        have hm1 : (a * i) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
        have hm2 : (a * (i - j)) % p < p := Nat.mod_lt _ (by have := hp.1; omega)
        exact hmod_cancel ((a * i) % p) ((a * (i - j)) % p) hm1 hm2 h2
      have hij := prime_dvd_mul_aux p (i - j) hp a ha0 hap hsub
      have hmod : (i - j) % p = i - j := Nat.mod_eq_of_lt (by omega)
      omega
  have hgo : ∀ m, (∃ x, x < m ∧ (a * x) % p = 1) →
      findInvMod.go p a m < m ∧ (a * findInvMod.go p a m) % p = 1 := by
    intro m
    induction m with
    | zero => intro ⟨_, hx, _⟩; omega
    | succ r ihr =>
      intro ⟨x, hx, heq⟩
      unfold findInvMod.go
      by_cases hr : (a * r) % p = 1
      · simp only [beq_iff_eq, ite_pos hr]
        exact ⟨Nat.lt_succ_self r, hr⟩
      · have hne : ((a * r) % p == 1) = false := beq_false_of_ne hr
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hxlt : x < r := by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hx) with rfl | hlt
          · exact False.elim (hr heq)
          · exact hlt
        rcases ihr ⟨x, hxlt, heq⟩ with ⟨h1, h2⟩
        exact ⟨Nat.lt_succ_of_lt h1, h2⟩
  exact hgo p hex

def primeFieldOps (p : Nat) (hp : IsPrimeNat p) : FiniteFieldOps p where
  hq := hp.1
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  inv a := if h : 0 < a.val then ⟨findInvMod p a.val, (findInvMod_spec p a.val hp h a.isLt).1⟩
           else ⟨0, by have := hp.1; omega⟩
  zero := ⟨0, by have := hp.1; omega⟩
  one := ⟨1, by have := hp.1; omega⟩
  zero_ne_one := by intro h; have h1 : (0 : Nat) = 1 := congrArg Fin.val h; exact Nat.zero_ne_one h1
  add_assoc a b c := Fin.ext (by
    dsimp only
    rw [Nat.add_mod ((a.val + b.val) % p), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc,
        Nat.add_mod a.val, ← Nat.mod_mod (b.val + c.val) p, ← Nat.add_mod, Nat.mod_mod])
  add_comm a b := Fin.ext (by simp [Nat.add_comm])
  zero_add a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  add_neg a := Fin.ext (by
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self])
  mul_comm a b := Fin.ext (by simp [Nat.mul_comm])
  mul_assoc a b c := Fin.ext (by
    dsimp only
    rw [Nat.mul_mod ((a.val * b.val) % p), Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc,
        Nat.mul_mod a.val, ← Nat.mod_mod (b.val * c.val) p, ← Nat.mul_mod, Nat.mod_mod])
  one_mul a := Fin.ext (by simp [Nat.mod_eq_of_lt a.isLt])
  mul_add a b c := Fin.ext (by
    dsimp only
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod])
  mul_inv a hne := Fin.ext (by
    have hpos : 0 < a.val := by
      rcases Nat.eq_zero_or_pos a.val with h0 | hpos
      · exact False.elim (hne (Fin.ext h0))
      · exact hpos
    simp only [dite_pos hpos]
    exact (findInvMod_spec p a.val hp hpos a.isLt).2)

def gf4Add (a b : Fin 4) : Fin 4 :=
  ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

def gf4MulTable (a b : Nat) : Nat :=
  match a, b with
  | 0, _ => 0 | _, 0 => 0
  | 1, x => x | x, 1 => x
  | 2, 2 => 3 | 2, 3 => 1
  | 3, 2 => 1 | 3, 3 => 2
  | _, _ => 0

def gf4Mul (a b : Fin 4) : Fin 4 :=
  ⟨gf4MulTable a.val b.val % 4, Nat.mod_lt _ (by decide)⟩

def gf4Inv (a : Fin 4) : Fin 4 :=
  match a.val with
  | 1 => ⟨1, by decide⟩
  | 2 => ⟨3, by decide⟩
  | 3 => ⟨2, by decide⟩
  | _ => ⟨0, by decide⟩

def gf4FieldOps : FiniteFieldOps 4 where
  hq := by decide
  add := gf4Add
  neg a := a
  mul := gf4Mul
  inv := gf4Inv
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  zero_ne_one := by decide
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_neg := by decide
  mul_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_add := by decide
  mul_inv := by decide

/-- Explicit SetColoring on K_{q^2} built from any FiniteFieldOps q (k = 2 affine/dual coloring). -/
def affinePlaneSetColoring {q : Nat} (F : FiniteFieldOps q) : SetColoring (q * q) (q * q) q where
  color u v c :=
    if u.val == v.val then false
    else
      let hq : 0 < q := by have := F.hq; omega
      let u0 : Fin q := ⟨u.val / q, Nat.div_lt_of_lt_mul u.isLt⟩
      let u1 : Fin q := ⟨u.val % q, Nat.mod_lt _ hq⟩
      let v0 : Fin q := ⟨v.val / q, Nat.div_lt_of_lt_mul v.isLt⟩
      let v1 : Fin q := ⟨v.val % q, Nat.mod_lt _ hq⟩
      let c0 : Fin q := ⟨c.val / q, Nat.div_lt_of_lt_mul c.isLt⟩
      let c1 : Fin q := ⟨c.val % q, Nat.mod_lt _ hq⟩
      decide (F.add (F.mul c0 u0) (F.mul c1 u1) = F.add (F.mul c0 v0) (F.mul c1 v1))
  loopless u c := by simp
  symm u v c := by
    by_cases huv : u.val = v.val
    · simp [huv]
    · have h1 : (u.val == v.val) = false := beq_false_of_ne huv
      have h2 : (v.val == u.val) = false := beq_false_of_ne (Ne.symm huv)
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : F.add (F.mul ⟨c.val / q, Nat.div_lt_of_lt_mul c.isLt⟩ ⟨u.val / q, Nat.div_lt_of_lt_mul u.isLt⟩)
          (F.mul ⟨c.val % q, Nat.mod_lt _ (by have := F.hq; omega)⟩ ⟨u.val % q, Nat.mod_lt _ (by have := F.hq; omega)⟩) =
        F.add (F.mul ⟨c.val / q, Nat.div_lt_of_lt_mul c.isLt⟩ ⟨v.val / q, Nat.div_lt_of_lt_mul v.isLt⟩)
          (F.mul ⟨c.val % q, Nat.mod_lt _ (by have := F.hq; omega)⟩ ⟨v.val % q, Nat.mod_lt _ (by have := F.hq; omega)⟩)
      · rw [decide_eq_true heq, decide_eq_true heq.symm]
      · rw [decide_eq_false heq, decide_eq_false (fun h => heq h.symm)]
  edgeCard u v huv := by
    have hq : 0 < q := by have := F.hq; omega
    have hne_uv : (u.val == v.val) = false := beq_false_of_ne (by omega)
    let uVec : Fin 2 → Fin q := fun i =>
      if i.val = 0 then ⟨u.val / q, Nat.div_lt_of_lt_mul u.isLt⟩ else ⟨u.val % q, Nat.mod_lt _ hq⟩
    let vVec : Fin 2 → Fin q := fun i =>
      if i.val = 0 then ⟨v.val / q, Nat.div_lt_of_lt_mul v.isLt⟩ else ⟨v.val % q, Nat.mod_lt _ hq⟩
    have hdiff : ∃ j : Fin 2, uVec j ≠ vVec j := by
      by_cases h0 : u.val / q = v.val / q
      · refine ⟨⟨1, by decide⟩, fun heq => ?_⟩
        have h1 : u.val % q = v.val % q := congrArg Fin.val heq
        have hu := Nat.div_add_mod u.val q
        have hv := Nat.div_add_mod v.val q
        have hmul_eq : q * (u.val / q) = q * (v.val / q) := congrArg (q * ·) h0
        omega
      · refine ⟨⟨0, by decide⟩, fun heq => h0 (congrArg Fin.val heq)⟩
    have hcnt := (finite_field_hyperplane_coloring_universal F 2).1 uVec vVec hdiff
    have hq1 : q ^ (2 - 1) = q := Nat.pow_one q
    rw [hq1] at hcnt
    -- Re-index sumFin over Fin (q * q) as double sumFin over Fin q x Fin q
    have hgrid : sumFin (fun c : Fin (q * q) =>
        if (if (u.val == v.val) = true then false else
          decide (F.add (F.mul ⟨c.val / q, Nat.div_lt_of_lt_mul c.isLt⟩ ⟨u.val / q, Nat.div_lt_of_lt_mul u.isLt⟩)
                        (F.mul ⟨c.val % q, Nat.mod_lt _ hq⟩ ⟨u.val % q, Nat.mod_lt _ hq⟩) =
                  F.add (F.mul ⟨c.val / q, Nat.div_lt_of_lt_mul c.isLt⟩ ⟨v.val / q, Nat.div_lt_of_lt_mul v.isLt⟩)
                        (F.mul ⟨c.val % q, Nat.mod_lt _ hq⟩ ⟨v.val % q, Nat.mod_lt _ hq⟩))) = true
        then 1 else 0) =
        countTuples q 2 (fun ell => decide (dotFin F ell uVec = dotFin F ell vVec)) := by
      unfold sumFin
      rw [residue_prefix_le_grid q q (by omega)]
      rw [sumNat_swap]
      simp only [countTuples, sumFin]
      apply sumNat_congr; intro c0 hc0; simp only [dite_pos hc0]
      apply sumNat_congr; intro c1 hc1; simp only [dite_pos hc1]
      have hidx : c1 + q * c0 < q * q := by
        have h1 : c0 + 1 ≤ q := hc0
        have h2 : q * (c0 + 1) ≤ q * q := Nat.mul_le_mul_left q h1
        rw [Nat.mul_add, Nat.mul_one] at h2
        omega
      simp only [dite_pos hidx, hne_uv, Bool.false_eq_true, ↓reduceIte]
      have hdiv : (c1 + q * c0) / q = c0 := by
        rw [Nat.add_comm, Nat.mul_add_div hq, Nat.div_eq_of_lt hc1, Nat.add_zero]
      have hmod : (c1 + q * c0) % q = c1 := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc1]
      have hfin0 : (⟨(c1 + q * c0) / q, Nat.div_lt_of_lt_mul hidx⟩ : Fin q) = ⟨c0, hc0⟩ := Fin.ext hdiv
      have hfin1 : (⟨(c1 + q * c0) % q, Nat.mod_lt _ hq⟩ : Fin q) = ⟨c1, hc1⟩ := Fin.ext hmod
      rw [hfin0, hfin1]
      have hdot_u : dotFin F (vecCons ⟨c0, hc0⟩ (vecCons ⟨c1, hc1⟩ Fin.elim0)) uVec =
          F.add (F.mul ⟨c0, hc0⟩ ⟨u.val / q, Nat.div_lt_of_lt_mul u.isLt⟩)
                (F.mul ⟨c1, hc1⟩ ⟨u.val % q, Nat.mod_lt _ hq⟩) := by
        simp only [dotFin, vecHead_cons, vecTail_cons, ff_add_zero]
        rfl
      have hdot_v : dotFin F (vecCons ⟨c0, hc0⟩ (vecCons ⟨c1, hc1⟩ Fin.elim0)) vVec =
          F.add (F.mul ⟨c0, hc0⟩ ⟨v.val / q, Nat.div_lt_of_lt_mul v.isLt⟩)
                (F.mul ⟨c1, hc1⟩ ⟨v.val % q, Nat.mod_lt _ hq⟩) := by
        simp only [dotFin, vecHead_cons, vecTail_cons, ff_add_zero]
        rfl
      simp only [hdot_u, hdot_v]
    exact Eq.trans hgrid hcnt

-- ---- 5.8 Theorem 32: Universal Fin n 4-Uniform Hypergraph Packing for Family A (p = 4d + 3) ----

def unionMemFin {n : Nat} (S : List (Fin n → Bool)) (v : Fin n) : Bool :=
  S.any (fun e => e v)

def unionCardFin {n : Nat} (S : List (Fin n → Bool)) : Nat :=
  countFin n (unionMemFin S)

end SetColoringErdosGyarfasSharp

-- Full Axiom Audit for ALL 32 Public Theorems (0 sorry, 0 custom axioms)


