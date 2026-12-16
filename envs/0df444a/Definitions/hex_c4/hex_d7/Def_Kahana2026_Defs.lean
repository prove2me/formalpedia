-- Prove2me | Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
-- name    : Kahana2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T21:24:36.037494+00:00
-- url     : https://prove2.me/theorems/c4d705e7-5c5c-5ff2-8148-699a6ad33296
-- title:
--   Public decisions: additive utilities, issue maxima, sorted ranks, Prop, Prop1, RRS, PO, the utility target, Algorithm 1
-- statement:
--   Players I (finite, nonempty, n = card I), issues Fin m, alternatives A t (finite, nonempty), utilities u i t a in R. Outcome A: one alternative per issue. util u i c = sum_t u i t (c t). peak u i t = max_a u i t a. ranking u i: the issues sorted by decreasing peak (Tuple.sort). rv u i j: the (j+1)-th largest maximum (zero-based rank), 0 for j >= m. pre v h = sum_{j<h} v j. propShare u i = (sum_t peak u i t) / n. rrsOf n m v = sum_{k < m/n} v((k+1) n - 1), the round robin share. ratio v P h = (h P - pre v h)/(h - 1). targetOf n m v P = RRS if P <= v 0, else max(RRS, min_{2<=h<=m} ratio h) (Algorithm 1, lines 4 and 5). tau u i: player i's target. Prop1At, Prop1: some single issue change reaches Prop (eq. 5). RRSAt, RRS: utility at least the round robin share. PO: no Pareto improvement. Eligible: every player meets the target. welfare: sum of utilities. step and scan: the scan of lines 6 to 12 (store the first eligible outcome, replace only on strict welfare increase). algorithm u order: the scan run on a list of outcomes. ex1k, ex1tab, ex1u, ex1c1, ex1c2: the instance and two outcomes of Example 1.
-- source:
--   I. Kahana, An Algorithm for Fair and Pareto Optimal Public Decisions, arXiv:2612.24407 (2026), Sections 2 to 4

import Mathlib

/-!
# Definitions for Kahana (2026), "An Algorithm for Fair and Pareto Optimal Public Decisions"

arXiv:2612.24407. Public decision making in the model of Conitzer, Freeman and Shah (EC 2017):
players `I` (a finite nonempty type, `n = card I`), issues `Fin m`, alternatives `A t` on issue `t`
(finite, nonempty), nonnegative additive utilities `u i t a`.

Ranks are zero-based: `rv u i j` is the `(j+1)`-th largest issue maximum of player `i`
(the paper's `u_max^{(j+1)}(i)`), extended by `0` for `j ≥ m`. Sorting uses `Tuple.sort`.
-/

open Finset

namespace Kahana2026

variable {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type} [∀ t, Fintype (A t)]
  [∀ t, Nonempty (A t)]

/-- An outcome chooses one alternative on every issue. -/
abbrev Outcome (A : Fin m → Type) := (t : Fin m) → A t

/-- Additive utility `u_i(c) = ∑_t u_i^t(c_t)` (eq. (1)). -/
def util (u : I → (t : Fin m) → A t → ℝ) (i : I) (c : Outcome A) : ℝ := ∑ t, u i t (c t)

/-- Player `i`'s maximum utility on issue `t` (eq. (2)). -/
noncomputable def peak (u : I → (t : Fin m) → A t → ℝ) (i : I) (t : Fin m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (u i t)

/-- A permutation listing the issues by decreasing maximum for player `i`. -/
noncomputable def ranking (u : I → (t : Fin m) → A t → ℝ) (i : I) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun t => - peak u i t)

/-- `rv u i j`: the `(j+1)`-th largest maximum of player `i` (zero-based rank), `0` beyond `m`. -/
noncomputable def rv (u : I → (t : Fin m) → A t → ℝ) (i : I) (j : ℕ) : ℝ :=
  if h : j < m then peak u i (ranking u i ⟨j, h⟩) else 0

/-- Prefix sum of the first `h` ranked values: the paper's `V_i([h])`. -/
def pre (v : ℕ → ℝ) (h : ℕ) : ℝ := ∑ j ∈ range h, v j

/-- Proportional share `Prop_i = (1/n) ∑_t u_max^t(i)` (eq. (4)). -/
noncomputable def propShare (u : I → (t : Fin m) → A t → ℝ) (i : I) : ℝ :=
  (∑ t, peak u i t) / (Fintype.card I : ℝ)

/-- Round robin share for `n` players and `m` issues, from zero-based ranked values `v`:
`∑_{k=1}^{⌊m/n⌋} v(kn - 1)` (eq. (6)). -/
def rrsOf (n m : ℕ) (v : ℕ → ℝ) : ℝ := ∑ k ∈ range (m / n), v ((k + 1) * n - 1)

/-- The ratio `(h Prop - V([h])) / (h - 1)` of eq. (10). -/
noncomputable def ratio (v : ℕ → ℝ) (P : ℝ) (h : ℕ) : ℝ := ((h : ℝ) * P - pre v h) / ((h : ℝ) - 1)

/-- The utility target, computed as in lines 4 and 5 of Algorithm 1:
`R` if `v 0 ≥ P`, otherwise `max {R, min_{2 ≤ h ≤ m} ratio h}`. -/
noncomputable def targetOf (n m : ℕ) (v : ℕ → ℝ) (P : ℝ) : ℝ :=
  if P ≤ v 0 then rrsOf n m v
  else if h : 2 ≤ m then
    max (rrsOf n m v) ((Finset.Icc 2 m).inf' ⟨2, Finset.mem_Icc.2 ⟨le_rfl, h⟩⟩ (ratio v P))
  else rrsOf n m v

/-- Player `i`'s target `τ_i`. -/
noncomputable def tau (u : I → (t : Fin m) → A t → ℝ) (i : I) : ℝ :=
  targetOf (Fintype.card I) m (rv u i) (propShare u i)

/-- Proportionality up to one issue for player `i` (eq. (5), `α = 1`). -/
def Prop1At (u : I → (t : Fin m) → A t → ℝ) (i : I) (c : Outcome A) : Prop :=
  ∃ t, util u i c - u i t (c t) + peak u i t ≥ propShare u i

/-- Prop1 for every player. -/
def Prop1 (u : I → (t : Fin m) → A t → ℝ) (c : Outcome A) : Prop := ∀ i, Prop1At u i c

/-- Round robin share for player `i` (Definition 5, `α = 1`). -/
def RRSAt (u : I → (t : Fin m) → A t → ℝ) (i : I) (c : Outcome A) : Prop :=
  util u i c ≥ rrsOf (Fintype.card I) m (rv u i)

/-- RRS for every player. -/
def RRS (u : I → (t : Fin m) → A t → ℝ) (c : Outcome A) : Prop := ∀ i, RRSAt u i c

/-- Pareto optimality (Definition 2). -/
def PO (u : I → (t : Fin m) → A t → ℝ) (c : Outcome A) : Prop :=
  ¬ ∃ c' : Outcome A, (∀ i, util u i c ≤ util u i c') ∧ ∃ i, util u i c < util u i c'

/-- Eligible outcomes: every player meets the target (eq. (13)). -/
def Eligible (u : I → (t : Fin m) → A t → ℝ) (c : Outcome A) : Prop := ∀ i, tau u i ≤ util u i c

/-- Welfare `W(c) = ∑_i u_i(c)` (eq. (14)). -/
def welfare (u : I → (t : Fin m) → A t → ℝ) (c : Outcome A) : ℝ := ∑ i, util u i c

/-- One step of the scan (lines 9 to 11): skip ineligible entries, store the first eligible one,
replace only on a strict welfare increase. -/
noncomputable def step {X : Type} (elig : X → Prop) [DecidablePred elig] (score : X → ℝ)
    (o : Option X) (x : X) : Option X :=
  if elig x then
    match o with
    | none => some x
    | some y => if score y < score x then some x else some y
  else o

/-- The scan over a list of outcomes (lines 6 to 12). -/
noncomputable def scan {X : Type} (elig : X → Prop) [DecidablePred elig] (score : X → ℝ) (xs : List X) :
    Option X :=
  xs.foldl (step elig score) none

open scoped Classical in
/-- Algorithm 1 run on an enumeration `order` of the outcomes. -/
noncomputable def algorithm (u : I → (t : Fin m) → A t → ℝ) (order : List (Outcome A)) :
    Option (Outcome A) :=
  scan (Eligible u) (welfare u) order

/-! ### The instance of Example 1 (two players, five issues) -/

/-- Number of alternatives: three on issue one, two on each of the other four. -/
def ex1k : Fin 5 → ℕ
  | 0 => 3
  | _ => 2

instance ex1k_nonempty (t : Fin 5) : Nonempty (Fin (ex1k t)) :=
  ⟨⟨0, by unfold ex1k; split <;> norm_num⟩⟩

/-- Utility pairs: issue one offers `(6,0), (0,6), (4,4)`; the others offer `(2,0), (0,2)`. -/
def ex1tab (i : Fin 2) (t : Fin 5) (k : ℕ) : ℝ :=
  if t = 0 then
    (if k = 0 then (if i = 0 then 6 else 0) else if k = 1 then (if i = 0 then 0 else 6) else 4)
  else
    (if k = 0 then (if i = 0 then 2 else 0) else (if i = 0 then 0 else 2))

/-- The utilities of Example 1. -/
def ex1u (i : Fin 2) (t : Fin 5) (a : Fin (ex1k t)) : ℝ := ex1tab i t a.val

/-- Choose `(0,6)` on issue one and split the other four evenly: totals `(4,10)`. -/
def ex1c1 : Outcome (fun t : Fin 5 => Fin (ex1k t)) :=
  fun t => ⟨(![1, 0, 0, 1, 1] : Fin 5 → ℕ) t, by fin_cases t <;> simp [ex1k]⟩

/-- Choose `(4,4)` on issue one and give player 2 the rest: totals `(4,12)`. -/
def ex1c2 : Outcome (fun t : Fin 5 => Fin (ex1k t)) :=
  fun t => ⟨(![2, 1, 1, 1, 1] : Fin 5 → ℕ) t, by fin_cases t <;> simp [ex1k]⟩

end Kahana2026


