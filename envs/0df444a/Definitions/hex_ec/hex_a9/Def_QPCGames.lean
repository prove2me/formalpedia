-- Prove2me | Definitions.hex_ec.hex_a9.Def_QPCGames
-- name    : QPCGames
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:35:12.280758+00:00
-- url     : https://prove2.me/theorems/eca9ee54-d0cf-5dcf-b049-2625ec01a428
-- title:
--   Bounded tests for synchronous game tables
-- statement:
--   A finite table specifies a game with rational question probabilities. The high case has a synchronous tracial projective strategy of score above $9/10$. In the low case every finite tensor product strategy with positive operator valued measurements scores at most $1/2$. A finite search on real coordinates detects a score of at least $3/4$ within a given dimension bound, with a controlled loss in the converse direction.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.Replacement, Positivity.GameTest, Positivity.GameEncoding, Positivity.GameMatrices, Positivity.GameRows.

import Definitions.hex_c4.hex_70.Def_QPCProblem
import Mathlib.Computability.Reduce
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block

/- Positivity.Replacement -/
section
/-!
# Restricting a halting reduction by a decidable test

A computable test may certify halting for some machines, but it must miss a halting
machine. Redirecting every accepted input to that machine preserves the halting
answer and forces the entire range of a reduction to fail the test.
-/

namespace CapacityPositivity

open Encodable Nat.Partrec.Code
open Nat.Partrec (Code)

/-- Hard-wire the input to a semidecider. The resulting program ignores its argument. -/
theorem re_oneOne_halting_zero {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    p ≤₁ (fun c : Code => (c.eval 0).Dom) := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp hp)
  refine ⟨fun x => Code.comp c (Code.const (encode x)),
    (primrec₂_comp.comp (Primrec.const c) (primrec_const.comp Primrec.encode)).to_comp, ?_, ?_⟩
  · intro x y h
    exact encode_injective (const_inj (Code.comp.inj h).2)
  · intro x
    change p x ↔ ((Code.comp c (Code.const (encode x))).eval 0).Dom
    simp [eval, hc, Part.dom_iff_mem, Part.mem_assert_iff]

/-- A sound decidable halting test always misses a halting program. -/
theorem exists_halting_rejected (test : Code → Prop) (htest : ComputablePred test)
    (hsound : ∀ c, test c → (c.eval 0).Dom) :
    ∃ z : Code, (z.eval 0).Dom ∧ ¬test z := by
  by_contra h
  apply ComputablePred.halting_problem 0
  exact htest.of_eq fun c =>
    ⟨hsound c, fun hc => Classical.byContradiction fun hn => h ⟨c, hc, hn⟩⟩

/-- A uniform search over pairs of programs and time bounds finds a missed halting
program for every member of a computable family of sound tests. -/
theorem search_halting_rejected {ι : Type*} [Primcodable ι] (test : ι → Code → Prop)
    (htest : ComputablePred (fun p : ι × Code => test p.1 p.2))
    (hsound : ∀ i c, test i c → (c.eval 0).Dom) :
    ∃ z : ι → Code, Computable z ∧ ∀ i, ((z i).eval 0).Dom ∧ ¬test i (z i) := by
  let entry := Denumerable.ofNat (Code × ℕ)
  have he : Computable entry := (Primrec.ofNat _).to_comp
  obtain ⟨reject, hr, heq⟩ := ComputablePred.computable_iff.mp htest.not
  have spec (i : ι) (c : Code) : ¬test i c ↔ reject (i, c) = true :=
    Iff.of_eq (congrFun heq (i, c))
  let ok := fun (i : ι) (n : ℕ) =>
    reject (i, (entry n).1) && (evaln (entry n).2 (entry n).1 0).isSome
  have hok : ComputablePred (fun p : ι × ℕ => ok p.1 p.2 = true) := by
    have h := he.comp (Computable.snd (α := ι))
    refine ComputablePred.computable_iff.mpr ⟨_, ?_, rfl⟩
    exact Primrec.and.to_comp.comp (hr.comp (Computable.fst.pair (Computable.fst.comp h)))
      (Primrec.option_isSome.to_comp.comp (primrec_evaln.to_comp.comp
        (((Computable.snd.comp h).pair (Computable.fst.comp h)).pair (Computable.const 0))))
  have hex (i : ι) : ∃ n, ok i n = true := by
    have ht : ComputablePred (test i) := by
      obtain ⟨d, hd⟩ := htest
      exact ⟨fun c => d (i, c), hd.comp ((Computable.const i).pair Computable.id)⟩
    obtain ⟨z, hz, hn⟩ := exists_halting_rejected _ ht (hsound i)
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hz
    obtain ⟨k, hk⟩ := evaln_complete.mp hx
    refine ⟨encode (z, k), ?_⟩
    simpa [ok, entry, (spec i z).mp hn] using Option.isSome_iff_exists.mpr ⟨x, hk⟩
  have hfind := Computable.find (P := fun i n => ok i n = true) hok hex
  refine ⟨fun i => (entry (Nat.find (hex i))).1, Computable.fst.comp (he.comp hfind), fun i => ?_⟩
  obtain ⟨hn, hs⟩ := Bool.and_eq_true_iff.mp (Nat.find_spec (hex i))
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨Part.dom_iff_mem.mpr ⟨x, evaln_sound hx⟩, (spec _ _).mpr hn⟩

/-- Replace all test successes by one fixed halting program. Every failure is unchanged. -/
theorem replace_accepted (test : Code → Prop) (htest : ComputablePred test)
    (hsound : ∀ c, test c → (c.eval 0).Dom) :
    ∃ (z : Code) (f : Code → Code), (z.eval 0).Dom ∧ ¬test z ∧ Computable f ∧
      ∀ c, ¬test (f c) ∧ ((c.eval 0).Dom ↔ ((f c).eval 0).Dom) ∧
        (test c → f c = z) ∧ (¬test c → f c = c) := by
  obtain ⟨z, hz, hfail⟩ := exists_halting_rejected test htest hsound
  obtain ⟨d, hd⟩ := htest
  let f : Code → Code := fun c => if test c then z else c
  refine ⟨z, f, hz, hfail, ?_, ?_⟩
  · refine (hd.cond (Computable.const z) Computable.id).of_eq fun c => ?_
    simp [f, Bool.cond_decide]
  · intro c
    by_cases h : test c
    · rw [show f c = z from if_pos h]
      exact ⟨hfail, iff_of_true (hsound c h) hz, fun _ => rfl, fun hn => (hn h).elim⟩
    · rw [show f c = c from if_neg h]
      exact ⟨h, Iff.rfl, fun hp => (h hp).elim, fun _ => rfl⟩

/-- Every recursively enumerable predicate reduces to halting on test failures alone. -/
theorem re_reduce_avoiding {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p)
    (test : Code → Prop) (htest : ComputablePred test)
    (hsound : ∀ c, test c → (c.eval 0).Dom) :
    ∃ f : α → Code, Computable f ∧ ∀ a, ¬test (f a) ∧ (p a ↔ ((f a).eval 0).Dom) := by
  obtain ⟨g, hg, hred⟩ := (re_oneOne_halting_zero hp).to_many_one
  obtain ⟨_, f, _, _, hf, h⟩ := replace_accepted test htest hsound
  exact ⟨f ∘ g, hf.comp hg, fun a => ⟨(h (g a)).1, (hred a).trans (h (g a)).2.1⟩⟩

end CapacityPositivity
end

/- Positivity.GameTest -/
section
/-!
# A computable test from bounded quadratic constraints

A finite system of weak quadratic inequalities on the unit cube has a semidecidable
infeasibility test. At stage `n` we subdivide the first `n` coordinates into intervals
of length `1 / (n+1)`. We discard a box whenever a left lower bound exceeds a right
upper bound. If each stage has a surviving box, compactness gives a feasible point.

This permits a one-sided test in the delayed-witness argument. Simulate a program
in parallel with the search for an infeasibility certificate. The simulation wins
only on halting programs. The other branch can win only if there is no witness.
-/

namespace CapacityPositivity.GameTest

open Filter Topology
open Nat.Partrec (Code)
open Nat.Partrec.Code (evaln evaln_complete evaln_sound primrec_evaln)

/-- A sum of products of coordinates. Coordinate zero is fixed at one. Multiplicities
encode natural coefficients. A difference of two such sums permits signed coefficients. -/
abbrev Quadratic := List (ℕ × ℕ)

/-- Each pair in the list represents a weak inequality, left side at most right side. -/
abbrev Constraints := List (Quadratic × Quadratic)

def value {R : Type} [Zero R] [Add R] [Mul R] (x : ℕ → R) (p : Quadratic) : R :=
  p.foldr (fun t s => x t.1 * x t.2 + s) 0

/-- Existence of a point of the closed cube satisfying the constraints exactly. -/
def Feasible (C : Constraints) : Prop :=
  ∃ x ∈ Set.Icc (0 : ℕ → ℝ) 1, x 0 = 1 ∧ ∀ p ∈ C, value x p.1 ≤ value x p.2

private theorem value_mono {x y : ℕ → ℝ} (hx : 0 ≤ x) (h : x ≤ y) (p : Quadratic) :
    value x p ≤ value y p := by
  induction p with
  | nil => exact le_rfl
  | cons t p ih => exact add_le_add (mul_le_mul (h _) (h _) (hx _) ((hx _).trans (h _))) ih

private theorem value_limit {x : ℕ → ℝ} {u : ℕ → ℕ → ℝ} (h : Tendsto u atTop (𝓝 x))
    (p : Quadratic) : Tendsto (fun n => value (u n) p) atTop (𝓝 (value x p)) := by
  induction p with
  | nil => exact tendsto_const_nhds
  | cons t p ih =>
    exact ((tendsto_pi_nhds.mp h t.1).mul (tendsto_pi_nhds.mp h t.2)).add ih

/-- At stage `n` a box has one integer for each of the first `k` free coordinates. -/
def boxes (n k : ℕ) : List (List ℕ) :=
  Nat.rec (motive := fun _ => List (List ℕ)) [[]]
    (fun _ prev => (List.range (n + 2)).flatMap fun j => prev.map (j :: ·)) k

private theorem boxes_succ (n k : ℕ) (t : List ℕ) :
    t ∈ boxes n (k + 1) ↔ ∃ j ≤ n + 1, ∃ u ∈ boxes n k, j :: u = t := by
  change t ∈ (List.range (n + 2)).flatMap (fun j => (boxes n k).map (j :: ·)) ↔ _
  simp [List.mem_flatMap, Nat.lt_succ_iff]

private theorem boxes_bound {n k : ℕ} {t : List ℕ} (ht : t ∈ boxes n k) :
    t.length = k ∧ ∀ i, t.getD i 0 ≤ n + 1 := by
  induction k generalizing t with
  | zero =>
    have ht' : t = [] := List.mem_singleton.mp ht
    simp [ht', List.getD]
  | succ k ih =>
    obtain ⟨j, hj, u, hu, rfl⟩ := (boxes_succ n k t).mp ht
    obtain ⟨hl, hb⟩ := ih hu
    refine ⟨by simp [hl], fun i => ?_⟩
    cases i with
    | zero => exact hj
    | succ i => exact hb i

private theorem cover (n k : ℕ) (x : ℕ → ℝ) (hx : x ∈ Set.Icc (0 : ℕ → ℝ) 1) :
    ∃ t ∈ boxes n k, ∀ i, (t.getD i 0 : ℝ) ≤ x i * (n + 1) ∧
      x i * (n + 1) ≤ (t.getD i n : ℝ) + 1 := by
  induction k generalizing x with
  | zero =>
    refine ⟨[], List.mem_singleton.mpr rfl, fun i => ?_⟩
    have hb : 0 ≤ x i ∧ x i ≤ 1 := ⟨hx.1 i, hx.2 i⟩
    simp only [List.getD, List.getElem?_nil, Option.getD_none, Nat.cast_zero]
    exact ⟨mul_nonneg hb.1 (by positivity), mul_le_of_le_one_left (by positivity) hb.2⟩
  | succ k ih =>
    obtain ⟨u, hu, hs⟩ := ih (fun i => x (i + 1)) ⟨fun i => hx.1 (i+1), fun i => hx.2 (i+1)⟩
    have hb : 0 ≤ x 0 ∧ x 0 ≤ 1 := ⟨hx.1 0, hx.2 0⟩
    let j := ⌊x 0 * (n + 1)⌋₊
    have hj : j ≤ n + 1 := Nat.floor_le_of_le (by
      push_cast
      exact mul_le_of_le_one_left (by positivity) hb.2)
    refine ⟨j :: u, (boxes_succ _ _ _).mpr ⟨j, hj, u, hu, rfl⟩, fun i => ?_⟩
    cases i with
    | zero =>
      exact ⟨Nat.floor_le (mul_nonneg hb.1 (by positivity)), (Nat.lt_floor_add_one _).le⟩
    | succ i => exact hs i

def lower (b : ℕ × List ℕ) (i : ℕ) : ℕ := Nat.casesOn i (b.1 + 1) (fun j => b.2.getD j 0)
def upper (b : ℕ × List ℕ) (i : ℕ) : ℕ := Nat.casesOn i (b.1 + 1) (fun j => b.2.getD j b.1 + 1)

private noncomputable def vertex (f : (ℕ × List ℕ) → ℕ → ℕ) (n : ℕ) (t : List ℕ)
    (i : ℕ) : ℝ := (f (n,t) i : ℝ) / (n + 1)

private theorem vertex_zero (n : ℕ) (t : List ℕ) :
    vertex lower n t 0 = 1 ∧ vertex upper n t 0 = 1 := by
  simp [vertex, lower, upper, div_self (show (n : ℝ) + 1 ≠ 0 by positivity)]

private theorem lower_mem {n k : ℕ} {t : List ℕ} (ht : t ∈ boxes n k) :
    vertex lower n t ∈ Set.Icc (0 : ℕ → ℝ) 1 := by
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (by positivity), fun i => ?_⟩
  cases i with
  | zero => exact (vertex_zero _ _).1.le
  | succ i =>
    change (t.getD i 0 : ℝ) / (n + 1) ≤ 1
    apply (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr
    exact_mod_cast (boxes_bound ht).2 i

private theorem vertex_value (f : (ℕ × List ℕ) → ℕ → ℕ) (n : ℕ) (t : List ℕ) (p : Quadratic) :
    value (vertex f n t) p = (↑(value (f (n,t)) p) : ℝ) / ((n + 1) * (n + 1)) := by
  induction p with
  | nil => simp [value]
  | cons j p ih =>
    change vertex f n t j.1 * vertex f n t j.2 + value (vertex f n t) p =
      ((↑(f (n,t) j.1 * f (n,t) j.2 + value (f (n,t)) p) : ℝ) / _)
    rw [ih, Nat.cast_add, Nat.cast_mul, add_div, vertex, vertex, div_mul_div_comm]

def Survives (C : Constraints) (n : ℕ) (t : List ℕ) : Prop :=
  ∀ p ∈ C, value (lower (n,t)) p.1 ≤ value (upper (n,t)) p.2

private theorem survives_iff (C : Constraints) (n : ℕ) (t : List ℕ) :
    Survives C n t ↔ ∀ p ∈ C, value (vertex lower n t) p.1 ≤ value (vertex upper n t) p.2 := by
  unfold Survives
  simp only [vertex_value, div_le_div_iff_of_pos_right (by positivity :
    (0 : ℝ) < (n + 1) * (n + 1)), Nat.cast_le]

private theorem survives_of_feasible (C : Constraints) (h : Feasible C) (n : ℕ) :
    ∃ t ∈ boxes n n, Survives C n t := by
  obtain ⟨x, hx, h0, hp⟩ := h
  obtain ⟨t, ht, hs⟩ := cover n n (fun i => x (i+1)) ⟨fun i => hx.1 (i+1), fun i => hx.2 (i+1)⟩
  have hb (i : ℕ) : vertex lower n t i ≤ x i ∧ x i ≤ vertex upper n t i := by
    cases i with
    | zero => rw [h0, (vertex_zero _ _).1, (vertex_zero _ _).2]; exact ⟨le_rfl, le_rfl⟩
    | succ i =>
      simp only [vertex, lower, upper, Nat.cast_add, Nat.cast_one,
        div_le_iff₀ (by positivity : (0 : ℝ) < n + 1),
        le_div_iff₀ (by positivity : (0 : ℝ) < n + 1)]
      exact hs i
  refine ⟨t, ht, (survives_iff _ _ _).mpr fun p hmem => ?_⟩
  exact (value_mono (lower_mem ht).1 (fun i => (hb i).1) _).trans
    ((hp p hmem).trans (value_mono hx.1 (fun i => (hb i).2) _))

/-- Surviving boxes at every resolution give an exact real point. -/
theorem feasible_iff (C : Constraints) :
    Feasible C ↔ ∀ n, ∃ t ∈ boxes n n, Survives C n t := by
  refine ⟨survives_of_feasible C, fun h => ?_⟩
  choose t ht hs using h
  let L := fun n => vertex lower n (t n)
  let U := fun n => vertex upper n (t n)
  obtain ⟨x, hx, φ, hφ, hL⟩ := isCompact_Icc.tendsto_subseq
    (x := L) (fun n => lower_mem (ht n))
  have h0 : x 0 = 1 := tendsto_nhds_unique (tendsto_pi_nhds.mp hL 0)
    (tendsto_const_nhds.congr fun _ => (vertex_zero _ _).1.symm)
  have hU : Tendsto (U ∘ φ) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    cases i with
    | zero =>
      rw [h0]
      exact tendsto_const_nhds.congr fun _ => (vertex_zero _ _).2.symm
    | succ i =>
      have heps := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      have hl := (tendsto_pi_nhds.mp hL (i + 1)).add heps
      rw [add_zero] at hl
      apply hl.congr'
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i)] with k hk
      have hi : i < (t (φ k)).length := by rw [(boxes_bound (ht _)).1]; exact hk
      change ((t (φ k)).getD i 0 : ℝ) / (φ k + 1) + 1 / (φ k + 1 : ℝ) =
        (↑((t (φ k)).getD i (φ k) + 1) : ℝ) / (φ k + 1)
      simp [List.getD, List.getElem?_eq_getElem hi, add_div]
  refine ⟨x, hx, h0, fun p hp => ?_⟩
  exact le_of_tendsto_of_tendsto (value_limit hL _) (value_limit hU _)
    (Eventually.of_forall fun n => (survives_iff _ _ _).mp (hs (φ n)) _ hp)

/-- A finite certificate of infeasibility, checked with integer arithmetic. -/
def Excluded (C : Constraints) (n : ℕ) := ¬∃ t ∈ boxes n n, Survives C n t

theorem excluded_iff (C : Constraints) : (∃ n, Excluded C n) ↔ ¬Feasible C := by
  simp only [feasible_iff, not_forall, Excluded]

section Effective
open Primrec

private theorem boxes_rec : Primrec₂ boxes :=
  nat_rec (g := fun (n : ℕ) (q : ℕ × List (List ℕ)) =>
      (List.range (n + 2)).flatMap fun j => q.2.map (j :: ·))
    (const [[]]) <| (list_flatMap (g := fun (p : ℕ × ℕ × List (List ℕ)) j =>
      p.2.2.map (j :: ·))
      (list_range.comp (nat_add.comp fst (const 2)))
      (list_map (g := fun (p : (ℕ × ℕ × List (List ℕ)) × ℕ) (t : List ℕ) => p.2 :: t)
        (snd.comp (snd.comp fst))
        (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂

private theorem lower_rec : Primrec₂ lower :=
  (nat_casesOn (h := fun (p : (ℕ × List ℕ) × ℕ) j => p.1.2.getD j 0)
    snd (nat_add.comp (fst.comp fst) (const 1))
    ((list_getD 0).comp (snd.comp (fst.comp fst)) snd).to₂).to₂

private theorem upper_rec : Primrec₂ upper :=
  (nat_casesOn (h := fun (p : (ℕ × List ℕ) × ℕ) j => p.1.2.getD j p.1.1 + 1)
    snd (nat_add.comp (fst.comp fst) (const 1))
    (nat_add.comp (option_getD.comp
      (list_getElem?.comp (snd.comp (fst.comp fst)) snd) (fst.comp (fst.comp fst)))
      (const 1)).to₂).to₂

private theorem value_rec {f : (ℕ × List ℕ) → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun b p => value (f b) p :=
  (list_foldr (h := fun (p : (ℕ × List ℕ) × Quadratic) (q : (ℕ × ℕ) × ℕ) =>
      f p.1 q.1.1 * f p.1 q.1.2 + q.2)
    snd (const 0) (nat_add.comp (nat_mul.comp
      (hf.comp (fst.comp fst) (fst.comp (fst.comp snd)))
      (hf.comp (fst.comp fst) (snd.comp (fst.comp snd)))) (snd.comp snd)).to₂).to₂

/-- Testing all the boxes in a given subdivision is primitive recursive. -/
theorem excluded_rec : PrimrecRel Excluded := by
  have cmp : PrimrecRel fun (p : Quadratic × Quadratic) b =>
      value (lower b) p.1 ≤ value (upper b) p.2 :=
    nat_le.comp ((value_rec lower_rec).comp snd (fst.comp fst))
      ((value_rec upper_rec).comp snd (snd.comp fst))
  have hs : PrimrecRel fun (t : List ℕ) (a : Constraints × ℕ) => Survives a.1 a.2 t :=
    cmp.forall_mem_list.comp (fst.comp snd) ((snd.comp snd).pair fst)
  exact (hs.exists_mem_list.comp (boxes_rec.comp snd snd) Primrec.id).not

end Effective

/-- Infeasibility of a finite system is recursively enumerable. -/
theorem infeasible_re : REPred fun C => ¬Feasible C := by
  obtain ⟨d, hd⟩ := excluded_rec
  have hs : Partrec (fun C => Nat.rfind fun n => Part.some (@decide (Excluded C n) (d (C,n)))) :=
    Partrec.rfind hd.to_comp.partrec
  refine hs.dom_re.of_eq fun C => ?_
  rw [← excluded_iff]
  refine Nat.rfind_dom.trans ?_
  simp

/-- Race the finite tests against bounded simulation. Assuming a feasible point
implies halting, the resulting decidable test accepts all feasible systems and
only halting programs. -/
theorem feasible_halting_test (C : Code → Constraints) (hc : Computable C)
    (hsound : ∀ c, Feasible (C c) → (c.eval 0).Dom) :
    ∃ test : Code → Prop, ComputablePred test ∧ (∀ c, test c → (c.eval 0).Dom) ∧
      (∀ c, Feasible (C c) → test c) := by
  classical
  let halt := fun c n => (evaln n c 0).isSome
  let stop := fun c n => halt c n = true ∨ Excluded (C c) n
  have hh : Computable₂ halt := (Primrec.option_isSome.to_comp.comp
    (primrec_evaln.to_comp.comp
      ((Computable.snd.pair Computable.fst).pair (Computable.const 0)))).to₂
  have check : ComputablePred (fun p : Code × ℕ => stop p.1 p.2) := by
    have he : Computable (fun p : Code × ℕ => decide (Excluded (C p.1) p.2)) :=
      excluded_rec.decide.to_comp.comp (hc.comp Computable.fst) Computable.snd
    refine ComputablePred.computable_iff.mpr ⟨_, Primrec.or.to_comp.comp hh he, ?_⟩
    funext p
    simp [stop]
  have total (c : Code) : ∃ n, stop c n := by
    by_cases h : Feasible (C c)
    · obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp (hsound c h)
      obtain ⟨n, hn⟩ := evaln_complete.mp hx
      exact ⟨n, Or.inl (Option.isSome_iff_exists.mpr ⟨x, hn⟩)⟩
    · obtain ⟨n, hn⟩ := (excluded_iff _).mpr h
      exact ⟨n, Or.inr hn⟩
  have hfind := Computable.find (P := stop) check total
  refine ⟨fun c => halt c (Nat.find (total c)) = true,
    ComputablePred.computable_iff.mpr ⟨_, hh.comp Computable.id hfind, rfl⟩, ?_, ?_⟩
  · intro c h
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
    exact Part.dom_iff_mem.mpr ⟨x, evaln_sound hx⟩
  · intro c h
    exact (Nat.find_spec (total c)).resolve_right fun he => (excluded_iff _).mp ⟨_, he⟩ h

/-- A computable system of bounded quadratic inequalities sound for halting can
be avoided on every output of a many-one reduction from any enumerable problem. -/
theorem re_reduce_infeasible {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p)
    (C : Code → Constraints) (hc : Computable C)
    (hsound : ∀ c, Feasible (C c) → (c.eval 0).Dom) :
    ∃ f : α → Code, Computable f ∧ ∀ a, ¬Feasible (C (f a)) ∧ (p a ↔ ((f a).eval 0).Dom) := by
  obtain ⟨test, ht, hs, h⟩ := feasible_halting_test C hc hsound
  obtain ⟨f, hf, hred⟩ := re_reduce_avoiding hp test ht hs
  exact ⟨f, hf, fun a => ⟨fun hfeas => (hred a).1 (h _ hfeas), (hred a).2⟩⟩

end CapacityPositivity.GameTest
end

/- Positivity.GameEncoding -/
section
/-!
# Encoding bounded amplitudes as cube coordinates

A real coordinate in `[-1,1]` is a difference of two coordinates in the unit
interval. We expand products on the two sides of each quadratic inequality.
The distinguished signed coordinate zero is fixed to one by a separate constraint.
-/

namespace CapacityPositivity.GameEncoding
open GameTest

def SignedFeasible (C : Constraints) : Prop :=
  ∃ z : ℕ → ℝ, (∀ i, -1 ≤ z i ∧ z i ≤ 1) ∧ z 0 = 1 ∧
    ∀ p ∈ C, value z p.1 ≤ value z p.2

def pos (i : ℕ) := Nat.pair i 0 + 1
def neg (i : ℕ) := Nat.pair i 1 + 1

def same (p : Quadratic) : Quadratic :=
  p.flatMap fun t => [(pos t.1, pos t.2), (neg t.1, neg t.2)]

def cross (p : Quadratic) : Quadratic :=
  p.flatMap fun t => [(pos t.1, neg t.2), (neg t.1, pos t.2)]

def compileRow (p : Quadratic × Quadratic) : Quadratic × Quadratic :=
  (same p.1 ++ cross p.2, same p.2 ++ cross p.1)

def compile (C : Constraints) : Constraints :=
  ([(0, 0), (neg 0, 0)], [(pos 0, 0)]) :: C.map compileRow

private theorem value_append (x : ℕ → ℝ) (p q : Quadratic) :
    value x (p ++ q) = value x p + value x q := by
  induction p with
  | nil => simp [value]
  | cons t p ih =>
    simp only [value, List.cons_append, List.foldr_cons] at *
    rw [ih, add_assoc]

private theorem value_signed (x : ℕ → ℝ) (p : Quadratic) :
    value (fun i => x (pos i) - x (neg i)) p = value x (same p) - value x (cross p) := by
  induction p with
  | nil => simp [value, same, cross]
  | cons t p ih =>
    change (x (pos t.1) - x (neg t.1)) * (x (pos t.2) - x (neg t.2)) +
        value (fun i => x (pos i) - x (neg i)) p =
      (x (pos t.1) * x (pos t.2) + (x (neg t.1) * x (neg t.2) + value x (same p))) -
      (x (pos t.1) * x (neg t.2) + (x (neg t.1) * x (pos t.2) + value x (cross p)))
    rw [ih]
    ring

private theorem rows_iff (x : ℕ → ℝ) (C : Constraints) :
    (∀ p ∈ C.map compileRow, value x p.1 ≤ value x p.2) ↔
      ∀ p ∈ C, value (fun i => x (pos i) - x (neg i)) p.1 ≤
        value (fun i => x (pos i) - x (neg i)) p.2 := by
  simp only [List.forall_mem_map, compileRow, value_append, value_signed]
  exact forall_congr' fun p => forall_congr' fun _ => by constructor <;> intro h <;> linarith

/-- The compiled system lives in the unit cube and has exactly the same feasibility. -/
theorem compile_iff (C : Constraints) : Feasible (compile C) ↔ SignedFeasible C := by
  constructor
  · rintro ⟨x, hx, h0, h⟩
    obtain ⟨hunit, hr⟩ := List.forall_mem_cons.mp h
    have hb (i) : 0 ≤ x i ∧ x i ≤ 1 := ⟨hx.1 i, hx.2 i⟩
    refine ⟨fun i => x (pos i) - x (neg i), ?_, ?_, (rows_iff _ _).mp hr⟩
    · intro i
      constructor <;> linarith [hb (pos i), hb (neg i)]
    · simp only [value, List.foldr_cons, List.foldr_nil, h0, mul_one, add_zero] at hunit
      linarith [hb (pos 0), hb (neg 0)]
  · rintro ⟨z, hz, h0, h⟩
    let x : ℕ → ℝ := fun n => Nat.casesOn n 1 fun j =>
      if j.unpair.2 = 0 then (1 + z j.unpair.1) / 2 else (1 - z j.unpair.1) / 2
    have hx (i) : 0 ≤ x i ∧ x i ≤ 1 := by
      cases i with
      | zero => exact ⟨zero_le_one, le_rfl⟩
      | succ i =>
        simp only [x]
        split <;> constructor <;> linarith [hz i.unpair.1]
    have he : (fun i => x (pos i) - x (neg i)) = z := by
      funext i
      simp [x, pos, neg]
      ring
    refine ⟨x, ⟨fun i => (hx i).1, fun i => (hx i).2⟩, rfl,
      List.forall_mem_cons.mpr ⟨?_, (rows_iff x C).mpr ?_⟩⟩
    · simp [x, pos, neg, value, h0]
    · rw [he]
      exact h

section
open Primrec

private theorem pair_pos_rec : Primrec pos :=
  nat_add.comp (Primrec₂.natPair.comp Primrec.id (const 0)) (const 1)
private theorem pair_neg_rec : Primrec neg :=
  nat_add.comp (Primrec₂.natPair.comp Primrec.id (const 1)) (const 1)

private theorem expand_rec {a b c d : ℕ → ℕ} (ha : Primrec a) (hb : Primrec b)
    (hc : Primrec c) (hd : Primrec d) : Primrec fun p : Quadratic =>
      p.flatMap fun t => [(a t.1, b t.2), (c t.1, d t.2)] :=
  list_flatMap (g := fun (_ : Quadratic) (t : ℕ × ℕ) => [(a t.1, b t.2), (c t.1, d t.2)])
    Primrec.id (list_cons.comp
      ((ha.comp (fst.comp snd)).pair (hb.comp (snd.comp snd)))
      (list_cons.comp ((hc.comp (fst.comp snd)).pair (hd.comp (snd.comp snd)))
        (const []))).to₂

theorem compile_rec : Primrec compile := by
  have hs : Primrec same := expand_rec pair_pos_rec pair_pos_rec pair_neg_rec pair_neg_rec
  have hc : Primrec cross := expand_rec pair_pos_rec pair_neg_rec pair_neg_rec pair_pos_rec
  have hr : Primrec compileRow :=
    (list_append.comp (hs.comp fst) (hc.comp snd)).pair
      (list_append.comp (hs.comp snd) (hc.comp fst))
  exact list_cons.comp (const ([(0, 0), (neg 0, 0)], [(pos 0, 0)]))
    (list_map (g := fun (_ : Constraints) p => compileRow p) Primrec.id (hr.comp snd).to₂)

end

/-! ## Real finite-dimensional strategies

Both parties use the common padded question and answer alphabets `range m`.
A label consists of a question and an answer. The list of winning events repeats
each event according to its integer weight after clearing the common denominator.
A game code is `((d, m), winning events, threshold)`.

Coordinate tags 0, 1, 2, 3 and 4 store the state, the two players' Kraus operators,
the partially contracted state and the final amplitudes, respectively.
-/

abbrev Label := ℕ × ℕ
abbrev Event := Label × Label
abbrev Shape := ℕ × ℕ
abbrev Game := Shape × List Event × ℕ
abbrev Slot := ℕ × ℕ

def cart {α β : Type} (a : List α) (b : List β) := a.flatMap fun i => b.map (i, ·)
def square (n : ℕ) := cart (List.range n) (List.range n)

def wire {α : Type} [Encodable α] (tag : ℕ) (a : α) := Nat.pair tag (Encodable.encode a) + 1

def stateRow (s : Shape) : Quadratic × Quadratic :=
  ((square s.1).map fun i => (wire 0 i, wire 0 i), [(0,0)])

/-- Each Kraus family has orthonormal stacked columns, so that the effects sum to identity. -/
def krausRow (tag d m x : ℕ) (ij : Slot) : Quadratic × Quadratic :=
  ((cart (List.range m) (List.range d)).map fun ak =>
    (wire tag ((x,ak.1),ak.2,ij.1), wire tag ((x,ak.1),ak.2,ij.2)),
    if ij.1 = ij.2 then [(0,0)] else [])

def leftRow (d : ℕ) (l : Label) (kj : Slot) : Quadratic × Quadratic :=
  ((List.range d).map fun i => (wire 1 (l,kj.1,i), wire 0 (i,kj.2)), [(wire 3 (l,kj),0)])

def rightRow (d : ℕ) (e : Event) (kl : Slot) : Quadratic × Quadratic :=
  ((List.range d).map fun j => (wire 3 (e.1,kl.1,j), wire 2 (e.2,kl.2,j)), [(wire 4 (e,kl),0)])

def normRows (s : Shape) (tag : ℕ) : Constraints :=
  (cart (List.range s.2) (square s.1)).map fun p => krausRow tag s.1 s.2 p.1 p.2

def leftRows (s : Shape) : Constraints :=
  (cart (square s.2) (square s.1)).map fun p => leftRow s.1 p.1 p.2

def rightRows (s : Shape) : Constraints :=
  (cart (cart (square s.2) (square s.2)) (square s.1)).map fun p => rightRow s.1 p.1 p.2

def equations (s : Shape) : Constraints :=
  stateRow s :: (normRows s 1 ++ normRows s 2 ++ leftRows s ++ rightRows s)

/-- Events outside the two alphabets do not contribute to the score. -/
def wins (g : Game) : List Event :=
  g.2.1.filter fun e =>
    e.1.1 < g.1.2 ∧ e.1.2 < g.1.2 ∧ e.2.1 < g.1.2 ∧ e.2.2 < g.1.2

def score (g : Game) : Quadratic :=
  (cart (wins g) (square g.1.1)).map fun p => (wire 4 p, wire 4 p)

def units (k : ℕ) : Quadratic := (List.range k).map fun _ => (0,0)

def rows (g : Game) : Constraints :=
  (units g.2.2, score g) :: (equations g.1 ++ (equations g.1).map Prod.swap)

/-- Real amplitude strategy expressed by its normalization, two matrix contractions
and a lower bound on the weighted sum of squared winning amplitudes. -/
def RealStrategy (g : Game) : Prop :=
  ∃ z : ℕ → ℝ, (∀ i, -1 ≤ z i ∧ z i ≤ 1) ∧ z 0 = 1 ∧
    (∀ r ∈ equations g.1, value z r.1 = value z r.2) ∧ (g.2.2 : ℝ) ≤ value z (score g)

private theorem value_units {z : ℕ → ℝ} (hz : z 0 = 1) (k : ℕ) :
    value z (units k) = (k : ℝ) := by
  induction k with
  | zero => simp [units, value]
  | succ k ih =>
    rw [units, List.range_succ, List.map_append, value_append]
    change value z (units k) + (z 0 * z 0 + 0) = _
    simp [ih, hz]

theorem realStrategy_iff (g : Game) : Feasible (compile (rows g)) ↔ RealStrategy g := by
  rw [compile_iff]
  unfold SignedFeasible RealStrategy
  refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun h0 => ?_
  simp only [rows, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    Prod.fst_swap, Prod.snd_swap, value_units h0]
  exact ⟨fun ⟨h, h₁, h₂⟩ => ⟨fun r hr => le_antisymm (h₁ r hr) (h₂ r hr), h⟩,
    fun ⟨h, h'⟩ => ⟨h', fun r hr => (h r hr).le, fun r hr => (h r hr).ge⟩⟩

section
open Primrec

private theorem cart_rec {α β : Type} [Primcodable α] [Primcodable β] :
    Primrec₂ (cart (α := α) (β := β)) :=
  (list_flatMap (g := fun (p : List α × List β) (i : α) => p.2.map (i, ·)) fst
    (list_map (g := fun (q : (List α × List β) × α) (j : β) => (q.2, j)) (snd.comp fst)
      ((snd.comp fst).pair snd).to₂).to₂).to₂

private theorem square_rec : Primrec square :=
  cart_rec.comp list_range list_range

private theorem wire_rec {α : Type} [Primcodable α] (n : ℕ) : Primrec (wire (α := α) n) :=
  nat_add.comp (Primrec₂.natPair.comp (const n) Primrec.encode) (const 1)

private theorem squares_rec {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} (hf : Primrec f) (n : ℕ) :
    Primrec fun x => (f x).map fun i => (wire n i, wire n i) :=
  list_map (g := fun (_ : α) (i : β) => (wire n i, wire n i)) hf
    (((wire_rec n).comp snd).pair ((wire_rec n).comp snd)).to₂

private theorem state_rec : Primrec stateRow :=
  (squares_rec (square_rec.comp fst) 0).pair (const [(0,0)])

private theorem norm_rec (tag : ℕ) : Primrec fun s => normRows s tag := by
  let k := fun (p : Shape × ℕ × Slot) (ak : ℕ × ℕ) =>
    (wire tag ((p.2.1,ak.1),ak.2,p.2.2.1), wire tag ((p.2.1,ak.1),ak.2,p.2.2.2))
  have hk : Primrec₂ k := by
    let arg := fun q : (Shape × ℕ × Slot) × (ℕ × ℕ) => (q.1.2.1, q.2.1)
    have ha : Primrec arg := (fst.comp (snd.comp fst)).pair (fst.comp snd)
    have hij : Primrec (fun q : (Shape × ℕ × Slot) × (ℕ × ℕ) => q.1.2.2) :=
      snd.comp (snd.comp fst)
    exact (((wire_rec tag).comp (ha.pair ((snd.comp snd).pair (fst.comp hij)))).pair
      ((wire_rec tag).comp (ha.pair ((snd.comp snd).pair (snd.comp hij))))).to₂
  have hr : Primrec (fun p : Shape × ℕ × Slot => krausRow tag p.1.1 p.1.2 p.2.1 p.2.2) :=
    (list_map (g := k) (cart_rec.comp (list_range.comp (snd.comp fst))
      (list_range.comp (fst.comp fst))) hk).pair
        (Primrec.ite (Primrec.eq.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd)))
          (const [(0,0)]) (const []))
  exact list_map (g := fun (s : Shape) (p : ℕ × Slot) => krausRow tag s.1 s.2 p.1 p.2)
    (cart_rec.comp (list_range.comp snd) (square_rec.comp fst)) hr.to₂

private theorem left_rec : Primrec leftRows := by
  let f := fun (p : Shape × Label × Slot) (i : ℕ) =>
    (wire 1 (p.2.1,p.2.2.1,i), wire 0 (i,p.2.2.2))
  have hf : Primrec₂ f := by
    have h : Primrec (fun q : (Shape × Label × Slot) × ℕ => q.1.2) := snd.comp fst
    exact (((wire_rec 1).comp ((fst.comp h).pair ((fst.comp (snd.comp h)).pair snd))).pair
      ((wire_rec 0).comp (snd.pair (snd.comp (snd.comp h))))).to₂
  have hr : Primrec (fun p : Shape × Label × Slot => leftRow p.1.1 p.2.1 p.2.2) :=
    (list_map (g := f) (list_range.comp (fst.comp fst)) hf).pair
      (list_cons.comp (((wire_rec 3).comp snd).pair (const 0)) (const []))
  exact list_map (g := fun (s : Shape) (p : Label × Slot) => leftRow s.1 p.1 p.2)
    (cart_rec.comp (square_rec.comp snd) (square_rec.comp fst)) hr.to₂

private theorem right_rec : Primrec rightRows := by
  let f := fun (p : Shape × Event × Slot) (j : ℕ) =>
    (wire 3 (p.2.1.1,p.2.2.1,j), wire 2 (p.2.1.2,p.2.2.2,j))
  have hf : Primrec₂ f := by
    have h : Primrec (fun q : (Shape × Event × Slot) × ℕ => q.1.2) := snd.comp fst
    exact (((wire_rec 3).comp ((fst.comp (fst.comp h)).pair
      ((fst.comp (snd.comp h)).pair snd))).pair ((wire_rec 2).comp
        ((snd.comp (fst.comp h)).pair ((snd.comp (snd.comp h)).pair snd)))).to₂
  have hr : Primrec (fun p : Shape × Event × Slot => rightRow p.1.1 p.2.1 p.2.2) :=
    (list_map (g := f) (list_range.comp (fst.comp fst)) hf).pair
      (list_cons.comp (((wire_rec 4).comp snd).pair (const 0)) (const []))
  exact list_map (g := fun (s : Shape) (p : Event × Slot) => rightRow s.1 p.1 p.2)
    (cart_rec.comp (cart_rec.comp (square_rec.comp snd) (square_rec.comp snd))
      (square_rec.comp fst)) hr.to₂

private theorem eq_rec : Primrec equations :=
  list_cons.comp state_rec (list_append.comp (list_append.comp
    (list_append.comp (norm_rec 1) (norm_rec 2)) left_rec) right_rec)

theorem game_rec : Primrec fun g => compile (rows g) := by
  have hv : PrimrecRel fun (e : Event) (m : ℕ) =>
      e.1.1 < m ∧ e.1.2 < m ∧ e.2.1 < m ∧ e.2.2 < m :=
    (nat_lt.comp (fst.comp (fst.comp fst)) snd).and
      ((nat_lt.comp (snd.comp (fst.comp fst)) snd).and
        ((nat_lt.comp (fst.comp (snd.comp fst)) snd).and
          (nat_lt.comp (snd.comp (snd.comp fst)) snd)))
  have hw : Primrec wins := hv.listFilter.comp (fst.comp snd) (snd.comp fst)
  have hs : Primrec score :=
    squares_rec (cart_rec.comp hw (square_rec.comp (fst.comp fst))) 4
  have hu : Primrec units :=
    list_map (g := fun (_ _ : ℕ) => (0,0)) list_range (Primrec₂.const (0,0))
  have he : Primrec fun g : Game => equations g.1 := eq_rec.comp fst
  exact compile_rec.comp (list_cons.comp ((hu.comp (snd.comp snd)).pair hs)
    (list_append.comp he (list_map (g := fun (_ : Game) (p : Quadratic × Quadratic) => p.swap) he
      ((snd.comp snd).pair (fst.comp snd)).to₂)))

end

open Nat.Partrec (Code)

/-- Bounded real game infeasibility can be recognized by a partial algorithm. -/
theorem no_strategy_re : REPred fun g => ¬RealStrategy g := by
  have hp : Partrec fun C => Part.assert (¬Feasible C) (fun _ => Part.some ()) := infeasible_re
  exact REPred.of_eq (p := fun g => ¬Feasible (compile (rows g)))
    (hp.comp game_rec.to_comp) (fun g => not_congr (realStrategy_iff g))

/-- A decidable test accepting all games with a bounded strategy and only halting programs. -/
theorem real_game_test (G : Code → Game) (hg : Computable G)
    (hs : ∀ c, RealStrategy (G c) → (c.eval 0).Dom) :
    ∃ test : Code → Prop, ComputablePred test ∧ (∀ c, test c → (c.eval 0).Dom) ∧
      (∀ c, RealStrategy (G c) → test c) := by
  obtain ⟨t, ht, hsound, h⟩ := feasible_halting_test (fun c => compile (rows (G c)))
    (game_rec.to_comp.comp hg) (fun c hc => hs c ((realStrategy_iff _).mp hc))
  exact ⟨t, ht, hsound, fun c hc => h c ((realStrategy_iff _).mpr hc)⟩

end CapacityPositivity.GameEncoding
end

/- Positivity.GameMatrices -/
section
/-!
# Finite game strategies and their amplitudes

The row and column indices of the state matrix are the two local registers.
For each question the measurement operators have a common output space with
one copy per answer. The squared norm after both operators act is exactly the
Born probability for their effects.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

abbrev Mat (d : ℕ) (R : Type) := Matrix (Fin d) (Fin d) R
abbrev Family (d m : ℕ) (R : Type) := Fin m → Fin m → Mat d R
abbrev Probabilities (m : ℕ) := Fin m → Fin m → Fin m → Fin m → ℝ

variable {d m : ℕ}

def massR (ψ : Mat d ℝ) : ℝ := ∑ i, ∑ j, ψ i j * ψ i j
def massC (ψ : Mat d ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (ψ i j)

def IsPOVM (E : Family d m ℂ) : Prop :=
  (∀ x a, (E x a).PosSemidef) ∧ ∀ x, ∑ a, E x a = 1

def IsStacked (A : Family d m ℝ) : Prop :=
  ∀ x, ∑ a, (A x a)ᵀ * A x a = 1

def born (ψ E F : Mat d ℂ) : ℝ :=
  (ψᴴ * (E * ψ * Fᵀ)).trace.re

structure ComplexPlay (d m : ℕ) where
  ψ : Mat d ℂ
  left : Family d m ℂ
  right : Family d m ℂ
  unit : massC ψ = 1
  alice : IsPOVM left
  bob : IsPOVM right

structure RealPlay (d m : ℕ) where
  ψ : Mat d ℝ
  left : Family d m ℝ
  right : Family d m ℝ
  unit : massR ψ = 1
  alice : IsStacked left
  bob : IsStacked right

def ComplexPlay.prob (S : ComplexPlay d m) : Probabilities m :=
  fun x a y b => born S.ψ (S.left x a) (S.right y b)

def RealPlay.prob (S : RealPlay d m) : Probabilities m :=
  fun x a y b => massR (S.left x a * S.ψ * (S.right y b)ᵀ)

/-- The natural-weight score counts repetitions in the event list. -/
def totalScore (m : ℕ) (events : List Event) (p : Probabilities m) : ℝ :=
  (events.map fun e =>
    if h : e.1.1 < m ∧ e.1.2 < m ∧ e.2.1 < m ∧ e.2.2 < m then
      p ⟨_,h.1⟩ ⟨_,h.2.1⟩ ⟨_,h.2.2.1⟩ ⟨_,h.2.2.2⟩
    else 0).sum

def ComplexStrategy (g : Game) : Prop :=
  ∃ S : ComplexPlay g.1.1 g.1.2, (g.2.2 : ℝ) ≤ totalScore g.1.2 g.2.1 S.prob

def vector (ψ : Mat d ℂ) (p : Fin d × Fin d) := ψ p.1 p.2

theorem vector_unit (ψ : Mat d ℂ) :
    star (vector ψ) ⬝ᵥ vector ψ = (massC ψ : ℂ) := by
  simp [dotProduct, Fintype.sum_prod_type, vector, massC, Complex.normSq_eq_conj_mul_self]

/-- Agreement with the finite tensor-product convention of the game reduction. -/
theorem born_tensor (ψ E F : Mat d ℂ) :
    born ψ E F = (star (vector ψ) ⬝ᵥ ((E ⊗ₖ F) *ᵥ vector ψ)).re := by
  unfold born
  congr 1
  simp only [trace, diag_apply, mul_apply, conjTranspose_apply, transpose_apply,
    dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, vector, kroneckerMap_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem massC_trace (ψ : Mat d ℂ) : massC ψ = (ψᴴ * ψ).trace.re := by
  simp only [massC, trace, diag_apply, mul_apply, conjTranspose_apply, Complex.re_sum]
  rw [Finset.sum_comm]
  simp [Complex.normSq_apply]

theorem born_gram (ψ A B : Mat d ℂ) :
    born ψ (Aᴴ * A) (Bᴴ * B)ᵀ = massC (A * ψ * Bᴴ) := by
  rw [born, transpose_transpose, massC_trace, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc B, Matrix.trace_mul_comm B]
  simp only [Matrix.mul_assoc]

/-- The positive square root gives a Kraus operator on the original register. -/
theorem povm_factor {E : Family d m ℂ} (h : IsPOVM E) :
    ∃ A : Family d m ℂ, ∀ x a, (A x a)ᴴ * A x a = E x a := by
  refine ⟨fun x a => CFC.sqrt (E x a), fun x a => ?_⟩
  have hp := Matrix.nonneg_iff_posSemidef.mpr (h.1 x a)
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (E x a))).isHermitian.eq
  rw [hs]
  exact CFC.sqrt_mul_sqrt_self _ hp

theorem transpose_povm {E : Family d m ℂ} (h : IsPOVM E) :
    IsPOVM (fun x a => (E x a)ᵀ) := by
  refine ⟨fun x a => (h.1 x a).transpose, fun x => ?_⟩
  rw [← Matrix.transpose_sum, h.2, Matrix.transpose_one]

theorem massR_trace (ψ : Mat d ℝ) : massR ψ = (ψᵀ * ψ).trace := by
  simp only [massR, trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]

theorem massR_transpose (ψ : Mat d ℝ) : massR ψᵀ = massR ψ := by
  simp only [massR, transpose_apply]
  rw [Finset.sum_comm]

private theorem term_le {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (i : Fin n) :
    f i ≤ ∑ j, f j :=
  Finset.single_le_sum (fun j _ => hf j) (Finset.mem_univ i)

theorem massR_nonneg (ψ : Mat d ℝ) : 0 ≤ massR ψ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem entry_unit (ψ : Mat d ℝ) (h : massR ψ ≤ 1) (i j : Fin d) : ψ i j ∈ Set.Icc (-1) 1 := by
  have hsq : ψ i j * ψ i j ≤ 1 :=
    (term_le (fun k => ψ i k * ψ i k) (fun _ => mul_self_nonneg _) j).trans
      ((term_le (fun k => ∑ l, ψ k l * ψ k l)
        (fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) i).trans h)
  constructor <;> nlinarith

theorem IsStacked.entry {A : Family d m ℝ} (h : IsStacked A)
    (x a : Fin m) (i j : Fin d) : A x a i j ∈ Set.Icc (-1) 1 := by
  have total := congrArg (fun M => M j j) (h x)
  simp only [Matrix.sum_apply, mul_apply, transpose_apply, one_apply_eq] at total
  have hsq : A x a i j * A x a i j ≤ 1 :=
    (term_le (fun k => A x a k j * A x a k j) (fun _ => mul_self_nonneg _) i).trans
      ((term_le (fun b => ∑ k, A x b k j * A x b k j)
        (fun _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) a).trans total.le)
  constructor <;> nlinarith

theorem IsStacked.contract {A : Family d m ℝ} (h : IsStacked A)
    (x a : Fin m) (ψ : Mat d ℝ) : massR (A x a * ψ) ≤ massR ψ := by
  refine (term_le (fun b => massR (A x b * ψ)) (fun _ => massR_nonneg _) a).trans_eq ?_
  simp only [massR_trace, transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum]
  simp_rw [← Matrix.mul_assoc]
  rw [← Matrix.sum_mul, h, Matrix.one_mul]

theorem RealPlay.prob_le_one (S : RealPlay d m) (x a y b : Fin m) : S.prob x a y b ≤ 1 := by
  rw [RealPlay.prob, ← massR_transpose, transpose_mul, transpose_transpose]
  refine (S.bob.contract y b _).trans ?_
  rw [massR_transpose]
  exact (S.alice.contract x a _).trans S.unit.le

end CapacityPositivity.GameEncoding
end
end

/- Positivity.GameRows -/
section
/-!
# Reading the quadratic constraints as matrix equations

The four contractions are checked on natural-number ranges in the compiler.
Here the same sums use finite matrix indices. The score retains duplicate
winning events and ignores out-of-range labels.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix GameTest

def stateAt (z : ℕ → ℝ) (d : ℕ) : Mat d ℝ :=
  fun i j => z (wire 0 (i.val,j.val))

def gateAt (z : ℕ → ℝ) (t d m : ℕ) : Family d m ℝ :=
  fun x a i j => z (wire t ((x.val,a.val),i.val,j.val))

def finalAt (z : ℕ → ℝ) (d m : ℕ) (x a y b : Fin m) : Mat d ℝ :=
  fun i j => z (wire 4 (((x.val,a.val),(y.val,b.val)),i.val,j.val))

def Contracted (z : ℕ → ℝ) (d m : ℕ) : Prop :=
  massR (stateAt z d) = 1 ∧ IsStacked (gateAt z 1 d m) ∧ IsStacked (gateAt z 2 d m) ∧
    (∀ x a, gateAt z 3 d m x a = gateAt z 1 d m x a * stateAt z d) ∧
    (∀ x a y b, finalAt z d m x a y b = gateAt z 3 d m x a * (gateAt z 2 d m y b)ᵀ)

private theorem eval_map {α : Type} (z : ℕ → ℝ) (L : List α) (f : α → ℕ × ℕ) :
    value z (L.map f) = (L.map fun i => z (f i).1 * z (f i).2).sum := by
  induction L with
  | nil => simp [value]
  | cons i L ih => simp [value] at ih ⊢; exact ih

private theorem sum_cart {α β : Type} (L : List α) (M : List β) (f : α × β → ℝ) :
    ((cart L M).map f).sum = (L.map fun i => (M.map fun j => f (i,j)).sum).sum := by
  induction L with
  | nil => simp [cart]
  | cons i L ih => simp [cart, Function.comp_def] at ih ⊢; exact ih

private theorem sum_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]

private theorem all_range {P : ℕ → Prop} {n : ℕ} :
    (∀ i ∈ List.range n, P i) ↔ ∀ i : Fin n, P i.val := by
  simp only [List.mem_range]
  exact ⟨fun h i => h _ i.isLt, fun h i hi => h ⟨i,hi⟩⟩

private theorem all_cart {α β : Type} {L : List α} {M : List β} {P : α × β → Prop} :
    (∀ p ∈ cart L M, P p) ↔ ∀ i ∈ L, ∀ j ∈ M, P (i,j) := by
  simp only [cart, List.forall_mem_flatMap, List.forall_mem_map]

private theorem norm_iff {z : ℕ → ℝ} (hz : z 0 = 1) (d m t : ℕ) :
    (∀ r ∈ normRows (d,m) t, value z r.1 = value z r.2) ↔ IsStacked (gateAt z t d m) := by
  simp only [normRows, square, List.forall_mem_map, all_cart, all_range, krausRow, eval_map,
    sum_cart, sum_range, Fin.val_inj]
  have rhs (i j : Fin d) :
      value z (if i = j then [(0,0)] else []) = (1 : Mat d ℝ) i j := by
    by_cases h : i = j <;> simp [value, one_apply, h, hz]
  simp only [rhs]
  unfold IsStacked
  refine forall_congr' fun x => ?_
  rw [← Matrix.ext_iff]
  simp only [Matrix.sum_apply, mul_apply, transpose_apply, gateAt]

private theorem left_iff {z : ℕ → ℝ} (hz : z 0 = 1) (d m : ℕ) :
    (∀ r ∈ leftRows (d,m), value z r.1 = value z r.2) ↔
      ∀ x a, gateAt z 3 d m x a = gateAt z 1 d m x a * stateAt z d := by
  simp only [leftRows, square, List.forall_mem_map, all_cart, all_range, leftRow, eval_map,
    sum_range, ← Matrix.ext_iff, mul_apply, gateAt, stateAt]
  simp only [value, List.foldr_cons, List.foldr_nil, hz, mul_one, add_zero]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => eq_comm

private theorem right_iff {z : ℕ → ℝ} (hz : z 0 = 1) (d m : ℕ) :
    (∀ r ∈ rightRows (d,m), value z r.1 = value z r.2) ↔
      ∀ x a y b, finalAt z d m x a y b = gateAt z 3 d m x a * (gateAt z 2 d m y b)ᵀ := by
  simp only [rightRows, square, List.forall_mem_map, all_cart, all_range, rightRow, eval_map,
    sum_range, ← Matrix.ext_iff, mul_apply, transpose_apply, gateAt, finalAt]
  simp only [value, List.foldr_cons, List.foldr_nil, hz, mul_one, add_zero]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => eq_comm

theorem equations_iff {z : ℕ → ℝ} (hz : z 0 = 1) (d m : ℕ) :
    (∀ r ∈ equations (d,m), value z r.1 = value z r.2) ↔ Contracted z d m := by
  simp only [equations, List.forall_mem_cons, List.forall_mem_append, norm_iff hz, left_iff hz,
    right_iff hz, and_assoc, Contracted, stateRow, square, eval_map, sum_cart, sum_range]
  simp only [value, List.foldr_cons, List.foldr_nil, hz, one_mul, add_zero, massR, stateAt]

theorem value_score (z : ℕ → ℝ) (d m : ℕ) (L : List Event) (k : ℕ) :
    value z (score ((d,m),L,k)) =
      totalScore m L (fun x a y b => massR (finalAt z d m x a y b)) := by
  simp only [score, eval_map, sum_cart, square, sum_range, wins, totalScore, massR, finalAt]
  induction L with
  | nil => simp
  | cons e L ih =>
    by_cases h : e.1.1 < m ∧ e.1.2 < m ∧ e.2.1 < m ∧ e.2.2 < m
    · simp only [List.filter_cons, decide_eq_true h, if_true, List.map_cons,
        List.sum_cons, dif_pos h, ih]
    · simp only [List.filter_cons, decide_eq_false h, Bool.false_eq_true, if_false,
        List.map_cons, List.sum_cons, dif_neg h, zero_add, ih]

end CapacityPositivity.GameEncoding
end
end

/- Positivity.GameCoordinates -/
section
/-!
# Completeness and soundness of the real game constraints

Only the matrices of the two measurements, the normalized state, and the
two successive amplitudes have to be recorded. Unused coordinates can take
the value one, including the distinguished constant coordinate.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix GameTest

variable {d m : ℕ}

private inductive SlotIndex (d m : ℕ)
  | state (i j : Fin d)
  | alice (x a : Fin m) (i j : Fin d)
  | bob (y b : Fin m) (i j : Fin d)
  | partialState (x a : Fin m) (i j : Fin d)
  | amplitude (x a y b : Fin m) (i j : Fin d)

private def address : SlotIndex d m → ℕ
  | .state i j => wire 0 (i.val,j.val)
  | .alice x a i j => wire 1 ((x.val,a.val),i.val,j.val)
  | .bob y b i j => wire 2 ((y.val,b.val),i.val,j.val)
  | .partialState x a i j => wire 3 ((x.val,a.val),i.val,j.val)
  | .amplitude x a y b i j => wire 4 (((x.val,a.val),(y.val,b.val)),i.val,j.val)

private theorem address_injective : Function.Injective (address (d := d) (m := m)) := by
  intro p q
  cases p <;> cases q <;>
    simp [address, wire, Nat.pair_eq_pair, Fin.val_inj, and_assoc]

private def contents (S : RealPlay d m) : SlotIndex d m → ℝ
  | .state i j => S.ψ i j
  | .alice x a i j => S.left x a i j
  | .bob y b i j => S.right y b i j
  | .partialState x a i j => (S.left x a * S.ψ) i j
  | .amplitude x a y b i j => (S.left x a * S.ψ * (S.right y b)ᵀ) i j

private theorem contents_bound (S : RealPlay d m) (p : SlotIndex d m) :
    contents S p ∈ Set.Icc (-1) 1 := by
  cases p with
  | state i j => exact entry_unit _ S.unit.le i j
  | alice x a i j => exact S.alice.entry x a i j
  | bob y b i j => exact S.bob.entry y b i j
  | partialState x a i j => exact entry_unit _ ((S.alice.contract x a S.ψ).trans S.unit.le) i j
  | amplitude x a y b i j => exact entry_unit _ (S.prob_le_one x a y b) i j

/-- All addresses can be populated simultaneously without an extraneous
coordinate bound on the strategy. -/
theorem RealPlay.assign (S : RealPlay d m) :
    ∃ z : ℕ → ℝ, (∀ i, -1 ≤ z i ∧ z i ≤ 1) ∧ z 0 = 1 ∧ Contracted z d m ∧
      ∀ x a y b, massR (finalAt z d m x a y b) = S.prob x a y b := by
  let z := Function.extend address (contents S) (fun _ => 1)
  have hz (p : SlotIndex d m) : z (address p) = contents S p :=
    address_injective.extend_apply _ _ _
  have state : stateAt z d = S.ψ := Matrix.ext fun i j => hz (.state i j)
  have left : gateAt z 1 d m = S.left :=
    funext fun x => funext fun a => Matrix.ext fun i j => hz (.alice x a i j)
  have right : gateAt z 2 d m = S.right :=
    funext fun y => funext fun b => Matrix.ext fun i j => hz (.bob y b i j)
  have partialState (x a) : gateAt z 3 d m x a = S.left x a * S.ψ :=
    Matrix.ext fun i j => hz (.partialState x a i j)
  have final (x a y b) : finalAt z d m x a y b = S.left x a * S.ψ * (S.right y b)ᵀ :=
    Matrix.ext fun i j => hz (.amplitude x a y b i j)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases h : ∃ p : SlotIndex d m, address p = i
    · obtain ⟨p,rfl⟩ := h
      rw [hz]
      exact contents_bound S p
    · rw [show z i = 1 from Function.extend_apply' _ _ _ h]
      norm_num
  · apply Function.extend_apply'
    rintro ⟨p,hp⟩
    cases p <;> simp [address, wire] at hp
  · rw [Contracted, state, left, right]
    refine ⟨S.unit, S.alice, S.bob, partialState, ?_⟩
    intro x a y b
    rw [partialState, final]
  · intro x a y b
    rw [final]
    rfl

/-- The inequalities from the compiler describe precisely the real
amplitude strategies, with the same objective and local dimension. -/
theorem realPlay_iff (d m : ℕ) (L : List Event) (k : ℕ) :
    RealStrategy ((d,m),L,k) ↔ ∃ S : RealPlay d m, (k : ℝ) ≤ totalScore m L S.prob := by
  constructor
  · rintro ⟨z, _, hz, rows, hs⟩
    obtain ⟨hψ,hA,hB,hL,hR⟩ := (equations_iff hz d m).mp rows
    refine ⟨⟨stateAt z d, gateAt z 1 d m, gateAt z 2 d m, hψ,hA,hB⟩, ?_⟩
    rw [value_score] at hs
    simp_rw [hR, hL] at hs
    exact hs
  · rintro ⟨S,hS⟩
    obtain ⟨z,hz,h₀,h,hp⟩ := S.assign
    refine ⟨z, hz, h₀, (equations_iff h₀ _ _).mpr h, ?_⟩
    rw [value_score]
    simp_rw [hp]
    exact hS

end CapacityPositivity.GameEncoding
end
end

/- Positivity.GameRealify -/
section
/-!
# Real and complex strategies with the same probabilities

Replace each complex entry by its two-by-two real multiplication matrix.
This doubles both local dimensions and the squared norm of the state.
A factor of `1/√2` restores normalization. Factoring Bob's transposed effects
accounts for the transpose on his side of the coefficient matrix.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix
open scoped ComplexOrder

variable {d m : ℕ}

private def cell (z : ℂ) (p q : Bool) : ℝ :=
  if p then (if q then z.re else z.im) else (if q then -z.im else z.re)

private def split (d : ℕ) : Fin d × Bool ≃ Fin (d * 2) :=
  Fintype.equivFinOfCardEq (by simp)

private def expand (A : Mat d ℂ) : Mat (d * 2) ℝ :=
  fun p q => cell (A ((split d).symm p).1 ((split d).symm q).1)
    ((split d).symm p).2 ((split d).symm q).2

private theorem expand_apply (A : Mat d ℂ) (i j : Fin d) (p q : Bool) :
    expand A (split d (i,p)) (split d (j,q)) = cell (A i j) p q := by
  simp [expand]

private theorem expand_mul (A B : Mat d ℂ) :
    expand (A * B) = expand A * expand B := by
  ext i j
  obtain ⟨⟨i,p⟩, rfl⟩ := (split d).surjective i
  obtain ⟨⟨j,q⟩, rfl⟩ := (split d).surjective j
  rw [Matrix.mul_apply, ← Equiv.sum_comp (split d), Fintype.sum_prod_type, expand_apply,
    Matrix.mul_apply]
  cases p <;> cases q <;>
    simp only [Fintype.sum_bool, expand_apply, cell, Bool.false_eq_true, if_true, if_false,
      Complex.re_sum, Complex.im_sum, ← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intros <;> simp only [Complex.mul_re, Complex.mul_im] <;> ring

private theorem expand_star (A : Mat d ℂ) : expand Aᴴ = (expand A)ᵀ := by
  ext i j
  obtain ⟨⟨i,p⟩, rfl⟩ := (split d).surjective i
  obtain ⟨⟨j,q⟩, rfl⟩ := (split d).surjective j
  cases p <;> cases q <;> simp [expand_apply, cell]

private theorem expand_one : expand (1 : Mat d ℂ) = 1 := by
  ext i j
  obtain ⟨⟨i,p⟩, rfl⟩ := (split d).surjective i
  obtain ⟨⟨j,q⟩, rfl⟩ := (split d).surjective j
  by_cases h : i = j <;> cases p <;> cases q <;>
    simp [expand_apply, cell, one_apply, h]

private theorem expand_sum (A : Fin m → Mat d ℂ) :
    expand (∑ a, A a) = ∑ a, expand (A a) := by
  ext i j
  obtain ⟨⟨i,p⟩, rfl⟩ := (split d).surjective i
  obtain ⟨⟨j,q⟩, rfl⟩ := (split d).surjective j
  cases p <;> cases q <;>
    simp [expand_apply, Matrix.sum_apply, cell, Complex.re_sum, Complex.im_sum]

private theorem expand_stacked (A : Family d m ℂ) (h : ∀ x, ∑ a, (A x a)ᴴ * A x a = 1) :
    IsStacked (fun x a => expand (A x a)) := by
  intro x
  simpa only [expand_sum, expand_mul, expand_star, expand_one] using congrArg expand (h x)

private theorem expand_trace (A : Mat d ℂ) :
    (expand A).trace = 2 * A.trace.re := by
  rw [trace, ← Equiv.sum_comp (split d), Fintype.sum_prod_type, trace, Complex.re_sum,
    Finset.mul_sum]
  simp [expand_apply, cell, two_mul]

private theorem expand_mass (A : Mat d ℂ) :
    massR ((Real.sqrt 2)⁻¹ • expand A) = massC A := by
  let r := (Real.sqrt 2)⁻¹
  have h : r * r * 2 = 1 := by
    rw [← sq, show r = (Real.sqrt 2)⁻¹ from rfl, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [massR_trace, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    trace_smul, ← expand_star, ← expand_mul, expand_trace, massC_trace]
  change r * (r * (2 * _)) = _
  rw [← mul_assoc, ← mul_assoc, h, one_mul]

/-- Every complex strategy has a real one at twice the local dimension.
The entire conditional answer distribution is preserved. -/
theorem complex_to_real (S : ComplexPlay d m) :
    ∃ R : RealPlay (d * 2) m, R.prob = S.prob := by
  obtain ⟨A, hA⟩ := povm_factor S.alice
  obtain ⟨B, hB⟩ := povm_factor (transpose_povm S.bob)
  have ha : ∀ x, ∑ a, (A x a)ᴴ * A x a = 1 := by
    intro x
    simp only [hA, S.alice.2]
  have hb : ∀ x, ∑ b, (B x b)ᴴ * B x b = 1 := by
    intro y
    simp only [hB, ← Matrix.transpose_sum, S.bob.2, Matrix.transpose_one]
  refine ⟨⟨(Real.sqrt 2)⁻¹ • expand S.ψ, fun x a => expand (A x a), fun y b => expand (B y b),
    (expand_mass _).trans S.unit, expand_stacked _ ha, expand_stacked _ hb⟩, ?_⟩
  funext x a y b
  change massR (expand (A x a) * ((Real.sqrt 2)⁻¹ • expand S.ψ) * (expand (B y b))ᵀ) =
    born S.ψ (S.left x a) (S.right y b)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← expand_star, ← expand_mul, ← expand_mul,
    expand_mass, ← born_gram, hA, hB, Matrix.transpose_transpose]

private def includeReal (A : Mat d ℝ) : Mat d ℂ := fun i j => A i j

private theorem include_mul (A B : Mat d ℝ) :
    includeReal (A * B) = includeReal A * includeReal B := by
  ext i j : 1
  simp [includeReal, Matrix.mul_apply]

private theorem include_transpose (A : Mat d ℝ) :
    includeReal Aᵀ = (includeReal A)ᴴ := by
  ext i j : 1
  simp [includeReal]

private theorem include_mass (A : Mat d ℝ) : massC (includeReal A) = massR A := by
  simp [massC, massR, includeReal, Complex.normSq_apply]

private def effects (A : Family d m ℝ) : Family d m ℂ :=
  fun x a => (includeReal (A x a))ᴴ * includeReal (A x a)

private theorem effects_povm {A : Family d m ℝ} (h : IsStacked A) : IsPOVM (effects A) := by
  refine ⟨fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _, fun x => ?_⟩
  simp only [effects, ← include_transpose, ← include_mul]
  ext i j : 1
  have entry := congrArg (fun M => M i j) (h x)
  simp only [Matrix.sum_apply, one_apply] at entry
  by_cases hij : i = j <;>
    simp only [includeReal, Matrix.sum_apply, ← Complex.ofReal_sum, entry, one_apply] <;>
    simp [hij]

/-- A real solution already gives complex POVMs at the original dimension. -/
theorem real_to_complex (S : RealPlay d m) :
    ∃ C : ComplexPlay d m, C.prob = S.prob := by
  refine ⟨⟨includeReal S.ψ, effects S.left, fun y b => (effects S.right y b)ᵀ,
    (include_mass _).trans S.unit, effects_povm S.alice, transpose_povm (effects_povm S.bob)⟩, ?_⟩
  funext x a y b
  change born (includeReal S.ψ) (effects S.left x a) (effects S.right y b)ᵀ = _
  rw [effects, effects, born_gram, ← include_transpose, ← include_mul, ← include_mul, include_mass]
  rfl

end CapacityPositivity.GameEncoding
end
end

/- Positivity.GamePadding -/
section
/-!
# Padding a real strategy to a prescribed dimension

The extra summand carries zero state amplitude. On that summand a player
answers the question itself, making every measurement complete there too.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix

variable {d k m : ℕ}

private def pad (A : Mat d ℝ) (B : Mat k ℝ) : Mat (d + k) ℝ :=
  (fromBlocks A 0 0 B).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem pad_mul (A C : Mat d ℝ) (B D : Mat k ℝ) :
    pad A B * pad C D = pad (A * C) (B * D) := by
  simp [pad, Matrix.submatrix_mul_equiv, fromBlocks_multiply]

private theorem pad_transpose (A : Mat d ℝ) (B : Mat k ℝ) :
    (pad A B)ᵀ = pad Aᵀ Bᵀ := by
  simp [pad, Matrix.transpose_submatrix, fromBlocks_transpose]

private theorem pad_sum (A : Fin m → Mat d ℝ) (B : Fin m → Mat k ℝ) :
    ∑ a, pad (A a) (B a) = pad (∑ a, A a) (∑ a, B a) := by
  ext i j
  simp only [pad, Matrix.sum_apply, Matrix.submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp [Matrix.sum_apply]

private theorem pad_mass (A : Mat d ℝ) (k : ℕ) : massR (pad A (0 : Mat k ℝ)) = massR A := by
  rw [massR_trace, pad_transpose, pad_mul, Matrix.mul_zero, massR_trace]
  rw [trace, ← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
  simp [pad, trace]

private def padded (A : Family d m ℝ) (k : ℕ) : Family (d+k) m ℝ :=
  fun x a => pad (A x a) (if a = x then (1 : Mat k ℝ) else 0)

private theorem padded_stacked {A : Family d m ℝ} (h : IsStacked A) (k : ℕ) :
    IsStacked (padded A k) := by
  intro x
  simp only [padded, pad_transpose, pad_mul]
  rw [pad_sum, h, Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · simp [pad, fromBlocks_one, submatrix_one_equiv]
  · intro a _ ha
    simp [ha]

theorem RealPlay.enlarge {n : ℕ} (S : RealPlay d m) (h : d ≤ n) :
    ∃ T : RealPlay n m, T.prob = S.prob := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨⟨pad S.ψ (0 : Mat k ℝ), padded S.left k, padded S.right k,
    (pad_mass _ _).trans S.unit, padded_stacked S.alice k, padded_stacked S.bob k⟩, ?_⟩
  funext x a y b
  simp only [RealPlay.prob, padded, pad_transpose, pad_mul, Matrix.mul_zero,
    Matrix.zero_mul, pad_mass]

end CapacityPositivity.GameEncoding
end
end

/- Positivity.GameBound -/
section
/-!
# A computable rejection test for bounded complex strategies

The polynomial system for local dimension twice the prescribed bound accepts
every complex strategy within the bound. Conversely, a feasible point gives
a complex strategy at that doubled dimension. These two implications suffice
when the no case excludes good strategies in every finite dimension.
-/

namespace CapacityPositivity.GameEncoding

open GameTest
open Nat.Partrec (Code)

def doubleDim (g : Game) : Game := ((g.1.1 * 2, g.1.2), g.2)

def BoundedComplex (g : Game) : Prop :=
  ∃ d ≤ g.1.1, ComplexStrategy ((d,g.1.2),g.2)

def boundedRows (g : Game) : Constraints := compile (rows (doubleDim g))

theorem doubleDim_rec : Primrec doubleDim := by
  open Primrec in
    exact ((nat_mul.comp (fst.comp fst) (const 2)).pair (snd.comp fst)).pair snd

theorem boundedRows_rec : Primrec boundedRows := game_rec.comp doubleDim_rec

/-- Soundness keeps the exact local dimension of the polynomial system. -/
theorem real_implies_complex (g : Game) (h : RealStrategy g) : ComplexStrategy g := by
  obtain ⟨⟨d,m⟩,L,k⟩ := g
  obtain ⟨R,hr⟩ := (realPlay_iff d m L k).mp h
  obtain ⟨S,hp⟩ := real_to_complex R
  exact ⟨S, hp.symm ▸ hr⟩

/-- Completeness at a dimension bound, including strategies on smaller spaces. -/
theorem bounded_complex_to_real (g : Game) (h : BoundedComplex g) : RealStrategy (doubleDim g) := by
  obtain ⟨⟨n,m⟩,L,k⟩ := g
  obtain ⟨d,hd,S,hs⟩ := h
  obtain ⟨R,hR⟩ := complex_to_real S
  obtain ⟨T,hT⟩ := R.enlarge (Nat.mul_le_mul_right 2 hd)
  apply (realPlay_iff (n*2) m L k).mpr
  refine ⟨T, ?_⟩
  rw [hT, hR]
  exact hs

theorem boundedRows_complete (g : Game) (h : BoundedComplex g) : Feasible (boundedRows g) :=
  (realStrategy_iff _).mpr (bounded_complex_to_real g h)

theorem boundedRows_sound (g : Game) (h : Feasible (boundedRows g)) :
    ComplexStrategy (doubleDim g) :=
  real_implies_complex _ ((realStrategy_iff _).mp h)

/-- A total computable test catches every program with a sufficiently good
bounded complex strategy. Only halting programs can pass the test. -/
theorem bounded_complex_test (G : Code → Game) (hg : Computable G)
    (hs : ∀ c, ComplexStrategy (doubleDim (G c)) → (c.eval 0).Dom) :
    ∃ test : Code → Prop, ComputablePred test ∧ (∀ c, test c → (c.eval 0).Dom) ∧
      ∀ c, BoundedComplex (G c) → test c := by
  obtain ⟨test,ht,hp,ha⟩ := feasible_halting_test (fun c => boundedRows (G c))
    (boundedRows_rec.to_comp.comp hg) (fun c h => hs c (boundedRows_sound _ h))
  exact ⟨test,ht,hp,fun c h => ha c (boundedRows_complete _ h)⟩

/-- Avoiding the accepted inputs forces every output to lack a strategy
of the dimension prescribed by its own game code. -/
theorem re_reduce_no_bounded_complex {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p)
    (G : Code → Game) (hg : Computable G)
    (hs : ∀ c, ComplexStrategy (doubleDim (G c)) → (c.eval 0).Dom) :
    ∃ f : α → Code, Computable f ∧
      ∀ a, ¬BoundedComplex (G (f a)) ∧ (p a ↔ ((f a).eval 0).Dom) := by
  obtain ⟨test,ht,hsound,ha⟩ := bounded_complex_test G hg hs
  obtain ⟨f,hf,h⟩ := re_reduce_avoiding hp test ht hsound
  exact ⟨f,hf,fun a => ⟨fun hb => (h a).1 (ha _ hb), (h a).2⟩⟩

end CapacityPositivity.GameEncoding
end

/- Positivity.GameWeights -/
section
/-!
# From integer game tables to the bounded polynomial test

Use the four fields of the MIPRE game code. The first two store alphabet
sizes minus one. Repeated weights add and the acceptance list is read by
membership, so duplicate accepted tuples have no effect. Zero total weight
uses the point mass at question pair (0,0).
-/

namespace CapacityPositivity.GameEncoding

abbrev Table := ℕ × ℕ × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ)

namespace Table

def questions (t : Table) := t.1 + 1
def answers (t : Table) := t.2.1 + 1
def width (t : Table) := max t.questions t.answers

def raw (t : Table) (xy : Slot) : ℕ :=
  ((t.2.2.1.filter fun u => decide (u.1 = xy.1 ∧ u.2.1 = xy.2)).map fun u => u.2.2).sum

def total (t : Table) := ((square t.questions).map t.raw).sum

def weight (t : Table) (xy : Slot) : ℕ :=
  if t.total = 0 then (if xy.1 = 0 ∧ xy.2 = 0 then 1 else 0) else t.raw xy

def denominator (t : Table) := if t.total = 0 then 1 else t.total

def accept (t : Table) (xy ab : Slot) : Bool :=
  if xy.1 = xy.2 ∧ ab.1 ≠ ab.2 then false
  else decide ((xy.1,xy.2,ab.1,ab.2) ∈ t.2.2.2)

/-- Multiplying the score by four removes the denominator of the threshold. -/
def copies (t : Table) (p : Slot × Slot) : List Event :=
  if t.accept p.1 p.2 then
    (List.range (4 * t.weight p.1)).map fun _ => ((p.1.1,p.2.1),(p.1.2,p.2.2))
  else []

def winning (t : Table) : List Event :=
  (cart (square t.questions) (square t.answers)).flatMap t.copies

def game (t : Table) (n : ℕ) : Game := ((n,t.width),t.winning,3 * t.denominator)

section Effective
open Primrec

private theorem sum_rec : Primrec (fun L : List ℕ => L.sum) := by
  refine (list_foldr (h := fun (_ : List ℕ) p => p.1 + p.2) Primrec.id (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq ?_
  intro L
  induction L <;> simp_all

private theorem cart_rec {α β : Type} [Primcodable α] [Primcodable β] :
    Primrec₂ (cart (α := α) (β := β)) :=
  (list_flatMap (g := fun (p : List α × List β) (i : α) => p.2.map (i, ·)) fst
    (list_map (g := fun (q : (List α × List β) × α) (j : β) => (q.2,j)) (snd.comp fst)
      ((snd.comp fst).pair snd).to₂).to₂).to₂

private theorem questions_rec : Primrec questions := nat_add.comp fst (const 1)
private theorem answers_rec : Primrec answers := nat_add.comp (fst.comp snd) (const 1)
private theorem square_rec : Primrec square := cart_rec.comp list_range list_range

private theorem raw_rec : Primrec₂ raw := by
  have hit : PrimrecRel fun (u : ℕ × ℕ × ℕ) (xy : Slot) => u.1 = xy.1 ∧ u.2.1 = xy.2 :=
    (Primrec.eq.comp (fst.comp fst) (fst.comp snd)).and
      (Primrec.eq.comp (fst.comp (snd.comp fst)) (snd.comp snd))
  exact (sum_rec.comp (list_map (g := fun (_ : Table × Slot) (u : ℕ × ℕ × ℕ) => u.2.2)
    (hit.listFilter.comp (fst.comp (snd.comp (snd.comp fst))) snd)
    (snd.comp (snd.comp snd)).to₂)).to₂

private theorem total_rec : Primrec total :=
  sum_rec.comp (list_map (g := raw) (square_rec.comp questions_rec) raw_rec)

private theorem weight_rec : Primrec₂ weight :=
  Primrec.ite (Primrec.eq.comp (total_rec.comp fst) (const 0))
    (Primrec.ite ((Primrec.eq.comp (fst.comp snd) (const 0)).and
      (Primrec.eq.comp (snd.comp snd) (const 0))) (const 1) (const 0)) raw_rec

private theorem accept_rec : Primrec₂ fun (t : Table) (p : Slot × Slot) => t.accept p.1 p.2 := by
  have hm : PrimrecRel fun (L : List (ℕ × ℕ × ℕ × ℕ)) a => a ∈ L :=
    Primrec.eq.exists_mem_list.of_eq fun L a => by simp
  have test : PrimrecPred fun p : Table × Slot × Slot =>
      (p.2.1.1,p.2.1.2,p.2.2.1,p.2.2.2) ∈ p.1.2.2.2 :=
    hm.comp (snd.comp (snd.comp (snd.comp fst)))
      ((fst.comp (fst.comp snd)).pair ((snd.comp (fst.comp snd)).pair (snd.comp snd)))
  exact Primrec.ite ((Primrec.eq.comp (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd))).and
    (Primrec.eq.comp (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))).not)
    (const false) test.decide

private theorem copies_rec : Primrec₂ copies := by
  have hp : Primrec fun p : Table × Slot × Slot =>
      ((p.2.1.1,p.2.2.1),(p.2.1.2,p.2.2.2)) :=
    ((fst.comp (fst.comp snd)).pair (fst.comp (snd.comp snd))).pair
      ((snd.comp (fst.comp snd)).pair (snd.comp (snd.comp snd)))
  exact Primrec.ite (Primrec.eq.comp accept_rec (const true))
    (list_map (g := fun (p : Table × Slot × Slot) (_ : ℕ) =>
      ((p.2.1.1,p.2.2.1),(p.2.1.2,p.2.2.2)))
      (list_range.comp (nat_mul.comp (const 4) (weight_rec.comp fst (fst.comp snd))))
      (hp.comp fst).to₂) (const [])

theorem game_rec : Primrec₂ game := by
  have hw : Primrec winning := list_flatMap (g := copies)
    (cart_rec.comp (square_rec.comp questions_rec) (square_rec.comp answers_rec)) copies_rec
  have hd : Primrec denominator :=
    Primrec.ite (Primrec.eq.comp total_rec (const 0)) (const 1) total_rec
  exact (snd.pair ((nat_max.comp questions_rec answers_rec).comp fst)).pair
    ((hw.comp fst).pair (nat_mul.comp (const 3) (hd.comp fst)))

theorem constraints_rec : Primrec₂ fun t n => boundedRows (game t n) :=
  boundedRows_rec.comp₂ game_rec

end Effective
end Table
end CapacityPositivity.GameEncoding
end

/- Positivity.GameObjective -/
section
/-!
# The score of a coded synchronous game

Padding the alphabets leaves both answer probabilities and question weights
on the original labels unchanged. A winning event for question pair (x,y)
occurs four times its unnormalized weight in the polynomial objective.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

variable (t : Table)

abbrev Prob (t : Table) :=
  Fin t.questions → Fin t.answers → Fin t.questions → Fin t.answers → ℝ

def qcast : Fin t.questions → Fin t.width := Fin.castLE (le_max_left ..)
def acast : Fin t.answers → Fin t.width := Fin.castLE (le_max_right ..)

def restrict (p : Probabilities t.width) : t.Prob :=
  fun x a y b => p (t.qcast x) (t.acast a) (t.qcast y) (t.acast b)

def totalWeight := ∑ x : Fin t.questions, ∑ y : Fin t.questions, t.raw (x.val,y.val)

def μ (x y : Fin t.questions) : ℝ :=
  if t.totalWeight = 0 then (if x.val = 0 ∧ y.val = 0 then 1 else 0)
  else (t.raw (x.val,y.val) : ℝ) / (t.totalWeight : ℝ)

def D (x y : Fin t.questions) (a b : Fin t.answers) : Bool :=
  if x = y ∧ a ≠ b then false else decide ((x.val,y.val,a.val,b.val) ∈ t.2.2.2)

def value (p : t.Prob) : ℝ :=
  ∑ x, ∑ y, t.μ x y * ∑ a, ∑ b, (if t.D x y a b then 1 else 0) * p x a y b

private theorem sum_cart {α β M : Type} [AddCommMonoid M] (L : List α) (N : List β)
    (f : α × β → M) :
    ((cart L N).map f).sum = (L.map fun i => (N.map fun j => f (i,j)).sum).sum := by
  induction L with
  | nil => simp [cart]
  | cons i L ih => simp [cart, Function.comp_def] at ih ⊢; rw [ih]

private theorem sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]

private theorem score_flatMap {α : Type} (m : ℕ) (p : Probabilities m) (L : List α)
    (f : α → List Event) :
    totalScore m (L.flatMap f) p = (L.map fun i => totalScore m (f i) p).sum := by
  induction L <;> simp_all [totalScore]

theorem total_eq : t.total = t.totalWeight := by
  simp only [total, square, sum_cart, sum_range, totalWeight]

theorem denominator_pos : 0 < (t.denominator : ℝ) := by
  have : 0 < t.denominator := by
    unfold denominator
    split <;> omega
  exact_mod_cast this

theorem weight_eq (x y : Fin t.questions) :
    (t.weight (x.val,y.val) : ℝ) = t.denominator * t.μ x y := by
  by_cases h : t.totalWeight = 0
  · simp [weight, μ, denominator, total_eq, h, apply_ite Nat.cast]
  · have hn : (t.totalWeight : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    simp [weight, μ, denominator, total_eq, h, mul_div_cancel₀ _ hn]

theorem accept_eq (x y : Fin t.questions) (a b : Fin t.answers) :
    t.accept (x.val,y.val) (a.val,b.val) = t.D x y a b := by
  simp [accept, D, Fin.val_inj]

theorem score_eq (p : Probabilities t.width) :
    totalScore t.width t.winning p = 4 * t.denominator * t.value (t.restrict p) := by
  simp only [winning, score_flatMap, square, sum_cart, sum_range, value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hx : x.val < t.width := (t.qcast x).isLt
  have hy : y.val < t.width := (t.qcast y).isLt
  have ha : a.val < t.width := (t.acast a).isLt
  have hb : b.val < t.width := (t.acast b).isLt
  cases h : t.D x y a b <;>
    simp [copies, accept_eq, h, totalScore, hx, hy, ha, hb,
      List.map_const', nsmul_eq_mul, restrict, acast, qcast, Fin.castLE, weight_eq]
  ring

theorem strategy_iff (d : ℕ) :
    ComplexStrategy (t.game d) ↔
    ∃ S : ComplexPlay d t.width, 3 / 4 ≤ t.value (t.restrict S.prob) := by
  unfold ComplexStrategy game
  refine exists_congr fun S => ?_
  simp only [score_eq, Nat.cast_mul, Nat.cast_ofNat]
  have hp : 0 < 4 * (t.denominator : ℝ) := mul_pos (by norm_num) t.denominator_pos
  rw [show 3 * (t.denominator : ℝ) = 4 * t.denominator * (3 / 4 : ℝ) by ring,
    mul_le_mul_iff_right₀ hp]

end CapacityPositivity.GameEncoding.Table
end
end

/- Positivity.GameAlphabet -/
section
/-!
# Unequal question and answer alphabets

The constraint compiler uses a single alphabet. To recover the original
game, discard unused questions and merge each unused answer into answer
zero. Every listed winning probability can only increase. In the other
direction, pad each measurement with zero effects and repeat question zero.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {d m n : ℕ}

private def merge (f : Fin m → Fin n) (E : Fin m → Mat d ℂ) (a : Fin n) : Mat d ℂ :=
  ∑ b, if f b = a then E b else 0

private theorem merge_psd (f : Fin m → Fin n) {E : Fin m → Mat d ℂ}
    (hp : ∀ b, (E b).PosSemidef) (a : Fin n) :
    (merge f E a).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  apply Finset.sum_nonneg
  intro b _
  split
  · exact Matrix.nonneg_iff_posSemidef.mpr (hp b)
  · exact le_rfl

private theorem merge_total (f : Fin m → Fin n) (E : Fin m → Mat d ℂ) :
    ∑ a, merge f E a = ∑ b, E b := by
  unfold merge
  rw [Finset.sum_comm]
  simp

private theorem merge_inj {f : Fin m → Fin n} (hf : Function.Injective f)
    (E : Fin m → Mat d ℂ) (a : Fin m) : merge f E (f a) = E a := by
  simp [merge, hf.eq_iff]

private theorem merge_le (f : Fin m → Fin n) {E : Fin m → Mat d ℂ}
    (hp : ∀ b, (E b).PosSemidef) (a : Fin m) : E a ≤ merge f E (f a) := by
  have h (b : Fin m) (_ : b ∈ Finset.univ) :
      0 ≤ (if f b = f a then E b else 0) := by
    split
    · exact Matrix.nonneg_iff_posSemidef.mpr (hp b)
    · exact le_rfl
  simpa [merge] using Finset.single_le_sum h (Finset.mem_univ a)

private theorem born_nonneg (ψ : Mat d ℂ) {E F : Mat d ℂ}
    (he : 0 ≤ E) (hf : 0 ≤ F) : 0 ≤ born ψ E F := by
  have factor (M : Mat d ℂ) (hm : 0 ≤ M) : ∃ A, Aᴴ * A = M := by
    refine ⟨CFC.sqrt M, ?_⟩
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hm
  obtain ⟨A,hA⟩ := factor E he
  obtain ⟨B,hB⟩ := factor Fᵀ (Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.nonneg_iff_posSemidef.mp hf).transpose)
  have hB' : (Bᴴ * B)ᵀ = F := by rw [hB, transpose_transpose]
  rw [← hA, ← hB', born_gram]
  exact Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem born_mono (ψ : Mat d ℂ) {E F G H : Mat d ℂ}
    (he : 0 ≤ E) (hf : 0 ≤ F) (hl : E ≤ G) (hr : F ≤ H) :
    born ψ E F ≤ born ψ G H := by
  have h₁ := born_nonneg ψ (sub_nonneg.mpr hl) hf
  have h₂ := born_nonneg ψ (he.trans hl) (sub_nonneg.mpr hr)
  simp only [born, Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.trace_sub,
    Complex.sub_re] at h₁ h₂
  exact (sub_nonneg.mp h₁).trans (sub_nonneg.mp h₂)

variable (t : Table)

abbrev Effects (t : Table) (d : ℕ) := Fin t.questions → Fin t.answers → Mat d ℂ

def Normalized (E : t.Effects d) : Prop :=
  (∀ x a, (E x a).PosSemidef) ∧ ∀ x, ∑ a, E x a = 1

structure Play (t : Table) (d : ℕ) where
  ψ : Mat d ℂ
  left : t.Effects d
  right : t.Effects d
  unit : massC ψ = 1
  alice : t.Normalized left
  bob : t.Normalized right

def Play.prob {t : Table} (S : t.Play d) : t.Prob :=
  fun x a y b => born S.ψ (S.left x a) (S.right y b)

private def decode {m n : ℕ} (h : 0 < n) (i : Fin m) : Fin n :=
  if hi : i.val < n then ⟨i.val,hi⟩ else ⟨0,h⟩

private def extend (E : t.Effects d) : Family d t.width ℂ :=
  fun x => merge t.acast (E (decode (Nat.succ_pos _) x))

private theorem extend_povm {E : t.Effects d} (h : t.Normalized E) :
    IsPOVM (t.extend E) := by
  refine ⟨fun x a => merge_psd _ (h.1 _) a, fun x => ?_⟩
  exact (merge_total _ _).trans (h.2 _)

private theorem extend_eq (E : t.Effects d) (x : Fin t.questions) (a : Fin t.answers) :
    t.extend E (t.qcast x) (t.acast a) = E x a := by
  have hi : Function.Injective t.acast := fun i j h => Fin.ext (congrArg (@Fin.val t.width) h)
  have hd : decode (show 0 < t.questions from Nat.succ_pos _) (t.qcast x) = x :=
    dif_pos x.isLt
  rw [extend, merge_inj hi, hd]

theorem pad (S : t.Play d) :
    ∃ T : ComplexPlay d t.width, t.restrict T.prob = S.prob := by
  refine ⟨⟨S.ψ,t.extend S.left,t.extend S.right,S.unit,
    t.extend_povm S.alice,t.extend_povm S.bob⟩, ?_⟩
  funext x a y b
  simp only [restrict, ComplexPlay.prob, extend_eq, Play.prob]

private def trim (E : Family d t.width ℂ) : t.Effects d :=
  fun x => merge (decode (Nat.succ_pos _)) (E (t.qcast x))

private theorem trim_povm {E : Family d t.width ℂ} (h : IsPOVM E) :
    t.Normalized (t.trim E) := by
  refine ⟨fun x a => merge_psd _ (h.1 _) a, fun x => ?_⟩
  exact (merge_total _ _).trans (h.2 _)

private theorem trim_le {E : Family d t.width ℂ} (h : IsPOVM E)
    (x : Fin t.questions) (a : Fin t.answers) :
    E (t.qcast x) (t.acast a) ≤ t.trim E x a := by
  have hd : decode (show 0 < t.answers from Nat.succ_pos _) (t.acast a) = a :=
    dif_pos a.isLt
  have H := merge_le (decode (show 0 < t.answers from Nat.succ_pos _)) (h.1 (t.qcast x)) (t.acast a)
  rw [hd] at H
  exact H

theorem recover (S : ComplexPlay d t.width) :
    ∃ T : t.Play d, ∀ x a y b, t.restrict S.prob x a y b ≤ T.prob x a y b := by
  refine ⟨⟨S.ψ,t.trim S.left,t.trim S.right,S.unit,t.trim_povm S.alice,t.trim_povm S.bob⟩,
    fun x a y b => ?_⟩
  exact born_mono S.ψ (Matrix.nonneg_iff_posSemidef.mpr (S.alice.1 _ _))
    (Matrix.nonneg_iff_posSemidef.mpr (S.bob.1 _ _)) (t.trim_le S.alice x a) (t.trim_le S.bob y b)

theorem value_mono {p q : t.Prob} (h : ∀ x a y b, p x a y b ≤ q x a y b) :
    t.value p ≤ t.value q := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left ?_ ?_
  · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (h x a y b) ?_
    split <;> norm_num
  · unfold μ
    split_ifs <;> positivity

theorem complex_iff (d : ℕ) : ComplexStrategy (t.game d) ↔
    ∃ S : t.Play d, 3 / 4 ≤ t.value S.prob := by
  rw [strategy_iff]
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨T,hT⟩ := t.recover S
    exact ⟨T,hS.trans (t.value_mono hT)⟩
  · rintro ⟨S,hS⟩
    obtain ⟨T,hT⟩ := t.pad S
    exact ⟨T, hT.symm ▸ hS⟩

end CapacityPositivity.GameEncoding.Table
end
end

/- Positivity.GameDecision -/
section
/-!
# A bounded strategy test on computably generated game tables

The halting premise below uses synchronous projective measurements for
completeness and arbitrary finite POVMs for soundness. The test needs only
the soundness premise. It accepts every strategy meeting a closed threshold
of 3/4 within the prescribed dimension, and rejects all nonhalting inputs.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open Nat.Partrec (Code)
open GameTest

def High (t : Table) : Prop :=
  ∃ (d : ℕ) (_ : 0 < d) (E : t.Effects d), t.Normalized E ∧
    (∀ x a, E x a * E x a = E x a) ∧
    9 / 10 < t.value (fun x a y b => (E x a * E y b).trace.re / (d : ℝ))

def Low (t : Table) : Prop := ∀ (d : ℕ) (S : t.Play d), t.value S.prob ≤ 1 / 2

def Promise (T : Code → Table) : Prop :=
  Computable T ∧ ∀ c, ((c.eval 0).Dom → (T c).High) ∧ (¬(c.eval 0).Dom → (T c).Low)

def Good (t : Table) (n : ℕ) : Prop :=
  ∃ d ≤ n, ∃ S : t.Play d, 3 / 4 ≤ t.value S.prob

theorem feasible_of_good (t : Table) (n : ℕ) (h : t.Good n) :
    Feasible (boundedRows (t.game n)) := by
  obtain ⟨d,hd,hs⟩ := h
  exact boundedRows_complete _ ⟨d,hd,(t.complex_iff d).mpr hs⟩

theorem good_of_feasible (t : Table) (n : ℕ) (h : Feasible (boundedRows (t.game n))) :
    ∃ S : t.Play (n * 2), 3 / 4 ≤ t.value S.prob :=
  (t.complex_iff (n * 2)).mp (boundedRows_sound _ h)

theorem bounded_test (T : Code → Table) (n : Code → ℕ) (hT : Computable T)
    (hn : Computable n) (hs : ∀ c, ¬(c.eval 0).Dom → (T c).Low) :
    ∃ test : Code → Prop, ComputablePred test ∧ (∀ c, test c → (c.eval 0).Dom) ∧
      ∀ c, (T c).Good (n c) → test c := by
  have hc : Computable fun c => boundedRows ((T c).game (n c)) :=
    constraints_rec.to_comp.comp hT hn
  have sound (c : Code) (h : Feasible (boundedRows ((T c).game (n c)))) : (c.eval 0).Dom := by
    by_contra hno
    obtain ⟨S,hS⟩ := good_of_feasible _ _ h
    exact absurd (hS.trans (hs c hno _ S)) (by norm_num)
  obtain ⟨test,ht,hp,ha⟩ := feasible_halting_test _ hc sound
  exact ⟨test,ht,hp,fun c hg => ha c (feasible_of_good _ _ hg)⟩

/-- The bound can depend on the full description of the output game. -/
theorem re_reduce_late {α : Type*} [Primcodable α] {p : α → Prop} (hp : REPred p)
    (T : Code → Table) (hT : Promise T) (n : Table → ℕ) (hn : Computable n) :
    ∃ g : α → Table, Computable g ∧ ∀ a,
      (p a → (g a).High) ∧ (¬p a → (g a).Low) ∧
      ∀ d ≤ n (g a), ∀ S : (g a).Play d, (g a).value S.prob < 3 / 4 := by
  obtain ⟨test,ht,hs,ha⟩ := bounded_test T (n ∘ T) hT.1 (hn.comp hT.1) (fun c => (hT.2 c).2)
  obtain ⟨f,hf,h⟩ := re_reduce_avoiding hp test ht hs
  refine ⟨T ∘ f,hT.1.comp hf,fun a => ⟨?_,?_,?_⟩⟩
  · exact fun hy => (hT.2 _).1 ((h a).2.mp hy)
  · exact fun hno => (hT.2 _).2 (mt (h a).2.mpr hno)
  · exact fun d hd S => lt_of_not_ge fun hb => (h a).1 (ha _ ⟨d,hd,S,hb⟩)

end CapacityPositivity.GameEncoding.Table
end
end


