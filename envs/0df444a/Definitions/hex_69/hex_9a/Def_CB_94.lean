-- Prove2me | Definitions.hex_69.hex_9a.Def_CB_94
-- name    : CB_94
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T04:25:43.407201+00:00
-- url     : https://prove2.me/theorems/699a0bb0-c92f-5a35-be19-fa1f6238f9a1
-- title:
--   Coordinating Boundaries library, part 94
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.DAG.Defs` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_93`, `Definitions.Def_CB_28`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_84.hex_c0.Def_CB_93
import Definitions.hex_2e.hex_e8.Def_CB_28

section
open Classical
namespace CoordBoundaries.Throughput.M2.DAG
open Alg M1 M1.R1
abbrev DIn := (ℕ × ℕ) × PartL × List (List ℕ) × ℕ × List ℕ × List ℕ × LInst
section
variable (x : DIn)
def Kx : ℕ := x.1.1
def fu : ℕ := x.1.2
def plx : PartL := x.2.1
def rsx : List (List ℕ) := x.2.2.1
def kx : ℕ := x.2.2.2.1
def hlx : List ℕ := x.2.2.2.2.1
def alx : List ℕ := x.2.2.2.2.2.1
def Lx : LInst := x.2.2.2.2.2.2
def kap (rs : List (List ℕ)) : ℕ := (rs.map fun ρ => ρ.foldr max 0).foldr max 0 + 1
def cK : ℕ := min (kap (rsx x)) (fu x)
def P2 : ℕ := 2 ^ cK x
def Hh : ℕ := hiB (plx x) (kx x)
def Lo : ℕ := loB (plx x) (kx x)
def Md : ℕ := max 1 (min (Lx x).1 (Kx x))
def nS : ℕ := (rsx x).length * Md x * P2 x * (Hh x + 1)
def idx (r i u t : ℕ) : ℕ := 1 + t + (Hh x + 1) * (u + P2 x * (i + Md x * r))
def col (r j : ℕ) : ℕ := ((rsx x).getD r []).getD j 0
def tb (u c : ℕ) : Bool := u.testBit (min c (fu x))
def cardU (u : ℕ) : ℕ := ((List.range (cK x)).filter fun c => u.testBit c).length
def dT (v : ℕ) : ℕ := v % (Hh x + 1)
def dU (v : ℕ) : ℕ := v / (Hh x + 1) % P2 x
def dI (v : ℕ) : ℕ := v / (Hh x + 1) / P2 x % Md x
def dR (v : ℕ) : ℕ := v / (Hh x + 1) / P2 x / Md x
def stj (t j : ℕ) : ℕ := max t (max (job (Lx x) j).2.1 (Lo x))
def cond (r i u t j : ℕ) : Bool :=
  eligB (plx x) (Lx x) j (kx x) && (!decide (j ∈ hlx x) || decide (j ∈ alx x)) &&
  decide (i < (Lx x).1) && decide (col x r j < cK x) && !(tb x u (col x r j)) &&
  (!decide (col x r j ∈ (alx x).map (col x r)) || decide (j ∈ alx x)) &&
  decide (stj x t j + (job (Lx x) j).1 ≤ min (job (Lx x) j).2.2 (Hh x))
def jArc (v r i u t j : ℕ) : Arc :=
  (v + 1, idx x r i (u + 2 ^ min (col x r j) (fu x)) (stj x t j + (job (Lx x) j).1), some j)
def nextA (v r i u : ℕ) : List Arc :=
  if i + 1 < Md x then [(v + 1, idx x r (i + 1) u (Lo x), none)] else []
def accB (r u : ℕ) : Bool :=
  (alx x).all (fun a => tb x u (col x r a)) && decide (cardU x u ≤ Kx x)
def accA (v r u : ℕ) : List Arc := if accB x r u then [(v + 1, nS x + 2, none)] else []
def arcsAt (v r i u t : ℕ) : List Arc :=
  (((List.range (Lx x).2.length).filter (cond x r i u t)).map (jArc x v r i u t)) ++
    (nextA x v r i u ++ accA x v r u)
def arcsFrom (v : ℕ) : List Arc := arcsAt x v (dR x v) (dI x v) (dU x v) (dT x v)
def injB (r : ℕ) : Bool :=
  (alx x).all fun a => (alx x).all fun b => !decide (col x r a = col x r b) || decide (a = b)
def rootArcs : List Arc :=
  ((List.range (rsx x).length).filter (injB x)).map fun r => (0, idx x r 0 0 (Lo x), none)
def raw : List Arc :=
  (nS x + 1, nS x + 2, none) :: (rootArcs x ++ (List.range (min (nS x) (fu x))).flatMap (arcsFrom x))
def dg : List Arc := (raw x).eraseDupsBy fun a b => decide (a = b)
end
theorem testBit_add_two_pow : ∀ (c u : ℕ), u.testBit c = false → ∀ i,
    (u + 2 ^ c).testBit i = (u.testBit i || decide (c = i)) := by
  intro c
  induction c with
  | zero =>
    intro u hu i
    have hev : u % 2 = 0 := by
      rw [Nat.testBit_zero] at hu; simp at hu; omega
    cases i with
    | zero => rw [Nat.testBit_zero, Nat.testBit_zero]; simp; omega
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have : (u + 2 ^ 0) / 2 = u / 2 := by simp; omega
      rw [this]; simp
  | succ c ih =>
    intro u hu i
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have : (u + 2 ^ (c + 1)) % 2 = u % 2 := by rw [pow_succ]; omega
      rw [this]; simp
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have h2 : (u + 2 ^ (c + 1)) / 2 = u / 2 + 2 ^ c := by rw [pow_succ]; omega
      rw [h2, ih (u / 2) (by rw [← Nat.testBit_succ]; exact hu) i]
      simp
theorem lt_add_two_pow {u c : ℕ} : u < u + 2 ^ c := by
  have := Nat.one_le_two_pow (n := c); omega
theorem add_two_pow_lt {u c κ : ℕ} (hu : u < 2 ^ κ) (hb : u.testBit c = false) (hc : c < κ) :
    u + 2 ^ c < 2 ^ κ := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [testBit_add_two_pow c u hb i, Nat.testBit_lt_two_pow (lt_of_lt_of_le hu
    (Nat.pow_le_pow_right (by norm_num) hi))]
  simp; omega
end CoordBoundaries.Throughput.M2.DAG
end


