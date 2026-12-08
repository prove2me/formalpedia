-- Prove2me | Definitions.hex_de.hex_25.Def_Prove2MeErdosHammerConvexDensities
-- name    : Prove2MeErdosHammerConvexDensities
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:33:47.917903+00:00
-- url     : https://prove2.me/theorems/de254c6d-aa8b-55f3-92a5-e7a31225ae19
-- title:
--   Binary Erdős–Szekeres convex probability and balanced-substitution density — definitions
-- statement:
--   Finite words give the binary order type by lexicographic order and the first splitting bit of each increasing triple. A selected point must be outside every triangle of three other points. Distinct ordered samples are counted once. The cup and two-chain sequences are the displayed recurrences. For the planar extremum, general position excludes all collinear triples and convex position means every selected point is outside the convex hull of the rest. The supremum of fixed-size extremal densities is their limit by subsampling.
-- source:
--   Erdős–Hammer problem and Goaoc et al., arXiv:1811.02236, Proposition 17, https://www.erdosproblems.com/838

import Mathlib

namespace Prove2MeErdosHammerConvexDensities

abbrev Word (d : ℕ) := Fin d → Bool

def LexLt {d : ℕ} (a b : Word d) : Prop :=
  ∃ i : Fin d, a i=false ∧ b i=true ∧ ∀ j, j < i → a j=b j

def Up {d : ℕ} (a b c : Word d) : Prop :=
  ∃ i : Fin d, a i=false ∧ b i=false ∧ c i=true ∧
    ∀ j, j < i → a j=b j ∧ b j=c j

def OrderedTurn {d : ℕ} (a b c : Word d) : Prop :=
  LexLt a b ∧ LexLt b c ∧ Up a b c

def ReversedTurn {d : ℕ} (a b c : Word d) : Prop :=
  LexLt a b ∧ LexLt b c ∧ ¬ Up a b c

def PositiveTurn {d : ℕ} (a b c : Word d) : Prop :=
  OrderedTurn a b c ∨ OrderedTurn b c a ∨ OrderedTurn c a b ∨
  ReversedTurn a c b ∨ ReversedTurn c b a ∨ ReversedTurn b a c

def StrictlyInside {d : ℕ} (x a b c : Word d) : Prop :=
  (PositiveTurn a b x ↔ PositiveTurn a b c) ∧
  (PositiveTurn b c x ↔ PositiveTurn a b c) ∧
  (PositiveTurn c a x ↔ PositiveTurn a b c)

def BinaryConvex {d k : ℕ} (w : Fin k ↪ Word d) : Prop :=
  ∀ i a b c : Fin k, i ≠ a → i ≠ b → i ≠ c → a ≠ b → a ≠ c → b ≠ c →
    ¬ StrictlyInside (w i) (w a) (w b) (w c)

noncomputable def binaryFraction (k d : ℕ) : ℝ :=
  (Set.ncard {w : Fin k ↪ Word d | BinaryConvex w} : ℝ)/((2^d).descFactorial k : ℝ)

noncomputable def cupProb : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k+2 => (k+2 : ℝ)/((2 : ℝ)^(k+2)-2)*cupProb (k+1)

noncomputable def convexProb (k : ℕ) : ℝ :=
  if k < 2 then 1 else
    (∑ j ∈ Finset.Ico 1 k, (k.choose j : ℝ)*cupProb j*cupProb (k-j))/((2 : ℝ)^k-2)

noncomputable def log2 (x : ℝ) : ℝ := Real.log x/Real.log 2

abbrev Plane := ℝ × ℝ

def cross (a b c : Plane) : ℝ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)

def GeneralPosition {n : ℕ} (p : Fin n → Plane) : Prop :=
  Function.Injective p ∧ ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c → cross (p a) (p b) (p c) ≠ 0

def ConvexVertices {n : ℕ} (p : Fin n → Plane) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, p a ∉ convexHull ℝ (p '' {b | b ∈ S ∧ b ≠ a})

noncomputable def extremal (k n : ℕ) : ℝ :=
  sInf {v | ∃ p : Fin n → Plane, GeneralPosition p ∧
    v=(Set.ncard {S : Finset (Fin n) | S.card=k ∧ ConvexVertices p S} : ℝ)/(n.choose k : ℝ)}

noncomputable def limitingDensity (k : ℕ) : ℝ :=
  sSup {v | ∃ n : ℕ, k ≤ n ∧ v=extremal k n}

end Prove2MeErdosHammerConvexDensities


