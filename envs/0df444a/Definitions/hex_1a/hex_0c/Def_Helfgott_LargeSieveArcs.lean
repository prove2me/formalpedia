-- Prove2me | Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs
-- name    : Helfgott_LargeSieveArcs
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-08T03:14:39.15629+00:00
-- url     : https://prove2.me/theorems/1a0c324b-9694-588f-a94b-786e1494d275
-- title:
--   Arc geometry and prime support for the major-arc large sieve
-- source:
--   calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/LargeSieveArcs.lean and LargeSievePrimes.lean

import Mathlib
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Fourier.AddCircle
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights

open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

def qt (q : ℕ) : ℕ := if Even q then q else 2 * q

def PrimeSupported (x : ℝ) (a : ℕ → ℂ) : Prop :=
  (∀ n, a n ≠ 0 → n.Prime ∧ √x < n) ∧ Summable fun n => ‖a n‖

noncomputable def wrad (δ₀ R x : ℝ) (q : ℕ) : ℝ := δ₀ * R / (qt q * x)

noncomputable def Qset (R : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * R⌋₊).filter (fun q => (qt q : ℝ) ≤ 2 * R)

def Bset (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun b => Nat.Coprime b q)

noncomputable def arc (δ₀ R x : ℝ) (q b : ℕ) : Set (AddCircle (1 : ℝ)) :=
  {α | dist α ((b : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) < wrad δ₀ R x q}

end Helfgott


