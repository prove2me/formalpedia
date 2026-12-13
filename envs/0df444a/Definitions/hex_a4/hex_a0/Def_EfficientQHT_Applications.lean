-- Prove2me | Definitions.hex_a4.hex_a0.Def_EfficientQHT_Applications
-- name    : EfficientQHT_Applications
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-12T23:25:34.483643+00:00
-- url     : https://prove2.me/theorems/a4a0c6ee-598e-58e4-9529-3eb1dd593f7e
-- title:
--   Correlation tests, adaptive queries and sparse approximation
-- statement:
--   Functions for the value oracle are bounded by one and have dyadic inputs and outputs. A positive test requires correlation at least $1-a$ with a member of the specified family at support size $k$. Classical algorithms use a finite distribution over adaptive query trees with arbitrary real query points. Each query sees only past answers and the seed. Sparse comparators have unit Gaussian energy with all but $\varepsilon$ on at most $s$ indices. Risk is Gaussian mean squared error.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, §§5.3–5.4 and Appendix D

import Mathlib
import Definitions.hex_3d.hex_7c.Def_EfficientQHT_Gaussian

namespace EfficientQHT
open QAlgorithms MeasureTheory
noncomputable section
open scoped Classical
variable {n : ℕ}

def fixedInput (P R : ℕ) (f : Point n → ℝ) : Prop :=
  Measurable f ∧ cells P f ∧ ∀ x, |f x| ≤ 1 ∧ ∃ z : ℤ, f x * (2:ℝ)^R = (z:ℝ)

def nearSigns (k : ℕ) (a : ℝ) (f : Point n → ℝ) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧
    1-a ≤ ∫ x, f x * ∏ i ∈ S, (if x i < 0 then (-1:ℝ) else 1) ∂normalLaw n

def nearHermite (k : ℕ) (a : ℝ) (f : Point n → ℝ) : Prop :=
  ∃ v : Index n, (Finset.univ.filter (fun i => v i ≠ 0)).card = k ∧ 1-a ≤ coeff f v

def tests (yes no : Prop) (p : ℝ) : Prop :=
  (yes → 2/3 ≤ p) ∧ (no → p ≤ 1/3)

def history (ask : List ℝ → Point n) (f : Point n → ℝ) : ℕ → List ℝ
  | 0 => []
  | r+1 => let h := history ask f r
           f (ask h) :: h

structure ClassicalTree (n : ℕ) (α : Type) where
  seeds : ℕ
  weight : Fin seeds → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  ask : Fin seeds → List ℝ → Point n
  report : Fin seeds → List ℝ → α

def classicalProb {α : Type} (T : ClassicalTree n α) (r : ℕ) (f : Point n → ℝ)
    (A : α → Prop) : ℝ :=
  eventProb T.weight (fun i => A (T.report i (history (T.ask i) f r)))

def accurateSparse (s : ℕ) (ε : ℝ) (g : Point n → ℝ) : Prop :=
  Measurable g ∧ energy g = 1 ∧ ∃ S : Finset (Index n), S.card ≤ s ∧
    1-ε ≤ ∑ v ∈ S, (coeff g v)^2

def risk (f g : Point n → ℝ) : ℝ := energy (fun x => f x - g x)
end
end EfficientQHT


