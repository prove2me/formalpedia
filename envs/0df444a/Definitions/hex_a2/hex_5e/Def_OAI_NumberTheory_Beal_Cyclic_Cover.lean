-- Prove2me | Definitions.hex_a2.hex_5e.Def_OAI_NumberTheory_Beal_Cyclic_Cover
-- name    : OAI_NumberTheory_Beal_Cyclic_Cover
-- status  : Definition
-- author  : @Tariolle
-- created : 2026-12-17T00:22:18.082882+00:00
-- url     : https://prove2.me/theorems/a25e02d3-9c03-5e75-bc23-754e65650949
-- title:
--   Cyclic shapes: the square and hexagonal root data
-- statement:
--   Two *cyclic shapes* index the cyclotomic data used in the cyclic height inequality: the **square** shape and the **hexagonal** shape. For a shape $s$ one has
--
--   $$n_{\square}=2,\ e_{\square}=0,\qquad n_{\text{hex}}=3,\ e_{\text{hex}}=1,$$
--
--   and an element $w$ of a field $K$ is a **root** of $s$ when
--
--   $$w^2+e_s\,w+1=0,$$
--
--   so square roots are the primitive fourth roots of unity $\pm i$ and hexagonal roots are the primitive cube roots of unity. The file also defines the flag row $\bigl(1-z,\ w-(-w-e_s)z\bigr)$, the constant $\delta_s=\log\sqrt{4-e_s^2}$, and the logarithmic flag weights used for short and long flags.
--
--   These are the basic objects on which the local predicate and the global inequality of the cyclic method are stated.
--
--   **Formalization Note** The file also registers, as a scoped instance in `OAI.NumberTheory.Beal.Cyclic`, the fact that the value of a `Nat.Primes` element is prime.
-- source:
--   https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic/Cover.lean

import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic

scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

inductive Shape
  | square
  | hex
  deriving DecidableEq

namespace Shape

def n : Shape → ℕ
  | .square => 2
  | .hex => 3

def e : Shape → ℕ
  | .square => 0
  | .hex => 1

/-- The cyclotomic identity α² + e α + 1 = 0. -/
def Root (s : Shape) {K : Type*} [Field K] (w : K) : Prop :=
  w^2 + (s.e : K) * w + 1 = 0

def row (s : Shape) {K : Type*} [Field K] (w z : K) : Fin 2 → K :=
  ![1 - z, w - (-w - s.e)*z]

def delta (s : Shape) : ℝ :=
  Real.log (Real.sqrt (4 - (s.e : ℝ)^2))

/-- Log norm of flag. Shorter if z^n=1, longer if z^n=-1. -/
def weightLog : Shape → (short : Bool) → ℝ
  | .square, true => 0
  | .square, false => Real.log 2 / 2
  | .hex, true => Real.log (4/3) / 4
  | .hex, false => Real.log 12 / 4

end Shape

end OAI.NumberTheory.Beal.Cyclic


