-- Prove2me | Definitions.hex_59.hex_b8.Def_NullConeRadial_entry
-- name    : NullConeRadial_entry
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-29T21:47:51.677107+00:00
-- url     : https://prove2.me/theorems/59b87e83-c1fe-445d-9fa9-f3c9f3e46264
-- title:
--   Polynomial oscillator model for a connected graviton-pair entry
-- statement:
--   On the finite-particle polynomial domain, the vacuum is the constant polynomial 1, creation multiplies by the mode variable, and annihilation differentiates in that variable. The connected entry subtracts the product of the two vacuum means from the rotated quadratic correlation. The Gaussian widths and phases are fixed by Eq. (4.32).
-- source:
--   Chandrasekaran, An algebraic quantization of gravity from the null cone, arXiv:2611.34924v1, Eqs. (4.32)–(4.33) and Figure 21. https://arxiv.org/html/2611.34924v1#S4.E33

import Definitions.hex_d3.hex_3b.Def_NullConeGravity_pairRadialData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.Exponential

namespace NullConeOscillator
open MvPolynomial
noncomputable section
variable {ι : Type*}
abbrev State (ι : Type*) := MvPolynomial ι ℂ

def vacuumValue (p : State ι) : ℂ := aeval (0 : ι → ℂ) p

def coordinate (width : ℂ) (i : ι) (p : State ι) : State ι :=
  C width * (X i * p + pderiv i p)

def square (width : ℂ) (i : ι) (p : State ι) : State ι :=
  coordinate width i (coordinate width i p)

def rotate (phase : ι → ℂ) : State ι →ₐ[ℂ] State ι :=
  bind₁ fun i => C (phase i) * X i

/-- The opposite rotation sits on the left of the annihilating insertion.
The disconnected product is explicitly subtracted at the same vacuum. -/
def connected (width phase : ι → ℂ) (i j : ι) : ℂ :=
  vacuumValue (rotate (fun k => (phase k)⁻¹)
    (square (width i) i (rotate phase (square (width j) j 1)))) -
    vacuumValue (square (width i) i 1) * vacuumValue (square (width j) j 1)

end
end NullConeOscillator

namespace NullConeRadial
open NullConeGravity NullConeOscillator
noncomputable section

def width (s : ℝ) (k : ℕ) : ℂ := Real.sqrt (radialVar s k)
def phase (s : ℝ) (k : ℕ) : ℂ := Complex.exp (-Complex.I * (k + 1 : ℂ) / (s : ℂ))

def entry (s : ℝ) {N : ℕ} (i j : Fin N) : ℂ :=
  connected (fun k : Fin N => width s k) (fun k : Fin N => phase s k) i j

end
end NullConeRadial


