-- Prove2me | Definitions.hex_59.hex_f4.Def_MittenQLDPC_Counterexample
-- name    : MittenQLDPC_Counterexample
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:30.72648+00:00
-- url     : https://prove2.me/theorems/59f44150-76dd-5e60-859e-57e5e5519363
-- title:
--   The base matrices $A$, $B\in\mathbb F_2[C_4\times C_2]^{3\times4}$ of the Remark 10 counterexample (G10)
-- statement:
--   $G=C_4\times C_2=\langle x,y\mid x^4=y^2=e,\ xy=yx\rangle$ (`C4C2`, with `cx`, `cy`), `mono i j` $=x^iy^j$, and `ceA`, `ceB` the twelve-entry matrices $A$, $B$ of (G10), transcribed from the page image.
-- source:
--   arXiv:2607.28795v2, Remark 10, (G10), p. 63

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix

noncomputable section

/-!
# The data of the Remark 10 counterexample, (G10)

Bhardwaj et al., arXiv:2607.28795v2, Remark 10, (G10), p. 63 (transcribed from the page image).

* `C4C2 = C₄ × C₂ = ⟨x, y | x⁴ = y² = e, xy = yx⟩` is `Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`
  with `x = (ofAdd 1, 1)` and `y = (1, ofAdd 1)`; `|G| = 8`.
* `mono i j = x^i y^j ∈ F₂[G]` (`mono 0 0 = 1 = e`).
* `ceA`, `ceB ∈ R^{3×4}` are the two base matrices of (G10), entries listed row by row.
-/

namespace MittenQLDPC

open ZSZLPCodes

/-- `G = C₄ × C₂`. -/
abbrev C4C2 := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)

/-- The generator `x` of order 4. -/
def cx : C4C2 := (Multiplicative.ofAdd 1, 1)

/-- The generator `y` of order 2. -/
def cy : C4C2 := (1, Multiplicative.ofAdd 1)

/-- The monomial `x^i y^j ∈ F₂[C₄ × C₂]`. -/
def mono (i j : ℕ) : GA C4C2 := gOf (cx ^ i * cy ^ j)

/-- The base matrix `A` of (G10). -/
def ceA : Matrix (Fin 3) (Fin 4) (GA C4C2) :=
  !![mono 0 0 + mono 1 0 + mono 1 1 + mono 3 1,
      mono 0 0 + mono 0 1 + mono 1 1 + mono 2 0 + mono 3 0,
      mono 0 0 + mono 1 1 + mono 2 1,
      mono 1 0 + mono 1 1 + mono 2 1 + mono 3 0;
    mono 0 1 + mono 2 0 + mono 2 1 + mono 3 0,
      mono 0 0 + mono 1 0 + mono 2 1,
      mono 0 0 + mono 2 1 + mono 3 0,
      mono 0 0 + mono 0 1 + mono 1 0 + mono 1 1 + mono 3 0 + mono 3 1;
    mono 0 0 + mono 0 1 + mono 2 1 + mono 3 1,
      mono 0 0 + mono 0 1 + mono 1 0 + mono 3 0 + mono 3 1,
      mono 0 0 + mono 1 0 + mono 2 1 + mono 3 1,
      mono 1 0 + mono 3 0 + mono 3 1]

/-- The base matrix `B` of (G10). -/
def ceB : Matrix (Fin 3) (Fin 4) (GA C4C2) :=
  !![mono 1 1 + mono 2 1 + mono 3 0 + mono 3 1,
      mono 1 0 + mono 1 1 + mono 2 0 + mono 2 1 + mono 3 0,
      mono 1 1 + mono 2 1,
      mono 1 1 + mono 2 1 + mono 3 0;
    mono 0 1 + mono 1 0 + mono 2 0 + mono 3 0,
      mono 0 0 + mono 1 0 + mono 3 0,
      mono 1 0 + mono 2 0 + mono 3 0 + mono 3 1,
      mono 2 0 + mono 3 0 + mono 3 1;
    mono 0 0 + mono 1 0 + mono 3 1,
      mono 0 1 + mono 3 0,
      mono 0 1 + mono 1 0 + mono 1 1 + mono 3 1,
      mono 0 0 + mono 1 1 + mono 2 0 + mono 3 0]

end MittenQLDPC


