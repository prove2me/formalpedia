-- Prove2me | Definitions.hex_b9.hex_74.Def_B66P0605
-- name    : B66P0605
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:19:09.747194+00:00
-- url     : https://prove2.me/theorems/b9741586-1bc7-5f63-a805-773ca3c8b607
-- title:
--   Coefficient matrix and admissible widths for reversed polynomial layers
-- statement:
--   Degree indices are explicit finite coefficient tables. Achievability means exact bivariate coefficient equality on every original output entry; a zero coefficient table is allowed.
-- source:
--   Formalized research result, inventory entry P06-05.

import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Algebra.Field.ZMod

namespace SwappedPolynomialLayers

/-- A row packages a y exponent and an output row; a column packages an x exponent and an output column. -/
def flattened {F : Type} [Field F] {nx ny rows mid cols : Nat}
    (A : Fin nx → Matrix (Fin rows) (Fin mid) F) (B : Fin ny → Matrix (Fin mid) (Fin cols) F) :
    Matrix (Fin ny × Fin rows) (Fin nx × Fin cols) F :=
  fun jr ic => (A ic.1 * B jr.1) jr.2 ic.2

/-- Coefficientwise equality of the formal bivariate matrix products, with no change to output indices. -/
def fits {F : Type} [Field F] {nx ny rows mid cols : Nat}
    (A : Fin nx → Matrix (Fin rows) (Fin mid) F) (B : Fin ny → Matrix (Fin mid) (Fin cols) F) (w : Nat) : Prop :=
  ∃ (P : Fin ny → Matrix (Fin rows) (Fin w) F) (Q : Fin nx → Matrix (Fin w) (Fin cols) F), ∀ i j, P j * Q i = A i * B j

end SwappedPolynomialLayers


