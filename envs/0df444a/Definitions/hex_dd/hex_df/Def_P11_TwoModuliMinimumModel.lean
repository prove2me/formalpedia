-- Prove2me | Definitions.hex_dd.hex_df.Def_P11_TwoModuliMinimumModel
-- name    : P11_TwoModuliMinimumModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:27:08.199085+00:00
-- url     : https://prove2.me/theorems/dddf28fe-5500-5ced-abfc-4acb9090782c
-- title:
--   A fixed integer linear form, two divisibility tests and maximum absolute coordinate
-- statement:
--   Defines F(x,y,z) = 2793131x − 1395030y − 1398101z on integer triples, the cost max(|x|,|y|,|z|), divisibility by both 255 and 127, and a statement combining a difference-lattice parametrization with the sharp cost bound.
-- source:
--   P11 fixed two-modulus integer calculation. The original lattice parametrization and box exclusion are combined with both directions of the bridge to the original coefficients.

import Lean

namespace TwoModuliMinimum

def value (x y z : Int) : Int := x*2793131 + y*(-1395030) + z*(-1398101)

def cost (x y z : Int) : Nat := max x.natAbs (max y.natAbs z.natAbs)

def divisible (x y z : Int) : Prop :=
  (255 : Int) ∣ value x y z ∧ (127 : Int) ∣ value x y z

def Statement : Prop :=
  (∀ x y z : Int, divisible x y z ↔
    ∃ k j : Int, x - z = 15*k ∧ y - z = -200*k + 2159*j) ∧
  (∀ x y z : Int, divisible x y z → value x y z ≠ 0 → 80 ≤ cost x y z) ∧
  (divisible 71 80 (-79) ∧ value 71 80 (-79) ≠ 0 ∧ cost 71 80 (-79) = 80 ∧
    value 71 80 (-79) = 32385*6088)

end TwoModuliMinimum


