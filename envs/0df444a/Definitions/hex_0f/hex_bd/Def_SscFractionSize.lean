-- Prove2me | Definitions.hex_0f.hex_bd.Def_SscFractionSize
-- name    : SscFractionSize
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:43.59124+00:00
-- url     : https://prove2.me/theorems/0fbd9632-21bd-593b-9447-00e2d207f091
-- title:
--   Storage of exact rational coefficients
-- statement:
--   Common reduced denominators and the sum of absolute coefficient values control binary storage during Hermite reconstruction.

import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Factorial.Basic

namespace Ssc.D1.RationalJet

/-- Every reduced coefficient denominator divides the same integer. -/
def common (D : ℕ) (xs : List ℚ) : Prop := ∀ x ∈ xs, x.den ∣ D

/-- Sum of absolute coefficient values in an ascending rational list. -/
def mass : List ℚ → ℚ
  | [] => 0
  | x::xs => |x|+mass xs

end Ssc.D1.RationalJet


