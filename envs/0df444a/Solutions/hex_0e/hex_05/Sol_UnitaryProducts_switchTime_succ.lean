-- Prove2me | solution 1 for UnitaryProducts.switchTime_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:05:48.107789+00:00
-- url     : https://prove2.me/submissions/6e2b3be9-e2ee-477f-a6f9-f72c6d605014

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Finset
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (τ : ℕ → ℝ) (j : ℕ) : switchTime τ (j + 1) = switchTime τ j + τ j :=
  sum_range_succ _ _
end UnitaryProducts
