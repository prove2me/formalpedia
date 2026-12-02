-- Prove2me | solution 1 for UnitaryProducts.evol_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:47.873235+00:00
-- url     : https://prove2.me/submissions/e545e4b8-a5cc-4413-92a5-9653040ad698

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
theorem _root_.solution (G : 𝕄) (u v : ℝ) : evol G (u + v) = evol G u * evol G v := by
  let +nondep : NormedAlgebra ℚ 𝕄 := .restrictScalars ℚ ℂ 𝕄
  rw [evol, add_smul]
  exact exp_add_of_commute (((Commute.refl _).smul_left _).smul_right _)
end UnitaryProducts
