-- Prove2me | solution 1 for UnitaryProducts.evol_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:45.908416+00:00
-- url     : https://prove2.me/submissions/31dcd37d-557f-4788-87b0-0c6a15e07918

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
theorem _root_.solution (G : 𝕄) : evol G 0 = 1 := by simp [evol]
end UnitaryProducts
