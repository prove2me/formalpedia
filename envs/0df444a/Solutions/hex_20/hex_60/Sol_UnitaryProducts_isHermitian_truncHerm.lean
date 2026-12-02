-- Prove2me | solution 1 for UnitaryProducts.isHermitian_truncHerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:40.085705+00:00
-- url     : https://prove2.me/submissions/e8706ff9-1160-46c2-a425-232ddf65317c

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_f5.hex_87.Thm_UnitaryProducts_star_truncBitsC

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
theorem _root_.solution (k : ℕ) {A : 𝕄} (hA : A.IsHermitian) :
    (truncHerm k A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, truncHerm, Matrix.of_apply, star_truncBitsC, hA.apply]
end UnitaryProducts
