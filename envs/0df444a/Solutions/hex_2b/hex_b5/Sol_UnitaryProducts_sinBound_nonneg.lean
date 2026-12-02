-- Prove2me | solution 1 for UnitaryProducts.sinBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:24:40.341386+00:00
-- url     : https://prove2.me/submissions/fc8b3989-8aa6-49b0-9e62-113ec25bb208

module
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open Real
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open UnitaryProducts.Corrector Complex NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {w : ℝ} (hw0 : 0 < w) (hw : w < 2 * π) : 0 ≤ sinBound w :=
  div_nonneg (by linarith) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).le
end UnitaryProducts
