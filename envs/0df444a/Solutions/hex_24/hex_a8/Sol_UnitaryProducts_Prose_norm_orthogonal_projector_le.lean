-- Prove2me | solution 1 for UnitaryProducts.Prose.norm_orthogonal_projector_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:38.811162+00:00
-- url     : https://prove2.me/submissions/91e3338a-3a6b-4f4b-af9c-0c5218e275f8

module
public import Definitions.hex_4c.hex_8a.Def_UnitaryProducts_Evolution_Regulated
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
open UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution {P : 𝕄} (hP : P.IsHermitian) (hPP : P * P = P) :
    ‖P‖ ≤ 1 := by
  have hs : star P = P := hP
  have hh := CStarRing.norm_star_mul_self (x := P)
  rw [hs, hPP] at hh
  have hid : ‖P‖ ^ 2 = ‖P‖ := by simpa only [pow_two] using hh.symm
  rcases eq_zero_or_one_of_sq_eq_self hid with hzero | hone
  · rw [hzero]; norm_num
  · exact hone.le
end UnitaryProducts.Prose
