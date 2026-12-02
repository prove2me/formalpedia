-- Prove2me | solution 1 for UnitaryProducts.isStarProjection_windowProj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:54.293142+00:00
-- url     : https://prove2.me/submissions/18cad22b-ec28-48f6-bf85-6954a08feb5f

module
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Theorems.hex_59.hex_05.Thm_UnitaryProducts_isStarProjection_specProj


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator InnerProductSpace
open NormedSpace Complex Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (m c : ℝ) (A : 𝕄) : IsStarProjection (windowProj m c A) := by
  unfold windowProj
  split_ifs with h
  exacts [isStarProjection_specProj h _, IsStarProjection.zero _]
end UnitaryProducts
