-- Prove2me | solution 1 for UnitaryProducts.norm_leak_le_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:09:49.53881+00:00
-- url     : https://prove2.me/submissions/ad473bc1-3232-4c2f-9ee4-197b48b3f87a

module
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Theorems.hex_65.hex_f2.Thm_UnitaryProducts_norm_le_one_of_isStarProjection

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {P₀ Pₜ : 𝕄} (hP₀ : IsStarProjection P₀) (hPₜ : IsStarProjection Pₜ)
    (U : 𝕄) : ‖(1 - Pₜ) * U * P₀‖ ≤ ‖U‖ := by
  simpa using norm_mul_le_of_le (norm_mul_le_of_le (norm_le_one_of_isStarProjection hPₜ.one_sub)
    le_rfl) (norm_le_one_of_isStarProjection hP₀)
end UnitaryProducts
