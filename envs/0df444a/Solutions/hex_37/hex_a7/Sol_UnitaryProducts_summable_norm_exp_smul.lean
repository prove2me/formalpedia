-- Prove2me | solution 1 for UnitaryProducts.summable_norm_exp_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:09.865189+00:00
-- url     : https://prove2.me/submissions/d11c8a3b-ac83-49dd-a7c0-600bd9933906

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (X : 𝕄) (z : ℂ) :
    Summable (fun n : ℕ ↦ ‖((Nat.factorial n : ℂ)⁻¹ * z ^ n) • X ^ n‖) := by
  simpa [smul_pow, smul_smul] using NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) (z • X)
end UnitaryProducts
