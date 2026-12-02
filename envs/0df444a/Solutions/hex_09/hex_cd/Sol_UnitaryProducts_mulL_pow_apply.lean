-- Prove2me | solution 1 for UnitaryProducts.mulL_pow_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:15:36.320511+00:00
-- url     : https://prove2.me/submissions/988e33fc-1c6a-4e3b-b9a9-3c1b5580f138

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_a6.hex_95.Thm_UnitaryProducts_mulL_apply

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (X : 𝕄) (n : ℕ) : ∀ E : 𝕄, (mulL X ^ n) E = X ^ n * E := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro E; rw [pow_succ, ContinuousLinearMap.mul_apply, ih, mulL_apply, pow_succ, mul_assoc]
end UnitaryProducts
