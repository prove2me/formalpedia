-- Prove2me | solution 1 for UnitaryProducts.evol_mem_unitary
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:05:44.381327+00:00
-- url     : https://prove2.me/submissions/ccad69ff-05bd-4bc1-af8d-f1fcb718a337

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
theorem _root_.solution {G : 𝕄} (hG : G.IsHermitian) (u : ℝ) : evol G u ∈ unitary 𝕄 := by
  let +nondep : NormedAlgebra ℚ 𝕄 := .restrictScalars ℚ ℂ 𝕄
  have hI : -I ∈ skewAdjoint ℂ := by
    rw [skewAdjoint.mem_iff, star_neg, Complex.star_def, Complex.conj_I]
  exact exp_mem_unitary_of_mem_skewAdjoint
    (skewAdjoint.smul_mem u (hG.isSelfAdjoint.smul_mem_skewAdjoint hI))
end UnitaryProducts
