-- Prove2me | solution 1 for UnitaryProducts.phiSeries_adL_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:20:58.038844+00:00
-- url     : https://prove2.me/submissions/d85fd276-8944-4b30-bb0a-0eb5e08d9fef

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_38.hex_02.Thm_UnitaryProducts_integral_conj_smul
public import Theorems.hex_bc.hex_06.Thm_UnitaryProducts_tsum_apply_of_summable
public import Theorems.hex_42.hex_a5.Thm_UnitaryProducts_Corrector_summable_norm_phiSeries_term


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] (H E : 𝕄) :
    phiSeries (I • adL H) E = ∫ τ in (0 : ℝ)..1, evol H (-τ) * E * evol H τ := by
  have hsum : Summable (fun n : ℕ ↦ ((Nat.factorial (n + 1) : ℂ)⁻¹) • (I • adL H) ^ n) :=
    (summable_norm_phiSeries_term (I • adL H)).of_norm
  have hkey := integral_conj_smul H E 0
  simp only [pow_zero, one_smul, Nat.cast_zero, add_zero] at hkey
  rw [phiSeries, tsum_apply_of_summable hsum, hkey]
  refine tsum_congr fun n ↦ ?_
  simp only [ContinuousLinearMap.smul_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, mul_inv]
  ring_nf
end UnitaryProducts
