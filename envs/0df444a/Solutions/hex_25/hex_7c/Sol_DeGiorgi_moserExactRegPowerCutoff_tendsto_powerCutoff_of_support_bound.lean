-- Prove2me | solution 1 for DeGiorgi.moserExactRegPowerCutoff_tendsto_powerCutoff_of_support_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:49:25.425759+00:00
-- url     : https://prove2.me/submissions/6c90d689-b954-4166-9781-d1f8140f90c7

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_a7.hex_3b.Thm_DeGiorgi_moserExactRegPow_tendsto_rpow_of_nonneg_lt_N
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u η : E → ℝ} {N p : ℝ} {x : E}
    (hp : 1 < p)
    (hbound : x ∈ tsupport η → max (u x) 0 < N) :
    Tendsto (fun n : ℕ => moserExactRegPowerCutoff η u (moserEpsSeq n) N p x)
      atTop (nhds (moserPowerCutoff (d := d) η u p x)) := by
  by_cases hx : x ∈ tsupport η
  · have ht0 : 0 ≤ max (u x) 0 := le_max_right _ _
    have htN : max (u x) 0 < N := hbound hx
    have hpow :=
      moserExactRegPow_tendsto_rpow_of_nonneg_lt_N
        (N := N) (p := p) (t := max (u x) 0) ht0 htN hp
    have hmul : Tendsto
        (fun n : ℕ => η x * moserExactRegPow (moserEpsSeq n) N p (max (u x) 0))
        atTop
        (nhds (η x * (max (u x) 0) ^ (p / 2))) := by
      exact Tendsto.const_mul (η x) hpow
    simpa [moserExactRegPowerCutoff, moserPowerCutoff,
      abs_of_nonneg (show (0 : ℝ) ≤ max (u x) 0 by exact le_max_right _ _)] using hmul
  · have hηx : η x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [moserExactRegPowerCutoff, moserPowerCutoff, hηx]
end DeGiorgi
