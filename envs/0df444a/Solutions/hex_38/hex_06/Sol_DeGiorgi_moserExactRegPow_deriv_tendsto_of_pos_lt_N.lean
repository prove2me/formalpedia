-- Prove2me | solution 1 for DeGiorgi.moserExactRegPow_deriv_tendsto_of_pos_lt_N
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:48:52.006515+00:00
-- url     : https://prove2.me/submissions/1a335ecb-e1b7-4dda-bbe3-2c3301acb67f

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
import Theorems.hex_56.hex_f4.Thm_DeGiorgi_moserExactRegPow_deriv_eq_shifted
import Theorems.hex_4c.hex_ec.Thm_DeGiorgi_moserEpsSeq_pos
import Theorems.hex_99.hex_ff.Thm_DeGiorgi_tendsto_moserEpsSeq
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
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
namespace DeGiorgi
theorem _root_.solution
    {N p t : ℝ}
    (ht0 : 0 < t) (htN : t < N) :
    Tendsto (fun n : ℕ => deriv (moserExactRegPow (moserEpsSeq n) N p) t)
      atTop (nhds ((p / 2) * t ^ (p / 2 - 1))) := by
  have hsum :
      Tendsto (fun n : ℕ => moserEpsSeq n + t) atTop (nhds (0 + t)) :=
    tendsto_moserEpsSeq.add tendsto_const_nhds
  have hpow :
      Tendsto (fun n : ℕ => (moserEpsSeq n + t) ^ (p / 2 - 1))
        atTop (nhds ((0 + t) ^ (p / 2 - 1))) := by
    have ht_ne : (0 : ℝ) + t ≠ 0 := by linarith
    simpa [zero_add] using hsum.rpow_const (Or.inl ht_ne)
  have hmul :
      Tendsto (fun n : ℕ => (p / 2) * (moserEpsSeq n + t) ^ (p / 2 - 1))
        atTop (nhds ((p / 2) * t ^ (p / 2 - 1))) := by
    simpa [zero_add] using Tendsto.const_mul (p / 2) hpow
  have heq :
      (fun n : ℕ => deriv (moserExactRegPow (moserEpsSeq n) N p) t) =ᶠ[atTop]
        (fun n : ℕ => (p / 2) * (moserEpsSeq n + t) ^ (p / 2 - 1)) := by
    exact Filter.Eventually.of_forall fun n => by
      simpa using
        (moserExactRegPow_deriv_eq_shifted (ε := moserEpsSeq n) (N := N) (p := p)
          (hε := moserEpsSeq_pos n) ht0 htN)
  exact Tendsto.congr' heq.symm hmul
end DeGiorgi
