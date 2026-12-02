-- Prove2me | solution 1 for DeGiorgi.superExactShiftReg_deriv_tendsto_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:12:31.002072+00:00
-- url     : https://prove2.me/submissions/e542df6c-8ed5-4df1-8988-5c5619c4e57a

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Theorems.hex_6a.hex_0e.Thm_DeGiorgi_superEpsSeq_pos
import Theorems.hex_a1.hex_eb.Thm_DeGiorgi_tendsto_superEpsSeq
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
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
namespace DeGiorgi
theorem _root_.solution
    {a t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun n : ℕ => deriv (superExactShiftReg (superEpsSeq n) a) t)
      Filter.atTop (nhds (a * t ^ (a - 1))) := by
  have hsum :
      Filter.Tendsto (fun n : ℕ => superEpsSeq n + t) Filter.atTop (nhds (0 + t)) :=
    tendsto_superEpsSeq.add tendsto_const_nhds
  have hpow :
      Filter.Tendsto (fun n : ℕ => (superEpsSeq n + t) ^ (a - 1))
        Filter.atTop (nhds ((0 + t) ^ (a - 1))) := by
    have ht_ne : (0 : ℝ) + t ≠ 0 := by linarith
    simpa [zero_add] using hsum.rpow_const (Or.inl ht_ne)
  have hmul :
      Filter.Tendsto (fun n : ℕ => a * (superEpsSeq n + t) ^ (a - 1))
        Filter.atTop (nhds (a * t ^ (a - 1))) := by
    simpa [zero_add] using Filter.Tendsto.const_mul a hpow
  have heq :
      (fun n : ℕ => deriv (superExactShiftReg (superEpsSeq n) a) t) =ᶠ[Filter.atTop]
        (fun n : ℕ => a * (superEpsSeq n + t) ^ (a - 1)) := by
    exact Filter.Eventually.of_forall fun n => by
      simpa using
        (superExactShiftReg_deriv_eq_shifted (ε := superEpsSeq n) (a := a)
          (superEpsSeq_pos n) ht)
  exact hmul.congr' heq.symm
end DeGiorgi
