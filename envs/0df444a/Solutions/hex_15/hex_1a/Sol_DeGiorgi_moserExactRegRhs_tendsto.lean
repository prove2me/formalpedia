-- Prove2me | solution 1 for DeGiorgi.moserExactRegRhs_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:49:32.314298+00:00
-- url     : https://prove2.me/submissions/c74ada2c-c701-491d-8637-768d4bcdc90a

import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Definitions.hex_29.hex_d5.Def_DeGiorgi_MoserIteration_CutoffPrep_ExactRegularization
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
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} {p : ℝ} {x : E}
    (hp : 1 < p) :
    Tendsto (fun n : ℕ => (moserEpsSeq n + |max (u x) 0|) ^ p)
      atTop (nhds (|max (u x) 0| ^ p)) := by
  have hp_nonneg : 0 ≤ p := by linarith
  have hsum :
      Tendsto (fun n : ℕ => moserEpsSeq n + |max (u x) 0|) atTop
        (nhds (0 + |max (u x) 0|)) :=
    tendsto_moserEpsSeq.add tendsto_const_nhds
  simpa [zero_add] using hsum.rpow_const (Or.inr hp_nonneg)
end DeGiorgi
