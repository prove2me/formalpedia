-- Prove2me | solution 1 for PositivityTheory.Xgp.gram_size.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:59:02.394346+00:00
-- url     : https://prove2.me/submissions/a580a5c8-fb98-4aed-b156-eb40a37665a3

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_5e.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PHermitianDetMono
import Definitions.hex_59.hex_ea.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XGramSize
import Theorems.hex_00.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_FourB_HermitianDetMono_proof_e79f7e0fcefc
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.gram_size
namespace PositivityTheory.Xgp.gram_size
theorem _root_.solution {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℂ) (m : ℝ) (hm : 1 ≤ m) (hA : A.PosDef) (hB : B.PosDef)
    (h : ((m : ℂ) • B - A).PosSemidef) : Real.log A.det.re - Real.log B.det.re ≤ k * Real.log m := by
  have h1 : A.det.re ≤ ((m : ℂ) • B).det.re :=
    GroundTheory.Heights₂.Heights.FourB.HermitianDetMono.proof k ((m : ℂ) • B) A hA.posSemidef h
  have e : ((m : ℂ) • B).det.re = m ^ k * B.det.re := by
    rw [det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have hA' : 0 < A.det.re := by simpa using (Complex.lt_def.mp hA.det_pos).1
  have hB' : 0 < B.det.re := by simpa using (Complex.lt_def.mp hB.det_pos).1
  have hm' : 0 < m := by linarith
  rw [e] at h1
  have h2 := Real.log_le_log hA' h1
  rw [Real.log_mul (by positivity) hB'.ne', Real.log_pow] at h2
  linarith
end PositivityTheory.Xgp.gram_size
