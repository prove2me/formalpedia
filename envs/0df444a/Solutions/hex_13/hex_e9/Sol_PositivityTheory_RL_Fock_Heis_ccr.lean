-- Prove2me | solution 1 for PositivityTheory.RL.Fock.Heis.ccr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:02:16.767715+00:00
-- url     : https://prove2.me/submissions/85fa101d-093b-4814-975a-fd78192a5fc8

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_18.hex_b7.Thm_PositivityTheory_RL_Fock_Heis_fderiv_D
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L)
theorem solution (c c' : L → ℂ) (f : 𝓢(V, ℂ)) :
    H.D c (H.D c' f) = H.D c' (H.D c f) + (4 * Real.pi * I * (∑ l, c l * star (c' l)).im) • f := by
  ext x
  have hs : fderiv ℝ (fderiv ℝ f) x (H.v c) (H.v c') = fderiv ℝ (fderiv ℝ f) x (H.v c') (H.v c) :=
    ((f.smooth 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hf := congrArg (fun t : ℝ => (t : ℂ)) (H.form c c')
  simp only [ofReal_sub, ofReal_mul, ofReal_neg, ofReal_ofNat] at hf
  rw [SchwartzMap.add_apply, SchwartzMap.smul_apply, H.hD c, H.hD c' (H.D c f), fderiv_D, fderiv_D, H.hD, H.hD, hs, smul_eq_mul]
  linear_combination (-2 * Real.pi * I * f x) * hf
