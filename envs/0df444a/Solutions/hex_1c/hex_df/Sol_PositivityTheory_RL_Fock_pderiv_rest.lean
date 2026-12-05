-- Prove2me | solution 1 for PositivityTheory.RL.Fock.pderiv_rest
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:37.82362+00:00
-- url     : https://prove2.me/submissions/9f685ebd-d278-47e6-b648-54aef23d25fb

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_c1.hex_57.Thm_PositivityTheory_RL_Fock_pderiv_rename_ne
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
open MvPolynomial
open scoped TensorProduct
variable (W N : Type) [Fintype W] [DecidableEq W]
variable {W N}
theorem solution (P : W → MvPolynomial N ℂ) (w : W) (l : N) :
    pderiv (w, l) (∏ w' ∈ Finset.univ.erase w, rename (Prod.mk w') (P w')) = 0 := by
  refine Finset.prod_induction _ (fun q => pderiv (w, l) q = 0) (fun a b ha hb => ?_) pderiv_one fun w' hw' =>
    pderiv_rename_ne (Finset.ne_of_mem_erase hw') l _
  rw [pderiv_mul, ha, hb]
  simp
