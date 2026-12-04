-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.CKC.capelli_determinant_rising_factorial
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:15:39.585056+00:00
-- url     : https://prove2.me/submissions/2b625383-2b56-4eb9-9313-e8436c25588d

import Mathlib
import Definitions.hex_05.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_FderivDeterminantPowerColumnNeg
import Definitions.hex_cc.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyG
import Definitions.hex_e0.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_CayleyEq
import Definitions.hex_be.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CapelliDeterminantRisingFactorial
import Theorems.hex_4e.hex_af.Thm_PositivityTheory_Rg_Sw_HSt_CKC_rec_stepc
import Theorems.hex_3c.hex_0b.Thm_PositivityTheory_Rg_Sw_LVs_CK_detD_fin
import Theorems.hex_f1.hex_90.Thm_PositivityTheory_Rg_Sw_HSt_CKC_analyticAt_determinant_power_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.CKC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK
theorem solution (t : ℂ) : ∀ N : ℕ, detD (Hc N t) = ∏ i ∈ Finset.range N, (t + i) := by
  intro N
  induction N with
  | zero =>
    rw [detD_fin 0 _ (analyticAt_determinant_power_zero 0 t)]
    simp [Hc, iteratedFDeriv_zero_apply]
  | succ N ih =>
    rw [PositivityTheory.Rg.Sw.HSt.CKC.rec_stepc t N, ih, Finset.prod_range_succ]
    ring
