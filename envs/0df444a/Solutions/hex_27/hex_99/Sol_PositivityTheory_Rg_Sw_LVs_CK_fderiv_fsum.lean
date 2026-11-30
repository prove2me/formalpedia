-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LVs.CK.fderiv_fsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T11:59:00.939107+00:00
-- url     : https://prove2.me/submissions/ff134d20-8b98-4e07-8ce6-59c0ae02264b

import Mathlib
import Definitions.hex_07.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_FderivDeterminantPowerColumnSum
import Definitions.hex_45.hex_d6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_FderivFsum
import Theorems.hex_4d.hex_28.Thm_PositivityTheory_Rg_Sw_LVs_CK_fsum_line
import Theorems.hex_26.hex_21.Thm_PositivityTheory_Rg_Sw_LVs_CK_analyticAt_fsum
import Theorems.hex_d2.hex_66.Thm_PositivityTheory_Rg_Sw_LVs_CK_phiL_apply
import Theorems.hex_c6.hex_e7.Thm_PositivityTheory_Rg_Sw_LVs_CK_piL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.Rg.Sw.LVs.CK.phiL_apply
attribute [local simp] PositivityTheory.Rg.Sw.LVs.CK.piL_apply



set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}
namespace PositivityTheory.Rg.Sw.LVs.CK
theorem _root_.solution (t : ℤ) (c k0 : Fin N) (y : Matrix (Fin N) (Fin (N + 1)) ℂ) (hy : (1 + piF y).det ≠ 0) :
    fderiv ℂ (fsum t c) y (Matrix.single k0 0 1) = -fderiv ℂ (H N t) (piF y) (Matrix.single k0 c 1) := by
  have hd : DifferentiableAt ℂ (fsum t c) y := (analyticAt_fsum t c y hy).differentiableAt
  have hl : HasDerivAt (fun s : ℂ => y + s • Matrix.single k0 0 (1 : ℂ)) (Matrix.single k0 0 1) 0 := by
    have h0 := ((hasDerivAt_id (0 : ℂ)).smul_const (Matrix.single k0 0 (1 : ℂ))).const_add y
    simp only [id_eq, one_smul] at h0
    exact h0
  have h1 : HasDerivAt (fun s : ℂ => fsum t c (y + s • Matrix.single k0 0 1))
      (fderiv ℂ (fsum t c) y (Matrix.single k0 0 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hd.hasFDerivAt hl (by simp)
  have h2 : HasDerivAt (fun s : ℂ => fsum t c (y + s • Matrix.single k0 0 1))
      (-fderiv ℂ (H N t) (piF y) (Matrix.single k0 c 1)) 0 := by
    have he : (fun s : ℂ => fsum t c (y + s • Matrix.single k0 0 1)) =
        fun s => fsum t c y - s * fderiv ℂ (H N t) (piF y) (Matrix.single k0 c 1) :=
      funext fun s => fsum_line t c k0 y s
    rw [he]
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const
      (fderiv ℂ (H N t) (piF y) (Matrix.single k0 c 1))).const_sub (fsum t c y)
  exact h1.unique h2
end PositivityTheory.Rg.Sw.LVs.CK
