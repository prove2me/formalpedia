-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCurve.hyp_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:38:43.307932+00:00
-- url     : https://prove2.me/submissions/660fa394-aa1e-41c3-8dd6-7226df0589fc

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_4e.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalCalculusCurve
import Theorems.hex_4d.hex_3e.Thm_GlobalTheory_CompanionTheory_WaveCurve_sg_re
import Theorems.hex_5c.hex_50.Thm_GlobalTheory_CompanionTheory_WaveCurve_norm_cosh_le
import Theorems.hex_c5.hex_1b.Thm_GlobalTheory_CompanionTheory_WaveCurve_norm_sinh_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics
open scoped ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCurve
open PositivityTheory.RgBcC.Fc
local notation "sg(" y ")" => (((y : ℝ) : ℂ) ^ (1 / 2 : ℂ))
namespace GlobalTheory.CompanionTheory.WaveCurve
theorem _root_.solution (j : ℕ) (t y : ℝ) :
    ‖(if Even j then Complex.cosh else Complex.sinh) ((t : ℂ) * sg(y))‖ ≤
      Real.exp (|t| * Real.sqrt (max y 0)) := by
  have hre : |((t : ℂ) * sg(y)).re| = |t| * Real.sqrt (max y 0) := by
    rw [Complex.re_ofReal_mul, sg_re, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← hre]
  split_ifs
  · exact norm_cosh_le _
  · exact norm_sinh_le _
end GlobalTheory.CompanionTheory.WaveCurve
