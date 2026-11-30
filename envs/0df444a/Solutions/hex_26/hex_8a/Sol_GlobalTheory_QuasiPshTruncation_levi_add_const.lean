-- Prove2me | solution 1 for GlobalTheory.QuasiPshTruncation.levi_add_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:49:12.880093+00:00
-- url     : https://prove2.me/submissions/21765d53-556c-4875-ae5c-de697e4adde9

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_f0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothAbsOfLeAbs
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.QuasiPshTruncation
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Filter Topology
open scoped ContDiff
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GlobalTheory.QuasiPshTruncation
theorem _root_.solution (f : (ι → ℂ) → ℝ) (k : ℝ) (z w : ι → ℂ) :
    levi (fun y => f y + k) z w = levi f z w := by
  have h : fderiv ℝ (fun y => f y + k) = fderiv ℝ f := funext fun y => fderiv_add_const k
  unfold levi
  rw [h]
end GlobalTheory.QuasiPshTruncation
