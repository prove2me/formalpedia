-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.real_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:21.725145+00:00
-- url     : https://prove2.me/submissions/7a0a5718-9b45-4ed9-abab-0674f65b19ce

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_9d.hex_ad.Thm_Formalism_CohomologicalDescent_LR_idx_surj
import Theorems.hex_a3.hex_aa.Thm_Formalism_CohomologicalDescent_LR_der_diag_iff
import Theorems.hex_c6.hex_58.Thm_Formalism_CohomologicalDescent_LR_mem_wt
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution : RealWeight := by
  intro p q w lam2 v μ
  rw [mem_wt, der_diag_iff]
  constructor
  · intro h a
    apply Subtype.ext
    rw [EV_coe, h]
    simp
  · intro h a
    obtain ⟨a', rfl⟩ := idx_surj p q a
    have h1 := congrArg Subtype.val (h a')
    rw [EV_coe] at h1
    rw [h1]
    simp
end Formalism.CohomologicalDescent.LR
