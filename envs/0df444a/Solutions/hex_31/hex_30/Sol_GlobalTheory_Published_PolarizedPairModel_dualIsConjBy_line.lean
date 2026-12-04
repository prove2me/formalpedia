-- Prove2me | solution 1 for GlobalTheory.Published.PolarizedPairModel.dualIsConjBy_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:08:04.348812+00:00
-- url     : https://prove2.me/submissions/1d22670f-a7b6-4cd3-9bb3-0c80f3e11b5d

import Mathlib
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_63.hex_e9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__PolarizedPairLineIff_81c9b27904965676
import Theorems.hex_ff.hex_70.Thm_GlobalTheory_Published_PolarizedPairModel_paired_line
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.PolarizedPairModel
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
namespace GlobalTheory.Published.PolarizedPairModel
theorem _root_.solution (ξ ψ : HChar L) : DualIsConjBy (line ξ) ψ ↔
    ∀ o : Op L 1, opMul (ξ * ψ⁻¹) o * opMul ξ (conjOp o) = 1 ∧ opAdd (ξ * ψ⁻¹) o + opAdd ξ (conjOp o) = 0 := by
  rw [DualIsConjBy, ← CuspSub.twist_mul]
  exact paired_line _ _
end GlobalTheory.Published.PolarizedPairModel
