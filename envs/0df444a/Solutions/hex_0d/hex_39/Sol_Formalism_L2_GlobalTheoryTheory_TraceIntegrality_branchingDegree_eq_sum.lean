-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branchingDegree_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:12:21.99215+00:00
-- url     : https://prove2.me/submissions/a2fc1c58-3f39-4f27-aa09-7e4231541985

import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Theorems.hex_52.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_detShift_last
import Theorems.hex_dc.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lt_nonneg
import Theorems.hex_71.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_sg_nonneg
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility Formalism.MainNotions.flipTwoThree
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {n : ℕ} (lt : DomWeight (n + 1)) (sg : DomWeight n) (h0 : lt.w (Fin.last n) = 0)
    (hI : Interlace lt sg) : degP lt sg = ((∑ i, (lamNat lt i - sgNat sg i) : ℕ) : ℤ) := by
  unfold degP
  rw [Fin.sum_univ_castSucc (f := lt.w), h0, add_zero, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := (hI i).2
  have h2 := sg_nonneg lt sg h0 hI i
  have h3 := lt_nonneg lt h0 i.castSucc
  unfold lamNat sgNat DomWeight.natW
  rw [detShift_last lt h0]
  omega
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
