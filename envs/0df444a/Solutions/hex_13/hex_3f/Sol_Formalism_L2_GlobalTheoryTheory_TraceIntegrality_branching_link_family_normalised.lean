-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.branching_link_family_normalised
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:36:37.508128+00:00
-- url     : https://prove2.me/submissions/b43a301f-2e5c-4baa-8101-5ac6226a693f

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_b0.hex_f6.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PLinks
import Definitions.hex_14.hex_2a.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Numeric
import Definitions.hex_c1.hex_05.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Interlace
import Definitions.hex_ed.hex_dc.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFockbLemmas
import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Theorems.hex_ef.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_integral_shift
import Theorems.hex_18.hex_18.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_branching_link_family
import Theorems.hex_26.hex_9a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_interlace_shift
import Theorems.hex_a7.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_shiftW_w
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
theorem shiftW_shiftW_neg {N : ℕ} (lam : DomWeight N) (c : ℤ) : shiftW (shiftW lam (-c)) c = lam := by
  cases lam with
  | mk w anti =>
    simp only [shiftW, DomWeight.mk.injEq]
    funext i
    ring
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end
end
section
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
theorem branching_integral_of_normalised (h : BranchingIntegralNormalised) : BranchingIntegral := by
  intro n lt sg hI T hT G hG
  have e1 := shiftW_shiftW_neg lt (lt.w (Fin.last n))
  have e2 := shiftW_shiftW_neg sg (lt.w (Fin.last n))
  have h0 := h n (shiftW lt (-lt.w (Fin.last n))) (shiftW sg (-lt.w (Fin.last n)))
    (by simp only [shiftW_w]; ring) (interlace_shift lt sg _ hI) T hT G hG
  have h1 := branching_integral_shift _ _ (lt.w (Fin.last n)) T hT G hG h0
  rwa [e1, e2] at h1
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
end
end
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
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
theorem solution (h : BranchingIntegralNormalised) : Link3F := by
  exact branching_link_family (branching_integral_of_normalised h)
