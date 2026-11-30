-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.fockF_finset_sum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:38:38.466913+00:00
-- url     : https://prove2.me/submissions/b43e6a74-70bc-4359-a531-64aa9e9a4617

import Definitions.hex_60.hex_6a.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingLinkFamilyNormalised
import Definitions.hex_23.hex_5e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_InitMinorIdEqLpMinor
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Definitions.hex_a8.hex_5b.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchScale
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_d0.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_FockSelfImEqZero
import Theorems.hex_95.hex_0b.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_fockF_finset_sum_left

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
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {σ ι : Type} (s : Finset ι) (f : MvPolynomial σ ℂ) (g : ι → MvPolynomial σ ℂ) :
    fockF f (∑ i ∈ s, g i) = ∑ i ∈ s, fockF f (g i) := by
  rw [fock_conj_symm (∑ i ∈ s, g i) f, fockF_finset_sum_left, star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (fock_conj_symm (g i) f).symm
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
