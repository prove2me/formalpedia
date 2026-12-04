-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LPR.irreducible_generation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:56:58.423682+00:00
-- url     : https://prove2.me/submissions/297a5ded-9f02-48d9-ac65-1294a099df97

import Definitions.hex_6f.hex_64.Def_Formalism_PieriBlockIdeals_StatementLPR
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LPR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample Formalism.CohomologicalDescent.LP Formalism.CohomologicalDescent.LR
namespace Formalism.CohomologicalDescent.LPR
theorem _root_.solution : IrredGen := by
  intro K N q _ _ _ _ _ _ T B hB h hh hmin S hS hhS

  have hPstab : Stab T (B.orthogonal S) := by
    intro a b y hy
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hy ⊢
    intro x hx
    rw [← hB.adj b a x y]
    exact hy _ (hS b a x hx)
  by_cases hP : B.orthogonal S = ⊥
  · have hrefl : B.IsRefl := fun x y hxy => by rw [hB.symm]; exact hxy
    have hdisj : Disjoint S (B.orthogonal S) := by
      rw [Submodule.disjoint_def]
      intro x hxS hxP
      by_contra hne
      exact (hB.pos x hne).ne' ((LinearMap.BilinForm.mem_orthogonal_iff.mp hxP) x hxS)
    have hnd := B.nondegenerate_restrict_of_disjoint_orthogonal hrefl hdisj
    have hc := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl hnd
    rw [hP] at hc
    exact eq_top_of_isCompl_bot hc
  · exfalso
    have hhP : h ∈ B.orthogonal S := hmin _ hPstab hP
    have h0 : B h h = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hhP) h hhS
    exact (hB.pos h hh).ne' h0
end Formalism.CohomologicalDescent.LPR
