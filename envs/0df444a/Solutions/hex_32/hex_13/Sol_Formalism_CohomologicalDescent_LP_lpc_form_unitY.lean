-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lpc_form_unitY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:34:20.136208+00:00
-- url     : https://prove2.me/submissions/0590ba63-07b4-48d3-8ba2-908e845ce125

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Theorems.hex_3b.hex_e6.Thm_Formalism_CohomologicalDescent_LP_lpc_form_apply
import Theorems.hex_c4.hex_e0.Thm_Formalism_CohomologicalDescent_Symmetrization_unitOnTensor_apply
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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K R P M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M] [Module K M]
  [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] {n : ℕ}
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution (B : LinearMap.BilinForm K M) (s : Fin n) (a b : R) (x y : Tens R P M n) :
    tensForm n B (unitY K s a b x) y = tensForm n B x (unitY K s b a y) := by
  rw [lpc_form_apply, lpc_form_apply]
  simp only [unitOnTensor_apply]
  have e1 : ∀ g : Fin n → R × P, B (if (g s).1 = a then x (Function.update g s (b, (g s).2)) else 0) (y g) =
      if (g s).1 = a then B (x (Function.update g s (b, (g s).2))) (y g) else 0 := by
    intro g
    split_ifs <;> simp
  have e2 : ∀ g : Fin n → R × P, B (x g) (if (g s).1 = b then y (Function.update g s (a, (g s).2)) else 0) =
      if (g s).1 = b then B (x g) (y (Function.update g s (a, (g s).2))) else 0 := by
    intro g
    split_ifs <;> simp
  simp only [e1, e2]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun g => Function.update g s (b, (g s).2)) (fun g => Function.update g s (a, (g s).2)) ?_ ?_ ?_ ?_ ?_
  · intro g _
    simp
  · intro g _
    simp
  · intro g hg
    have hg' : (g s).1 = a := (Finset.mem_filter.1 hg).2
    simp only [Function.update_self, Function.update_idem]
    rw [← hg']
    exact Function.update_eq_self _ _
  · intro g hg
    have hg' : (g s).1 = b := (Finset.mem_filter.1 hg).2
    simp only [Function.update_self, Function.update_idem]
    rw [← hg']
    exact Function.update_eq_self _ _
  · intro g hg
    have hg' : (g s).1 = a := (Finset.mem_filter.1 hg).2
    simp only [Function.update_self, Function.update_idem]
    congr 2
    rw [← hg']
    exact (Function.update_eq_self _ _).symm
end Formalism.CohomologicalDescent.LP
