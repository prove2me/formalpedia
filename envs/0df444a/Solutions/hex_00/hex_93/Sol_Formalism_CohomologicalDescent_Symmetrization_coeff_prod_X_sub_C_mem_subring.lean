-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.coeff_prod_X_sub_C_mem_subring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:36:41.581051+00:00
-- url     : https://prove2.me/submissions/35f1c380-9154-45e7-a700-af50b2ed7ea8

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_0a.hex_76.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_succ_X_sub_C_mul_alt
import Theorems.hex_fb.hex_7f.Thm_Formalism_CohomologicalDescent_Symmetrization_coeff_zero_X_sub_C_mul_alt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {A : Type*} [Ring A] (Sr : Subring A) : ∀ (n : ℕ) (x : Fin n → A), (∀ j, x j ∈ Sr) →
    ∀ a, (List.ofFn fun j => (X - C (x j) : A[X])).prod.coeff a ∈ Sr := by
  intro n
  induction n with
  | zero =>
    intro x _ a
    rw [List.ofFn_zero, List.prod_nil, coeff_one]
    split_ifs
    · exact Sr.one_mem
    · exact Sr.zero_mem
  | succ n ih =>
    intro x hx a
    rw [List.ofFn_succ, List.prod_cons]
    have h := ih (fun j => x j.succ) (fun j => hx j.succ)
    cases a with
    | zero => rw [coeff_zero_X_sub_C_mul_alt]; exact Sr.neg_mem (Sr.mul_mem (hx 0) (h 0))
    | succ a => rw [coeff_succ_X_sub_C_mul_alt]; exact Sr.sub_mem (h a) (Sr.mul_mem (hx 0) (h (a + 1)))
end Formalism.CohomologicalDescent.Symmetrization
