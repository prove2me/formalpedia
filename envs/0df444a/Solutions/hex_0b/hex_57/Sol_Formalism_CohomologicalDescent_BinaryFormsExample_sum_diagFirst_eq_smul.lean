-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.sum_diagFirst_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:34:34.853899+00:00
-- url     : https://prove2.me/submissions/78f0d1f7-4240-4412-a7e9-54b6c8a651ad

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_80.hex_12.Thm_Formalism_CohomologicalDescent_Symmetrization_unitFirst_apply_formula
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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution {k R P M : Type*} [CommRing k] [AddCommGroup M] [Module k M] [DecidableEq R] [DecidableEq P]
    [Fintype P] (w : k) (n : ℕ) (z : Tens R P M n) :
    ∑ α : P, diagX k w α α z = ((Fintype.card P : k) * w - (n : k)) • z := by
  funext g
  have h1 : ∀ j : Fin n, ∑ α : P, (unitX k j α α z) g = z g := by
    intro j
    simp only [unitFirst_apply_formula]
    rw [Finset.sum_ite_eq]
    simp
  simp only [diagX, if_true, Finset.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    LinearMap.sum_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => h1 j]
  simp [sub_smul, mul_smul, Nat.cast_smul_eq_nsmul]
end Formalism.CohomologicalDescent.BinaryFormsExample
