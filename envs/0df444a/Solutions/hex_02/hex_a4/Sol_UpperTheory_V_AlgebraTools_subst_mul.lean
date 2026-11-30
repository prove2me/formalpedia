-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.subst_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:34:39.865577+00:00
-- url     : https://prove2.me/submissions/67db6b65-7de1-408b-816b-cc50f2898d3c

import Mathlib
import Definitions.hex_43.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_InducedAutomorphicForms_IsIrreducibleIff
import Theorems.hex_c6.hex_1c.Thm_UpperTheory_V_AlgebraTools_matRep_apply
import Theorems.hex_8d.hex_56.Thm_UpperTheory_V_AlgebraTools_subst_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.matRep_apply

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution {k n : Type} [CommRing k] [Fintype n] (A B : Matrix n n k) :
    subst (A * B) = (subst A).comp (subst B) := by
  ext1 i
  simp only [AlgHom.comp_apply, subst_X, map_sum, map_smul, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
end UpperTheory.V.AlgebraTools
