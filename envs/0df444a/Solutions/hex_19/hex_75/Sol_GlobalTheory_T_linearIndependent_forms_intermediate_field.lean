-- Prove2me | solution 1 for GlobalTheory.T.linearIndependent_forms_intermediate_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:37:07.639749+00:00
-- url     : https://prove2.me/submissions/58b98dc4-65dd-48f1-951d-16d4c1fd776a

import Mathlib
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentFormsIntermediateField
import Mathlib
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearIndependentFormsIntermediateFieldStatement
import Theorems.hex_36.hex_b6.Thm_GlobalTheory_ksForm_tensor_linearIndependent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ks L0 L WL : Type) [Field Ks] [Field L0] [Field L] [Algebra Ks L0] [Algebra L0 L] [Algebra Ks L]
    [IsScalarTower Ks L0 L] [AddCommGroup WL] [Module L WL] [Module Ks WL] [IsScalarTower Ks L WL]
    (WK : Submodule Ks WL) (n : ℕ) (bs : Fin n → WL), (∀ a, bs a ∈ WK) → Submodule.span Ks (Set.range bs) = WK →
    LinearIndependent L bs → ∀ (ι : L0 ⊗[Ks] WK →ₗ[Ks] WL), (∀ (c : L0) (f : WK), ι (c ⊗ₜ[Ks] f) = algebraMap L0 L c • (f : WL)) →
    ∀ (m : ℕ) (x : Fin m → L0 ⊗[Ks] WK), LinearIndependent L0 x → LinearIndependent L (fun a => ι (x a)) := by
  first | exact @GlobalTheory.ksForm_tensor_linearIndependent | exact GlobalTheory.ksForm_tensor_linearIndependent | (intros; apply GlobalTheory.ksForm_tensor_linearIndependent <;> assumption)
end _root_.GlobalTheory.T
