-- Prove2me | solution 1 for GlobalTheory.LeviCut.GridScalarProof.proj_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:14.745484+00:00
-- url     : https://prove2.me/submissions/a051ce34-3e29-48c8-9c38-54122a48a380

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_LeviCut_GridScalarProof_pow_mem_of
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
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℚ M] {S : Submodule ℚ M} {P Q : Module.End ℚ M}
    (hP : ∀ U ∈ S, P U ∈ S) (hQ : ∀ U ∈ S, Q U ∈ S) (K j : ℕ) : ∀ U ∈ S, proj K j P Q U ∈ S := by
  intro U hU
  simp only [proj, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (pow_mem_of hQ k _ (pow_mem_of hP k U hU))
end GlobalTheory.LeviCut.GridScalarProof
