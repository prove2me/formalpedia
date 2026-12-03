-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_pow_smul_mem_of_forall_exists__299681cd4d40
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:22:08.209231+00:00
-- url     : https://prove2.me/submissions/52c5dd68-7624-4388-a9f6-54c55335c180

import Mathlib
import Definitions.hex_27.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfForallExists
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_29.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSmulMemOfForallExistsStatement
import Theorems.hex_8b.hex_a0.Thm_GlobalTheory_Submodule_exists_pow_smul_mem_of_forall_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) [CommRing S] (I : Ideal S) (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M] (N : Submodule S M), (∀ y : M, ∃ k : ℕ, ∀ a ∈ I ^ k, a • y ∈ N) → ∃ k : ℕ, ∀ a ∈ I ^ k, ∀ y : M, a • y ∈ N := by
  first | exact @GlobalTheory.Submodule.exists_pow_smul_mem_of_forall_exists | exact GlobalTheory.Submodule.exists_pow_smul_mem_of_forall_exists | (intros; apply GlobalTheory.Submodule.exists_pow_smul_mem_of_forall_exists <;> assumption)
end _root_.GlobalTheory.T
