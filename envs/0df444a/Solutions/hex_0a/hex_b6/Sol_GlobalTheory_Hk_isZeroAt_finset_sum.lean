-- Prove2me | solution 1 for GlobalTheory.Hk.isZeroAt_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:41:20.521913+00:00
-- url     : https://prove2.me/submissions/f525c87a-11f4-4505-9ec0-664f83920e5c

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_09.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspFormGamma1InterGamma0SlashRatIsZeroAtStatement
import Definitions.hex_f6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableHeckeOperatorsExplicitStatement
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitSlashInvariantGamma1InterGStatement
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitEqSumSlashStatement
import Definitions.hex_d3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsZeroAtFinsetSum
import Theorems.hex_37.hex_06.Thm_GlobalTheory_Hk_isZeroAt_zero_fun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.Hk
namespace GlobalTheory.Hk
theorem _root_.solution {ι : Type*} (s : Finset ι) (c : OnePoint ℝ) (k : ℤ) (F : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, c.IsZeroAt (F i) k) : c.IsZeroAt (∑ i ∈ s, F i) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isZeroAt_zero_fun c k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end GlobalTheory.Hk
