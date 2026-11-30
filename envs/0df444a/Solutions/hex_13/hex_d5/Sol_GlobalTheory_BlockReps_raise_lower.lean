-- Prove2me | solution 1 for GlobalTheory.BlockReps.raise_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:36:24.374633+00:00
-- url     : https://prove2.me/submissions/1e25ca4a-2d09-4be3-ab5c-5c55e38210f5

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_BlockReps_Eab_mul
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_TensorHW_isKC_Eab
import Theorems.hex_00.hex_08.Thm_GlobalTheory_TensorHW_lie_apply
import Theorems.hex_53.hex_73.Thm_GlobalTheory_TensorHW_mem_wt
import Theorems.hex_71.hex_9d.Thm_GlobalTheory_TensorHW_same_of_pos
import Theorems.hex_34.hex_0f.Thm_P2M_GlobalTheory_TensorHW_same_of_pos__e566b5a37044


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
namespace GlobalTheory.BlockReps
theorem _root_.solution (hL : IsKLieAct act) {a b : Ix p q} (hab : posC a b) {κ : Ix p q → ℚ} {y : V}
    (hy : y ∈ wtSub act κ) :
    act (Eab a b) (act (Eab b a) y) =
      act (Eab b a) (act (Eab a b) y) + (((κ a : ℚ) : ℂ) - ((κ b : ℚ) : ℂ)) • y := by
  rw [lie_apply hL (isKC_Eab (same_of_pos hab)) (isKC_Eab (same_of_pos' hab)), Eab_mul, Eab_mul,
    if_pos rfl, if_pos rfl, map_sub, LinearMap.sub_apply, mem_wt.1 hy, mem_wt.1 hy, sub_smul]
end GlobalTheory.BlockReps
