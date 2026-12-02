-- Prove2me | solution 1 for GlobalTheory.T.level_character_no_blocks_pth_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T13:16:40.891889+00:00
-- url     : https://prove2.me/submissions/45d8caec-fc12-4c36-8cbe-7ac73b64ae07

import Mathlib
import Definitions.hex_70.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelCharacterNoBlocksPthRootOfUnity
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_39.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelCharacterNoBlocksPthRootOfUnityStatement
import Theorems.hex_4e.hex_60.Thm_GlobalTheory_lamJ_zero_blocks_mem_range_and_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k K : Type) [Field k] [Field K] (s : K →+* ℂ) (p : ℕ), p.Prime → (p : k) = 0 → (∃ ζ : K, IsPrimitiveRoot ζ p) → ∀ (n : ℕ) (ψ : AddChar k ℂ) (χ : ℕ → MulChar k ℂ) (a t skip : ℕ) (M : Matrix (Fin n) (Fin n) k), (∃ r : K, s r = lamJ ψ χ a t 0 skip M) ∧ lamJ ψ χ a t 0 skip M ^ p = 1 := by
  first | exact @GlobalTheory.lamJ_zero_blocks_mem_range_and_pow_eq_one | exact GlobalTheory.lamJ_zero_blocks_mem_range_and_pow_eq_one | (intros; apply GlobalTheory.lamJ_zero_blocks_mem_range_and_pow_eq_one <;> assumption)
end _root_.GlobalTheory.T
