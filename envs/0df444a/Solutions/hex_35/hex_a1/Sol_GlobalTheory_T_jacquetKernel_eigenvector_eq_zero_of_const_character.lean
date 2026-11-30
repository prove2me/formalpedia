-- Prove2me | solution 1 for GlobalTheory.T.jacquetKernel_eigenvector_eq_zero_of_const_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:43:25.423526+00:00
-- url     : https://prove2.me/submissions/27a29d1c-0ae7-403e-8f07-909197a640d8

import Mathlib
import Definitions.hex_ec.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetKernelEigenvectorEqZeroOfConstCharacter
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_7a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JacquetKernelEigenvectorEqZeroOfConstCharacterStatement
import Theorems.hex_d5.hex_82.Thm_GlobalTheory_PsType_eq_zero_of_isEig_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (χ : kˣ →* ℂˣ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin n) k) V), IsSmooth π → IsSmoothChar χ → ∀ v ∈ twKer π (unipB k (Fin n)) 1, IsEig π (grp fun _ => χ) (theta fun _ => χ) v → v = 0 := by
  first | exact @GlobalTheory.PsType.eq_zero_of_isEig_const | exact GlobalTheory.PsType.eq_zero_of_isEig_const | (intros; apply GlobalTheory.PsType.eq_zero_of_isEig_const <;> assumption)
end _root_.GlobalTheory.T
