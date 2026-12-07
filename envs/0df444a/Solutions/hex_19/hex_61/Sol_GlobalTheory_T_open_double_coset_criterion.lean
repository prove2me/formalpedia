-- Prove2me | solution 1 for GlobalTheory.T.open_double_coset_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:07.61186+00:00
-- url     : https://prove2.me/submissions/fc61dd85-95a3-4065-abaf-cfe7a1577ee2

import Mathlib
import Definitions.hex_79.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterion
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterionStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_77.hex_4d.Thm_GlobalTheory_CompanionTheory_BZRes_mem_dcos_wGL_iff
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZRes Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {i t : ℕ} (h : (i + 1) + t = i + t + 1), 0 < t → ∀ g : GL (Fin (i + t + 1)) k, g ∈ dcos (parab k (two (stdSum h))) (Mir k (i + t)) (wGL k h) ↔ ∃ a : Fin (i + 1), ((g⁻¹ : GL (Fin (i + t + 1)) k) : Matrix (Fin (i + t + 1)) (Fin (i + t + 1)) k) (Fin.last (i + t)) (stdSum h (Sum.inl a)) ≠ 0 := by
  first | exact @GlobalTheory.CompanionTheory.BZRes.mem_dcos_wGL_iff | exact GlobalTheory.CompanionTheory.BZRes.mem_dcos_wGL_iff | (intros; apply GlobalTheory.CompanionTheory.BZRes.mem_dcos_wGL_iff <;> assumption)
end _root_.GlobalTheory.T
