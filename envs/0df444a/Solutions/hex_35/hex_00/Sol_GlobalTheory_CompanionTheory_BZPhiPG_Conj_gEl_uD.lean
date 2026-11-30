-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZPhiPG.Conj.gEl_uD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:30:35.297608+00:00
-- url     : https://prove2.me/submissions/49545791-2765-480e-b52d-c0912e5f955a

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_eb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentFactorizationCharacterTrivial
import Theorems.hex_dd.hex_e1.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Conj_blockIndex_true
import Theorems.hex_69.hex_8e.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Conj_blockIndex_false
import Theorems.hex_45.hex_f1.Thm_GlobalTheory_CompanionTheory_BZPhiPG_Conj_gEl_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.Conj
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZPhiPG.Conj
theorem _root_.solution (i t : ℕ) (m : Mir k (i + (t + 1))) (d : Fin (t + 1) → k)
    (s : Σ x, Two (Fin (i + 1)) (Fin (t + 1)) x) :
    ((gEl i t m).val.mulVec (uD i t d)) (eGP (i + 1) t s) =
      ∑ y : Fin (t + 1), (m : GL (Fin (i + (t + 1) + 1)) k).val (ePG i (t + 1) s) (ePG i (t + 1) ⟨true, y⟩) * d y := by
  rw [gEl_mulVec, Finset.sum_eq_zero, zero_add]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [blockIndex_true]
    congr 1
    exact Fin.append_right _ _ y
  · intro x _
    rw [blockIndex_false]
    have : uD i t d (Fin.castAdd (t + 1) x) = 0 := Fin.append_left _ _ x
    rw [this, mul_zero]
end GlobalTheory.CompanionTheory.BZPhiPG.Conj
