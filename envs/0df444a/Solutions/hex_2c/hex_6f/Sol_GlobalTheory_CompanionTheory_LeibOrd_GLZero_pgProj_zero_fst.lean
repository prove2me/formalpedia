-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibOrd.GLZero.pgProj_zero_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:04.711556+00:00
-- url     : https://prove2.me/submissions/f0a3ee0c-a7e3-4c20-a552-37baae2f1f6a

import Mathlib
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_ee.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPreservesIsomorphism
import Definitions.hex_e9.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiProductLeftRankZero
import Theorems.hex_ba.hex_0b.Thm_GlobalTheory_CompanionTheory_LeibOrd_GLZero_ePG_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.CompanionTheory.LeibOrd.GLZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LeibOrd.GLZero
theorem _root_.solution (i : ℕ) (h : HPG k i 0) : (pgProj k i 0 h).1 = (h : Mir k (i + 0)) := by
  apply Subtype.ext
  apply Units.ext
  ext a b
  show ((leviProj k (ePG i 0) (hpgIncl k i 0 h) false : GL (Fin (i + 1)) k) : Matrix _ _ k) a b = _
  rw [leviProj_apply]
  show (((h : Mir k (i + 0)) : GL (Fin (i + 0 + 1)) k) : Matrix _ _ k) (ePG i 0 ⟨false, a⟩) (ePG i 0 ⟨false, b⟩) = _
  rw [ePG_zero, ePG_zero]
end GlobalTheory.CompanionTheory.LeibOrd.GLZero
