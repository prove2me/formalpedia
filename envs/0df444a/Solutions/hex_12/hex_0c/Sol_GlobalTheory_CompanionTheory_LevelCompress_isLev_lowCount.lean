-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevelCompress.isLev_lowCount
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:28:21.601757+00:00
-- url     : https://prove2.me/submissions/bfe58071-f185-4529-a497-3eb2a87691a2

import Mathlib
import Definitions.hex_29.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_IsCoreMod
import Definitions.hex_f9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealCompression
import Theorems.hex_dc.hex_27.Thm_GlobalTheory_CompanionTheory_LevelCompress_lowCount_le_of_le
import Theorems.hex_79.hex_c4.Thm_GlobalTheory_CompanionTheory_LevelCompress_lowCount_lt_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevelCompress
open PositivityTheory.RgBcC.RealD
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LevelCompress
theorem _root_.solution {lam : Fin n → ℤ} {lev : Fin n → ℕ} (h : IsLev lam lev) :
    IsLev lam (lowCount lev) := by
  refine ⟨fun a b hab => lowCount_le_of_le (h.1 hab), fun a b hab => h.2 a b ?_⟩
  rcases lt_trichotomy (lev a) (lev b) with h1 | h1 | h1
  · exact absurd hab (ne_of_lt (lowCount_lt_of_lt h1))
  · exact h1
  · exact absurd hab (ne_of_gt (lowCount_lt_of_lt h1))
end GlobalTheory.CompanionTheory.LevelCompress
