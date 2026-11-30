-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Dbl.hodgeTateLatticePoint_finrank_tateModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:48.939287+00:00
-- url     : https://prove2.me/submissions/3ce040cd-d236-4b04-8f22-de1732b58141

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_73.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicDoubleCosetOfEqualCorank
import Theorems.hex_5e.hex_68.Thm_GlobalTheory_CompanionTheory_Jp_Dbl_phi_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp Module
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Dbl
variable {k : Type} [Field k]
variable {V : Type} [AddCommGroup V] [Module k V]
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Dbl
theorem _root_.solution (g : GL (Ix n) k) : finrank k (LinearMap.range (phi g)) = n := by
  rw [LinearMap.finrank_range_of_inj (phi_inj g)]; simp
end GlobalTheory.CompanionTheory.Jp.Dbl
