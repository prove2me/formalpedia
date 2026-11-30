-- Prove2me | solution 1 for GlobalTheory.T.mirabolic_extension_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:18:09.252492+00:00
-- url     : https://prove2.me/submissions/c7a5b62a-eaa7-4ce9-83ae-2f57228eab6e

import Mathlib
import Definitions.hex_00.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExact
import Definitions.hex_7a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonOfGiso
import Definitions.hex_b3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicExtensionExactStatement
import Theorems.hex_5e.hex_04.Thm_GlobalTheory_CompanionTheory_LeibOrd_ses_of_mext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (A B C : MRep k n), MExt A B C → Ses A.ρ B.ρ C.ρ := by
  first | exact @GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext | exact GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext | (intros; apply GlobalTheory.CompanionTheory.LeibOrd.ses_of_mext <;> assumption)
end _root_.GlobalTheory.T
