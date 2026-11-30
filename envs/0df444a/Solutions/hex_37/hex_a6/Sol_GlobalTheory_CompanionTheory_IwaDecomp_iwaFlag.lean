-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwaDecomp.iwaFlag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:42:50.275824+00:00
-- url     : https://prove2.me/submissions/4085d538-c746-4636-a097-72d7467f34f9

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
import Theorems.hex_41.hex_44.Thm_GlobalTheory_CompanionTheory_IwaDecomp_exists_eq_mul_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module PositivityTheory.Rg.BcB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDecomp
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwaDecomp
theorem _root_.solution : PositivityTheory.Rg.BcB.D4.IwaFlag := fun _ W₁ W₂ h g => by
  obtain ⟨q, k, e, hk, h₁, h₂⟩ := exists_eq_mul_unitary W₁ W₂ h g
  exact ⟨q, ⟨h₁, h₂⟩, k, hk, e⟩
end GlobalTheory.CompanionTheory.IwaDecomp
