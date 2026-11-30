-- Prove2me | solution 1 for GlobalTheory.T.eigenspace_frobenius_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:57:17.347474+00:00
-- url     : https://prove2.me/submissions/2c17ad25-03dd-4e6c-a6b9-1e75a1e45dd0

import Mathlib
import Definitions.hex_40.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenspaceFrobeniusTwist
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_05.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenspaceFrobeniusTwistStatement
import Theorems.hex_3b.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Crv_eig_frobenius_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) (O : Type) (ρ : O → Matrix (Fin d) (Fin d) K) (χ : O → K), eig (fun a => Matrix.toLin' ((ρ a).map (· ^ p))) (fun a => χ a ^ p) = frobSub p (eig (fun a => Matrix.toLin' (ρ a)) χ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Crv.eig_frobenius_twist | exact GlobalTheory.CompanionTheory.Ar.Crv.eig_frobenius_twist | (intros; apply GlobalTheory.CompanionTheory.Ar.Crv.eig_frobenius_twist <;> assumption)
end _root_.GlobalTheory.T
