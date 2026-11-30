-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.eig_frobenius_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:31.555807+00:00
-- url     : https://prove2.me/submissions/a309bf95-9b80-4100-9ac3-436fccce1f9a

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_92.hex_58.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EigFrob
import Definitions.hex_40.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenspaceFrobeniusTwist
import Theorems.hex_30.hex_d1.Thm_PositivityTheory_HtPt_Ci_eig_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
namespace GlobalTheory.CompanionTheory.Ar.Crv
theorem _root_.solution : ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (d : ℕ) (O : Type) (ρ : O → Matrix (Fin d) (Fin d) K) (χ : O → K), eig (fun a => Matrix.toLin' ((ρ a).map (· ^ p))) (fun a => χ a ^ p) = frobSub p (eig (fun a => Matrix.toLin' (ρ a)) χ) :=
  PositivityTheory.HtPt.Ci.eig_frob
end GlobalTheory.CompanionTheory.Ar.Crv
