-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.BidetPairing.kap_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:24:13.408875+00:00
-- url     : https://prove2.me/submissions/f4854f64-4584-4d79-8969-bb9616ec8300

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {n : ℕ} {μ : Fin n → ℕ}
namespace Formalism.L2.PairingIndexBounds.Ent.BidetPairing
theorem _root_.solution (hμ : Antitone μ) (c : ℕ) : Antitone fun t : Fin n => c - μ t.rev := by
  intro a b hab
  have h1 : b.rev ≤ a.rev := Fin.rev_le_rev.2 hab
  have h2 := hμ h1
  show c - μ b.rev ≤ c - μ a.rev
  omega
end Formalism.L2.PairingIndexBounds.Ent.BidetPairing
