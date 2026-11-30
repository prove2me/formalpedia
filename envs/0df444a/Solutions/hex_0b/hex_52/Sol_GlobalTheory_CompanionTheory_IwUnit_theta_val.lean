-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.theta_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:29:52.441252+00:00
-- url     : https://prove2.me/submissions/115948fb-c37b-4786-9059-fc480a52f758

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] {n : ℕ}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution (σ : L →+* L) (g : GL (Fin n) L) :
    ((theta σ g : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) =
      tau σ ((g⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) := rfl
end GlobalTheory.CompanionTheory.IwUnit
