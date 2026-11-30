-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_IwUnit_antiJ_ne__c84d7bee60ab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:46.744196+00:00
-- url     : https://prove2.me/submissions/87e5209b-6aed-4c01-96ac-702fe0443e02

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
theorem _root_.solution {j k : Fin n} (h : k ≠ Fin.rev j) : antiJ L n k j = 0 :=
  if_neg fun e => h (Fin.ext (by have := j.2; rw [Fin.val_rev]; omega))
end GlobalTheory.CompanionTheory.IwUnit
