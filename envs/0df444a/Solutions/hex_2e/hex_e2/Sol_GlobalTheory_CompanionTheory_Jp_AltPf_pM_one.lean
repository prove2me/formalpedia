-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.AltPf.pM_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:57:13.763026+00:00
-- url     : https://prove2.me/submissions/d137aee6-846a-4f4c-8b7f-bf9a1dd2098d

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open GlobalTheory.CompanionTheory.Jp.AltPf
variable {n : ℕ}
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Jp.AltPf
theorem _root_.solution : pM (1 : GL (Fin n) R) 1 0 = 1 := by
  apply Units.ext
  simp [pM]
end GlobalTheory.CompanionTheory.Jp.AltPf
