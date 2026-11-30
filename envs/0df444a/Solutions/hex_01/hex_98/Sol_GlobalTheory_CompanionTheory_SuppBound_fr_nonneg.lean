-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppBound.fr_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:01:12.12319+00:00
-- url     : https://prove2.me/submissions/1fb15dba-bf58-4654-b573-a417513f186d

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SuppBound
theorem _root_.solution (N : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ fr N := by
  unfold fr
  positivity
end GlobalTheory.CompanionTheory.SuppBound
