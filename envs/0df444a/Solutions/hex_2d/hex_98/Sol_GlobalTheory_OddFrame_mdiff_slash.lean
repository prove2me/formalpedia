-- Prove2me | solution 1 for GlobalTheory.OddFrame.mdiff_slash
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:26.970885+00:00
-- url     : https://prove2.me/submissions/005ed73c-7187-4aec-be3d-c42130445d4c

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
theorem _root_.solution {f : ℍ → ℂ} (hf : MDiff f) (k : ℤ) (x : SL(2, ℤ)) : MDiff (f ∣[k] x) := by
  rw [ModularForm.SL_slash]
  exact hf.slash k _
end GlobalTheory.OddFrame
