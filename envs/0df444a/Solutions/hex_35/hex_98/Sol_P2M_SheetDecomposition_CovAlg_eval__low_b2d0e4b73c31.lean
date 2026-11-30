-- Prove2me | solution 1 for P2M_SheetDecomposition_CovAlg_eval__low_b2d0e4b73c31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:47:12.998018+00:00
-- url     : https://prove2.me/submissions/61570af2-0b92-4d16-ae60-9b45cb037ef2

import Mathlib
import Definitions.hex_c9.hex_60.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition SheetDecomposition.CovAlg
open Polynomial
namespace SheetDecomposition.CovAlg
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] {d : ℕ} (a : Fin d → R) (f : R →+* S) (x : S) :
    eval₂ f x (low a) = ∑ j, f (a j) * x ^ (j : ℕ) := by
  simp [low, eval₂_finset_sum]
end SheetDecomposition.CovAlg
