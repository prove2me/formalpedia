-- Prove2me | solution 2 for PositivityTheory.RgHe.Dec.shL_down_m
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:40.283987+00:00
-- url     : https://prove2.me/submissions/c544a21c-6281-466c-8acd-13c3bbb02ecc

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
theorem solution (lam : Fin (n + 1) → ℝ) (b : Fin (n + 1) ⊕ Fin n → ℕ) (j : Fin n) :
    shL lam (Function.update b (Sum.inr j) (b (Sum.inr j) - 1)) = shL lam b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
