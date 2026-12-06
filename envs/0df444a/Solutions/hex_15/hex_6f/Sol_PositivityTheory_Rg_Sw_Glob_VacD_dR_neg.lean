-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.VacD.dR_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:53:41.715628+00:00
-- url     : https://prove2.me/submissions/5a65293a-bfa0-4e29-853b-3b2b2e341644

import Definitions.hex_bd.hex_38.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GramXDiag
import Definitions.hex_7a.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DRConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacD
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.VacB
variable {n : ℕ}
theorem solution (β : Fin n → ℝ) : -dR β = dR (fun j => -β j) := by
  ext i j
  by_cases h : i = j <;> simp [dR, Matrix.diagonal_apply, h]
