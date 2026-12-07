-- Prove2me | solution 2 for PI.BlockRatReal.natW_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:53.656904+00:00
-- url     : https://prove2.me/submissions/205972e6-9272-4492-bfa2-79d308b6753e

import Mathlib
import Definitions.hex_26.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_EvenStep
import Definitions.hex_d5.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RationalRealBlocks_AntitoneStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
noncomputable section
open PI PI.BlockRatReal
theorem solution {m : ℕ} (w : Fin (m + 1) → ℤ) : natW w = nuOf w := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
