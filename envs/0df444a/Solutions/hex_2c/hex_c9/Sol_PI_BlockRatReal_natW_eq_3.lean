-- Prove2me | solution 3 for PI.BlockRatReal.natW_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:19:01.201035+00:00
-- url     : https://prove2.me/submissions/f58031a1-347a-4515-9bc5-517199800738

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold natW; try unfold nuOf; first | rfl | omega | ring | norm_num | simp_all | grind)
