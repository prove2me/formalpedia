-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.sb_normSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:12:39.777485+00:00
-- url     : https://prove2.me/submissions/c50ab61d-ca43-4905-bce8-382192adac8b

import Definitions.hex_33.hex_86.Def_ReciprocityTheory_SemistableReduction_ShareBallB
import Definitions.hex_bb.hex_ab.Def_ReciprocityTheory_SemistableReduction_ShareBallC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix Module
open scoped ComplexOrder
theorem solution {r : ℕ} (v : Fin r → ℂ) : 0 ≤ normSq v := by 
  first | positivity | exact abs_nonneg _ | exact norm_nonneg _ | exact sq_nonneg _ | exact Real.sqrt_nonneg _ | exact Finset.sum_nonneg (fun _ _ => by positivity) | exact tsum_nonneg (fun _ => by positivity)
