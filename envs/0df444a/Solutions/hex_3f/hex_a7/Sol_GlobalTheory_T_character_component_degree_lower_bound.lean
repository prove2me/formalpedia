-- Prove2me | solution 1 for GlobalTheory.T.character_component_degree_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:34:24.3629+00:00
-- url     : https://prove2.me/submissions/bdba70b2-b6e2-4b46-b402-e471ec68eb22

import Mathlib
import Definitions.hex_dd.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBound
import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_c0.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterComponentDegreeLowerBoundStatement
import Theorems.hex_86.hex_5d.Thm_GlobalTheory_FockLowDeg_lowerDeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
theorem solution : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k → x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x, f ≠ 0 → P * k + Q * k' ≤ f.totalDegree := by
  first | exact @GlobalTheory.FockLowDeg.lowerDeg | exact GlobalTheory.FockLowDeg.lowerDeg | (intros; apply GlobalTheory.FockLowDeg.lowerDeg <;> assumption)
