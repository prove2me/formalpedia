-- Prove2me | solution 1 for GlobalTheory.T.real_independent_skew_matrices
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:40:14.457921+00:00
-- url     : https://prove2.me/submissions/e7106eb1-7941-42d5-94d0-b64e022bdec4

import Mathlib
import Definitions.hex_e6.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatrices
import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_linearIndependent_of_skew_of_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ} (G : Matrix (Fin r) (Fin r) E), G.det ≠ 0 → ∀ e : Fin n → Matrix (Fin r) (Fin r) E, (∀ i, (e i)ᵀ * G + G * (e i).map cc = 0) → LinearIndependent (maximalRealSubfield E) e → LinearIndependent E e := by
  first | exact @GlobalTheory.linearIndependent_of_skew_of_real | exact GlobalTheory.linearIndependent_of_skew_of_real | (intros; apply GlobalTheory.linearIndependent_of_skew_of_real <;> assumption)
end _root_.GlobalTheory.T
