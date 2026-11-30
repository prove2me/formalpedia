-- Prove2me | solution 1 for GlobalTheory.T.skew_family_inner_re_eq_strictLower_add_diagIm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:04:28.769283+00:00
-- url     : https://prove2.me/submissions/2eee15ff-40c5-4e40-a53b-ab30460db0e8

import Mathlib
import Definitions.hex_fb.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyInnerReEqStrictLowerAddDiagIm
import Mathlib
import Definitions.hex_68.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyInnerReEqStrictLowerAddDiagImStatement
import Theorems.hex_6d.hex_a7.Thm_GlobalTheory_skew_family_inner_re_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {r : ℕ} (s : Fin r → ℝ), (∀ a, s a * s a = 1) → ∀ (Y Y' : ι × Fin r × Fin r → ℂ), (∀ τ a b, Y (τ, b, a) = -((s a * s b : ℝ) : ℂ) * conj (Y (τ, a, b))) → (∀ τ a b, Y' (τ, b, a) = -((s a * s b : ℝ) : ℂ) * conj (Y' (τ, a, b))) → ∑ p, (conj (Y p) * Y' p).re = 2 * ∑ q : ι × {p : Fin r × Fin r // p.2 < p.1}, (conj (Y (q.1, q.2.1.1, q.2.1.2)) * Y' (q.1, q.2.1.1, q.2.1.2)).re + ∑ τ, ∑ a, (Y (τ, a, a)).im * (Y' (τ, a, a)).im := by
  first | exact @GlobalTheory.skew_family_inner_re_split | exact GlobalTheory.skew_family_inner_re_split | (intros; apply GlobalTheory.skew_family_inner_re_split <;> assumption)
end _root_.GlobalTheory.T
