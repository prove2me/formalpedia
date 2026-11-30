-- Prove2me | solution 1 for GlobalTheory.FlagPoly.WallDiv.coef_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:34.176909+00:00
-- url     : https://prove2.me/submissions/f520c46c-588d-4255-97fd-bff47fb81346

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XSubXDvdOfVanishOnOpenHyperplane
import Definitions.hex_57.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishingOnWallsDivisible
import Theorems.hex_f1.hex_8e.Thm_GlobalTheory_FlagPoly_WallDiv_delPol_ne_zero
import Theorems.hex_97.hex_83.Thm_GlobalTheory_FlagPoly_WallDiv_rename_delPol
import Theorems.hex_93.hex_6c.Thm_GlobalTheory_FlagPoly_WallDiv_coeff_linear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.WallDiv
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.WallDiv
theorem _root_.solution {j : ℕ} {c : ι × Fin N → ℝ} (h : AntiL j (delPol ι N * ∑ x, c x • X x))
    (τ : ι) (a b : Fin N) (hb : (b : ℕ) = a + 1) (hj : (b : ℕ) ≠ j) : c (τ, a) = c (τ, b) := by
  have hab : a ≠ b := by intro h; rw [h] at hb; omega
  have h1 := h τ a b hb hj
  rw [map_mul, rename_delPol τ hab, neg_mul, neg_inj, mul_right_inj' delPol_ne_zero] at h1
  have h2 := congrArg (eval (Pi.single (τ, b) 1)) h1
  rw [eval_rename, coeff_linear] at h2
  rw [← h2, ← coeff_linear c (τ, a)]
  congr 2
  funext ⟨t, i⟩
  by_cases h : t = τ
  · subst h
    simp only [swapAt, Function.comp, if_true, Pi.single_apply, Prod.mk.injEq, true_and]
    simp only [Equiv.swap_apply_def]
    grind
  · simp [swapAt, h, Pi.single_apply]
end GlobalTheory.FlagPoly.WallDiv
