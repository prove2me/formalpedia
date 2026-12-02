-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.first_coefficient_le_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:11:28.632661+00:00
-- url     : https://prove2.me/submissions/2fb667dc-05da-4291-b89e-61355d35716f

import Definitions.hex_9a.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_RestWinOfLvl
import Definitions.hex_e2.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_FirstCoefficientLeDiv
import Theorems.hex_2a.hex_02.Thm_Formalism_MainNotions_G_GramWindowAlt_segG_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f8.hex_59.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_p25


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution : (((X.S C0 CE1 CE2).A0 X.p : ℤ) : ℝ) ≤ X.L.a / 25 := by
  unfold SegData.A0
  refine (Int.floor_le _).trans ?_
  have hp25 := p25 hS.hF
  have hp1 : 1 ≤ X.p := X.std.1.prime.one_lt.le
  have hQ : (X.p : ℝ) ≤ ((X.S C0 CE1 CE2).Qj X.p : ℝ) := by
    show (X.p : ℝ) ≤ ((X.p ^ segG X.L.TT X.j : ℕ) : ℝ)
    have : X.p ^ 1 ≤ X.p ^ segG X.L.TT X.j := Nat.pow_le_pow_right hp1 (segG_pos _ _)
    rw [pow_one] at this
    exact_mod_cast this
  have hQ25 : (25 : ℝ) ≤ ((X.S C0 CE1 CE2).Qj X.p : ℝ) := hp25.trans hQ
  have ha0 : (0 : ℝ) ≤ X.L.a := Nat.cast_nonneg _
  have hE := hS.E0
  have ha : (((X.S C0 CE1 CE2).a : ℕ) : ℝ) = X.L.a := rfl
  rw [ha, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith
end Formalism.MainNotions.G.GramWindowAlt
