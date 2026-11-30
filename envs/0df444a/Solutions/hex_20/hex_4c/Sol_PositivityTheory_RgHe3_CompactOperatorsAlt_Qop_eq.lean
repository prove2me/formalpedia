-- Prove2me | solution 1 for PositivityTheory.RgHe3.CompactOperatorsAlt.Qop_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:12.258012+00:00
-- url     : https://prove2.me/submissions/27c23ab1-100f-4c6e-aa71-907c243a9c16

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK
import Theorems.hex_27.hex_31.Thm_PositivityTheory_RgHe3_CompactOperatorsAlt_sum_adj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace PositivityTheory.RgHe3.CompactOperatorsAlt
theorem _root_.solution (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ M) (μ : Fin n → ℝ) :
    Qop ε E μ = ((2 : ℂ) • casimirK ε E - casimir E) +
      ∑ a, ((E a a - (μ a : ℂ) • (1 : Module.End ℂ M)) * (E a a - (μ a : ℂ) • (1 : Module.End ℂ M)) - E a a * E a a) := by
  rw [← sum_adj]
  simp only [Qop, Lop]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have key : ∀ b, (adjSign ε a b • E b a - (if a = b then (μ a : ℂ) else 0) • (1 : Module.End ℂ M)) *
      (E a b - (if a = b then (μ a : ℂ) else 0) • (1 : Module.End ℂ M)) =
      adjSign ε a b • (E b a * E a b) + if a = b then
        ((E a a - (μ a : ℂ) • (1 : Module.End ℂ M)) * (E a a - (μ a : ℂ) • (1 : Module.End ℂ M)) -
          E a a * E a a) else 0 := by
    intro b
    split_ifs with h
    · subst h
      simp only [adjSign, if_true, one_smul]
      abel
    · simp [smul_mul_assoc]
  simp only [key, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
end PositivityTheory.RgHe3.CompactOperatorsAlt
