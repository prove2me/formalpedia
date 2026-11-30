-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.good_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:12:07.736299+00:00
-- url     : https://prove2.me/submissions/7b9f6d5f-983d-4c52-b5d2-f51349c836ea

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_9c.hex_96.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleDev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open DirectSum
variable {k : ℕ}
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (X : HidaSetting k) (F : X.Mod) {N₀ N' : Submodule X.R F.M} (h : Good X F N₀)
    (hle : N₀ ≤ N') (hN' : F.IsHomSub N') {𝔮' : Ideal X.R} {d' : Deg k} (h1 : 𝔮'.IsPrime)
    (h2 : 𝔮'.IsHomogeneous X.𝒜) (h3 : F.Ann ≤ 𝔮')
    (h4 : Nonempty (SES (F.sub N₀) (F.sub N') (((GMod.self X.𝒜).quo 𝔮').shift d'))) :
    Good X F N' := by
  obtain ⟨t, N, 𝔮, d, hN0, rfl, hhom, hmono, hstep⟩ := h
  refine ⟨t + 1, fun i => if i ≤ t then N i else N', Function.update 𝔮 t 𝔮',
    Function.update d t d', ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Nat.zero_le, if_true]
    exact hN0
  · simp
  · intro i
    by_cases hi : i ≤ t
    · simp only [if_pos hi]; exact hhom i
    · simp only [if_neg hi]; exact hN'
  · intro i
    by_cases hi : i + 1 ≤ t
    · simp only [if_pos hi, if_pos (Nat.le_of_succ_le hi)]; exact hmono i
    · by_cases hi' : i ≤ t
      · have hit : i = t := by omega
        subst hit
        simp only [if_neg hi, if_pos hi']; exact hle
      · simp only [if_neg hi, if_neg hi']; exact le_rfl
  · intro i hi
    by_cases hit : i = t
    · subst hit
      simp only [le_refl, if_true, Nat.succ_le_iff, lt_irrefl, if_false, Function.update_self]
      exact ⟨h1, h2, h3, h4⟩
    · have hlt : i < t := by omega
      simp only [if_pos hlt.le, if_pos (Nat.succ_le_of_lt hlt), Function.update_of_ne hit]
      exact hstep i hlt
end Formalism.MainNotions.V.Pf.V2.Calc
