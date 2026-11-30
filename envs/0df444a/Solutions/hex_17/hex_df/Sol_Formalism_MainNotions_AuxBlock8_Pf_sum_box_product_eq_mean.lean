-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.sum_box_product_eq_mean
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:25:36.50894+00:00
-- url     : https://prove2.me/submissions/5cb5ee7c-e753-4dc0-810f-a67e93cf0d54

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Mathlib.NumberTheory.Harmonic.Bounds
import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Theorems.hex_63.hex_7e.Thm_Formalism_MainNotions_AuxBlock8_Pf_box_marg
import Theorems.hex_ff.hex_40.Thm_Formalism_MainNotions_AuxBlock8_Pf_boxLoc_nonempty
import Theorems.hex_eb.hex_1a.Thm_Formalism_MainNotions_AuxBlock8_Pf_winA_nonempty
import Theorems.hex_26.hex_94.Thm_Formalism_MainNotions_AuxBlock8_Pf_winB_nonempty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (K : Consts) (Cm : ℝ) (N : NumMean D L K Cm) (p : ℕ) (t0 : HH D)
    (F : (Fin (addOrderOf (hP D p)) → ℤ) → (Fin (addOrderOf (hP D p)) → ℤ) → ℝ) :
    ∑ a ∈ box D (winA D L.sc), ∑ b ∈ box D (winB D K L.sc), F (wPos D p t0 a) (wPos D p t0 b) =
      ((box D (winA D L.sc)).card : ℝ) * ((box D (winB D K L.sc)).card : ℝ) *
        meanLoc D K L.sc _ (topsPos D p t0) F := by
  obtain ⟨cA, hA, hcA⟩ := box_marg (D := D) p t0 (winA D L.sc)
  obtain ⟨cB, hB, hcB⟩ := box_marg (D := D) p t0 (winB D K L.sc)
  have hLA : ((boxLoc _ (topsPos D p t0) (winA D L.sc)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (boxLoc_nonempty _ _ _ (winA_nonempty K Cm N)))
  have hLB : ((boxLoc _ (topsPos D p t0) (winB D K L.sc)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (boxLoc_nonempty _ _ _ (winB_nonempty K Cm N)))
  have e1 : ∀ a, ∑ b ∈ box D (winB D K L.sc), F (wPos D p t0 a) (wPos D p t0 b) =
      cB * ∑ b' ∈ boxLoc _ (topsPos D p t0) (winB D K L.sc), F (wPos D p t0 a) b' :=
    fun a => hB (fun b' => F (wPos D p t0 a) b')
  have e2 : ∀ b', ∑ a ∈ box D (winA D L.sc), F (wPos D p t0 a) b' =
      cA * ∑ a' ∈ boxLoc _ (topsPos D p t0) (winA D L.sc), F a' b' :=
    fun b' => hA (fun a' => F a' b')
  simp_rw [e1]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [e2]
  rw [← Finset.mul_sum, Finset.sum_comm, hcA, hcB]
  unfold meanLoc
  field_simp
end Formalism.MainNotions.AuxBlock8.Pf
