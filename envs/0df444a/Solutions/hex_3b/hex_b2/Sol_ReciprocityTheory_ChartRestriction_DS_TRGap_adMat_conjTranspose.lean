-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.adMat_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:49:57.038627+00:00
-- url     : https://prove2.me/submissions/c92055e5-c661-40e9-9d04-48d53cb32f3c

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) : (adMat ε k)ᴴ = adMat ε kᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, adMat]
  by_cases hx : IsPhys ε x <;> by_cases hy : IsPhys ε y
  · simp [hx, hy, star_mul', mul_comm]
  · have : y ≠ x := fun h => hy (h ▸ hx)
    simp [hx, hy, this]
  · have : x ≠ y := fun h => hx (h ▸ hy)
    simp [hx, hy, this, Ne.symm this]
  · simp only [hx, hy, if_false]
    by_cases h : y = x
    · subst h; simp
    · simp [h, Ne.symm h]
end ReciprocityTheory.ChartRestriction.DS.TRGap
