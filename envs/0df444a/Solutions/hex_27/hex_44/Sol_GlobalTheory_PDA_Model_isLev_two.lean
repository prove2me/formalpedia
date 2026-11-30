-- Prove2me | solution 1 for GlobalTheory.PDA.Model.isLev_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:16:16.766372+00:00
-- url     : https://prove2.me/submissions/678b0da3-9d2a-47e5-b7b0-0da2551b9e9d

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_a8.hex_ac.Def_Development_WeilBound_LevelCriteria_IsLevOneIff
import Theorems.hex_1d.hex_2c.Thm_GlobalTheory_PDA_Model_fil_one
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers Polynomial TensorProduct
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Model
variable {B : Type} [CommRing B] {J : Ideal B}
namespace GlobalTheory.PDA.Model
theorem _root_.solution [DecidablePred (fun x ↦ x ∈ J)] (h2 : J ^ 2 = 0) :
    IsLev (OfSquareZero.dividedPowers h2) 2 := by
  set δ := OfSquareZero.dividedPowers h2 with hδ
  refine le_bot_iff.1 (Ideal.span_le.2 ?_)
  rintro _ ⟨l, hl, hs, rfl⟩
  induction l with
  | nil => simp at hs
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, SetLike.mem_coe, Ideal.mem_bot, List.sum_cons] at hs ih ⊢
    have hl' : ∀ q ∈ l, q.2 ∈ J := fun q hq ↦ hl q (by simp [hq])
    have hp : p.2 ∈ J := hl p (by simp)
    rcases Nat.lt_trichotomy p.1 1 with h | h | h
    · rw [ih hl' (by omega), mul_zero]
    · have hm : (l.map fun p ↦ δ.dpow p.1 p.2).prod ∈ J :=
        (fil_one δ).le (Ideal.subset_span ⟨l, hl', by omega, rfl⟩)
      have := Ideal.mul_mem_mul (δ.dpow_mem (n := p.1) (by omega) hp) hm
      rw [← pow_two, h2] at this
      simpa using this
    · have : δ.dpow p.1 p.2 = 0 := OfSquareZero.dpow_of_two_le h2 h p.2
      rw [this, zero_mul]
end GlobalTheory.PDA.Model
