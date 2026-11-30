-- Prove2me | solution 1 for GlobalTheory.Cris.ExpBij.exists_widePullback_of_iteratedLine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:11:26.257358+00:00
-- url     : https://prove2.me/submissions/68d67b21-0c8e-4666-bf2e-b77ef3ab11a9

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_Cris_ExpBij_mul_mem_dpFil
import Theorems.hex_16.hex_97.Thm_GlobalTheory_Cris_ExpBij_pow_mem_dpFil
import Theorems.hex_ee.hex_23.Thm_GlobalTheory_Cris_ExpBij_dpow_mem_dpFil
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
open DividedPowers GlobalTheory.Cris
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.ExpBij
variable {B : Type} [CommRing B] {J : Ideal B}
variable (δ : DividedPowers J)
namespace GlobalTheory.Cris.ExpBij
theorem _root_.solution (l : List (ℕ × B)) (hl : ∀ p ∈ l, p.2 ∈ J) (h1 : 1 ≤ (l.map Prod.fst).sum) :
    (l.map fun p ↦ δ.dpow p.1 p.2).prod ∈ J ∧
      ∀ n, δ.dpow n (l.map fun p ↦ δ.dpow p.1 p.2).prod ∈ dpFil δ (n * (l.map Prod.fst).sum) := by
  induction l with
  | nil => simp at h1
  | cons p l ih =>
    have hp : p.2 ∈ J := hl p (by simp)
    have hl' : ∀ q ∈ l, q.2 ∈ J := fun q hq ↦ hl q (by simp [hq])
    simp only [List.map_cons, List.sum_cons, List.prod_cons] at h1 ⊢
    by_cases h0 : p.1 = 0
    · rw [h0, δ.dpow_zero hp, one_mul, zero_add]
      exact ih hl' (by omega)
    · have hm := δ.dpow_mem h0 hp
      refine ⟨J.mul_mem_right _ hm, fun n ↦ ?_⟩
      rw [δ.dpow_mul_right hm, δ.dpow_comp h0 hp, mul_add]
      exact mul_mem_dpFil δ (Ideal.mul_mem_left _ _ (dpow_mem_dpFil δ hp _))
        (pow_mem_dpFil δ (Ideal.subset_span ⟨l, hl', le_rfl, rfl⟩) n)
end GlobalTheory.Cris.ExpBij
