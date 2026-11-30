-- Prove2me | solution 1 for GlobalTheory.PDA.fil_one_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:19:22.907024+00:00
-- url     : https://prove2.me/submissions/e89aad42-cf08-4ae5-9fa1-a5956021bd80

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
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


section
set_option autoImplicit false
noncomputable section
open DividedPowers
namespace GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
set_option autoImplicit false in
open DividedPowers in
variable {B : Type} [CommRing B] {J : Ideal B} in
attribute [instance] _root_.GlobalTheory.PDA.PDPoly.ring
  _root_.GlobalTheory.PDA.PDPoly.alg in
private lemma prod_dpow_mem_of_one_le_sum (δ : DividedPowers J) :
    ∀ l : List (ℕ × B), (∀ p ∈ l, p.2 ∈ J) → 1 ≤ (l.map Prod.fst).sum →
      (l.map fun p ↦ δ.dpow p.1 p.2).prod ∈ J
  | [], _, h => by simp at h
  | p :: l, hl, h => by
    rw [List.map_cons, List.prod_cons]
    by_cases hp : p.1 = 0
    · refine J.mul_mem_left _ (prod_dpow_mem_of_one_le_sum δ l
        (fun q hq => hl q (List.mem_cons_of_mem _ hq)) ?_)
      simpa [hp] using h
    · exact J.mul_mem_right _ (δ.dpow_mem hp (hl p (by simp)))
section Inhabitants
open Polynomial TensorProduct
end Inhabitants
end GlobalTheory.PDA
end
end

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] _root_.GlobalTheory.PDA.PDPoly.ring
  _root_.GlobalTheory.PDA.PDPoly.alg
namespace GlobalTheory.PDA
namespace _root_.GlobalTheory.PDA
theorem _root_.solution (δ : DividedPowers J) :
    _root_.GlobalTheory.PDA.fil δ 1 = J := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨l, hl, hN, rfl⟩
    exact prod_dpow_mem_of_one_le_sum δ l hl hN
  · intro x hx
    exact Ideal.subset_span ⟨[(1, x)], by simpa using hx, by simp, by simp [δ.dpow_one hx]⟩
end _root_.GlobalTheory.PDA
end GlobalTheory.PDA
