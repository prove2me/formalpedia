-- Prove2me | solution 1 for P2M_GlobalTheory_PDA_exists_isPreDividedPowers_of_generators__09d9d4be4fd1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:59:44.445148+00:00
-- url     : https://prove2.me/submissions/ec5ef878-cd29-430a-b302-fc7b7d9ee44e

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_94.hex_14.Thm_GlobalTheory_PDA_Gen_L_add
import Theorems.hex_c5.hex_36.Thm_GlobalTheory_PDA_Gen_L_smul
import Theorems.hex_d0.hex_16.Thm_GlobalTheory_PDA_Gen_L_single
import Theorems.hex_42.hex_a2.Thm_GlobalTheory_PDA_Gen_E_add
import Theorems.hex_b7.hex_38.Thm_GlobalTheory_PDA_Gen_E_single
import Theorems.hex_6e.hex_39.Thm_GlobalTheory_PDA_Gen_E_smul
import Theorems.hex_c8.hex_2b.Thm_GlobalTheory_PDA_Gen_mem_span_iff
import Theorems.hex_fa.hex_58.Thm_GlobalTheory_PDA_Gen_E_props
import Theorems.hex_12.hex_79.Thm_GlobalTheory_PDA_Gen_gam_L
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
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA
open Gen
namespace GlobalTheory.PDA
theorem _root_.solution : ∀ (B ι : Type) [CommRing B] (x : ι → B) (g : ι → ℕ → B), (∀ i, g i 0 = 1) →
    (∀ i, g i 1 = x i) → (∀ i n, n ≠ 0 → g i n ∈ Ideal.span (Set.range x)) →
    (∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n)) →
    (∀ c : ι →₀ B, (c.sum fun i a ↦ a * x i) = 0 → (c.prod fun i a ↦ PowerSeries.mk fun n ↦ a ^ n * g i n) = 1) →
    ∃ γ : ℕ → B → B, IsPreDP (Ideal.span (Set.range x)) γ ∧ ∀ i n, γ n (x i) = g i n := by
  intro B ι _ x g h0 h1 hJ hm hE'
  have hE : ∀ c : ι →₀ B, L x c = 0 → E g c = 1 := hE'
  have P := E_props h0 h1 hJ hm
  have G := gam_L h0 hm hE
  refine ⟨gam x g, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n y hy
    unfold gam
    rw [dif_neg fun h ↦ hy (mem_span_iff.2 h)]
  · intro y hy
    obtain ⟨c, rfl⟩ := mem_span_iff.1 hy
    rw [G]; exact (P c).1
  · intro y hy
    obtain ⟨c, rfl⟩ := mem_span_iff.1 hy
    rw [G]; exact (P c).2.1
  · intro n hn y hy
    obtain ⟨c, rfl⟩ := mem_span_iff.1 hy
    rw [G]; exact (P c).2.2.1 n hn
  · intro n y hy z hz
    obtain ⟨c, rfl⟩ := mem_span_iff.1 hy
    obtain ⟨c', rfl⟩ := mem_span_iff.1 hz
    rw [← L_add, G, E_add h0 hm, coeff_mul]
    simp only [G]
  · intro n a y hy
    obtain ⟨c, rfl⟩ := mem_span_iff.1 hy
    rw [← L_smul, G, G, E_smul h0 hm, coeff_rescale]
  · intro m n y hy
    obtain ⟨c, rfl⟩ := mem_span_iff.1 hy
    rw [G, G, G]; exact (P c).2.2.2 m n
  · intro i n
    have hx : x i = L x (Finsupp.single i 1) := by rw [L_single, one_mul]
    rw [hx, G, E_single h0]
    simp [ser]
end GlobalTheory.PDA
