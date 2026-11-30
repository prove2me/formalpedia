-- Prove2me | solution 1 for GlobalTheory.KZ.FinLev.rel_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:47:53.044241+00:00
-- url     : https://prove2.me/submissions/7d4953d7-f3a1-43f2-a054-043985284b9c

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_c2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMeromorphicRootOfMemModularFunctionTowerUnStatement
import Definitions.hex_8e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneCodiscreteGermIdentityAndUnitsStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_46.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusUpperHalfPlanePropertiesStatement
import Definitions.hex_8e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerUnitsFiniteModPowersAtLevel
import Theorems.hex_27.hex_3b.Thm_GlobalTheory_KZ_FinLev_mob_mem
import Theorems.hex_98.hex_89.Thm_GlobalTheory_KZ_FinLev_mob_mul
import Theorems.hex_24.hex_12.Thm_GlobalTheory_KZ_FinLev_diff_comp
import Theorems.hex_5c.hex_7c.Thm_GlobalTheory_KZ_FinLev_eqOn_of_eventually
import Theorems.hex_61.hex_6e.Thm_GlobalTheory_KZ_FinLev_eventually_ne_zero
import Theorems.hex_24.hex_41.Thm_GlobalTheory_KZ_FinLev_comp_ne_zero
import Theorems.hex_f7.hex_1f.Thm_GlobalTheory_FNMob_mob_mem
import Theorems.hex_7e.hex_1c.Thm_GlobalTheory_FNMob_mob_mul
import Theorems.hex_fa.hex_81.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_const_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Matrix GlobalTheory.KZ Filter Topology
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FinLev
namespace GlobalTheory.KZ.FinLev
theorem _root_.solution {a b : ℂ → ℂ} (ha : DifferentiableOn ℂ a Hs) (hb : DifferentiableOn ℂ b Hs) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ Hs) (hz₂ : z₂ ∈ Hs) (h₁ : a z₁ ≠ 0) (h₂ : b z₂ ≠ 0) {γ δ : SL(2, ℤ)} {ζ η : ℂ}
    (hγ : RootRel a b γ ζ) (hδ : RootRel a b δ η) : RootRel a b (γ * δ) (ζ * η) := by
  obtain ⟨w₁, hw₁, e₁⟩ := comp_ne_zero hz₁ h₁ δ
  obtain ⟨w₂, hw₂, e₂⟩ := comp_ne_zero hz₂ h₂ δ
  have hev := (eventually_ne_zero (diff_comp ha δ) hw₁ e₁).and (eventually_ne_zero (diff_comp hb δ) hw₂ e₂)
  have hs : ∀ᶠ z in codiscreteWithin Hs, z ∈ Hs := Filter.self_mem_codiscreteWithin Hs
  refine eqOn_of_eventually ((diff_comp ha (γ * δ)).mul hb)
    ((ha.mul (diff_comp hb (γ * δ))).const_mul (ζ * η)) ?_
  filter_upwards [hev, hs] with z hn hz
  obtain ⟨n1, n2⟩ := hn
  have e1 := hγ _ (mob_mem δ hz)
  have e2 := hδ z hz
  show a (mob (ofSL (γ * δ)) z) * b z = ζ * η * (a z * b (mob (ofSL (γ * δ)) z))
  rw [mob_mul γ δ hz]
  apply mul_right_cancel₀ (mul_ne_zero n1 n2)
  linear_combination (a (mob (ofSL δ) z) * b z) * e1 +
    (ζ * a (mob (ofSL δ) z) * b (mob (ofSL γ) (mob (ofSL δ) z))) * e2
end GlobalTheory.KZ.FinLev
