-- Prove2me | solution 1 for GlobalTheory.KZ.LevelOneFrac.germ_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:58:51.313451+00:00
-- url     : https://prove2.me/submissions/0b5161ec-7501-4dfd-914d-7f7d6517bc71

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_18.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlTwoInvariantHolomorphicMemAdjoinJInvariantStatement
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerMemAdjoinJOfSlTwoIntInvariant
import Theorems.hex_e1.hex_69.Thm_P2M_GlobalTheory_KZ_LevelOneFrac_isOpen_Hs__9e8bfd66f340
import Theorems.hex_87.hex_3b.Thm_P2M_GlobalTheory_KZ_LevelOneFrac_isConnected_Hs__1f38412f236c
import Theorems.hex_35.hex_d2.Thm_GlobalTheory_KZ_LevelOneFrac_exists_differentiableOn
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.LevelOneFrac
open Filter Topology Polynomial
namespace GlobalTheory.KZ.LevelOneFrac
theorem _root_.solution (G : Mero) (a b : ℂ → ℂ) (ha : DifferentiableOn ℂ a Hs) (hb : DifferentiableOn ℂ b Hs)
    (hb0 : (b : Mero) ≠ 0) (hab : G * (b : Mero) = (a : Mero)) (p : Mero[X]) (hp : p.Monic)
    (hc : ∀ i, ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ p.coeff i = (φ : Mero)) (he : p.eval G = 0) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ Hs ∧ G = (φ : Mero) := by
  have hA : AnalyticOnNhd ℂ a Hs := ha.analyticOnNhd isOpen_Hs'
  have hB : AnalyticOnNhd ℂ b Hs := hb.analyticOnNhd isOpen_Hs'
  have hx : ∃ x ∈ Hs, b x ≠ 0 := by
    by_contra h
    push Not at h
    apply hb0
    rw [← Filter.Germ.coe_zero]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [Filter.self_mem_codiscreteWithin Hs] with z hz using h z hz
  obtain ⟨x, hxH, hx0⟩ := hx
  have hne : b ⁻¹' {0}ᶜ ∈ codiscreteWithin Hs :=
    hB.preimage_zero_mem_codiscreteWithin hx0 hxH isConnected_Hs'
  have h1 : ((b * b⁻¹ : ℂ → ℂ) : Mero) = 1 := by
    rw [← Filter.Germ.coe_one]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hne] with z hz
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply]
    exact mul_inv_cancel₀ hz
  have hG : G = ((a / b : ℂ → ℂ) : Mero) := by
    calc G = G * ((b * b⁻¹ : ℂ → ℂ) : Mero) := by rw [h1, mul_one]
      _ = (G * (b : Mero)) * ((b⁻¹ : ℂ → ℂ) : Mero) := by rw [Filter.Germ.coe_mul, mul_assoc]
      _ = ((a / b : ℂ → ℂ) : Mero) := by rw [hab, ← Filter.Germ.coe_mul, div_eq_mul_inv]
  have hM : MeromorphicOn (a / b) Hs := fun z hz => (hA z hz).meromorphicAt.div (hB z hz).meromorphicAt
  choose c hcd hce using hc
  set n := p.natDegree
  set g : ℂ → ℂ := a / b
  have key : ((fun w => g w ^ n + ∑ i ∈ Finset.range n, c i w * g w ^ i : ℂ → ℂ) : Mero) = 0 := by
    have e1 : ((fun w => g w ^ n + ∑ i ∈ Finset.range n, c i w * g w ^ i : ℂ → ℂ) : Mero) =
        Filter.Germ.coeRingHom _ (g ^ n + ∑ i ∈ Finset.range n, c i * g ^ i) := by
      congr 1
      ext w
      simp [Finset.sum_apply]
    rw [e1, map_add, map_pow, map_sum]
    simp_rw [map_mul, map_pow]
    change (g : Mero) ^ n + ∑ i ∈ Finset.range n, (c i : Mero) * (g : Mero) ^ i = 0
    rw [← hG]
    simp_rw [← hce]
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at he
    rw [add_comm]
    exact he
  have hrel : ∀ᶠ w in codiscreteWithin Hs, g w ^ n + ∑ i ∈ Finset.range n, c i w * g w ^ i = 0 := by
    have := Filter.Germ.coe_eq.1 (key.trans Filter.Germ.coe_zero.symm)
    filter_upwards [this] with w hw using hw
  obtain ⟨φ, hφ, hgφ⟩ := exists_differentiableOn hM n c hcd hrel
  exact ⟨φ, hφ, hG.trans (Filter.Germ.coe_eq.2 hgφ)⟩
end GlobalTheory.KZ.LevelOneFrac
