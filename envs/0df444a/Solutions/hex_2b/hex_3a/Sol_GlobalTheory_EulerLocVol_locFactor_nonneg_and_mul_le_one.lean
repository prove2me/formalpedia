-- Prove2me | solution 1 for GlobalTheory.EulerLocVol.locFactor_nonneg_and_mul_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:09.650851+00:00
-- url     : https://prove2.me/submissions/97cb8afd-e1e1-4d1a-b455-d8851248a942

import Mathlib
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_2c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorProductBound
import Definitions.hex_af.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorLowerBound
import Definitions.hex_b7.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodLocalVolumeFactorLeZeta
import Theorems.hex_7d.hex_ad.Thm_GlobalTheory_EulerLocVol_locFactor_eq_of_isPrime
import Theorems.hex_80.hex_97.Thm_GlobalTheory_FiniteOrders_card_specialLinearGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.EulerLocVol
namespace GlobalTheory.EulerLocVol
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ)
    (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (hr : 1 ≤ r) :
    0 ≤ locFactor E r v ∧
      locFactor E r v * ∏ i ∈ Finset.Icc 2 r, (1 - ((Ideal.absNorm v.asIdeal : ℝ) ^ i)⁻¹) ≤ 1 := by
  set q : ℝ := (Ideal.absNorm v.asIdeal : ℝ) with hqdef
  have hq1 : (1 : ℝ) ≤ q := by
    have : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    rw [hqdef]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have ht : ∀ i : ℕ, 0 ≤ (q ^ i)⁻¹ ∧ (q ^ i)⁻¹ ≤ 1 := fun i =>
    ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ hq1)⟩
  have hg0 : 0 ≤ ∏ i ∈ Finset.Icc 2 r, (1 - (q ^ i)⁻¹) :=
    Finset.prod_nonneg fun i _ => sub_nonneg.2 (ht i).2
  have hg1 : ∏ i ∈ Finset.Icc 2 r, (1 - (q ^ i)⁻¹) ≤ 1 :=
    Finset.prod_le_one (fun i _ => sub_nonneg.2 (ht i).2) fun i _ => sub_le_self _ (ht i).1
  by_cases hp : (v.asIdeal.map (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E))).IsPrime
  · rw [locFactor_eq_of_isPrime E r v hr hp, ← hqdef, ← Finset.prod_mul_distrib]
    have hf0 : ∀ i : ℕ, 0 ≤ 1 - (-1) ^ i * (q ^ i)⁻¹ := by
      intro i
      obtain ⟨h0, h1⟩ := ht i
      rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> linarith
    refine ⟨Finset.prod_nonneg fun i _ => hf0 i, ?_⟩
    refine Finset.prod_le_one (fun i _ => mul_nonneg (hf0 i) (sub_nonneg.2 (ht i).2)) fun i _ => ?_
    obtain ⟨h0, h1⟩ := ht i
    rcases neg_one_pow_eq_or ℝ i with h | h <;> rw [h] <;> nlinarith
  · have heq : locFactor E r v = ∏ i ∈ Finset.Icc 2 r, (1 - (q ^ i)⁻¹) := by
      let _ : Field (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal) := Ideal.Quotient.field _
      have hc : Nat.card (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      have h := GlobalTheory.FiniteOrders.card_specialLinearGroup hc (Fin r) (Fintype.card_fin r) hr
      have hq : (0 : ℝ) < q := by linarith
      unfold locFactor resOrder
      rw [if_neg hp]
      have h' : (Nat.card (Matrix.SpecialLinearGroup (Fin r) (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal)) : ℝ) =
          q ^ (r ^ 2 - 1) * ∏ i ∈ Finset.Icc 2 r, (1 - (q ^ i)⁻¹) := by
        have := congrArg (fun x : ℚ => (x : ℝ)) h
        push_cast at this
        exact this
      rw [h', ← hqdef, mul_div_cancel_left₀ _ (pow_ne_zero _ hq.ne')]
    rw [heq]
    exact ⟨hg0, mul_le_one₀ hg1 hg0 hg1⟩
end GlobalTheory.EulerLocVol
