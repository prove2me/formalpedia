-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.Aux.conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:24:14.668214+00:00
-- url     : https://prove2.me/submissions/96860acc-1b77-4012-a94f-2c32539ebf6a

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_7f.hex_cf.Thm_ZCDPtoGDP_Sharp_eq_7
import Theorems.hex_15.hex_20.Thm_ZCDPtoGDP_Sharp_eq_11
import Theorems.hex_67.hex_10.Thm_ZCDPtoGDP_Sharp_lemma_20
import Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts
import Theorems.hex_52.hex_47.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

universe u v

namespace ZG_Conv
open ZCDPtoGDP.Sharp

lemma test_integral_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : Ω → ℝ) (hφ : IsTest φ) : 0 ≤ ∫ ω, φ ω ∂P ∧ ∫ ω, φ ω ∂P ≤ 1 := by
  refine ⟨integral_nonneg fun ω => (hφ.2 ω).1, ?_⟩
  have hint : Integrable φ P := by
    refine Integrable.of_bound (C := 1) hφ.1.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hφ.2 ω).1], (hφ.2 ω).2⟩
  calc ∫ ω, φ ω ∂P ≤ ∫ _ω, (1:ℝ) ∂P := integral_mono hint (integrable_const _) fun ω => (hφ.2 ω).2
    _ = 1 := by simp

/-- Rényi divergence of a Bernoulli pair is `⊤` when the second law puts no mass where the first does. -/
lemma renyi_top_left (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    renyiDiv 2 (bern q) (bern 0) = ⊤ := by
  rw [(Aux.bern_renyi q 0 2 hq0.le hq1 le_rfl zero_le_one (by norm_num)).2]
  have h1 : ENNReal.ofReal q ^ (2:ℝ) * ENNReal.ofReal 0 ^ ((1:ℝ) - 2) = ⊤ := by
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)]
    exact ENNReal.mul_top (by positivity)
  rw [h1, top_add, ENNReal.log_top]
  norm_num

lemma renyi_top_right (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    renyiDiv 2 (bern p) (bern 1) = ⊤ := by
  rw [(Aux.bern_renyi p 1 2 hp0 hp1.le zero_le_one le_rfl (by norm_num)).2]
  have h1 : ENNReal.ofReal (1 - p) ^ (2:ℝ) * ENNReal.ofReal (1 - 1) ^ ((1:ℝ) - 2) = ⊤ := by
    rw [sub_self, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by norm_num)]
    have : 0 < 1 - p := by linarith
    exact ENNReal.mul_top (by positivity)
  rw [h1, add_top, ENNReal.log_top]
  norm_num

lemma gauss_le_one (μ α : ℝ) : gaussTradeOff μ α ≤ 1 := by
  unfold gaussTradeOff
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact ((Aux.phi_facts).2.2.1 _).2.le

end ZG_Conv

open ZCDPtoGDP.Sharp in
theorem solution (ρ t : ℝ) (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hρt : t * Real.tanh (t / 2) = ρ)
    {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]
    (adj : X → X → Prop) (hsymm : ∀ x x', adj x x' → adj x' x)
    (M : Kernel X Ω) [IsMarkovKernel M] (hM : IsZCDP adj M ρ) :
    IsGDP adj M (2 * stdNormalQuantile (Real.sigmoid t)) := by
  obtain ⟨hPhiD, hPhiMono, hPhiBd, hPhiNeg, -, -, hPhiQ, hQPhi, hQneg, hQmono, -⟩ := Aux.phi_facts
  set μ := 2 * stdNormalQuantile (Real.sigmoid t) with hμ
  -- basic facts on μ
  have hPhi0 : stdNormalCDF 0 = 1 / 2 := by have := hPhiNeg 0; simp at this; linarith
  have hσt : stdNormalCDF (stdNormalQuantile (Real.sigmoid t)) = Real.sigmoid t :=
    hPhiQ _ (Real.sigmoid_pos t) (Real.sigmoid_lt_one t)
  have hμ0 : 0 ≤ μ := by
    have h1 : (1:ℝ) / 2 ≤ Real.sigmoid t := by
      have := Real.sigmoid_le ht; rwa [Real.sigmoid_zero, ← one_div] at this
    have : 0 ≤ stdNormalQuantile (Real.sigmoid t) := by
      by_contra hneg; push Not at hneg
      have := hPhiMono hneg; rw [hσt, hPhi0] at this; linarith
    rw [hμ]; linarith
  have hμinv : muZCDPInv μ = ρ := by
    obtain ⟨_, hs, -, hatanh⟩ := (ZCDPtoGDP.Sharp.eq_11).1 μ hμ0
    have hμ2 : μ / 2 = stdNormalQuantile (Real.sigmoid t) := by rw [hμ]; ring
    have hs2 : stdNormalCDF (μ / 2) = Real.sigmoid t := by rw [hμ2, hσt]
    have ha : Real.log (stdNormalCDF (μ / 2) / stdNormalCDF (-μ / 2)) = t :=
      Real.sigmoid_injective (hs.trans hs2)
    rw [← hatanh, ha, hρt]
  intro x x' hadj α hα0 hα1
  by_contra hlt
  push Not at hlt
  set P := M x
  set Q := M x'
  -- extract a test
  have : Nonempty {φ : Ω → ℝ // IsTest φ ∧ ∫ ω, φ ω ∂P ≤ α} :=
    ⟨⟨fun _ => 0, ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩, by simpa using hα0⟩⟩
  obtain ⟨⟨φ, hφ, hφα⟩, hφlt⟩ := exists_lt_of_ciInf_lt hlt
  simp only at hφlt
  obtain ⟨hp0, hp1⟩ := ZG_Conv.test_integral_bounds P φ hφ
  obtain ⟨hq0, hq1⟩ := ZG_Conv.test_integral_bounds Q φ hφ
  set p := ∫ ω, φ ω ∂P with hp
  set q := ∫ ω, φ ω ∂Q with hq
  have hG1 := ZG_Conv.gauss_le_one μ α
  have hzP := hM x x' hadj
  have hzQ := hM x' x (hsymm x x' hadj)
  have h7 := fun η hη => ZCDPtoGDP.Sharp.eq_7 P Q φ hφ η hη
  -- α < 1
  have hα1' : α < 1 := by
    rcases lt_or_eq_of_le hα1 with h | h
    · exact h
    · exfalso; rw [h] at hlt hφlt
      have : gaussTradeOff μ 1 = 0 := by simp [gaussTradeOff]
      rw [this] at hφlt; linarith
  by_cases hpz : p = 0
  · -- p = 0 < q
    have hqpos : 0 < q := by linarith
    have h1 := (h7 2 (by norm_num)).2
    rw [← hp, ← hq, hpz, ZG_Conv.renyi_top_left q hqpos hq1] at h1
    have h2 := hzQ 2 (by norm_num)
    exact absurd (h1.trans h2) (by rw [top_le_iff]; exact EReal.coe_ne_top _)
  by_cases hqo : q = 1
  · have hp1' : p < 1 := lt_of_le_of_lt hφα hα1'
    have h1 := (h7 2 (by norm_num)).1
    rw [← hp, ← hq, hqo, ZG_Conv.renyi_top_right p hp0 hp1'] at h1
    have h2 := hzP 2 (by norm_num)
    exact absurd (h1.trans h2) (by rw [top_le_iff]; exact EReal.coe_ne_top _)
  -- interior case
  have hppos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have hqlt : q < 1 := lt_of_le_of_ne hq1 hqo
  have hαpos : 0 < α := lt_of_lt_of_le hppos hφα
  have hG : gaussTradeOff μ α = stdNormalCDF (stdNormalQuantile (1 - α) - μ) := by
    simp [gaussTradeOff, not_le.2 hαpos, not_le.2 hα1']
  rw [hG, hQneg α hαpos hα1', show -stdNormalQuantile α - μ = -(stdNormalQuantile α + μ) by ring,
    hPhiNeg] at hφlt
  have hqgt : stdNormalCDF (stdNormalQuantile p + μ) < q := by
    have hmono : stdNormalQuantile p ≤ stdNormalQuantile α :=
      hQmono.monotoneOn ⟨hppos, lt_of_le_of_lt hφα hα1'⟩ ⟨hαpos, hα1'⟩ hφα
    have := hPhiMono.monotone (show stdNormalQuantile p + μ ≤ stdNormalQuantile α + μ by linarith)
    linarith
  have hsep : μ < mSep p q := by
    have hq' : stdNormalCDF (stdNormalQuantile q) = q := hPhiQ q (by linarith [(hPhiBd (stdNormalQuantile p + μ)).1]) hqlt
    rw [← hq'] at hqgt
    have := hPhiMono.lt_iff_lt.1 hqgt
    unfold mSep; linarith
  have hpq : p < q := by
    have hq' : stdNormalCDF (stdNormalQuantile q) = q := hPhiQ q (by linarith [(hPhiBd (stdNormalQuantile p + μ)).1]) hqlt
    have hp' : stdNormalCDF (stdNormalQuantile p) = p := hPhiQ p hppos (lt_of_le_of_lt hφα hα1')
    have : stdNormalQuantile p < stdNormalQuantile q := by unfold mSep at hsep; linarith
    have := hPhiMono this; rwa [hq', hp'] at this
  have hK := (ZCDPtoGDP.Sharp.lemma_20).1 p q hppos hpq hqlt
  have hρlt : ρ < muZCDPInv (mSep p q) := by
    rw [← hμinv]
    exact (ZCDPtoGDP.Sharp.eq_11).2 (Set.mem_Ici.2 hμ0) (Set.mem_Ici.2 (hμ0.trans hsep.le)) hsep
  have hlt2 : ((ρ : ℝ) : EReal) < kZCDP p q := lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hρlt) hK
  unfold kZCDP at hlt2
  obtain ⟨⟨η, hη⟩, hηlt⟩ := lt_iSup_iff.1 hlt2
  simp only at hηlt
  have hmax : max (renyiDiv η (bern p) (bern q)) (renyiDiv η (bern q) (bern p)) ≤ ((ρ * η : ℝ) : EReal) :=
    max_le ((h7 η hη).1.trans (hzP η hη)) ((h7 η hη).2.trans (hzQ η hη))
  have hηpos : 0 < η := by linarith
  have := mul_le_mul_of_nonneg_left hmax (show (0:EReal) ≤ ((η⁻¹ : ℝ) : EReal) from
    EReal.coe_nonneg.2 (inv_nonneg.2 hηpos.le))
  rw [← EReal.coe_mul, show η⁻¹ * (ρ * η) = ρ by field_simp] at this
  exact absurd hηlt (not_lt.2 this)
