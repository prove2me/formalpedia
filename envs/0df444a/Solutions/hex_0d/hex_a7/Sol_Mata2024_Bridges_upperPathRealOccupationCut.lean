-- Prove2me | solution 1 for Mata2024.Bridges.upperPathRealOccupationCut
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:36:57.926377+00:00
-- url     : https://prove2.me/submissions/6533337c-6afc-42c6-bbad-e40707783c04

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

open Classical in
theorem solution (α : ℝ) (s : ℝ≥0) (u : ℝ≥0∞)
    (F G H : ℝ≥0 → ℝ) (hBefore : ∀ t < s, F t=G t)
    (hAfter : ∀ t, F (s+t)=H t)
    (hI₁ : IntegrableOn (fun t : ℝ => if (t.toNNReal : ℝ≥0∞) <
      (s : ℝ≥0∞)+u then Real.exp (-α*t)*F t.toNNReal else 0)
      (Ici (0:ℝ)))
    (hI₂ : IntegrableOn (fun t : ℝ => if (t.toNNReal : ℝ≥0∞) < u
      then Real.exp (-α*t)*H t.toNNReal else 0) (Ici (0:ℝ))) :
    (∫ t in Ici (0:ℝ), if (t.toNNReal : ℝ≥0∞) <
        (s : ℝ≥0∞)+u then Real.exp (-α*t)*F t.toNNReal else 0 ∂volume) =
    (∫ t in Ici (0:ℝ), if (t.toNNReal : ℝ≥0∞) < (s:ℝ≥0∞)
        then Real.exp (-α*t)*G t.toNNReal else 0 ∂volume) +
      Real.exp (-α*(s:ℝ))*(∫ t in Ici (0:ℝ), if (t.toNNReal : ℝ≥0∞) < u
        then Real.exp (-α*t)*H t.toNNReal else 0 ∂volume) := by
  let L (t : ℝ) := if (t.toNNReal : ℝ≥0∞) < (s : ℝ≥0∞)+u then Real.exp (-α*t)*F t.toNNReal else 0
  let K (t : ℝ) := if (t.toNNReal : ℝ≥0∞) < u
    then Real.exp (-α*t)*H t.toNNReal else 0
  let B (t : ℝ) := if (t.toNNReal : ℝ≥0∞) < (s:ℝ≥0∞)
    then Real.exp (-α*t)*G t.toNNReal else 0
  have he : Ici (0:ℝ) = Ico 0 (s:ℝ) ∪ Ici (s:ℝ) := by
    ext x; simp only [mem_Ici,mem_union,mem_Ico]
    constructor
    · intro hx; rcases lt_or_ge x (s:ℝ) with h|h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr h
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact s.coe_nonneg.trans h
  have hd : Disjoint (Ico (0:ℝ) (s:ℝ)) (Ici (s:ℝ)) :=
    disjoint_left.mpr (fun x hx hy => hx.2.not_ge hy)
  have hc : ∫ t in Ico (0:ℝ) (s:ℝ), L t = ∫ t in Ici (0:ℝ), B t := by
    rw [← integral_indicator measurableSet_Ico,← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases hz : 0 ≤ t
    · by_cases ht : t < (s:ℝ)
      · have htt : t.toNNReal < s := by exact_mod_cast (show (t.toNNReal:ℝ)<(s:ℝ) by simpa [Real.coe_toNNReal _ hz] using ht)
        have hTs : (t.toNNReal : ℝ≥0∞) < (s:ℝ≥0∞) := ENNReal.coe_lt_coe.mpr htt
        have hTu : (t.toNNReal : ℝ≥0∞) < (s:ℝ≥0∞)+(u:ℝ≥0∞) :=
          (ENNReal.coe_lt_coe.mpr htt).trans_le le_self_add
        simp [L,B,hz,ht,htt,hTu,hBefore _ htt]
      · have hTs : ¬ (t.toNNReal : ℝ≥0∞) < (s:ℝ≥0∞) := by
          intro H
          have HH : (t.toNNReal:ℝ)<(s:ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp H
          exact ht (by simpa [Real.coe_toNNReal _ hz] using HH)
        have hh : ¬ t.toNNReal < s := fun hs => hTs (ENNReal.coe_lt_coe.mpr hs)
        simp [B,hz,ht,hh]
    · simp [B,hz]
  have hTail :
      (∫ t in Ici (s:ℝ), L t) = Real.exp (-α*(s:ℝ))*(∫ t in Ici (0:ℝ),K t) := by
    have HP : MeasurePreserving (fun t : ℝ => t+(s:ℝ)) volume volume :=
      measurePreserving_add_right volume (s:ℝ)
    have hm : MeasurableEmbedding (fun t : ℝ => t+(s:ℝ)) :=
      (Homeomorph.addRight (s:ℝ)).measurableEmbedding
    have E : (fun t : ℝ => t+(s:ℝ)) ⁻¹' Ici (s:ℝ) = Ici 0 := by
      ext t; simp
    rw [← HP.setIntegral_preimage_emb hm L,E]
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    have Htime (v : ℝ) (hv : 0≤v) : ((v+(s:ℝ)).toNNReal) = s+v.toNNReal := by
      exact NNReal.eq (by simp [Real.coe_toNNReal _ hv,Real.coe_toNNReal _ (add_nonneg hv s.coe_nonneg),add_comm])
    have hn := Htime t ht
    have hlt : ((t+(s:ℝ)).toNNReal : ℝ≥0∞) < (s:ℝ≥0∞)+(u:ℝ≥0∞) ↔
        (t.toNNReal:ℝ≥0∞) < (u:ℝ≥0∞) := by
      rw [hn,ENNReal.coe_add,ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top]
    change (if ((t+(s:ℝ)).toNNReal : ℝ≥0∞) < (s:ℝ≥0∞)+u
      then Real.exp (-α*(t+(s:ℝ)))*F (t+(s:ℝ)).toNNReal else 0) =
      Real.exp (-α*(s:ℝ))*(if (t.toNNReal:ℝ≥0∞)<u then Real.exp (-α*t)*H t.toNNReal else 0)
    by_cases h : (t.toNNReal : ℝ≥0∞) < u
    · rw [if_pos (hlt.mpr h),if_pos h,hn,hAfter,mul_add,Real.exp_add]
      ring
    · simp only [if_neg h,if_neg (hlt.not.mpr h),mul_zero]
  have Q : (∫ t in Ici (0:ℝ), L t) =
      (∫ t in Ici (0:ℝ), B t) + Real.exp (-α*(s:ℝ))*(∫ t in Ici (0:ℝ),K t) := by
    conv_lhs => rw [he]
    rw [setIntegral_union hd measurableSet_Ici (hI₁.mono_set (fun _ hx => hx.1))
      (hI₁.mono_set (fun _ hx => s.coe_nonneg.trans hx)),hc,hTail]
  simpa only [L,B,K] using Q
