-- Prove2me | solution 1 for DarkKnights.footnote_13
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:39:45.249407+00:00
-- url     : https://prove2.me/submissions/01445da1-6805-4899-8eb9-a5d41d410f8e

import Mathlib
import Definitions.hex_51.hex_f3.Def_DarkKnights_Primitives
import Definitions.hex_bb.hex_73.Def_DarkKnights_ActiveBuyerModel

open MeasureTheory DarkKnights

lemma fn13_action (a b h : ℝ) (hb : 0 ≤ b) (hh1 : h ≤ 1) :
    (defaultAction a b (h * b) = Action.liquidate ↔ ¬ h * b ≤ a) ∧
      debtPayoff a b (h * b) = if h * b ≤ a then h * b else 0 := by
  have hhb : h * b ≤ b := by nlinarith
  unfold debtPayoff defaultAction
  by_cases hr : h * b ≤ a
  · by_cases hrep : 0 ≤ a - b ∧ (h * b ≤ a → a - h * b ≤ a - b)
    · have : b = h * b := le_antisymm (by linarith [hrep.2 hr]) hhb
      simp only [if_pos hrep, if_pos hr, reduceCtorEq, false_iff, not_not]
      exact ⟨hr, this⟩
    · rw [if_neg hrep, if_pos ⟨hr, by linarith⟩]
      simp [hr]
  · have h1 : ¬ (0 ≤ a - b ∧ (h * b ≤ a → a - h * b ≤ a - b)) := by
      rintro ⟨h1, -⟩; exact hr (by linarith)
    have h2 : ¬ (h * b ≤ a ∧ 0 ≤ a - h * b) := fun h2 => hr h2.1
    rw [if_neg h1, if_neg h2]
    simp [hr]

lemma fn13_value (α Z k b h : ℝ) (hZ : 0 < Z) (hk : 0 < k) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hh1 : h ≤ 1) (hbZ : b ≤ Z * k ^ α / 2) :
    debtValue1 α Z k b h = h * b - (h * b) ^ 2 / (Z * k ^ α) := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  set zR := h * b / k ^ α with hzR
  set S : Set ℝ := {z | zR ≤ z} with hS
  have hSm : MeasurableSet S := measurableSet_Ici
  have hiff : ∀ z : ℝ, h * b ≤ z * k ^ α ↔ zR ≤ z := fun z => (div_le_iff₀ hkα).symm
  have h1 : (fun z => debtPayoff (assetValue α z k) b (h * b)
      + h * b * liqInd (assetValue α z k) b (h * b)) = fun _ => h * b := by
    funext z
    obtain ⟨hl, hp⟩ := fn13_action (assetValue α z k) b h hb hh1
    unfold liqInd; rw [hp]
    by_cases hc : h * b ≤ assetValue α z k
    · rw [if_pos hc, if_neg (fun e => (hl.1 e) hc)]; ring
    · rw [if_neg hc, if_pos (hl.2 hc)]; ring
  have h2 : (fun z => h * b * liqInd (assetValue α z k) b (h * b))
      = fun z => h * b - S.indicator (fun _ => h * b) z := by
    funext z
    obtain ⟨hl, -⟩ := fn13_action (assetValue α z k) b h hb hh1
    have := hiff z
    unfold liqInd assetValue at *
    by_cases hc : zR ≤ z
    · rw [if_neg (fun e => (hl.1 e) (this.2 hc)), Set.indicator_of_mem (show z ∈ S from hc)]
      ring
    · rw [if_pos (hl.2 (fun e => hc (this.1 e))),
        Set.indicator_of_notMem (show z ∉ S from hc)]
      ring
  have hI2 : IntegrableOn (S.indicator (fun _ : ℝ => h * b)) (Set.Icc 0 Z) :=
    (continuous_const.integrableOn_Icc).indicator hSm
  have hc : IntegrableOn (fun _ : ℝ => h * b) (Set.Icc 0 Z) := continuous_const.integrableOn_Icc
  have hvol : (volume.real (Set.Icc (0 : ℝ) Z)) = Z := by
    simp [Real.volume_real_Icc_of_le hZ.le]
  have hzR0 : 0 ≤ zR := div_nonneg (mul_nonneg hh hb) hkα.le
  have hzRZ : zR ≤ Z := by
    rw [hzR, div_le_iff₀ hkα]; nlinarith
  have hset : Set.Icc (0 : ℝ) Z ∩ S = Set.Icc zR Z := by
    ext z; simp only [Set.mem_inter_iff, Set.mem_Icc, hS, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨-, h2⟩, h3⟩; exact ⟨h3, h2⟩
    · rintro ⟨h3, h2⟩; exact ⟨⟨by linarith, h2⟩, h3⟩
  unfold debtValue1 lenderGross1 cdsPrice1 expect
  rw [h1, h2, integral_sub hc hI2, setIntegral_indicator hSm, hset]
  simp only [setIntegral_const, hvol, smul_eq_mul, Real.volume_real_Icc_of_le hzRZ]
  rw [hzR]
  field_simp
  ring

theorem solution (α Z k b : ℝ) (hα : 0 < α) (hα1 : α < 1) (hZ : 0 < Z) (hk : 0 < k)
    (hb : 0 ≤ b) (hbZ : b ≤ Z * k ^ α / 2) :
    (0 < b → StrictMonoOn (fun h => debtValue1 α Z k b h) (Set.Icc (0 : ℝ) 1)) ∧
      ∀ h ∈ Set.Icc (0 : ℝ) 1, debtValue1 α Z k b h ≤ debtValue1 α Z k b 1 := by
  have hkα : 0 < k ^ α := Real.rpow_pos_of_pos hk α
  have hD : 0 < Z * k ^ α := mul_pos hZ hkα
  -- M(h₂) − M(h₁) = b (h₂ − h₁) (1 − b (h₁ + h₂)/(Z k^α))
  have key : ∀ h₁ ∈ Set.Icc (0 : ℝ) 1, ∀ h₂ ∈ Set.Icc (0 : ℝ) 1, h₁ ≤ h₂ →
      debtValue1 α Z k b h₂ - debtValue1 α Z k b h₁
        = b * (h₂ - h₁) * ((Z * k ^ α - b * (h₁ + h₂)) / (Z * k ^ α)) := by
    intro h₁ hh₁ h₂ hh₂ _
    rw [fn13_value α Z k b h₂ hZ hk hb hh₂.1 hh₂.2 hbZ,
      fn13_value α Z k b h₁ hZ hk hb hh₁.1 hh₁.2 hbZ]
    field_simp
    ring
  refine ⟨fun hb0 h₁ hh₁ h₂ hh₂ hlt => ?_, fun h hh => ?_⟩
  · have e := key h₁ hh₁ h₂ hh₂ hlt.le
    have hpos : 0 < b * (h₂ - h₁) * ((Z * k ^ α - b * (h₁ + h₂)) / (Z * k ^ α)) := by
      have : 0 < Z * k ^ α - b * (h₁ + h₂) := by nlinarith [hh₂.2]
      positivity
    simp only
    linarith
  · have e := key h hh 1 ⟨zero_le_one, le_rfl⟩ hh.2
    have hnn : 0 ≤ b * (1 - h) * ((Z * k ^ α - b * (h + 1)) / (Z * k ^ α)) := by
      have : 0 ≤ Z * k ^ α - b * (h + 1) := by nlinarith [hh.2]
      have : 0 ≤ 1 - h := by linarith [hh.2]
      positivity
    linarith
