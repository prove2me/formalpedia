-- Prove2me | solution 1 for AlgoTransparency.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:03:38.306463+00:00
-- url     : https://prove2.me/submissions/a708ea2e-cfe0-4410-ad31-c78b976e778d

import Mathlib
import Definitions.hex_94.hex_4f.Def_AlgoTransparency_Standing
import Definitions.hex_53.hex_17.Def_AlgoTransparency_IsTransparentEq
import Definitions.hex_f6.hex_6c.Def_AlgoTransparency_firmPayoffT

open AlgoTransparency

theorem lemma2_cases49 (p : Params) (hp : Standing p) (CH CL : ℝ)
    (hCH : 0 < CH) (hHL : CH < CL) (hHR : CH ≠ p.R) (hLR : CL ≠ p.R)
    (qH qL : ℝ) (P : TState → ℝ) (h : IsTransparentEq p CH CL qH qL P) :
    (qH = 0 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 1) := by
  obtain ⟨⟨hθ0, hθ1⟩, -, ⟨hβ0, hβR, hRα⟩, ⟨-, hαR⟩, ⟨hβlo, -⟩⟩ := hp
  obtain ⟨⟨hqH0, hqH1⟩, ⟨hqL0, hqL1⟩, -, hH1, hH2, hL1, hL2, hfirm, -, -⟩ := h
  simp only [uImpT, uNotT] at hH1 hH2 hL1 hL2
  have hθα : p.θ * p.α < p.R := by rwa [lt_div_iff₀ hθ0, mul_comm] at hαR
  have hE := hfirm .E
  have hF := hfirm .F
  simp only [marginT, massHT, massLT] at hE hF
  rcases hqH1.lt_or_eq with hqH | hqH
  · -- qH < 1: H weakly prefers not improving, so L strictly does: qL = 0
    have hqL : qL = 0 := by
      by_contra hne
      have := hL1 (lt_of_le_of_ne hqL0 (Ne.symm hne))
      have := hH2 hqH
      linarith
    subst hqL
    rcases hqH0.lt_or_eq with hpos | hzero
    · exfalso
      have hPE : P .E = 0 := by
        refine (hE ?_).2 ?_
        · nlinarith
        · nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hqH0) (le_of_lt hθ0)]
      have hPF : P .F = 1 := by
        refine (hF ?_).1 ?_
        · nlinarith [mul_pos hθ0 hpos]
        · nlinarith [mul_pos (mul_pos hθ0 hpos) (show 0 < p.α + p.β - p.R by linarith)]
      have := hH1 hpos
      have := hH2 hqH
      rw [hPE, hPF] at *
      exact hHR (by linarith)
    · exact Or.inl ⟨hzero.symm, rfl⟩
  · subst hqH
    rcases hqL1.lt_or_eq with hqL | hqL
    · rcases hqL0.lt_or_eq with hpos | hzero
      · exfalso
        have hPE : P .E = 0 := by
          have h1 : 0 < (1 - p.θ) * (1 - qL) := mul_pos (by linarith) (by linarith)
          refine (hE ?_).2 ?_
          · nlinarith
          · nlinarith [mul_pos h1 (show 0 < p.R by linarith)]
        have hPF : P .F = 1 := by
          refine (hF ?_).1 ?_
          · nlinarith
          · nlinarith [mul_le_mul_of_nonneg_left (le_of_lt hqL) (le_of_lt (sub_pos.2 hθ1))]
        have := hL1 hpos
        have := hL2 hqL
        rw [hPE, hPF] at *
        exact hLR (by linarith)
      · exact Or.inr (Or.inl ⟨rfl, hzero.symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, hqL⟩)

theorem lemma2_hire (p : Params) (hp : Standing p) (CH CL qH qL : ℝ) (P : TState → ℝ)
    (h : IsTransparentEq p CH CL qH qL P)
    (hc : (qH = 0 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 1)) :
    P .E = 0 ∧ P .F = 1 := by
  obtain ⟨⟨hθ0, hθ1⟩, -, ⟨hβ0, hβR, hRα⟩, ⟨-, hαR⟩, ⟨hβlo, -⟩⟩ := hp
  obtain ⟨-, -, -, -, -, -, -, hfirm, hE0, hF1⟩ := h
  have hθα : p.θ * p.α < p.R := by rwa [lt_div_iff₀ hθ0, mul_comm] at hαR
  have hE := hfirm .E
  have hF := hfirm .F
  simp only [marginT, massHT, massLT] at hE hF hE0 hF1
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨(hE (by nlinarith)).2 (by nlinarith), hF1 (by ring)⟩
  · exact ⟨(hE (by nlinarith)).2 (by nlinarith), (hF (by nlinarith)).1 (by nlinarith)⟩
  · exact ⟨hE0 (by ring), (hF (by nlinarith)).1 (by nlinarith)⟩

theorem solution (p : Params) (hp : Standing p) (CH CL : ℝ) (hCH : 0 < CH) (hHL : CH < CL) :
    (p.R < CH →
      (∃ (qH qL : ℝ) (P : TState → ℝ), IsTransparentEq p CH CL qH qL P) ∧
      ∀ (qH qL : ℝ) (P : TState → ℝ), IsTransparentEq p CH CL qH qL P →
        qH = 0 ∧ qL = 0 ∧ firmPayoffT p qH qL P = 0) ∧
    (CH < p.R ∧ p.R < CL →
      (∃ (qH qL : ℝ) (P : TState → ℝ), IsTransparentEq p CH CL qH qL P) ∧
      ∀ (qH qL : ℝ) (P : TState → ℝ), IsTransparentEq p CH CL qH qL P →
        qH = 1 ∧ qL = 0 ∧ firmPayoffT p qH qL P = p.θ * (p.α + p.β - p.R)) ∧
    (CL < p.R →
      (∃ (qH qL : ℝ) (P : TState → ℝ), IsTransparentEq p CH CL qH qL P) ∧
      ∀ (qH qL : ℝ) (P : TState → ℝ), IsTransparentEq p CH CL qH qL P →
        qH = 1 ∧ qL = 1 ∧ firmPayoffT p qH qL P = p.θ * (p.α + p.β) + (1 - p.θ) * p.β - p.R) := by
  have hp' := hp
  obtain ⟨⟨hθ0, hθ1⟩, -, ⟨hβ0, hβR, hRα⟩, ⟨-, hαR⟩, ⟨hβlo, -⟩⟩ := hp'
  have hθα : p.θ * p.α < p.R := by rwa [lt_div_iff₀ hθ0, mul_comm] at hαR
  set P0 : TState → ℝ := fun S => match S with
    | .E => 0
    | .F => 1 with hP0
  -- every equilibrium: its case, P = (0, 1), and the agents' IC at P = (0, 1)
  have key : ∀ qH qL P, CH ≠ p.R → CL ≠ p.R → IsTransparentEq p CH CL qH qL P →
      ((qH = 0 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 1)) ∧ P .E = 0 ∧ P .F = 1 := by
    intro qH qL P h1 h2 h
    have hc := lemma2_cases49 p hp CH CL hCH hHL h1 h2 qH qL P h
    exact ⟨hc, lemma2_hire p hp CH CL qH qL P h hc⟩
  have isEq : ∀ qH qL, ((qH = 0 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 0) ∨ (qH = 1 ∧ qL = 1)) →
      (0 < qH → 0 ≤ p.R - CH) → (qH < 1 → p.R - CH ≤ 0) →
      (0 < qL → 0 ≤ p.R - CL) → (qL < 1 → p.R - CL ≤ 0) →
      IsTransparentEq p CH CL qH qL P0 := by
    intro qH qL hc i1 i2 i3 i4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals first
      | (constructor <;> norm_num)
      | (intro hh; norm_num at hh; done)
      | (intro S; cases S <;> simp [P0]; done)
      | (simp only [uImpT, uNotT, P0] at *; intros; norm_num at *; linarith)
      | (intro S; cases S <;> simp only [marginT, massHT, massLT, P0] <;> intros <;>
          refine ⟨fun _ => rfl, fun _ => ?_⟩ <;> nlinarith)
      | (intro S hm; cases S <;> simp only [marginT, massHT, massLT] at hm ⊢ <;>
          constructor <;> intro hh <;> first | (simp [P0]; done) | (exfalso; nlinarith))
      | (intro hh; simp only [massHT, massLT] at hh; first | rfl | simp [P0] | nlinarith)
  have pay : ∀ qH qL P, P .E = 0 → P .F = 1 →
      firmPayoffT p qH qL P = marginT p qH qL .F := by
    intro qH qL P hE hF; simp [firmPayoffT, hE, hF]
  refine ⟨fun hR => ⟨⟨0, 0, P0, isEq 0 0 (Or.inl ⟨rfl, rfl⟩) (by intro h; norm_num at h)
      (fun _ => by linarith) (by intro h; norm_num at h) (fun _ => by linarith)⟩, ?_⟩,
    fun ⟨hR1, hR2⟩ => ⟨⟨1, 0, P0, isEq 1 0 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (fun _ => by linarith)
      (by intro h; norm_num at h) (by intro h; norm_num at h) (fun _ => by linarith)⟩, ?_⟩,
    fun hR => ⟨⟨1, 1, P0, isEq 1 1 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (fun _ => by linarith)
      (by intro h; norm_num at h) (fun _ => by linarith) (by intro h; norm_num at h)⟩, ?_⟩⟩
  all_goals
    intro qH qL P h
    have h' := h
    obtain ⟨-, -, -, hH1, hH2, hL1, hL2, -, -, -⟩ := h'
    simp only [uImpT, uNotT] at hH1 hH2 hL1 hL2
  · obtain ⟨hc, hE, hF⟩ := key qH qL P (by linarith) (by linarith) h
    rw [hE, hF] at hH1 hH2 hL1 hL2
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨rfl, rfl, ?_⟩; rw [pay _ _ _ hE hF]; simp [marginT, massHT, massLT]
    · have := hH1 one_pos; linarith
    · have := hH1 one_pos; linarith
  · obtain ⟨hc, hE, hF⟩ := key qH qL P (by linarith) (by linarith) h
    rw [hE, hF] at hH1 hH2 hL1 hL2
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hH2 one_pos; linarith
    · refine ⟨rfl, rfl, ?_⟩; rw [pay _ _ _ hE hF]; simp only [marginT, massHT, massLT]; ring
    · have := hL1 one_pos; linarith
  · obtain ⟨hc, hE, hF⟩ := key qH qL P (by linarith) (by linarith) h
    rw [hE, hF] at hH1 hH2 hL1 hL2
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hH2 one_pos; linarith
    · have := hL2 one_pos; linarith
    · refine ⟨rfl, rfl, ?_⟩; rw [pay _ _ _ hE hF]; simp only [marginT, massHT, massLT]; ring
