-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.fractional_decode
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:44:07.267183+00:00
-- url     : https://prove2.me/submissions/3f2fd309-91e7-476f-a0ef-82b490758d5f

import Mathlib
import Theorems.hex_05.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_potential_derivatives

open NetworkEquilibriumCLS.LinearNash

namespace PDFrac

theorem tau_pos {m n : ℕ} (hm : 0 < m) (h : BooleanPolynomial n) : 0 < tau m h := by
  unfold tau
  have : (0 : ℝ) < rowBound h := by unfold rowBound; positivity
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

theorem ctrl {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : Quadratic m) (h : BooleanPolynomial n)
    (v : Coordinate m n → ℝ) (hN : IsNormalized p) (hK : FunctionKKT (potential p h) v) (q : Fin n) :
    v (sIndex q) = v (tIndex q) := by
  obtain ⟨hcube, hk⟩ := hK
  have d := potential_derivatives m n hm hn p h v hN hcube q ⟨0, hm⟩
  have gs := d.2.2.1
  have gt := d.2.2.2
  have hS := hk (sIndex q)
  have hT := hk (tIndex q)
  have cs := hcube (sIndex q)
  have ct := hcube (tIndex q)
  simp only [controlS, controlT] at gs gt
  rw [gs] at hS; rw [gt] at hT
  rcases lt_trichotomy (v (sIndex q)) (v (tIndex q)) with hlt | heq | hgt
  · have h1 := hS.2 (by linarith)
    have h2 := hT.1 (by linarith)
    linarith
  · exact heq
  · have h1 := hS.1 (by linarith)
    have h2 := hT.2 (by linarith)
    linarith

end PDFrac

open PDFrac in
theorem solution :
    ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ),
      IsNormalized p → FunctionKKT (potential p h) v →
      ∀ q, 0 < controlAverage v q → controlAverage v q < 1 →
        copyX v q = copyY v q ∧ copyY v q = averageZ v q ∧
        QuadraticKKT p (averageZ v q) := by
  intro m n hm hn p h v hN hK q h0 h1
  have hst := ctrl hm hn p h v hN hK q
  obtain ⟨hcube, hk⟩ := hK
  have htau := tau_pos hm h
  have hs0 : 0 < v (sIndex q) := by
    simp only [controlAverage, controlS, controlT] at h0; rw [← hst] at h0; linarith
  have hs1 : v (sIndex q) < 1 := by
    simp only [controlAverage, controlS, controlT] at h1; rw [← hst] at h1; linarith
  have d0 := potential_derivatives m n hm hn p h v hN hcube q ⟨0, hm⟩
  have hR : residual h v q = 0 := by
    have gs := d0.2.2.1
    have hS := hk (sIndex q)
    simp only [controlS, controlT] at gs
    rw [gs, ← hst] at hS
    have := hS.1 hs0
    have := hS.2 hs1
    linarith
  have hD : ∀ i, differenceD v q i = 0 := by
    intro i
    have d := potential_derivatives m n hm hn p h v hN hcube q i
    have hX := hk (xIndex q i)
    have hY := hk (yIndex q i)
    rw [d.1, hR] at hX
    rw [d.2.1, hR] at hY
    have cx := hcube (xIndex q i)
    have cy := hcube (yIndex q i)
    have hQ : |(p.Q i i : ℝ)| ≤ 1 := by exact_mod_cast hN i
    have hQ' : 0 < 1 - (p.Q i i : ℝ) / 2 := by
      have := (abs_le.1 hQ).2; linarith
    have ht2 : 0 < tau m h ^ 2 / 4 := by positivity
    unfold differenceD copyX copyY at *
    rcases lt_trichotomy (v (xIndex q i) - v (yIndex q i)) 0 with hlt | heq | hgt
    · have a1 := hX.2 (by linarith)
      have a2 := hY.1 (by linarith)
      have : 0 < tau m h ^ 2 / 4 * ((1 - (p.Q i i : ℝ) / 2) * (v (yIndex q i) - v (xIndex q i))) :=
        mul_pos ht2 (mul_pos hQ' (by linarith))
      nlinarith
    · exact heq
    · have a1 := hX.1 (by linarith)
      have a2 := hY.2 (by linarith)
      have : 0 < tau m h ^ 2 / 4 * ((1 - (p.Q i i : ℝ) / 2) * (v (xIndex q i) - v (yIndex q i))) :=
        mul_pos ht2 (mul_pos hQ' (by linarith))
      nlinarith
  have hxy : copyX v q = copyY v q := by
    funext i; have := hD i; unfold differenceD at this; linarith
  have hyz : copyY v q = averageZ v q := by
    funext i; unfold averageZ; rw [hxy]; ring
  refine ⟨hxy, hyz, ?_, ?_⟩
  · intro i
    rw [← hyz]
    exact hcube (yIndex q i)
  · intro i
    have d := potential_derivatives m n hm hn p h v hN hcube q i
    have hX := hk (xIndex q i)
    rw [d.1, hR, hD i] at hX
    have ht2 : 0 < tau m h ^ 2 / 4 := by positivity
    have hzx : averageZ v q i = v (xIndex q i) := by
      rw [← hyz, ← hxy]; rfl
    rw [hzx]
    constructor
    · intro hpos
      have := hX.1 hpos
      by_contra hc; push Not at hc
      have : 0 < tau m h ^ 2 / 4 * sourceGradient p (averageZ v q) i := mul_pos ht2 hc
      linarith
    · intro hlt
      have := hX.2 hlt
      by_contra hc; push Not at hc
      have : tau m h ^ 2 / 4 * sourceGradient p (averageZ v q) i < 0 := mul_neg_of_pos_of_neg ht2 (by linarith)
      linarith
