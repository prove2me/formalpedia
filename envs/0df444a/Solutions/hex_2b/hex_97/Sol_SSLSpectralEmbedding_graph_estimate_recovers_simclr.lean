-- Prove2me | solution 1 for SSLSpectralEmbedding.graph_estimate_recovers_simclr
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:34:04.687893+00:00
-- url     : https://prove2.me/submissions/6a10de0b-15dd-4ee1-b4eb-9c7cd878dcc4

import Mathlib
import Definitions.hex_ae.hex_34.Def_SSLSpectralEmbedding_Basic

open Matrix

namespace SSLSpectralEmbedding

theorem _root_.solution {N K : ℕ} (hN : 2 ≤ N) (τ : ℝ) (hτ : 0 < τ)
    (d : (Fin K → ℝ) → (Fin K → ℝ) → ℝ) (hd : ∀ u v, d u v = d v u)
    (Z : Matrix (Fin N) (Fin K) ℝ) :
    (expKernel τ (distMat d Z) ∈ graphSet N ∧
      ∀ W ∈ graphSet N, W ≠ expKernel τ (distMat d Z) →
        graphObjective (distMat d Z) (entropyReg τ) (expKernel τ (distMat d Z)) <
          graphObjective (distMat d Z) (entropyReg τ) W) ∧
    (softmaxKernel τ (distMat d Z) ∈ rowStochSet N ∧
      ∀ W ∈ rowStochSet N, W ≠ softmaxKernel τ (distMat d Z) →
        graphObjective (distMat d Z) (entropyReg τ) (softmaxKernel τ (distMat d Z)) <
          graphObjective (distMat d Z) (entropyReg τ) W) ∧
    softmaxKernel τ (distMat cosineDist Z) = simclrSim τ Z := by
  classical
  let D := distMat d Z
  let E := expKernel τ D
  let s (i : Fin N) := ∑ j, E i j
  have hE (i j : Fin N) : 0 ≤ E i j := by dsimp [E, expKernel]; split <;> positivity
  have hp (i j : Fin N) (h : i ≠ j) : 0 < E i j := by simpa [E, expKernel, h] using Real.exp_pos (-D i j / τ)
  have hs (i : Fin N) : 0 < s i := by
    obtain ⟨j, hj⟩ : ∃ j : Fin N, j ≠ i := by
      letI : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
      exact exists_ne i
    exact Finset.sum_pos' (fun j _ => hE i j) ⟨j, Finset.mem_univ _, hp i j hj.symm⟩
  let P := softmaxKernel τ D
  have hP (i j : Fin N) : P i j = E i j / s i := by
    by_cases h : i = j <;> simp [P, E, s, softmaxKernel, expKernel, h, eq_comm]
  have hrow (i : Fin N) : ∑ j, P i j = 1 := by
    simp only [hP, ← Finset.sum_div]; exact div_self (hs i).ne'
  have scalar {p x : ℝ} (hp' : 0 < p) (hx : 0 ≤ x) (hne : x ≠ p) :
      0 < x * (Real.log x - Real.log p) - x + p := by
    rcases hx.eq_or_lt with hx|hx
    · subst x; simpa
    have hh := Real.log_lt_sub_one_of_pos (div_pos hp' hx) (by
      intro he; exact hne ((div_eq_one_iff_eq hx.ne').mp he).symm)
    rw [Real.log_div hp'.ne' hx.ne'] at hh
    have hh' := mul_lt_mul_of_pos_right hh hx
    simp only [sub_mul, div_mul_cancel₀ _ hx.ne', one_mul] at hh'
    linarith
  let f (i j : Fin N) (x : ℝ) := D i j * x + τ * x * (Real.log x - 1)
  have obj (W : Matrix (Fin N) (Fin N) ℝ) (hz : ∀ i, W i i = 0) :
      graphObjective D (entropyReg τ) W = ∑ i, ∑ j, f i j (W i j) := by
    simp only [graphObjective, entropyReg, f, Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases h : i = j <;> simp [h, hz]
  have strict (Q W : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
      (hq : ∀ i, Q i i = 0) (hw : ∀ i, W i i = 0) (hn : ∀ i j, 0 ≤ W i j)
      (hl : ∀ i j, i ≠ j → 0 < Q i j ∧ D i j + τ * Real.log (Q i j) = b i)
      (hm : ∀ i, b i * (∑ j, W i j - ∑ j, Q i j) = 0) (hne : W ≠ Q) :
      graphObjective D (entropyReg τ) Q < graphObjective D (entropyReg τ) W := by
    let g (i j : Fin N) := f i j (W i j) - f i j (Q i j) - b i * (W i j - Q i j)
    have gt (i j : Fin N) (h : W i j ≠ Q i j) : 0 < g i j := by
      have hij : i ≠ j := by rintro rfl; simp [hw, hq] at h
      obtain ⟨pos, he⟩ := hl i j hij
      have hh := mul_pos hτ (scalar pos (hn i j) h)
      dsimp [g, f]; rw [← he]; linarith only [hh]
    have ge (i j : Fin N) : 0 ≤ g i j := by
      by_cases h : W i j = Q i j
      · simp [g, h]
      · exact (gt i j h).le
    obtain ⟨i,j,hij⟩ : ∃ i j, W i j ≠ Q i j := by
      by_contra! he; exact hne (Matrix.ext he)
    have hh : 0 < ∑ i, ∑ j, g i j := Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => ge i j)
      ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun j _ => ge i j) ⟨j, Finset.mem_univ _, gt i j hij⟩⟩
    simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
    simp only [Finset.sum_sub_distrib, hm, Finset.sum_const_zero, sub_zero] at hh
    rw [obj Q hq, obj W hw]; linarith
  have ez (i : Fin N) : E i i = 0 := by simp [E, expKernel]
  have pz (i : Fin N) : P i i = 0 := by simp [hP, ez]
  have el (i j : Fin N) (h : i ≠ j) : D i j + τ * Real.log (E i j) = 0 := by
    simp [E, expKernel, h]; field_simp; ring
  refine ⟨⟨⟨?_, hE, ez⟩, ?_⟩, ⟨⟨?_, pz, hrow⟩, ?_⟩, ?_⟩
  · ext i j; by_cases h : i = j <;> simp [expKernel, distMat, h, Ne.symm, hd (Z j) (Z i)]
  · intro W hw hn
    exact strict E W 0 ez hw.2.2 hw.2.1 (fun i j h => ⟨hp i j h, el i j h⟩) (by simp) hn
  · intro i j; change 0 ≤ P i j; rw [hP]; exact div_nonneg (hE i j) (hs i).le
  · intro W hw hn
    apply strict P W (fun i => -(τ * Real.log (s i))) pz hw.2.1 hw.1 _ _ hn
    · intro i j h
      rw [hP, Real.log_div (hp i j h).ne' (hs i).ne']
      exact ⟨div_pos (hp i j h) (hs i), by linarith [el i j h]⟩
    · simp [hw.2.2, hrow]
  · have he (u v : Fin K → ℝ) : Real.exp (-(cosineDist u v) / τ) =
        Real.exp (-(1 / τ)) * Real.exp (cosSim u v / τ) := by
      rw [← Real.exp_add]; congr 1; unfold cosineDist; ring
    ext i j
    by_cases h : i = j
    · simp [softmaxKernel, simclrSim, h]
    · simp only [softmaxKernel, simclrSim, distMat, h, if_false, he]
      have pull (k : Fin N) : (if k = i then 0 else Real.exp (-(1 / τ)) * Real.exp (cosSim (Z i) (Z k) / τ)) = Real.exp (-(1 / τ)) * (if k = i then 0 else Real.exp (cosSim (Z i) (Z k) / τ)) := by split <;> simp
      simp_rw [pull]
      rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_ne_zero _)]

end SSLSpectralEmbedding
