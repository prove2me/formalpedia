-- Prove2me | solution 1 for PRUMicrocrypt.lemma_6_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:40:41.295674+00:00
-- url     : https://prove2.me/submissions/2d7fb837-e381-46a4-b79a-4b3f26f2f1e2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b5.hex_80.Def_PRUMicrocrypt_sensitivity
import Theorems.hex_ff.hex_fc.Thm_PRUMicrocrypt_lemma_J_1
import Theorems.hex_85.hex_95.Thm_PRUMicrocrypt_lemma_J_2

set_option autoImplicit false

open PRUMicrocrypt
/-- **Lemma 6.2 (Sensitivity of a maximum of polynomials).** "Let m ≥ 0 and D ≥ 1 be integers. Let
(p_a)_{a∈I} be a family of real-valued polynomials on {0, 1}^m, each of degree at most D and with
values in [0, 1]. Define the pointwise maximum f(x) = max_{a∈I} p_a(x) for every x. For every
0 < δ ≤ 1 and t ≥ 0, Pr_{X∼{0,1}^m}[S_δ(f, X) ≥ t] ≤ (2/δ) 2^{−tδ/(4π²D²)}."
A. Gulati, D. Khurana, K. Tomer, *How to Build Pseudorandom Unitaries in Microcrypt*,
arXiv:2610.03711 (version of 2026-11-03, sha256 b591a3e5…), Lemma 6.2, pp.33–34.

**Formalization Note.** The index family `I` is arbitrary; "`f(x) = max_a p_a(x)` for every `x`" is
read as an attained maximum (`IsGreatest`), as the proof (J.3, p.96) picks a maximizer. `t` is a
real number. -/
theorem solution (m D : ℕ) (hD : 1 ≤ D) {I : Type*} (p : I → (Fin m → Bool) → ℝ)
    (hdeg : ∀ a, IsPolyDegLE D (p a)) (hp : ∀ a x, 0 ≤ p a x ∧ p a x ≤ 1)
    (f : (Fin m → Bool) → ℝ) (hf : ∀ x, IsGreatest (Set.range fun a => p a x) (f x)) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      unifProb (fun X : Fin m → Bool => t ≤ (sensitivity δ f X : ℝ)) ≤
        (2 / δ) * (2 : ℝ) ^ (-(t * δ) / (4 * Real.pi ^ 2 * (D : ℝ) ^ 2)) := by
  intro δ hδ hδ1 t ht
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    obtain ⟨a, ha⟩ := (hf x).1
    rw [← ha]
    exact hp a x
  have hC : (1 : ℝ) ≤ Real.pi ^ 2 * (D : ℝ) ^ 2 / 4 := by
    have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    have h2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    have h3 : (9 : ℝ) * 1 ≤ Real.pi ^ 2 * (D : ℝ) ^ 2 := mul_le_mul h2 h1 (by norm_num) (by positivity)
    linarith
  have hcert : ∀ y, ∃ w : Fin m → ℝ, IsOneSidedCert f y w ∧ ∑ i, w i ≤ Real.pi ^ 2 * (D : ℝ) ^ 2 / 4 := by
    intro y
    obtain ⟨a, ha⟩ := (hf y).1
    obtain ⟨c, hc0, hc1, hc2⟩ := lemma_J_1 m D hD (p a) (hdeg a) (hp a) y
    refine ⟨c, ⟨hc0, fun x => ?_⟩, hc2⟩
    have hx : p a x ≤ f x := (hf x).2 ⟨a, rfl⟩
    have := hc1 x
    have h2 : p a y - p a x ≤ |p a y - p a x| := le_abs_self _
    simp only at ha
    rw [← ha]
    linarith
  have h := lemma_J_2 m (Real.pi ^ 2 * (D : ℝ) ^ 2 / 4) hC f hf01 hcert δ hδ hδ1 t ht
  have e : 16 * (Real.pi ^ 2 * (D : ℝ) ^ 2 / 4) = 4 * Real.pi ^ 2 * (D : ℝ) ^ 2 := by ring
  rw [e] at h
  exact h
