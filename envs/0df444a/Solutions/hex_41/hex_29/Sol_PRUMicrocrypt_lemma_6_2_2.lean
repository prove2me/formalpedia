-- Prove2me | solution 2 for PRUMicrocrypt.lemma_6_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:42:05.955075+00:00
-- url     : https://prove2.me/submissions/af07acd1-f2f9-4286-9ade-b299ba4fab27
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b5.hex_80.Def_PRUMicrocrypt_sensitivity
import Theorems.hex_ff.hex_fc.Thm_PRUMicrocrypt_lemma_J_1
import Theorems.hex_85.hex_95.Thm_PRUMicrocrypt_lemma_J_2

set_option autoImplicit false

open PRUMicrocrypt

theorem solution (m D : ℕ) (hD : 1 ≤ D) {I : Type*} (p : I → (Fin m → Bool) → ℝ)
    (hdeg : ∀ a, IsPolyDegLE D (p a)) (hp : ∀ a x, 0 ≤ p a x ∧ p a x ≤ 1)
    (f : (Fin m → Bool) → ℝ) (hf : ∀ x, IsGreatest (Set.range fun a => p a x) (f x)) :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ t : ℝ, 0 ≤ t →
      unifProb (fun X : Fin m → Bool => t ≤ (sensitivity δ f X : ℝ)) ≤
        (2 / δ) * (2 : ℝ) ^ (-(t * δ) / (4 * Real.pi ^ 2 * (D : ℝ) ^ 2)) := by
  intro δ hδ hδ1 t ht
  set C : ℝ := Real.pi ^ 2 * (D : ℝ) ^ 2 / 4 with hCdef
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
  have hC : 1 ≤ C := by
    rw [hCdef, le_div_iff₀ (by norm_num)]
    have : (1:ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
    nlinarith
  -- values of `f` lie in `[0,1]`
  have hf01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1 := by
    intro x
    obtain ⟨a, ha⟩ := (hf x).1
    rw [← ha]; exact hp a x
  -- one-sided certificates of mass at most `C`
  have hcert : ∀ y, ∃ w : Fin m → ℝ, IsOneSidedCert f y w ∧ ∑ i, w i ≤ C := by
    intro y
    obtain ⟨a, ha⟩ := (hf y).1
    simp only at ha
    obtain ⟨c, hc0, hcx, hcs⟩ := lemma_J_1 m D hD (p a) (hdeg a) (hp a) y
    refine ⟨c, ⟨hc0, fun x => ?_⟩, by rw [hCdef]; exact hcs⟩
    have h1 : p a x ≤ f x := (hf x).2 ⟨a, rfl⟩
    have h2 := hcx x
    have h3 : p a y - p a x ≤ |p a y - p a x| := le_abs_self _
    rw [← ha]
    linarith
  have h := lemma_J_2 m C hC f hf01 hcert δ hδ hδ1 t ht
  have h16 : 16 * C = 4 * Real.pi ^ 2 * (D : ℝ) ^ 2 := by rw [hCdef]; ring
  rw [h16] at h
  exact h
