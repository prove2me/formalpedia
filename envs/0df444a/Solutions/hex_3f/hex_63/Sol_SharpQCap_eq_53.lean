-- Prove2me | solution 1 for SharpQCap.eq_53
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:32:10.06536+00:00
-- url     : https://prove2.me/submissions/f87b5462-c733-484c-bfc8-2e374551ff47

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_21.hex_38.Def_SharpQCap_Examples

open SharpQCap
open WildeQIT
open Matrix

private noncomputable def cf (d : ℕ) (η : ℝ) (i : Fin d) : ℂ :=
  if i.val = 1 then ((Real.sqrt (1 - η) : ℝ) : ℂ) else 1

private lemma star_cf (d : ℕ) (η : ℝ) (i : Fin d) : star (cf d η i) = cf d η i := by
  unfold cf
  split_ifs
  · exact Complex.conj_ofReal _
  · simp

private lemma omega_apply_entry (d : ℕ) (hd : 2 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    ((omega d η h0 h1).apply X) i j = cf d η i * cf d η j * X i j +
      (if i.val = 0 ∧ j.val = 0 then (η : ℂ) * X ⟨1, by omega⟩ ⟨1, by omega⟩ else 0) := by
  have hK0 : omegaKraus d η 0 = Matrix.diagonal (cf d η) := by
    ext a b
    simp only [omegaKraus, Matrix.cons_val_zero, Matrix.of_apply, Matrix.diagonal_apply, cf]
  have hK1 : omegaKraus d η 1 =
      Matrix.single (⟨0, by omega⟩ : Fin d) (⟨1, by omega⟩ : Fin d) ((Real.sqrt η : ℝ) : ℂ) := by
    ext a b
    simp only [omegaKraus, Matrix.cons_val_one, Matrix.of_apply, Matrix.single_apply, Fin.ext_iff]
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 1 <;> simp [ha, hb, eq_comm]
  have happ : (omega d η h0 h1).apply X = omegaKraus d η 0 * X * (omegaKraus d η 0)ᴴ +
      omegaKraus d η 1 * X * (omegaKraus d η 1)ᴴ := by
    show ∑ k : Fin 2, omegaKraus d η k * X * (omegaKraus d η k)ᴴ = _
    rw [Fin.sum_univ_two]
  rw [happ, Matrix.add_apply, hK0, hK1]
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.conjTranspose_single, Matrix.single_mul_mul_single, Matrix.single_apply]
  rw [Pi.star_apply, star_cf]
  congr 1
  · ring
  · simp only [Fin.ext_iff, Fin.val_mk]
    by_cases hij : i.val = 0 ∧ j.val = 0
    · rw [if_pos ⟨hij.1.symm, hij.2.symm⟩, if_pos hij]
      have hs : ((Real.sqrt η : ℝ) : ℂ) * star ((Real.sqrt η : ℝ) : ℂ) = (η : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt h0]
      calc _ = (((Real.sqrt η : ℝ) : ℂ) * star ((Real.sqrt η : ℝ) : ℂ)) *
            X ⟨1, by omega⟩ ⟨1, by omega⟩ := by ring
        _ = _ := by rw [hs]
    · rw [if_neg (fun h => hij ⟨h.1.symm, h.2.symm⟩), if_neg hij]

private lemma omega_congr (d : ℕ) (a b : ℝ) (hab : a = b) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : omega d a ha0 ha1 = omega d b hb0 hb1 := by
  subst hab; rfl

theorem solution (d : ℕ) (hd : 3 ≤ d) :
    (∀ (η₁ η₂ : ℝ) (h₁0 : 0 ≤ η₁) (h₁1 : η₁ ≤ 1) (h₂0 : 0 ≤ η₂) (h₂1 : η₂ ≤ 1)
      (X : Matrix (Fin d) (Fin d) ℂ),
      (omega d η₁ h₁0 h₁1).apply ((omega d η₂ h₂0 h₂1).apply X) =
        (omega d (η₁ + η₂ - η₁ * η₂) (by nlinarith [mul_nonneg h₂0 (sub_nonneg.2 h₁1)])
          (by nlinarith [mul_nonneg (sub_nonneg.2 h₁1) (sub_nonneg.2 h₂1)])).apply X) ∧
    (∀ (η : ℝ) (h0 : 1 / 2 ≤ η) (h1 : η ≤ 1) (X : Matrix (Fin d) (Fin d) ℂ),
      (omega d η (by linarith) h1).apply X =
        (omega d (2 * η - 1) (by linarith) (by linarith)).apply
          ((omega d (1 / 2) (by norm_num) (by norm_num)).apply X)) := by
  have hd2 : 2 ≤ d := by omega
  have key : ∀ (η₁ η₂ : ℝ) (h₁0 : 0 ≤ η₁) (h₁1 : η₁ ≤ 1) (h₂0 : 0 ≤ η₂) (h₂1 : η₂ ≤ 1)
      (h₃0 : 0 ≤ η₁ + η₂ - η₁ * η₂) (h₃1 : η₁ + η₂ - η₁ * η₂ ≤ 1)
      (X : Matrix (Fin d) (Fin d) ℂ),
      (omega d η₁ h₁0 h₁1).apply ((omega d η₂ h₂0 h₂1).apply X) =
        (omega d (η₁ + η₂ - η₁ * η₂) h₃0 h₃1).apply X := by
    intro η₁ η₂ h₁0 h₁1 h₂0 h₂1 h₃0 h₃1 X
    ext i j
    rw [omega_apply_entry d hd2 η₁ h₁0 h₁1, omega_apply_entry d hd2 η₂ h₂0 h₂1,
      omega_apply_entry d hd2 η₂ h₂0 h₂1, omega_apply_entry d hd2 _ h₃0 h₃1]
    have hc : ∀ k : Fin d, cf d η₁ k * cf d η₂ k = cf d (η₁ + η₂ - η₁ * η₂) k := by
      intro k
      unfold cf
      split_ifs
      · rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by linarith),
          show (1 - η₁) * (1 - η₂) = 1 - (η₁ + η₂ - η₁ * η₂) by ring]
      · ring
    have hone : cf d η₂ ⟨1, by omega⟩ * cf d η₂ ⟨1, by omega⟩ = ((1 - η₂ : ℝ) : ℂ) := by
      unfold cf
      rw [if_pos rfl, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have hone0 : ¬ ((⟨1, by omega⟩ : Fin d).val = 0 ∧ (⟨1, by omega⟩ : Fin d).val = 0) := by
      simp
    rw [if_neg hone0, hone]
    by_cases hij : i.val = 0 ∧ j.val = 0
    · rw [if_pos hij, if_pos hij, if_pos hij]
      have h1 : ∀ (η : ℝ) (k : Fin d), k.val = 0 → cf d η k = 1 := by
        intro η k hk; unfold cf; rw [if_neg (by omega)]
      rw [h1 η₁ i hij.1, h1 η₁ j hij.2, h1 η₂ i hij.1, h1 η₂ j hij.2,
        h1 (η₁ + η₂ - η₁ * η₂) i hij.1, h1 (η₁ + η₂ - η₁ * η₂) j hij.2]
      push_cast
      ring
    · rw [if_neg hij, if_neg hij, if_neg hij, ← hc i, ← hc j]
      ring
  refine ⟨fun η₁ η₂ h₁0 h₁1 h₂0 h₂1 X => key η₁ η₂ h₁0 h₁1 h₂0 h₂1 _ _ X, ?_⟩
  intro η h0 h1 X
  have hη : (2 * η - 1) + 1 / 2 - (2 * η - 1) * (1 / 2) = η := by ring
  rw [key (2 * η - 1) (1 / 2) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by rw [hη]; linarith) (by rw [hη]; exact h1) X]
  rw [omega_congr d ((2 * η - 1) + 1 / 2 - (2 * η - 1) * (1 / 2)) η hη _ _ (by linarith) h1]
