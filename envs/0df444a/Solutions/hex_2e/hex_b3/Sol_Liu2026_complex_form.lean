-- Prove2me | solution 1 for Liu2026.complex_form
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T14:41:41.446047+00:00
-- url     : https://prove2.me/submissions/b5c4d291-6230-43f2-8b5a-e3f26d6fc061

import Theorems.hex_22.hex_96.Thm_Liu2026_main_frame
import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
open Liu2026

open Matrix

private lemma splitScalar {n : ℕ} (Q : Matrix (Fin n) (Fin 2) ℂ) (X : Matrix (Fin n) (Fin n) ℂ)
    (h : ScalarOn Q (X + Xᴴ)) (g : ScalarOn Q (Complex.I • (X - Xᴴ))) :
    ∃ z : ℂ, Qᴴ * X * Q = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨((a:ℂ) - Complex.I*b)/2,?_⟩
  rw [Matrix.mul_add,Matrix.add_mul] at ha
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul] at hb
  have e := congrArg (fun Y : Matrix (Fin 2) (Fin 2) ℂ => (-Complex.I) • Y) hb
  simp only [smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at e
  rw [div_eq_inv_mul,mul_smul,sub_smul,← ha]
  rw [sub_eq_add_neg,← neg_smul,← e]
  module
private lemma skewHerm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (Complex.I • (X - Xᴴ)).IsHermitian := by
  simp [Matrix.IsHermitian,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,neg_smul]; module

theorem solution (r n : ℕ) (T : Fin r → Matrix (Fin n) (Fin n) ℂ) (hn : 2 * r + 2 ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, IsFrame Q ∧
      ∀ l, ∃ z : ℂ, Qᴴ * T l * Q = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  let A := Fin.append (fun l => T l + (T l)ᴴ) (fun l => Complex.I • (T l - (T l)ᴴ))
  have h (j) : (A j).IsHermitian := by
    refine Fin.addCases (fun l => ?_) (fun l => ?_) j
    · simp [A,Matrix.IsHermitian,add_comm]
    · simpa only [A,Fin.append_right] using skewHerm (T l)
  obtain ⟨Q,hQ,hc⟩ := main_frame (r+r) n A h (by omega)
  refine ⟨Q,hQ,fun l => splitScalar Q (T l) ?_ ?_⟩
  · simpa only [A,Fin.append_left] using hc (Fin.castAdd r l)
  · simpa only [A,Fin.append_right] using hc (Fin.natAdd r l)

