-- Prove2me | solution 1 for Liu2026.ksq
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:35:48.54089+00:00
-- url     : https://prove2.me/submissions/a8b1aa5e-a144-450f-8476-d96779aaa8b8

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
set_option autoImplicit false
set_option autoImplicit false
namespace Liu2026
open Matrix
open scoped ComplexOrder

theorem ct2 (a b c d : ℂ) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ =
      !![(starRingEnd ℂ) a, (starRingEnd ℂ) c; (starRingEnd ℂ) b, (starRingEnd ℂ) d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem smul2 (r a b c d : ℂ) :
    r • (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![r * a, r * b; r * c, r * d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem eq2 {a b c d e f g h : ℂ} (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![e, f; g, h] := by
  subst h1 h2 h3 h4; rfl

theorem herm2 {a b c d : ℂ} (h : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian) :
    (starRingEnd ℂ) a = a ∧ (starRingEnd ℂ) b = c ∧ (starRingEnd ℂ) d = d := by
  unfold Matrix.IsHermitian at h
  rw [ct2] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h 1) 0
  · simpa using congrFun (congrFun h 1) 1

theorem ksq_arch (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsHermitian) (ht : K.trace = 0) :
    K * K = ((nsq K / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Matrix.eta_fin_two K] at hK ht ⊢
  obtain ⟨ha, hb, -⟩ := herm2 hK
  rw [trace_fin_two_of] at ht
  have hd : K 1 1 = - K 0 0 := by linear_combination ht
  rw [Complex.conj_eq_iff_re] at ha
  rw [← hb, hd, ← ha]
  unfold nsq
  simp only [ct2, mul_fin_two, trace_fin_two_of, Matrix.one_fin_two, smul2, map_neg,
    Complex.conj_conj, Complex.conj_ofReal]
  apply eq2 <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;> ring

end Liu2026

open Matrix

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Liu2026 in
theorem solution (K : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsHermitian) (ht : K.trace = 0) :
    K * K = ((nsq K / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  apply Liu2026.ksq_arch <;> assumption
