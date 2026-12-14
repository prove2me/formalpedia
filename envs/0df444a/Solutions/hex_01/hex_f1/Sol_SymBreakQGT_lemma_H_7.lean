-- Prove2me | solution 1 for SymBreakQGT.lemma_H_7
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:47:47.368203+00:00
-- url     : https://prove2.me/submissions/d59a6d2a-abe9-474c-aac7-198412c1ac27

import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
open scoped ComplexOrder

theorem solution {m : Type*} [Fintype m] (A B : Matrix m m ℝ) (hA : Aᵀ = A) (hB : Bᵀ = -B)
    (h : (A.map (fun x : ℝ => (x : ℂ)) + Complex.I • B.map (fun x : ℝ => (x : ℂ))).PosSemidef) :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, (A.map (fun x : ℝ => (x : ℂ)) + (Complex.I * (t : ℂ)) • B.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  intro t ht
  let P := A.map (fun x : ℝ => (x : ℂ)) + Complex.I • B.map (fun x : ℝ => (x : ℂ))
  have hP : P.PosSemidef := h
  have hp : 0 ≤ (1 + t) / 2 := by linarith [ht.1]
  have hm : 0 ≤ (1 - t) / 2 := by linarith [ht.2]
  have combination := (hP.smul hp).add (hP.transpose.smul hm)
  convert combination using 1
  ext i j
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  have hji : B j i = - B i j := congrFun (congrFun hB i) j
  simp only [P, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.transpose_apply, hij, hji,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring
