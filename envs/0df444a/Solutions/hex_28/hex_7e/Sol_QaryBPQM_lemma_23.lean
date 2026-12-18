-- Prove2me | solution 1 for QaryBPQM.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:50:08.456757+00:00
-- url     : https://prove2.me/submissions/61dd5f17-5c65-493f-9bb0-eb7d402540fc

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Theorems.hex_10.hex_e3.Thm_QaryBPQM_lemma_8
import Theorems.hex_bf.hex_18.Thm_QaryBPQM_lemma_13

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 23: the Holevo information of the bit-node combination of two
symmetric PSCs is the entropy of the cyclic convolution of their normalized eigen lists. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι₁ ι₂ : Type} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (ψ₁ : ZMod q → EuclideanSpace ℂ ι₁) (ψ₂ : ZMod q → EuclideanSpace ℂ ι₂)
    (lam₁ lam₂ : ZMod q → ℝ) (hψ₁ : IsSymPSC ψ₁) (hψ₂ : IsSymPSC ψ₂)
    (hlam₁ : HasEigenList ψ₁ lam₁) (hlam₂ : HasEigenList ψ₂ lam₂) :
    holevo (bitComb (pureChan ψ₁) (pureChan ψ₂)) =
      shannon (cconv (normEigen lam₁) (normEigen lam₂)) := by
  obtain ⟨h1, hsym, hE, _⟩ := QaryBPQM.lemma_13 hq ψ₁ ψ₂ lam₁ lam₂ hψ₁ hψ₂ hlam₁ hlam₂
  rw [h1, (QaryBPQM.lemma_8 hq _ (bitEigen lam₁ lam₂) hsym hE).1]
  congr 1
  funext j
  simp only [normEigen, bitEigen, cconv]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  field_simp
