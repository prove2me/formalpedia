-- Prove2me | solution 1 for BN.MX_z0_z
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T07:47:35.905286+00:00
-- url     : https://prove2.me/submissions/c04606c3-1a0c-4fc9-99d0-f3e5b98bd6c7

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem solution (i : Fin k) :
    M (Xconfig s t ρ x) idxZ0 (idxZ i) = 0 := by
  set X := Xconfig s t ρ x with hXdef
  set a0 : ConfigIdx k p := idxZ0 with ha0
  set ai : ConfigIdx k p := idxZ i with hai
  have hne : a0 ≠ ai := by
    intro h
    have := congrArg (configIdxEquiv k p) h
    simp [a0, ai, idxZ0, idxZ] at this
  have hX : X a0 ai = -Real.sqrt (s i) := by
    simp [X, a0, ai, Xconfig, configVec, idxZ0, idxZ, z0, zVec, dotProduct, Fin.sum_univ_two]
  have hsymm : X ai a0 = X a0 ai := by
    simp only [X, Xconfig, dotProduct_comm]
  have hf : ∀ a b : ConfigIdx k p, (e a - e b) a0 * (e a - e b) ai =
      -((if a = a0 then (if b = ai then (1:ℝ) else 0) else 0) +
        (if a = ai then (if b = a0 then (1:ℝ) else 0) else 0)) := by
    intro a b
    simp only [e, Pi.sub_apply, Pi.single_apply]
    by_cases h1 : a = a0 <;> by_cases h2 : b = ai <;> by_cases h3 : a = ai <;> by_cases h4 : b = a0 <;>
      simp_all [eq_comm] <;> ring_nf <;> simp_all
  unfold M
  simp only [Matrix.add_apply, Matrix.hadamard_apply, Matrix.sum_apply, Matrix.smul_apply,
    vecMulVec_apply, smul_eq_mul, hf]
  simp only [mul_neg, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_neg_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hX]
  have hc : laplacianCoeff X a0 ai + laplacianCoeff X ai a0 =
      if X a0 ai < 0 then (X a0 ai) ^ 2 else 0 := by
    unfold laplacianCoeff
    rw [hsymm]
    rcases lt_or_gt_of_ne hne with h | h
    · have : ¬ ai < a0 := not_lt.mpr h.le
      by_cases hn : X a0 ai < 0 <;> simp [h, this, hn]
    · have : ¬ a0 < ai := not_lt.mpr h.le
      by_cases hn : X a0 ai < 0 <;> simp [h, this, hn]
  have : -Real.sqrt (s i) * -Real.sqrt (s i) - (laplacianCoeff X a0 ai + laplacianCoeff X ai a0) = 0 := by
    rw [hc, hX]
    by_cases hs : 0 < Real.sqrt (s i)
    · simp [show -Real.sqrt (s i) < 0 by linarith]; ring
    · have h0 : Real.sqrt (s i) = 0 := le_antisymm (not_lt.mp hs) (Real.sqrt_nonneg _)
      simp [h0]
  have hs1 : (∑ a, ∑ b, if a = a0 then (if b = ai then laplacianCoeff X a b else 0) else 0)
      = laplacianCoeff X a0 ai := by
    rw [Finset.sum_eq_single a0]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hs2 : (∑ a, ∑ b, if a = ai then (if b = a0 then laplacianCoeff X a b else 0) else 0)
      = laplacianCoeff X ai a0 := by
    rw [Finset.sum_eq_single ai]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [hs1, hs2]
  linarith

