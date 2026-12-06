-- Prove2me | Definitions.hex_b2.hex_7f.Def_RNotes_PartIII_Chapter06_EtaProductPhase
-- name    : RNotes_PartIII_Chapter06_EtaProductPhase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:41:51.767021+00:00
-- url     : https://prove2.me/theorems/b27fda94-1725-5b22-aa44-42d33acd8808
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EtaProductPhase
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EtaProductPhase` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EtaProductPhase of the rnote repository at 70aab5fc.

import Definitions.hex_dc.hex_f3.Def_RNotes_PartIII_Chapter06_EtaSPhase
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EtaProductPhase
open Complex
open scoped BigOperators

noncomputable def q (z : ℂ) : ℂ := exp (2 * (Real.pi : ℂ) * I * z)
noncomputable def eulerProduct (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
/-- The literal product defining Dedekind eta, with the exponential prefactor simplified. -/
noncomputable def etaProduct (z : ℂ) : ℂ :=
  exp ((Real.pi : ℂ) * I * z / 12) * eulerProduct (q z)
noncomputable def tFactor : ℂ := exp ((Real.pi : ℂ) * I / 12)

theorem q_T (z : ℂ) : q (z + 1) = q z := by
  simp only [q, mul_add, mul_one]
  exact Complex.exp_periodic _

theorem q_double (z : ℂ) : q (2 * z) = q z ^ 2 := by
  rw [q, q, ← Complex.exp_nat_mul]
  congr 1
  ring

/-- Exact T multiplier of the defining eta product; no convergence hypothesis is needed. -/
theorem etaProduct_T (z : ℂ) : etaProduct (z + 1) = tFactor * etaProduct z := by
  unfold etaProduct
  rw [q_T]
  have h : (Real.pi : ℂ) * I * (z + 1) / 12 =
      (Real.pi : ℂ) * I / 12 + (Real.pi : ℂ) * I * z / 12 := by ring
  rw [h, Complex.exp_add]
  simp only [tFactor, mul_assoc]

theorem etaProduct_eq_pinned_definition (z : ℂ) : etaProduct z =
    exp (2 * (Real.pi : ℂ) * I * z / 24) *
      ∏' n : ℕ, (1 - (exp (2 * (Real.pi : ℂ) * I * z)) ^ (n + 1)) := by
  unfold etaProduct eulerProduct q
  congr 2
  ring

/-- The exponential prefactors cancel exactly in the overpartition eta quotient. -/
theorem etaQuotient_eq_eulerQuotient (z : ℂ) :
    etaProduct (2 * z) / etaProduct z ^ 2 = eulerProduct (q z ^ 2) / eulerProduct (q z) ^ 2 := by
  unfold etaProduct
  rw [q_double, mul_pow]
  have h : exp ((Real.pi : ℂ) * I * (2 * z) / 12) =
      exp ((Real.pi : ℂ) * I * z / 12) ^ 2 := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  rw [h]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (Complex.exp_ne_zero _))

/-- Exact cusp-zero eta-quotient inversion. The only producer is the full eta S law;
the principal multiplier is retained, including its phase. -/
theorem quotient_inversion_of_S (f : ℂ → ℂ)
    (hS : ∀ z : ℂ, 0 < z.im → f (-1 / z) = EtaSPhase.sFactor z * f z)
    {z : ℂ} (hz : 0 < z.im) :
    f (2 * z) / f z ^ 2 =
      (EtaSPhase.sFactor z ^ 2 / EtaSPhase.sFactor (2 * z)) *
        (f (-1 / (2 * z)) / f (-1 / z) ^ 2) := by
  have h2 : 0 < (2 * z).im := by simpa using mul_pos (by norm_num : (0 : ℝ) < 2) hz
  rw [hS (2 * z) h2, hS z hz, mul_pow]
  have hs := EtaSPhase.sFactor_ne_zero hz
  have hs2 := EtaSPhase.sFactor_ne_zero h2
  by_cases hf : f z = 0
  · simp [hf]
  · field_simp

end RNotes.PartIII.Chapter06.EtaProductPhase


