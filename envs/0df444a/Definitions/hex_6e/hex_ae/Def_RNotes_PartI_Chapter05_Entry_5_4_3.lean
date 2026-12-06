-- Prove2me | Definitions.hex_6e.hex_ae.Def_RNotes_PartI_Chapter05_Entry_5_4_3
-- name    : RNotes_PartI_Chapter05_Entry_5_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:19:48.776224+00:00
-- url     : https://prove2.me/theorems/6eaed6d6-21ee-595c-8bef-f4165fc7a175
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_4_3
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_4_3 of the rnote repository at 70aab5fc.

import Definitions.hex_d8.hex_36.Def_RNotes_PartI_Chapter05_ClassInvariantDefs
import Definitions.hex_d6.hex_cc.Def_RNotes_PartI_Chapter05_ClassInvariantAlgebra
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_78.hex_c2.Def_RNotes_PartI_Chapter05_ClassInvariantValues

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.4.3 (Lost Notebook p. 47)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 139,
one-based PDF page 147.

*Entry 5.4.3.* If `t := t_23 := 2^{1/3} (k_23 k'_23)^{1/12}`, then
`1 - t^2/(1 - t^3/1) = 0`.   (5.4.16)

(The book notes that the value of `t` was not given by Ramanujan.)
Encoding: `k` is any singular modulus `k_23` (`IsSingularModulus 23 k`).

Numerical check (mpmath, 40 digits; `k = θ_2^2/θ_3^2`, `k' = θ_4^2/θ_3^2` at
`q = e^{-π√23}`): residual `2.3e-41`.  Verdict: TRUE.

Proof: Via ClassInvariantAlgebra.cf23 (Q17639).
-/

namespace RNotes.PartI.Chapter05.Entry_5_4_3

open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantAlgebra

/-- `t_23 = 2^{1/3} (k k')^{1/12}`. -/
noncomputable def t (k : ℝ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * (k * compl k) ^ ((1 : ℝ) / 12)

/-- t_23 satisfies the algebraic equation u^3 + u^2 - 1 = 0. -/
theorem t_eqn (k : ℝ) (hk : IsSingularModulus 23 k) :
    t k ^ 3 + t k ^ 2 - 1 = 0 := by
  have hscale : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 6) =
      Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (1 : ℝ) / 3 + 1 / 6 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have ht : t k = ClassInvariantValues.productValue 23 := by
    unfold t
    rw [ClassInvariantBridge.singular_modulus_product_real 23 k (by norm_num) hk]
    calc
      _ = Real.sqrt 2 * Real.exp (-Real.pi * Real.sqrt 23 / 24) *
          ThetaConstants.realQPoch (ThetaConstants.ratioNome (Real.sqrt 23))
            (-(ThetaConstants.ratioNome (Real.sqrt 23))) := by
        simp only [← mul_assoc, hscale]
      _ = ClassInvariantValues.productValue 23 := by
        simp only [ClassInvariantValues.productValue, ThetaConstants.realQPoch,
          ThetaConstants.ratioNome, Complex.ofReal_neg]
  rw [ht]
  exact ClassInvariantValues.productValue23_eqn

/-- t_23 is positive. -/
theorem t_pos (k : ℝ) (hk : IsSingularModulus 23 k) : 0 < t k := by
  have hk0 : 0 < k := hk.1
  have hk1 : k < 1 := hk.2.1
  have hk2 : k ^ 2 < 1 := by
    calc
      k ^ 2 = k * k := pow_two k
      _ < 1 * k := mul_lt_mul_of_pos_right hk1 hk0
      _ = k := one_mul k
      _ < 1 := hk1
  have hc : 0 < RNotes.PartI.Chapter05.ClassInvariantDefs.compl k := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    exact Real.sqrt_pos.2 (sub_pos.mpr hk2)
  unfold t
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    (Real.rpow_pos_of_pos (mul_pos hk0 hc) _)

/-- Entry 5.4.3. -/
theorem entry_5_4_3 (k : ℝ) (hk : IsSingularModulus 23 k) :
    1 - t k ^ 2 / (1 - t k ^ 3 / 1) = 0 := by
  have hpos := t_pos k hk
  have heq := t_eqn k hk
  exact cf23 (t k) hpos heq

end RNotes.PartI.Chapter05.Entry_5_4_3


