-- Prove2me | Definitions.hex_e6.hex_2e.Def_RNotes_PartI_Chapter05_Entry_5_4_1
-- name    : RNotes_PartI_Chapter05_Entry_5_4_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:19:39.902292+00:00
-- url     : https://prove2.me/theorems/e62e0628-8b1b-55df-b3b4-90432dbed181
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.Entry_5_4_1
-- statement:
--   Support module `RNotes.PartI.Chapter05.Entry_5_4_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.Entry_5_4_1 of the rnote repository at 70aab5fc.

import Definitions.hex_d8.hex_36.Def_RNotes_PartI_Chapter05_ClassInvariantDefs
import Definitions.hex_d6.hex_cc.Def_RNotes_PartI_Chapter05_ClassInvariantAlgebra
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
import Definitions.hex_78.hex_c2.Def_RNotes_PartI_Chapter05_ClassInvariantValues

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.4.1 (Lost Notebook p. 47)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 138,
one-based PDF page 146.

*Entry 5.4.1.* If `K'/K = √47` and `t := t_47 := 2^{1/3} (k_47 k'_47)^{1/12}`, then
`1 - t/(1 - t^2/(1 - t^3/(1 - t^4/1))) = 0`.                         (5.4.4)
Furthermore,
`t_47 = √2 e^{-π√47/24} (q_47; -q_47)_∞`,                              (5.4.5)
where `q_47 = e^{-π√47}` (Section 5.4, `q_n := exp(-π√n)`).

Encoding: `k` is any singular modulus `k_47` (`IsSingularModulus 47 k`);
`(a;b)_∞` is `RNotes.qPochhammerInfinity a b` over `ℂ` (convergent for
`|b| < 1`).

Numerical check (mpmath, 40 digits; `k = θ_2^2/θ_3^2`, `k' = θ_4^2/θ_3^2` at
`q = e^{-π√47}`): (5.4.4) residual `1.0e-40`, (5.4.5) residual `1.1e-41`.
Verdict: TRUE.

Proof: Via ClassInvariantAlgebra.cf47 (Q17639).
-/

namespace RNotes.PartI.Chapter05.Entry_5_4_1

open RNotes RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ClassInvariantAlgebra

/-- `t_47 = 2^{1/3} (k k')^{1/12}`. -/
noncomputable def t (k : ℝ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * (k * compl k) ^ ((1 : ℝ) / 12)

/-- t_47 satisfies the algebraic equation u^5 + 2*u^4 + 2*u^3 + u^2 - 1 = 0. -/
theorem t_eqn (k : ℝ) (hk : IsSingularModulus 47 k) :
    t k ^ 5 + 2 * t k ^ 4 + 2 * t k ^ 3 + t k ^ 2 - 1 = 0 := by
  have hscale : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 6) =
      Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (1 : ℝ) / 3 + 1 / 6 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have ht : t k = ClassInvariantValues.productValue 47 := by
    unfold t
    rw [ClassInvariantBridge.singular_modulus_product_real 47 k (by norm_num) hk]
    calc
      _ = Real.sqrt 2 * Real.exp (-Real.pi * Real.sqrt 47 / 24) *
          ThetaConstants.realQPoch (ThetaConstants.ratioNome (Real.sqrt 47))
            (-(ThetaConstants.ratioNome (Real.sqrt 47))) := by
        simp only [← mul_assoc, hscale]
      _ = ClassInvariantValues.productValue 47 := by
        simp only [ClassInvariantValues.productValue, ThetaConstants.realQPoch,
          ThetaConstants.ratioNome, Complex.ofReal_neg]
  rw [ht]
  exact ClassInvariantValues.productValue47_eqn

/-- t_47 is positive. -/
theorem t_pos (k : ℝ) (hk : IsSingularModulus 47 k) : 0 < t k := by
  obtain ⟨hk0, hk1, _⟩ := hk
  have hsq : k ^ 2 < 1 :=
    pow_lt_one₀ hk0.le hk1 (by norm_num)
  have hc : 0 < RNotes.PartI.Chapter05.ClassInvariantDefs.compl k := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.compl
    exact Real.sqrt_pos.2 (sub_pos.mpr hsq)
  unfold t
  exact mul_pos
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    (Real.rpow_pos_of_pos (mul_pos hk0 hc) _)

/-- Entry 5.4.1, (5.4.4). -/
theorem entry_5_4_1_cf (k : ℝ) (hk : IsSingularModulus 47 k) :
    1 - t k / (1 - t k ^ 2 / (1 - t k ^ 3 / (1 - t k ^ 4 / 1))) = 0 := by
  have hpos := t_pos k hk
  have heq := t_eqn k hk
  exact cf47 (t k) hpos heq

/-- Entry 5.4.1, (5.4.5). -/
theorem entry_5_4_1_product (k : ℝ) (hk : IsSingularModulus 47 k) :
    ((t k : ℝ) : ℂ) =
      (Real.sqrt 2 : ℂ) * (Real.exp (-Real.pi * Real.sqrt 47 / 24) : ℂ) *
        qPochhammerInfinity (Real.exp (-Real.pi * Real.sqrt 47) : ℂ)
          (-(Real.exp (-Real.pi * Real.sqrt 47) : ℂ)) := by
  have hscale : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 6) =
      Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (1 : ℝ) / 3 + 1 / 6 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hscaleC :
      Complex.ofReal ((2 : ℝ) ^ ((1 : ℝ) / 3)) *
        Complex.ofReal ((2 : ℝ) ^ ((1 : ℝ) / 6)) = (Real.sqrt 2 : ℂ) := by
    simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal hscale
  unfold t
  rw [Complex.ofReal_mul,
    ClassInvariantBridge.singular_modulus_product 47 k (by norm_num) hk]
  simp only [← mul_assoc, hscaleC]

end RNotes.PartI.Chapter05.Entry_5_4_1


