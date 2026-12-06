-- Prove2me | Definitions.hex_4d.hex_a6.Def_RNotes_PartIII_Chapter06_EulerConjugation
-- name    : RNotes_PartIII_Chapter06_EulerConjugation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:16:13.531327+00:00
-- url     : https://prove2.me/theorems/4da6672d-626a-5ff8-86fd-4c68821615fa
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.EulerConjugation
-- statement:
--   Support module `RNotes.PartIII.Chapter06.EulerConjugation` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.EulerConjugation of the rnote repository at 70aab5fc.

import Definitions.hex_b2.hex_7f.Def_RNotes_PartIII_Chapter06_EtaProductPhase
import Mathlib.Tactic.Linarith

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter06.EulerConjugation
open Complex
open scoped ComplexConjugate BigOperators

theorem conj_eulerProduct (q : ℂ) :
    conj (EtaProductPhase.eulerProduct q) = EtaProductPhase.eulerProduct (conj q) := by
  unfold EtaProductPhase.eulerProduct
  rw [Function.LeftInverse.map_tprod (fun n : ℕ => 1 - q ^ (n + 1))
    Complex.continuous_conj Complex.continuous_conj (fun z => Complex.conj_conj z)]
  apply tprod_congr
  intro n
  simp

theorem conj_q (z : ℂ) : conj (EtaProductPhase.q z) = EtaProductPhase.q (-conj z) := by
  unfold EtaProductPhase.q
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, conj_ofReal, conj_I]
  ring

theorem conj_halfPower {z : ℂ} (hz : 0 < z.re) :
    conj (z ^ (1 / 2 : ℂ)) = conj z ^ (1 / 2 : ℂ) := by
  have hu : z.arg < Real.pi / 2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have hn : z.arg ≠ Real.pi := by linarith [Real.pi_pos]
  simpa only [map_div₀, map_one, map_ofNat] using (Complex.conj_cpow z (1 / 2 : ℂ) hn).symm

end RNotes.PartIII.Chapter06.EulerConjugation


