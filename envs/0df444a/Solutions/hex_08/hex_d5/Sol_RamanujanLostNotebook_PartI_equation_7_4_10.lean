-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_7_4_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:33:16.549406+00:00
-- url     : https://prove2.me/submissions/1609fa04-3f4e-41a7-8b25-5c4337b296d6

import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_5d.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Leading
import Definitions.hex_52.hex_a7.Def_RamanujanLostNotebook_PartI_ch07_ch07RLog
import Definitions.hex_79.hex_d2.Def_RamanujanLostNotebook_PartI_ch07_ch07RPrefix
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
import Definitions.hex_70.hex_f0.Def_RamanujanLostNotebook_PartI_ch07_ch07RSextic
import Definitions.hex_06.hex_28.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Proof
import Definitions.hex_c7.hex_1c.Def_RNotes_P2M_PartI_equation_7_4_10_aux
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_7_4_10`

Title: Editorial six-degree exponent expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Theorem (7.4.10), p. 194, eq. (7.4.10).
Follows from: only in part, from `RNotes.PartI.Chapter07.Entry_7_4_1_Proof.entry_7_4_1_cubic`. rnote proves only the cubic-order expansion for a>0: R a x - leadingFactor a * exp(exponentPrefix a x) = o(x^3); the node asks for six terms with O(x^7) for a>-1/4 (corrected 976a^6 coefficient). `Entry_7_4_1_Components.R_converges` gives convergence for a>0, x>0. Confidence high that it is only a weaker/lower-order match.
Difference: Order: rnote x^3 prefix with o(x^3) remainder; node six terms with O(x^7) (ch07RSextic).
Difference: Domain: rnote a>0; node real a>-1/4 (a=0 trivial, -1/4<a<0 not covered).
Difference: Form: rnote states the value `R a x - cubicApprox a x`; node states the normalized logarithm `ch07RLog a x - ch07RSextic a x` (log of R over rho(a)); passing needs rho>0 and exp(prefix) -> 1.
Difference: rnote `R` is a backward real tail limit (`limUnder`); platform `ch07RR` with `ch07CFConverges`; rnote gives no positivity conjunct (bound is private).
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a : ℝ) (ha : -1 / 4 < a) :
    (∀ x : ℝ, 0 < x → 0 < ch07RR a x ∧
      ch07CFConverges (ch07RRNumerator a x) (fun _ => 1) ((ch07RR a x : ℝ) : ℂ)) ∧
    (fun x : ℝ => ch07RLog a x - ch07RSextic a x)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ 7) := by
  refine ⟨(entry_7_4_1_factors).1 a ha, ?_⟩
  obtain ⟨S, ⟨hS, hSq⟩, -⟩ := FormalFactorsAux.square_exists_unique
  obtain ⟨F, ⟨hF, hEq⟩, -⟩ := FormalFactorsAux.fraction_exists_unique S hS
  have h1 := Eq7410.formal_log_error S hS hSq F hF hEq a ha
  have h2 := Eq7410.log_app_expansion S hS hSq F hF hEq (Real.sqrt (1+4*a)) (Eq7410.sqrt_pos_of a ha)
  have hsum := h1.add h2
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards with x
  have hρ : 2/(1+Real.sqrt (1+4*a)) = ch07Leading a := rfl
  rw [hρ, Eq7410.sextic_eq a x ha]
  ring_nf
