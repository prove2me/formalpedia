-- Prove2me | solution 1 for RoulletRioul2026.deriv_phi3
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:17:23.260341+00:00
-- url     : https://prove2.me/submissions/4e9dcfc6-4266-4203-91ae-d373a8b9c0d8

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace RoulletRioul2026

open Real Set Filter Topology


theorem sum_zmod3 (f : ZMod 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f

theorem phi3_eq : phi3 = fun s => negMulLog ((1 + 2 * s) / 3) + 2 * negMulLog ((1 - s) / 3) := by
  funext s
  simp (config := {decide := true}) only [phi3, ent, sum_zmod3, symDist, if_true, if_false]
  ring

theorem deriv_phi3_arch (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt phi3 (-(2 / 3 * log ((1 + 2 * s) / (1 - s)))) s := by
  obtain ⟨h0, h1⟩ := hs
  have ha : (1 + 2 * s) / 3 ≠ 0 := by positivity
  have hb : (1 - s) / 3 ≠ 0 := by
    have : 0 < 1 - s := by linarith
    positivity
  have d1 : HasDerivAt (fun u : ℝ => (1 + 2 * u) / 3) (2 / 3) s := by
    have := ((hasDerivAt_id s).const_mul 2).const_add 1 |>.div_const 3
    simpa using this
  have d2 : HasDerivAt (fun u : ℝ => (1 - u) / 3) (-1 / 3) s := by
    have := ((hasDerivAt_id s).const_sub 1).div_const 3
    simpa using this
  have e1 := (Real.hasDerivAt_negMulLog ha).comp s d1
  have e2 := ((Real.hasDerivAt_negMulLog hb).comp s d2).const_mul 2
  rw [phi3_eq]
  refine (e1.add e2).congr_deriv ?_
  rw [show (1 + 2 * s) / (1 - s) = ((1 + 2 * s) / 3) / ((1 - s) / 3) by field_simp,
    Real.log_div ha hb]
  ring


end RoulletRioul2026

open Real Set Filter Topology

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open RoulletRioul2026 in
theorem solution (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt phi3 (-(2 / 3 * log ((1 + 2 * s) / (1 - s)))) s := by
  apply RoulletRioul2026.deriv_phi3_arch <;> assumption
