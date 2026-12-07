-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.extended_progeny_discount_matches_chapter_eight
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:18:42.047219+00:00
-- url     : https://prove2.me/submissions/de704e7d-cf0d-413a-89e7-f79a5a210c9b

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extendedProgenyLaplace)
set_option autoImplicit false


theorem solution
    (q : Time) (τ : WithTop Time) :
    extendedProgenyLaplace q (show Mass from τ) =
      ENNReal.ofReal (discountedAt (q : ℝ) τ) := by
  cases τ with
  | top =>
    by_cases hq : q = 0
    · simp [extendedProgenyLaplace, discountedAt, hq]
      rfl
    · have hq' : ((q : ℝ≥0∞)) ≠ 0 := by exact_mod_cast hq
      simp [extendedProgenyLaplace, discountedAt, hq, Kyprianou.Ch10.Immigration.expNegExtended,
        ENNReal.mul_top hq']
      intro h
      exact absurd (ENNReal.mul_top hq') h
  | coe t =>
    by_cases hq : q = 0
    · subst hq
      simp [extendedProgenyLaplace, discountedAt]
    · have h1 : ((q : ℝ≥0∞) * (show Mass from ((t : Time) : WithTop Time))) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
      simp only [extendedProgenyLaplace, hq, if_false, Kyprianou.Ch10.Immigration.expNegExtended, h1]
      simp [discountedAt, ENNReal.toReal_mul]
