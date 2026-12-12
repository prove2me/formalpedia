-- Prove2me | solution 2 for ChiralCurvatureRectification.hadamard_sinh_antisymmetry
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:03:01.497705+00:00
-- url     : https://prove2.me/submissions/1581672e-628e-4581-a9e5-6fe4c3ca0d57

import Mathlib
import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (ra rc : Int) (alpha_ac alpha_ca : ZOmega)
    (hskew : alpha_ca = ZOmega.neg (ZOmega.conj alpha_ac)) :
    (rc * rc - ra * ra = -(ra * ra - rc * rc)) ∧
    (ra * ra - ra * ra = 0) ∧
    ZOmega.scale (rc * rc - ra * ra) alpha_ca =
      ZOmega.conj (ZOmega.scale (ra * ra - rc * rc) alpha_ac) := by
  subst hskew
  refine ⟨by ring, by ring, ?_⟩
  obtain ⟨a, b⟩ := alpha_ac
  simp only [ZOmega.neg, ZOmega.conj, ZOmega.scale]
  congr 1 <;> ring
