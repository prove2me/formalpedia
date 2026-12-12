-- Prove2me | solution 1 for ChiralCurvatureRectification.hadamard_sinh_antisymmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:01:15.681479+00:00
-- url     : https://prove2.me/submissions/5db41c7c-7920-48d6-9413-c59d0ab4578e

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (ra rc : Int) (alpha_ac alpha_ca : ZOmega)
    (hskew : alpha_ca = ZOmega.neg (ZOmega.conj alpha_ac)) :
    (rc * rc - ra * ra = -(ra * ra - rc * rc)) ∧
    (ra * ra - ra * ra = 0) ∧
    ZOmega.scale (rc * rc - ra * ra) alpha_ca =
      ZOmega.conj (ZOmega.scale (ra * ra - rc * rc) alpha_ac) := by
  refine ⟨by grind, by grind, ?_⟩
  subst hskew
  cases alpha_ac with
  | mk a b =>
    unfold ZOmega.scale ZOmega.neg ZOmega.conj
    simp only [ZOmega.mk.injEq]
    constructor <;> grind
