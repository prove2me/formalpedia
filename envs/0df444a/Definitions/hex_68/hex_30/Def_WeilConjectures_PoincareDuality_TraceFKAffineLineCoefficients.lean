-- Prove2me | Definitions.hex_68.hex_30.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineCoefficients
-- name    : WeilConjectures_PoincareDuality_TraceFKAffineLineCoefficients
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:34:56.354968+00:00
-- url     : https://prove2.me/theorems/68306b1b-a0a1-40f5-bbfa-e6459fde1168
-- title:
--   Constant sheaves on the affine line in the projective line
-- statement:
--   $\mathbb A^1_A$ is the complement of the section at infinity of $\mathbb P^1_A$ (`affineLineOpenIso`), and extension by zero of constant sheaves is compatible with it.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_38.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineExcision
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constant sheaves on the affine line in the projective line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Finiteness (infι isClosedImmersion_infι)
open WeilConjectures.TraceFormula.Additivity (shriekEqIso shriekIsoOfIso)

namespace WeilConjectures.PoincareDuality.TraceFK

variable (A : Type) [CommRing A]

local instance instIsClosedImmersionInfι : IsClosedImmersion (infι A) := isClosedImmersion_infι A

private theorem affineLine_open_range :
    Set.range (P1.ιU A) = Set.range (jCompl (infι A)) :=
  (affineLine_range A).trans (Scheme.Opens.range_ι (openCompl (infι A))).symm

/-- `𝔸¹_A` is the complement of the section at infinity of `ℙ¹_A`. -/
private def affineLineOpenIso : Spec (.of (Polynomial A)) ≅ (openCompl (infι A)).toScheme :=
  IsOpenImmersion.isoOfRangeEq (P1.ιU A) (jCompl (infι A)) (affineLine_open_range A)

set_option backward.isDefEq.respectTransparency.types false in

/-- Extension by zero of constant sheaves from `𝔸¹_A`, through this identification. -/
def affineLine_coefficients :
    Const (Spec (.of (Polynomial A))) ⋙ shriek (P1.ιU A) ≅
      (Const (P1 A) ⋙ restr (jCompl (infι A))) ⋙ shriek (jCompl (infι A)) := by
  let j := jCompl (infι A)
  let e := affineLineOpenIso A
  have he : e.hom ≫ j = P1.ιU A :=
    IsOpenImmersion.isoOfRangeEq_hom_fac (P1.ιU A) j (affineLine_open_range A)
  let a := Functor.isoWhiskerLeft (Const (Spec (.of (Polynomial A)))) (shriekIsoOfIso e) ≪≫
    smallEtalePullbackConstantIso e.inv
  let b := Functor.isoWhiskerLeft (Const (P1 A)) (restrIsoPullback j) ≪≫
    smallEtalePullbackConstantIso j
  exact Functor.isoWhiskerLeft _ (shriekEqIso he.symm ≪≫ shriekCompIso e.hom j) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (a ≪≫ b.symm) _

end WeilConjectures.PoincareDuality.TraceFK


