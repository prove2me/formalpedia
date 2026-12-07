-- Prove2me | Definitions.hex_d9.hex_0c.Def_WeilConjectures_CurveTrace_LccShriekTransportHeavy1
-- name    : WeilConjectures_CurveTrace_LccShriekTransportHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:30.404144+00:00
-- url     : https://prove2.me/theorems/d90ce592-1fe4-5917-8433-a290296461a5
-- title:
--   Extension by zero of constant sheaves along isomorphic opens
-- statement:
--   `shriekConstIsoOfIso a M`: $a_!\underline M\cong\underline M$ for an isomorphism $a$; `shriekConstIsoOfRangeEq`: $j_!\underline M\cong j'_!\underline M$ for open immersions with the same image. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2d.hex_d1.Def_WeilConjectures_CurveTrace_PerfectFiniteCoefficients
import Definitions.hex_15.hex_16.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidIsoHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero of constant sheaves along isomorphic opens -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

variable {Y U X : Scheme.{0}}

/-- Extension by zero of a constant sheaf along an isomorphism. -/
def shriekConstIsoOfIso (a : Y ⟶ U) [IsIso a] (M : Ab.{1}) :
    (shriek a).obj (const Y M) ≅ const U M :=
  (shriekIsoPullbackInv (asIso a)).app _ ≪≫ constIso (inv a) M

/-- Extensions by zero of a constant sheaf along open immersions with the same image agree. -/
def shriekConstIsoOfRangeEq (j : Y ⟶ X) [IsOpenImmersion j]
    (j' : U ⟶ X) [IsOpenImmersion j'] (hr : Set.range j = Set.range j') (M : Ab.{1}) :
    (shriek j).obj (const Y M) ≅ (shriek j').obj (const U M) := by
  let e := IsOpenImmersion.isoOfRangeEq j j' hr
  have he : e.hom ≫ j' = j := IsOpenImmersion.isoOfRangeEq_hom_fac j j' hr
  exact (shriekEqIso he.symm).app _ ≪≫ (shriekCompIso e.hom j').app _ ≪≫
    (shriek j').mapIso (shriekConstIsoOfIso e.hom M)

variable [IsIntegral X] {Z : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]

end WeilConjectures.CurveTrace


