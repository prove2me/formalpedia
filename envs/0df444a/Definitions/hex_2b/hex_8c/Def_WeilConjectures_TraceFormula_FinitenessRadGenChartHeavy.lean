-- Prove2me | Definitions.hex_2b.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessRadGenChartHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenChartHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:45.19659+00:00
-- url     : https://prove2.me/theorems/2b8c6cf1-5a7c-51c6-8068-625fe2616e7f
-- title:
--   Base change of the affine chart of the cover
-- statement:
--   $\operatorname{Spec}(B'[X]\otimes_{B_0[X]}$ `C0`$)$ is the pullback of the cover over $B'$ along the chart (`exists_isPullback_T`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a6.hex_28.Thm_WeilConjectures_ProjLine_chartiota_bcMap
import Definitions.hex_0c.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessRadGenChart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of the affine chart of the cover -/

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section Q

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B : Type) [CommRing B] [Algebra A B]

end Q

section BC

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

variable (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']

attribute [local instance] algPolyMap algC0 in

theorem exists_isPullback_T :
    ∃ w : Spec (.of (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) ⟶ U'B i0 p B',
      IsPullback w (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom))
        (pB i0 p B' ≫ jB i0 B') (cB i j hij B') := by
  have S3 := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct B0[X] B'[X] (C0 i0 p i j hij B0))
  have big := S3.flip.paste_horiz (isPullback_C0 i0 p i j hij B0)
  have hc : Spec.map (CommRingCat.ofHom (algebraMap B0[X] B'[X])) ≫ cB i j hij B0 =
      cB i j hij B' ≫ P1.bcMap B0 B' := (WeilConjectures.ProjLine.chartiota_bcMap _ B0 B' i j hij).symm
  rw [hc] at big
  exact ⟨_, IsPullback.of_right' big (isPullback_u'Map_comp i0 p B0 B')⟩

end BC

section ChartXB

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B']

end ChartXB

section C0Facts

attribute [local instance] ULift.algebra'

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p]
  (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]

variable (g0 : B0[X])
  (hg0 : (cB i j hij B0) ⁻¹' Set.range (jB i0 B0) = {x | g0 ∉ x.asIdeal})

end C0Facts

end WeilConjectures.TraceFormula.Finiteness


