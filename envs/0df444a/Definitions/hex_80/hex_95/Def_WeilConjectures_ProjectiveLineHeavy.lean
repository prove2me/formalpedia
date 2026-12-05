-- Prove2me | Definitions.hex_80.hex_95.Def_WeilConjectures_ProjectiveLineHeavy
-- name    : WeilConjectures_ProjectiveLineHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:52.234166+00:00
-- url     : https://prove2.me/theorems/809561e6-5181-5606-8cb0-5425fb01294e
-- title:
--   The standard charts of $\mathbb P^1$ commute with base change
-- statement:
--   For $A\to A'$, the two standard charts $\mathbb A^1\to\mathbb P^1$ commute with the base change map $\mathbb P^1_{A'}\to\mathbb P^1_A$ and $\operatorname{Spec}A'[T]\to\operatorname{Spec}A[T]$ (`ιU_bcMap`, `ιV_bcMap`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_a6.hex_28.Thm_WeilConjectures_ProjLine_chartiota_bcMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The standard charts of $\mathbb P^1$ commute with base change -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace WeilConjectures.ProjLine

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

open CommRingCat (ofHom)

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

open P1Over

section P1

attribute [local instance] ULift.algebra'

variable (A : Type u) [CommRing A]

namespace P1

section baseChange

variable (A' : Type u) [CommRing A'] [Algebra A A']

theorem ιU_bcMap :
    ιU A' ≫ bcMap A A' = Spec.map (ofHom (Polynomial.mapRingHom (algebraMap A A'))) ≫ ιU A :=
  WeilConjectures.ProjLine.chartiota_bcMap _ _ _ _ _ _

theorem ιV_bcMap :
    ιV A' ≫ bcMap A A' = Spec.map (ofHom (Polynomial.mapRingHom (algebraMap A A'))) ≫ ιV A :=
  WeilConjectures.ProjLine.chartiota_bcMap _ _ _ _ _ _

end baseChange

end P1

end P1

end WeilConjectures.ProjLine


