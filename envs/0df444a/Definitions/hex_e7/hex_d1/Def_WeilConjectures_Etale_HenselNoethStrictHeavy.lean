-- Prove2me | Definitions.hex_e7.hex_d1.Def_WeilConjectures_Etale_HenselNoethStrictHeavy
-- name    : WeilConjectures_Etale_HenselNoethStrictHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:37:07.48181+00:00
-- url     : https://prove2.me/theorems/e7d1209f-aca8-550b-b417-48a7b708f928
-- title:
--   The strict henselization of a noetherian local ring is noetherian
-- statement:
--   For a noetherian ring $A$ and a geometric point $s$, the strict henselization `OSh s` is a noetherian ring (instance `oSh_isNoetherianRing`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_HenselNoethStrict`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Stacks Project, Tag 06LJ; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Unramified.Locus
import Definitions.hex_4d.hex_f4.Def_WeilConjectures_Etale_AdicCompletionFlat
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent
import Definitions.hex_b4.hex_98.Def_WeilConjectures_Etale_HomogeneousInitialForms
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Theorems.hex_af.hex_9f.Thm_WeilConjectures_Etale_HenselNoeth_isNoetherianRing_OSh
import Definitions.hex_b9.hex_0d.Def_WeilConjectures_Etale_HenselNoethStrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The strict henselization of a noetherian local ring is noetherian -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.Etale.HenselNoeth

set_option backward.isDefEq.respectTransparency.types false

universe u

section Nbhd

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)

variable {s}

variable {R R0 : CommRingCat.{u}} {g : Spec R ⟶ S} [Etale g] {ψ : R ⟶ CommRingCat.of Ω}
  {h : Spec.map ψ ≫ g = s} {g0 : Spec R0 ⟶ S} [Etale g0] {ψ0 : R0 ⟶ CommRingCat.of Ω}
  {h0 : Spec.map ψ0 ≫ g0 = s}

variable (s)

end Nbhd

section Affine

variable {A : Type u} [CommRing A] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

instance oSh_isNoetherianRing [IsNoetherianRing A] : IsNoetherianRing (OSh s) := isNoetherianRing_OSh s

end Affine

end WeilConjectures.Etale.HenselNoeth


