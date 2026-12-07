-- Prove2me | Definitions.hex_1c.hex_c7.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy4
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteCalcHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:38:13.707158+00:00
-- url     : https://prove2.me/theorems/1cc7072a-535e-5774-9888-9b46d7ad31ee
-- title:
--   The unit for $f_*a_!$ through the graph square
-- statement:
--   Let $a:V\to C$ be étale, $f:C\to X$ finite with $a\circ f$ étale (universe $0$); write $P=V\times_XC$ (along $f\circ a$ and $f$) with projections $p:P\to V$, $b:P\to C$, and $d:V\to P$ the graph of $a$ (open and closed). The unit $G\to(f\circ a)^{*}f_*a_!G$ followed by base change equals the unit of $a_!\dashv a^{*}$ followed by the section-supported unit of the graph square (`compFiniteUnit_after_bc`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
--
--   **Formalization Note.** Declarations of this bundle carry a local limit `set_option maxHeartbeats 400000 in`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
import Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The unit for $f_*a_!$ through the graph square -/

open private WeilConjectures.Etale.TraceFlat.cancel_unit_tail from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private cancel_unit_tail from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

section Square

variable {P V C X : Scheme.{0}} {b : P ⟶ C} {p : P ⟶ V} {f : C ⟶ X}
  {g : V ⟶ X} (h : IsPullback b p f g) [IsFinite f]
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end Square

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private cancel_unit_tail from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

local notation "p" => finiteShriekGraphLeft a f
local notation "b" => finiteShriekGraphRight a f
local notation "d" => finiteShriekGraph a f
local notation "s" => u ≫ (a ≫ f)

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency.types false in
lemma compFiniteUnit_after_bc (G : SmallEtaleAbelianSheaf V) :
    (shriekCompFiniteUnit a f).app G ≫ (bcIso (finiteShriekSquare a f)).hom.app ((shriek a).obj G) =
      ((shriekAdj a).unit.app G ≫ (restrIsoPullback a).hom.app ((shriek a).obj G)) ≫
        (sectionSupportedUnit d p b a (finiteShriekGraph_left a f) (finiteShriekGraph_right a f)).app
          ((shriek a).obj G) := by
  let H := (shriek a).obj G
  let E := (bcIso (finiteShriekSquare a f)).app H
  let η := (shriekAdj a).unit.app G
  let r := (restrIsoPullback a).hom.app H
  let x := (sectionSupportedUnit d p b a (finiteShriekGraph_left a f) (finiteShriekGraph_right a f)).app H
  change (η ≫ r ≫ x ≫ E.inv ≫ 𝟙 _) ≫ E.hom = (η ≫ r) ≫ x
  exact cancel_unit_tail η r x E

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TraceFlat
open private cancel_unit_tail from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

section Section

variable {P : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (hd : d ≫ p = 𝟙 V)

end Section
end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private cancel_unit_tail from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private cancel_unit_tail from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V C X : Scheme.{0}} (a : V ⟶ C) [IsOpenImmersion a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ X)

variable (u : Spec (.of K) ⟶ V)

end WeilConjectures.Etale.TraceFlat

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat
open private cancel_unit_tail from Definitions.hex_78.hex_5c.Def_WeilConjectures_Etale_TraceFlatShriekFiniteCalc

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)] {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)


end WeilConjectures.Etale.TraceFlat


