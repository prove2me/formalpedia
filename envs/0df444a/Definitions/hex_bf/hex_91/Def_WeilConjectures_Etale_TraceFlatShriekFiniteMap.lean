-- Prove2me | Definitions.hex_bf.hex_91.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMap
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteMap
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:09.757467+00:00
-- url     : https://prove2.me/theorems/bf91d8c5-bc22-5f23-a26e-7585c20e9987
-- title:
--   Isomorphisms attached to an open and closed section
-- statement:
--   For $d:V\to P$ open and closed with $p\circ d=\mathrm{id}_V$ and $b\circ d=a$: `sectionPushIso`: $p_*d_*\cong\mathrm{id}$; `sectionRestrIso`: $a^{*}\cong d^{*}b^{*}$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a3.hex_35.Def_WeilConjectures_Etale_TraceFlatShriekFiniteGraph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Isomorphisms attached to an open and closed section -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Section

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
    (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)

/-- `p_* ∘ d_* ≅ id` for a section `d` of `p`. -/
def sectionPushIso :
    smallEtalePushforward d ⋙ smallEtalePushforward p ≅ 𝟭 (SmallEtaleAbelianSheaf V) :=
  smallEtalePushforwardComp d p ≪≫ eqToIso (congrArg (fun g ↦ smallEtalePushforward g) hd) ≪≫
    smallEtalePushforwardId V

/-- `a^* ≅ d^* ∘ b^*` when `d ≫ b = a`. -/
def sectionRestrIso :
    smallEtalePullback a ≅ smallEtalePullback b ⋙ restr d :=
  eqToIso (congrArg (fun g ↦ smallEtalePullback g) ha.symm) ≪≫ smallEtalePullbackComp d b ≪≫
    Functor.isoWhiskerLeft (smallEtalePullback b) (restrIsoPullback d).symm

end Section

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

end WeilConjectures.Etale.TraceFlat


