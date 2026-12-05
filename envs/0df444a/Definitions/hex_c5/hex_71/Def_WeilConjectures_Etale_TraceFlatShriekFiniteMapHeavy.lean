-- Prove2me | Definitions.hex_c5.hex_71.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
-- name    : WeilConjectures_Etale_TraceFlatShriekFiniteMapHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:54:54.085787+00:00
-- url     : https://prove2.me/theorems/c571d51e-2ebf-5e50-bc6e-91a57f59b373
-- title:
--   The comparison map $(f\circ a)_!\to f_*a_!$
-- statement:
--   - `sectionSupportedUnit`: the map $a^{*}\to p_*b^{*}$ supported on the section $d$ (through $d_*=d_!$).
--   - `shriekCompFiniteUnit a f`: the map $\mathrm{id}\to(f\circ a)^{*}f_*a_!$ through the graph square.
--   - `shriekCompFiniteMap a f`: its adjoint $(f\circ a)_!\to f_*a_!$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Definitions.hex_bf.hex_91.Def_WeilConjectures_Etale_TraceFlatShriekFiniteMap

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison map $(f\circ a)_!\to f_*a_!$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.TraceFlat

section Section

variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
    (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)

set_option backward.isDefEq.respectTransparency.types false in

/-- The map `a^* ⟶ p_* b^*` supported on the section `d`. -/
def sectionSupportedUnit : smallEtalePullback a ⟶ smallEtalePullback b ⋙ smallEtalePushforward p := by
  let A := smallEtalePullback a
  let B := smallEtalePullback b
  let R := restr d
  let D := smallEtalePushforward d
  let Q := smallEtalePushforward p
  exact (Functor.rightUnitor A).inv ≫ Functor.whiskerLeft A (sectionPushIso d p hd).inv ≫
    (Functor.associator A D Q).inv ≫ Functor.whiskerRight
      ((Functor.isoWhiskerRight (sectionRestrIso d b a ha) D).hom ≫
        (Functor.associator B R D).hom ≫
        Functor.whiskerLeft B
          (Functor.whiskerLeft R (ShriekFin.clopenIso d).inv ≫ (shriekAdj d).counit) ≫
        (Functor.rightUnitor B).hom) Q

end Section

variable {V C X : Scheme.{0}} (a : V ⟶ C) [Etale a] (f : C ⟶ X) [IsFinite f]
  [Etale (a ≫ f)]

/-- The map `id ⟶ (a ≫ f)^* f_* a_!` built from the graph square. -/
def shriekCompFiniteUnit :
    𝟭 (SmallEtaleAbelianSheaf V) ⟶
      (shriek a ⋙ smallEtalePushforward f) ⋙ smallEtalePullback (a ≫ f) :=
  let p := finiteShriekGraphLeft a f
  let b := finiteShriekGraphRight a f
  let d := finiteShriekGraph a f
  let H : IsPullback b p f (a ≫ f) := (IsPullback.of_hasPullback (a ≫ f) f).flip
  (shriekAdj a).unit ≫ Functor.whiskerLeft (shriek a) (restrIsoPullback a).hom ≫
    Functor.whiskerLeft (shriek a) (sectionSupportedUnit d p b a
      (finiteShriekGraph_left a f) (finiteShriekGraph_right a f)) ≫
    Functor.whiskerLeft (shriek a) (bcIso H).inv ≫ (Functor.associator _ _ _).inv

/-- The comparison `(a ≫ f)_! ⟶ f_* ∘ a_!`. -/
def shriekCompFiniteMap : shriek (a ≫ f) ⟶ shriek a ⋙ smallEtalePushforward f :=
  let L := shriek (a ≫ f)
  let A := (shriekAdj (a ≫ f)).ofNatIsoRight (restrIsoPullback (a ≫ f))
  let T := shriek a ⋙ smallEtalePushforward f
  (Functor.leftUnitor L).inv ≫ Functor.whiskerRight (shriekCompFiniteUnit a f) L ≫
    (Functor.associator T _ L).hom ≫ Functor.whiskerLeft T A.counit ≫
    (Functor.rightUnitor T).hom

end WeilConjectures.Etale.TraceFlat


