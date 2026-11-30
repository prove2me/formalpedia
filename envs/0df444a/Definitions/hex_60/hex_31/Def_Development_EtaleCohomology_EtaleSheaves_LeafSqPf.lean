-- Prove2me | Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafSqPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:12.971726+00:00
-- url     : https://prove2.me/theorems/603199ef-d5ac-536a-bd3a-fd01b4c1aa91
-- title:
--   Leaf Sq Pf
-- statement:
--   Definitions and structural lemmas for Leaf Sq Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSqPf.lean

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf
namespace LateralTheory.E.LeafSqPf
def LeafSqFree : Prop := ∀ (R : Type) [CommRing R] {P U E' E : PSh} (fst : P ⟶ U) (snd : P ⟶ E') (f : U ⟶ E) [Mono f]
  (g : E' ⟶ E), IsPullback fst snd f g →
  (∀ (T : Scheme.{0}) (y : E.obj (op T)), EtLoc T fun V k =>
    (∃ u : U.obj (op V), f.app (op V) u = E.map k.op y) ∨ ∃ a : E'.obj (op V), g.app (op V) a = E.map k.op y) →
  (∀ (T : Scheme.{0}) (a b : E'.obj (op T)), g.app (op T) a = g.app (op T) b → EtLoc T fun V k =>
    E'.map k.op a = E'.map k.op b ∨ ∃ u : U.obj (op V), f.app (op V) u = E.map k.op (g.app (op T) a)) →
  IsPushout ((free R).map snd) ((free R).map fst) ((free R).map g) ((free R).map f)
abbrev PMod (R : Type) [CommRing R] : Type 2 := Scheme.{0}ᵒᵖ ⥤ ModuleCat.{1} (ULift.{1} R)
def LocOnto {R : Type} [CommRing R] {MB MC MD : PMod R} (c : MB ⟶ MD) (d : MC ⟶ MD) : Prop :=
  ∀ (T : Scheme.{0}) (z : MD.obj (op T)), EtLoc T fun V k =>
    ∃ (x : MB.obj (op V)) (y : MC.obj (op V)), (c.app (op V)).hom x + (d.app (op V)).hom y = (MD.map k.op).hom z
def LocKer {R : Type} [CommRing R] {MA MB MC MD : PMod R} (a : MA ⟶ MB) (b : MA ⟶ MC) (c : MB ⟶ MD) (d : MC ⟶ MD) :
    Prop :=
  ∀ (T : Scheme.{0}) (x : MB.obj (op T)) (y : MC.obj (op T)), (c.app (op T)).hom x + (d.app (op T)).hom y = 0 →
    EtLoc T fun V k => ∃ w : MA.obj (op V), (a.app (op V)).hom w = (MB.map k.op).hom x ∧
      (b.app (op V)).hom w = -(MC.map k.op).hom y
def LeafSheafPush : Prop := ∀ (R : Type) [CommRing R] {MA MB MC MD : PMod R} (a : MA ⟶ MB) (b : MA ⟶ MC)
  (c : MB ⟶ MD) (d : MC ⟶ MD), a ≫ c = b ≫ d → LocOnto c d → LocKer a b c d →
  IsPushout ((presheafToSheaf Scheme.etaleTopology.{0} _).map a) ((presheafToSheaf Scheme.etaleTopology.{0} _).map b) ((presheafToSheaf Scheme.etaleTopology.{0} _).map c)
    ((presheafToSheaf Scheme.etaleTopology.{0} _).map d)
def LeafFreeLoc : Prop := ∀ (R : Type) [CommRing R] {P U E' E : PSh} (fst : P ⟶ U) (snd : P ⟶ E') (f : U ⟶ E) [Mono f]
  (g : E' ⟶ E), IsPullback fst snd f g →
  (∀ (T : Scheme.{0}) (y : E.obj (op T)), EtLoc T fun V k =>
    (∃ u : U.obj (op V), f.app (op V) u = E.map k.op y) ∨ ∃ a : E'.obj (op V), g.app (op V) a = E.map k.op y) →
  (∀ (T : Scheme.{0}) (a b : E'.obj (op T)), g.app (op T) a = g.app (op T) b → EtLoc T fun V k =>
    E'.map k.op a = E'.map k.op b ∨ ∃ u : U.obj (op V), f.app (op V) u = E.map k.op (g.app (op T) a)) →
  LocOnto ((freeP R).map g) ((freeP R).map f) ∧
    LocKer ((freeP R).map snd) ((freeP R).map fst) ((freeP R).map g) ((freeP R).map f)
end LateralTheory.E.LeafSqPf


