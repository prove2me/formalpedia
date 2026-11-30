-- Prove2me | Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf
-- name    : Development_EtaleCohomology_EtaleSheaves_AugBijPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:03:43.267768+00:00
-- url     : https://prove2.me/theorems/db79d3e1-1121-4ef9-84ee-efc3b01354f5
-- title:
--   Aug Bij Pf
-- statement:
--   Definitions and structural lemmas for Aug Bij Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/AugBijPf.lean

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.E.AugBijPf
def Sep : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (T : Scheme.{0}) (ι : Type) (V : ι → Scheme.{0}) (g : ∀ i, V i ⟶ T),
  (∀ i, Etale (g i)) → (∀ t : T, ∃ i, ∃ v : V i, (g i).base v = t) →
  ∀ x y : Sec F T, (∀ i, Sec.res (g i) x = Sec.res (g i) y) → x = y
def Glue : Prop := ∀ (R : Type) [CommRing R] (F : Shv R) (T : Scheme.{0}) (ι : Type) (V : ι → Scheme.{0}) (g : ∀ i, V i ⟶ T),
  (∀ i, Etale (g i)) → (∀ t : T, ∃ i, ∃ v : V i, (g i).base v = t) →
  ∀ x : ∀ i, Sec F (V i), (∀ i j, Sec.res (pullback.fst (g i) (g j)) (x i) = Sec.res (pullback.snd (g i) (g j)) (x j)) →
  ∃ y : Sec F T, ∀ i, Sec.res (g i) y = x i
def LocSurj : Prop := ∀ (q : ℕ) (φ : ∀ T : Scheme.{0}, Sec (tw q 0) T →+ LocallyConstant T (ZMod q)),
  (∀ {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec (tw q 0) U), φ V (Sec.res g x) = (φ U x).comap g.base.hom) →
  (∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)), φ U (twGen 0 ζ) = 1) →
  ∀ T : Scheme.{0}, IsUnit (q : Γ(T, ⊤)) → ∀ f : LocallyConstant T (ZMod q),
  ∃ (ι : Type) (V : ι → Scheme.{0}) (g : ∀ i, V i ⟶ T), (∀ i, Etale (g i)) ∧ (∀ t : T, ∃ i, ∃ v : V i, (g i).base v = t) ∧
    ∀ i, ∃ y : Sec (tw q 0) (V i), φ (V i) y = f.comap (g i).base.hom
def LocInj : Prop := ∀ (q : ℕ) (φ : ∀ T : Scheme.{0}, Sec (tw q 0) T →+ LocallyConstant T (ZMod q)),
  (∀ {V U : Scheme.{0}} (g : V ⟶ U) (x : Sec (tw q 0) U), φ V (Sec.res g x) = (φ U x).comap g.base.hom) →
  (∀ (U : Scheme.{0}) (ζ : Prim q Γ(U, ⊤)), φ U (twGen 0 ζ) = 1) →
  ∀ T : Scheme.{0}, IsUnit (q : Γ(T, ⊤)) → ∀ x : Sec (tw q 0) T, φ T x = 0 →
  ∃ (ι : Type) (V : ι → Scheme.{0}) (g : ∀ i, V i ⟶ T), (∀ i, Etale (g i)) ∧ (∀ t : T, ∃ i, ∃ v : V i, (g i).base v = t) ∧
    ∀ i, Sec.res (g i) x = 0
def Root : Prop := ∀ (q : ℕ) (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) →
  ∃ (W : Scheme.{0}) (h : W ⟶ U), Etale h ∧ (∀ u : U, ∃ w : W, h.base w = u) ∧ Nonempty (Prim q Γ(W, ⊤))
def SecLoc : Prop := ∀ (R : Type) [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)) (T : Scheme.{0})
  (x : Sec (ofRings R M) T), ∃ (ι : Type) (V : ι → Scheme.{0}) (g : ∀ i, V i ⟶ T), (∀ i, Etale (g i)) ∧
    (∀ t : T, ∃ i, ∃ v : V i, (g i).base v = t) ∧ ∀ i, ∃ a : M.obj Γ(V i, ⊤), Sec.res (g i) x = ofRings.sec M (V i) a
def GenEq : Prop := ∀ (q : ℕ) (U : Scheme.{0}) (ξ ζ : Prim q Γ(U, ⊤)), twGen 0 ξ = twGen 0 ζ
def ZarPow : Prop := ∀ (q : ℕ) (U : Scheme.{0}) (ξ ζ : Prim q Γ(U, ⊤)) (u : U),
  ∃ (O : U.Opens) (a : (ZMod q)ˣ), u ∈ O ∧ (ξ.map O.ι.appTop.hom).1 = (ζ.map O.ι.appTop.hom).1 ^ (a : ZMod q).val
def LocPow : Prop := ∀ (q : ℕ) (A : Type) [CommRing A] [IsLocalRing A] (ξ ζ : Prim q A),
  ∃ a : (ZMod q)ˣ, ξ.1 = ζ.1 ^ (a : ZMod q).val
end LateralTheory.E.AugBijPf


