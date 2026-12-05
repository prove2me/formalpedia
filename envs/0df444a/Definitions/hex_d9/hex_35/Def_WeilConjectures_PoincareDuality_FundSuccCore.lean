-- Prove2me | Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
-- name    : WeilConjectures_PoincareDuality_FundSuccCore
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T18:19:32.607159+00:00
-- url     : https://prove2.me/theorems/d9355c86-3812-5a61-a44b-7255938c0f20
-- title:
--   Base change of an elementary fibration along étale maps of the base
-- statement:
--   For an elementary fibration $D$ over $B$ with open $e:W\to D.X$ and $\varphi:B\to B'$: the base changes `bcP`, `bcW`, `bcE`, `bcW₀`, `bcJ₀`, `bcPi`, the higher compactly supported direct images `bcHigher`, and `RelStepConclusion`: the relative form of the fundamental lemma after an étale base change.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7f.hex_ed.Def_WeilConjectures_PoincareDuality_FundSuccElemFib
import Definitions.hex_dc.hex_73.Def_WeilConjectures_PoincareDuality_FundSuccElemFibBC
import Definitions.hex_35.hex_60.Def_WeilConjectures_PoincareDuality_FundSuccHcLeray
import Definitions.hex_bc.hex_ac.Def_WeilConjectures_PoincareDuality_FundSuccLCLerayForgetCoefficients
import Definitions.hex_7f.hex_9f.Def_WeilConjectures_PoincareDuality_FundSuccLerayNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of an elementary fibration along étale maps of the base -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib WeilConjectures.HigherDirectImage.Curve

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Rel

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e]

/-- The base change of the fibration along `Spec B' ⟶ Spec B`. -/
abbrev bcP {B' : Type} [CommRing B'] (φ : B →+* B') : Scheme.{0} :=
  pullback D.f (Spec.map (CommRingCat.ofHom φ))

/-- The base change of the open `W`. -/
abbrev bcW {B' : Type} [CommRing B'] (φ : B →+* B') : Scheme.{0} :=
  pullback e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ)))

/-- The open immersion of `bcW` into `bcP`. -/
abbrev bcE {B' : Type} [CommRing B'] (φ : B →+* B') : bcW D e φ ⟶ bcP D φ :=
  pullback.snd e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ)))

/-- Higher compactly supported direct images of the base-changed open over `Spec B'`. -/
abbrev bcHigher {B' : Type} [CommRing B'] (φ : B →+* B') (q : ℕ) :
    SmallEtaleAbelianSheaf (bcW D e φ) ⥤ SmallEtaleAbelianSheaf (Spec (.of B')) :=
  RfShriek.higher (bcE D e φ) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))) q

/-- The base change of an étale `W₀ ⟶ W`. -/
abbrev bcW₀ {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) {B' : Type} [CommRing B'] (φ : B →+* B') :
    Scheme.{0} :=
  pullback j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))))

/-- The étale map `bcW₀ ⟶ bcW`. -/
abbrev bcJ₀ {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) {B' : Type} [CommRing B'] (φ : B →+* B') :
    bcW₀ D e j₀ φ ⟶ bcW D e φ :=
  pullback.snd j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))))

/-- The relative form of the fundamental lemma after an étale base change of `B`. -/
def RelStepConclusion {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] (ν : ℕ) (w₀ : W₀) : Prop :=
  ∃ (B' : Type) (_ : CommRing B') (φ : B →+* B') (_ : φ.Etale) (U₂ : Scheme.{0})
    (j₂ : U₂ ⟶ bcW₀ D e j₀ φ) (_ : Etale j₂) (u₂ : U₂),
    IsAffine U₂ ∧ pullback.fst j₀ _ (j₂ u₂) = w₀ ∧
    (∀ q, q ≠ 2 → (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j₂ ν) = 0) ∧
    ∃ (α : (bcHigher D e φ 2).obj (shriekGen ℓ (j₂ ≫ bcJ₀ D e j₀ φ) ν) ⟶
        shriekGen ℓ (𝟙 (Spec (.of B'))) ν)
      (β : shriekGen ℓ (𝟙 (Spec (.of B'))) ν ⟶
        (bcHigher D e φ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ) ν)),
      α ≫ β = (bcHigher D e φ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) j₂ ν)

end Rel

/-- Compactly supported cohomology relative to the compactified base. -/
abbrev hcRel {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
    [IsOpenImmersion e] {Sb Zs : Scheme.{0}} (iS : Zs ⟶ Sb) [IsClosedImmersion iS]
    (eS : Spec (.of B) ⟶ (openCompl iS).toScheme) [IsIso eS] {F G : SmallEtaleAbelianSheaf W}
    (φ : F ⟶ G) (q p : ℕ) :=
  hcMap iS ((shriek eS).map ((RfShriek.higher e D.f q).map φ)) p

section E6

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] {B' : Type} [CommRing B']
  (φ : B →+* B')

/-- The projection from `bcW₀` to `Spec B'`. -/
abbrev bcPi : bcW₀ D e j₀ φ ⟶ Spec (.of B') :=
  bcJ₀ D e j₀ φ ≫ bcE D e φ ≫ pullback.snd D.f (Spec.map (CommRingCat.ofHom φ))

/-- The composite map from a further base change to `W₀`. -/
abbrev bcJ₁ {U₂ : Scheme.{0}} (j₂ : U₂ ⟶ bcW₀ D e j₀ φ) {W'' : Scheme.{0}}
    (h'' : W'' ⟶ Spec (.of B')) : pullback (j₂ ≫ bcPi D e j₀ φ) h'' ⟶ W₀ :=
  pullback.fst (j₂ ≫ bcPi D e j₀ φ) h'' ≫ j₂ ≫
    pullback.fst j₀ (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ))))

variable [Etale (Spec.map (CommRingCat.ofHom φ))]

end E6

end WeilConjectures.PoincareDuality.FundSucc


