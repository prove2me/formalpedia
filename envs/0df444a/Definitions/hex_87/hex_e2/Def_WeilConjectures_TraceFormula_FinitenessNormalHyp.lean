-- Prove2me | Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp
-- name    : WeilConjectures_TraceFormula_FinitenessNormalHyp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:37:04.659589+00:00
-- url     : https://prove2.me/theorems/87e23bdd-2fc2-5322-9f45-18a51d161214
-- title:
--   Normalized covers of the projective line and the radicial hypotheses
-- statement:
--   For $i_0:D_0\to\mathbb P^1_A$ closed, $p:U'\to\mathbb P^1_A\setminus D_0$ and an $A$-algebra $B$:
--   - `UB`, `jB`, `U'B`, `pB`: base changes to $\mathbb P^1_B$; `XB` the normalization of $\mathbb P^1_B$ in $U'_B$, with `πB`, `hB`, `toNormB`;
--   - `GoodCompactification`: `XB` is smooth of relative dimension 1 over $B$ and the complement of $U'_B$ is a closed subscheme finite étale over $B$;
--   - `RadicialData K A a` (structure): an integrally closed domain $A'$ finite and radicial over $A_a$;
--   - `ElemFibOfFiniteEtale` (structure): radicial data, a finite étale $A'\to A''$ and a good compactification presenting the cover as an elementary fibration;
--   - `NormalizationFiniteHyp`, `RadicialSmoothHyp`: finiteness of normalizations over $\mathbb P^1_B$, and existence of elementary fibrations after a radicial extension.
--
--   **Formalization Note.** Instances: $\mathbb P^1_B$ locally noetherian for $B$ noetherian; `jB` open immersion; `pB` finite; the composite quasi-compact and quasi-separated; finiteness and noetherianity of `R.A'`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_2b.hex_f0.Def_WeilConjectures_P1Proper_ElemFib
import Definitions.hex_5c.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Normalized covers of the projective line and the radicial hypotheses -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine WeilConjectures.P1Proper.ElemFib

set_option backward.isDefEq.respectTransparency.types false

/-- `ℙ¹_B` is locally noetherian for `B` noetherian. Registered as an instance. -/
instance isLocallyNoetherian_P1 (B : Type) [CommRing B] [IsNoetherianRing B] :
    IsLocallyNoetherian (P1 B) :=
  LocallyOfFiniteType.isLocallyNoetherian (P1.π B)

section BaseChange

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (B : Type) [CommRing B] [Algebra A B]

/-- The base change to `ℙ¹_B` of the complement of `D₀`. -/
abbrev UB : Scheme.{0} := pullback (jCompl i0) (P1.bcMap A B)

/-- The open immersion `UB ⟶ ℙ¹_B`. -/
abbrev jB : UB i0 B ⟶ P1 B := pullback.snd _ _

/-- The base change of the cover `U'` to `ℙ¹_B`. -/
abbrev U'B : Scheme.{0} := pullback p (pullback.fst (jCompl i0) (P1.bcMap A B))

/-- The base-changed cover `U'B ⟶ UB`. -/
abbrev pB : U'B i0 p B ⟶ UB i0 B := pullback.snd _ _

/-- `jB` is an open immersion. Registered as an instance. -/
instance instIsOpenImmersionJB : IsOpenImmersion (jB i0 B) := inferInstance

variable [IsFinite p]

/-- `pB` is finite. Registered as an instance. -/
instance instIsFinitePB : IsFinite (pB i0 p B) := inferInstance

variable [IsNoetherianRing B]

/-- `pB ≫ jB` is quasi-compact. Registered as an instance. -/
instance instQuasiCompactCompSchemePBJB : QuasiCompact (pB i0 p B ≫ jB i0 B) := inferInstance

/-- `pB ≫ jB` is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedCompSchemePBJB : QuasiSeparated (pB i0 p B ≫ jB i0 B) := inferInstance

/-- The normalization of `ℙ¹_B` in the cover `U'B`. -/
abbrev XB : Scheme.{0} := (pB i0 p B ≫ jB i0 B).normalization

/-- The map `XB ⟶ ℙ¹_B`. -/
abbrev πB : XB i0 p B ⟶ P1 B := (pB i0 p B ≫ jB i0 B).fromNormalization

/-- The structure map `XB ⟶ Spec B`. -/
abbrev hB : XB i0 p B ⟶ Spec (.of B) := πB i0 p B ≫ P1.π B

/-- The open inclusion `U'B ⟶ XB`. -/
abbrev toNormB : U'B i0 p B ⟶ XB i0 p B := (pB i0 p B ≫ jB i0 B).toNormalization

/-- `XB` is a smooth relative curve over `B` whose boundary is finite étale over `B`. -/
def GoodCompactification : Prop :=
  SmoothOfRelativeDimension 1 (hB i0 p B) ∧
    ∃ (Z : Scheme.{0}) (i : Z ⟶ XB i0 p B), IsClosedImmersion i ∧
      Set.range i = (Set.range (toNormB i0 p B))ᶜ ∧ IsFinite (i ≫ hB i0 p B) ∧
        Etale (i ≫ hB i0 p B)

end BaseChange

/-- An integrally closed domain `A'` finite and radicial over `A_a`, with compatible `K`-structure. -/
structure RadicialData (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A] (a : A) where

  A' : Type
  [commRing : CommRing A']
  [isDomain : IsDomain A']
  [isIntegrallyClosed : IsIntegrallyClosed A']
  [algebraLoc : Algebra (Localization.Away a) A']
  [algebra : Algebra A A']
  [tower : IsScalarTower A (Localization.Away a) A']
  [algebraK : Algebra K A']
  [towerK : IsScalarTower K A A']

  finite : Module.Finite (Localization.Away a) A'

  surjective : Surjective (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) A')))

  universallyInjective :
    UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap (Localization.Away a) A')))

  pow_mem : ∀ b : A', ∃ n : ℕ,
    b ^ ringExpChar A ^ n ∈ (algebraMap (Localization.Away a) A').range

attribute [instance] RadicialData.commRing RadicialData.isDomain RadicialData.isIntegrallyClosed
  RadicialData.algebraLoc RadicialData.algebra RadicialData.tower RadicialData.algebraK
  RadicialData.towerK

namespace RadicialData

variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {a : A}
  (R : RadicialData K A a)

/-- `R.A'` is finite over `A_a`. Registered as an instance. -/
instance instFiniteAwayA_prime : Module.Finite (Localization.Away a) R.A' := R.finite

/-- `R.A'` is of finite type over `K`. Registered as an instance. -/
instance instFiniteTypeA_prime [Algebra.FiniteType K A] : Algebra.FiniteType K R.A' :=
  have : Algebra.FiniteType A R.A' := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType A (Localization.Away a)) inferInstance
  Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A) this

/-- `R.A'` is noetherian. Registered as an instance. -/
instance instIsNoetherianRingA_primeOfFiniteType [Algebra.FiniteType K A] : IsNoetherianRing R.A' :=
  Algebra.FiniteType.isNoetherianRing K R.A'

end RadicialData

/-- Normalization of a reduced scheme of finite type over `ℙ¹_B` is finite. -/
def NormalizationFiniteHyp : Prop :=
  ∀ (k : Type) [Field k] (B : Type) [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
    {X : Scheme.{0}} (f : X ⟶ P1 B) [IsReduced X] [LocallyOfFiniteType f] [QuasiCompact f]
    [QuasiSeparated f], IsFinite f.fromNormalization

/-- After a radicial extension, a finite étale cover of `ℙ¹_A \ D₀` is an elementary fibration. -/
def RadicialSmoothHyp : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (A : Type) [CommRing A] [IsDomain A] [Algebra K A]
    [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
    [IsFinite (i0 ≫ P1.π A)] [Etale (i0 ≫ P1.π A)] {U' : Scheme.{0}}
    (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p] [IsIntegral U'],
    ∃ (a : A) (_ : a ≠ 0) (R : RadicialData K A a), GoodCompactification i0 p R.A'

/-- An elementary fibration presentation of a finite étale cover of `ℙ¹_A \ D₀`. -/
structure ElemFibOfFiniteEtale (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A]
    {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] {U' : Scheme.{0}}
    (p : U' ⟶ (openCompl i0).toScheme) where

  a : A
  ne_zero : a ≠ 0

  rad : RadicialData K A a

  A'' : Type
  [commRing₂ : CommRing A'']
  [algebra₂ : Algebra rad.A' A'']
  finite₂ : Module.Finite rad.A' A''
  etale₂ : Algebra.Etale rad.A' A''
  [algebraK₂ : Algebra K A'']
  [towerK₂ : IsScalarTower K rad.A' A'']
  finiteType₂ : Algebra.FiniteType K A''

  D : ElemFibData A''
  smooth : SmoothOfRelativeDimension 1 D.f
  geometricallyIntegral : GeometricallyIntegral D.f

  Z : Scheme.{0}
  i : Z ⟶ D.X
  isClosedImmersion : IsClosedImmersion i
  isFinite_i : IsFinite (i ≫ D.f)
  etale_i : Etale (i ≫ D.f)

  e : (openCompl i).toScheme ≅ U'B i0 p rad.A'

  isPullback : IsPullback (e.hom ≫ pB i0 p rad.A') (jCompl i) (jB i0 rad.A')
    (D.π ≫ P1.bcMap rad.A' A'')

attribute [instance] ElemFibOfFiniteEtale.commRing₂ ElemFibOfFiniteEtale.algebra₂
  ElemFibOfFiniteEtale.algebraK₂ ElemFibOfFiniteEtale.towerK₂
  ElemFibOfFiniteEtale.finiteType₂ ElemFibOfFiniteEtale.smooth
  ElemFibOfFiniteEtale.geometricallyIntegral ElemFibOfFiniteEtale.isClosedImmersion
  ElemFibOfFiniteEtale.isFinite_i ElemFibOfFiniteEtale.etale_i

end WeilConjectures.TraceFormula.Finiteness


