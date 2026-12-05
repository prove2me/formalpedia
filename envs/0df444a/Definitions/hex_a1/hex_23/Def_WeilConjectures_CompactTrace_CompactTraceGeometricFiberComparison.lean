-- Prove2me | Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
-- name    : WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:28.458008+00:00
-- url     : https://prove2.me/theorems/a123de64-a762-5c83-9a7b-7bf1f7d25c45
-- title:
--   The trace of an étale open in compactly supported coefficients, at geometric fibres
-- statement:
--   Let $j:U\to W$ and $a:W\to P$ be étale morphisms of schemes and $\Lambda$ an abelian group. Write $\Lambda_T$ for the constant sheaf on $T$.
--
--   - `sourceCoefficient` $=a_!j_!\Lambda_U$, `targetCoefficient` $=a_!\Lambda_W$, and `supportedTrace` $:a_!j_!\Lambda_U\to a_!\Lambda_W$, the image under $a_!$ of the trace $j_!\Lambda_U\to\Lambda_W$ (counit of $j_!\dashv j^*$); `openSourceIso`: $(a\circ j)_!\Lambda_U\cong a_!j_!\Lambda_U$;
--   - for $g:Y\to P$, the same objects on the fibre product (`sourceFiberCoefficient`, `targetFiberCoefficient`, `fiberTrace`) and the base change isomorphisms $g^*a_!j_!\Lambda_U\cong\dots$, $g^*a_!\Lambda_W\cong\dots$ (`sourceFiberIso`, `targetFiberIso`);
--   - for $f:P\to S$, a separably closed field $\Omega$, a geometric point $s:\operatorname{Spec}\Omega\to S$ and $q\in\mathbb N$: `stalkTrace` and `openStalkTrace`, the maps induced by the trace on the stalks $(R^qf_*a_!j_!\Lambda_U)_s\to(R^qf_*a_!\Lambda_W)_s$;
--   - `stalkToPulledStalkIso`, `stalkBaseChangeNat`, `stalkBaseChange`: the stalk at $s$ as the stalk of the pullback to $\operatorname{Spec}\Omega$, and the base change map $(R^qf_*F)_s\to (R^q f_{s*}F|_{P_s})_s$ to the geometric fibre;
--   - `cohomologyToStalk`: for $c:Y\to\operatorname{Spec}\Omega$, the map $H^q(Y,F)\to(R^qc_*F)_{\bar s}$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Theorem 8.7 (1), base change for direct images with proper support, p. 91 (PDF p. 107). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs
import Definitions.hex_8a.hex_83.Def_WeilConjectures_PoincareDuality_TraceFKHigherGlobalSectionCoefficient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace of an étale open in compactly supported coefficients, at geometric fibres -/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.P1Proper.ElemFib (extTopEquiv)
open WeilConjectures.PoincareDuality.TraceFK (higherGlobalSectionHom etaleAug genTransition)
open WeilConjectures.HigherDirectImage.Sp (tP)
namespace WeilConjectures.CompactTrace

/-- The coefficient `a_! j_! Λ` on `P`. -/
abbrev sourceCoefficient {U W P : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (j : U ⟶ W) [hj : Etale j] (Lambda : Ab.{1}) :=
  (shriek a).obj ((shriek j).obj (const U Lambda))

/-- The coefficient `a_! Λ` on `P`. -/
abbrev targetCoefficient {W P : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (Lambda : Ab.{1}) := (shriek a).obj (const W Lambda)

/-- The map `a_! j_! Λ ⟶ a_! Λ` induced by the trace of the étale morphism `j`. -/
def supportedTrace {U W P : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (j : U ⟶ W) [hj : Etale j] (Lambda : Ab.{1}) :
    sourceCoefficient a j Lambda ⟶ targetCoefficient a Lambda :=
  (shriek a).map (etaleAug j Lambda)

/-- The coefficient `a_! Λ` formed on the fibre product over `g`. -/
abbrev targetFiberCoefficient {W P Y : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (g : Y ⟶ P) (Lambda : Ab.{1}) :=
  (shriek (pullback.snd a g)).obj (const (pullback a g) Lambda)

/-- The coefficient `a_! j_! Λ` formed on the fibre products over `g`. -/
abbrev sourceFiberCoefficient {U W P Y : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (j : U ⟶ W) [hj : Etale j] (g : Y ⟶ P) (Lambda : Ab.{1}) :=
  (shriek (pullback.snd a g)).obj
    ((shriek (pullback.snd j (pullback.fst a g))).obj
      (const (pullback j (pullback.fst a g)) Lambda))

/-- The trace map formed on the fibre products over `g`. -/
def fiberTrace {U W P Y : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (j : U ⟶ W) [hj : Etale j] (g : Y ⟶ P) (Lambda : Ab.{1}) :
    sourceFiberCoefficient a j g Lambda ⟶ targetFiberCoefficient a g Lambda :=
  (shriek (pullback.snd a g)).map
    (etaleAug (pullback.snd j (pullback.fst a g)) Lambda)

/-- The base change isomorphism for `a_! Λ` along `g`. -/
def targetFiberIso {W P Y : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (g : Y ⟶ P) (Lambda : Ab.{1}) :
    (smallEtalePullback g).obj (targetCoefficient a Lambda) ≅
      targetFiberCoefficient a g Lambda :=
  (shriekBaseChangeIso a g).app (const W Lambda) ≪≫
    (shriek (pullback.snd a g)).mapIso (constIso (pullback.fst a g) Lambda)

/-- The base change isomorphism for `a_! j_! Λ` along `g`. -/
def sourceFiberIso {U W P Y : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (j : U ⟶ W) [hj : Etale j] (g : Y ⟶ P) (Lambda : Ab.{1}) :
    (smallEtalePullback g).obj (sourceCoefficient a j Lambda) ≅
      sourceFiberCoefficient a j g Lambda :=
  (shriekBaseChangeIso a g).app ((shriek j).obj (const U Lambda)) ≪≫
    (shriek (pullback.snd a g)).mapIso
      ((shriekBaseChangeIso j (pullback.fst a g)).app (const U Lambda) ≪≫
        (shriek (pullback.snd j (pullback.fst a g))).mapIso
          (constIso (pullback.fst j (pullback.fst a g)) Lambda))

/-- The isomorphism `(j ≫ a)_! Λ ≅ a_! j_! Λ`. -/
def openSourceIso {U W P : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (j : U ⟶ W) [hj : Etale j] (Lambda : Ab.{1}) :
    (shriek (j ≫ a)).obj (const U Lambda) ≅ sourceCoefficient a j Lambda :=
  (shriekCompIso j a).app (const U Lambda)

/-- The map induced by the trace on stalks at `s` of the higher direct images under `f`. -/
def stalkTrace {U W P S : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (j : U ⟶ W) [hj : Etale j] (f : P ⟶ S)
    {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ S) (q : ℕ) (Lambda : Ab.{1}) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage f q).obj (sourceCoefficient a j Lambda))) →+
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage f q).obj (targetCoefficient a Lambda))) :=
  ((Scheme.pointSmallEtale s).sheafFiber.map
    ((higherDirectImage f q).map (supportedTrace a j Lambda))).hom

/-- The stalk at `s` as the stalk at the identity point of the pullback along `s`. -/
def stalkToPulledStalkIso {S : Scheme.{0}} {Omega : Type}
    [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ S) :
    (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1}) ≅
      smallEtalePullback s ⋙
        (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber :=
  eqToIso (congrArg
    (fun t : Spec (.of Omega) ⟶ S => (Scheme.pointSmallEtale t).sheafFiber (A := Ab.{1}))
    (Category.id_comp s).symm) ≪≫ sheafFiberPullbackIso s (𝟙 _)

/-- The base change transformation from stalks of higher direct images at `s` to the cohomology of the geometric fibre. -/
def stalkBaseChangeNat {P S : Scheme.{0}} (f : P ⟶ S)
    {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ S) (q : ℕ) :
    higherDirectImage f q ⋙ (Scheme.pointSmallEtale s).sheafFiber (A := Ab.{1}) ⟶
      smallEtalePullback (pullback.fst f s) ⋙
        (higherDirectImage (pullback.snd f s) q ⋙
          (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber) :=
  Functor.whiskerLeft (higherDirectImage f q) (stalkToPulledStalkIso s).hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      (higherDirectImageBaseChangeNat (IsPullback.of_hasPullback f s) q)
      (Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber ≫
    (Functor.associator _ _ _).hom

/-- The component at `F` of the base change transformation to the geometric fibre. -/
abbrev stalkBaseChange {P S : Scheme.{0}} (f : P ⟶ S)
    {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ S) (q : ℕ) (F : SmallEtaleAbelianSheaf P) :=
  (stalkBaseChangeNat f s q).app F

/-- The map from the étale cohomology of `Y` over `Spec Ω` to the stalk of its higher direct image at the identity point. -/
def cohomologyToStalk {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    {Y : Scheme.{0}} (c : Y ⟶ Spec (.of Omega)) (q : ℕ)
    (F : SmallEtaleAbelianSheaf Y) :
    SmallEtaleCohomology Y F q →+
      ToType ((Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).sheafFiber.obj
        ((higherDirectImage c q).obj F)) :=
  ((Scheme.pointSmallEtale (𝟙 (Spec (.of Omega)))).toPresheafFiber (topEtale _)
    (tP (𝟙 (Spec (.of Omega)))) ((higherDirectImage c q).obj F).obj).hom.comp
      ((higherGlobalSectionHom c q F).comp (extTopEquiv F q).symm.toAddMonoidHom)

/-- The map on stalks of higher direct images induced by the trace, with source `(j ≫ a)_! Λ`. -/
def openStalkTrace {U W P S : Scheme.{0}} (a : W ⟶ P) [ha : Etale a]
    (j : U ⟶ W) [hj : Etale j] (f : P ⟶ S)
    {Omega : Type} [hOmega : Field Omega] [hClosed : IsSepClosed Omega]
    (s : Spec (.of Omega) ⟶ S) (q : ℕ) (Lambda : Ab.{1}) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage f q).obj ((shriek (j ≫ a)).obj (const U Lambda)))) →+
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj
      ((higherDirectImage f q).obj (targetCoefficient a Lambda))) :=
  ((Scheme.pointSmallEtale s).sheafFiber.map
    ((higherDirectImage f q).map (genTransition a j Lambda))).hom

end WeilConjectures.CompactTrace


