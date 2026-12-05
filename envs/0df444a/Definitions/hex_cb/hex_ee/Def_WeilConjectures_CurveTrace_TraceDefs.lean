-- Prove2me | Definitions.hex_cb.hex_ee.Def_WeilConjectures_CurveTrace_TraceDefs
-- name    : WeilConjectures_CurveTrace_TraceDefs
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:40:44.298466+00:00
-- url     : https://prove2.me/theorems/cbeee535-3609-5d80-88f2-82b0ebf1b68a
-- title:
--   The terms of the trace formula
-- statement:
--   - `HasDerivedTrace A φ t`: $A$ is represented by a bounded complex of finite projective modules on which $\varphi$ has alternating trace $t$ in $R/[R,R]$; `derivedTrace`: that trace (zero if none).
--   - `IsCtf K`: $K$ has constructible cohomology sheaves, is bounded above and its stalks have Tor-amplitude in a fixed interval $[a,b]$; `constSheaf`, `constPlus`: the constant sheaf $\mathbb Z/n$; `pullbackPlus`, `singlePlus`.
--   - For $c:X\to\operatorname{Spec}\kappa$, $\kappa$ finite of characteristic $p$, and $j:U\to X$ open: `compactSections n c j K` $=R\Gamma_c(U_{\bar\kappa},K)$ through $X_{\bar\kappa}$; `compactFrobenius`: the $r$-th power of Frobenius on it; `compactTrace`: its trace.
--   - `RatPt r`: the points of $U$ over the degree $r$ extension of $\kappa$; `localTrace`: the trace of Frobenius on the stalk at such a point; `fixedPointTrace`: their sum.
--   - `TraceIdentityAt K r`, `TraceIdentity K`: the trace formula $\mathrm{Tr}(F^r\mid R\Gamma_c)=\sum_{x}\mathrm{Tr}(F^r_x\mid K_{\bar x})$ for one or all $r\ge1$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG): for $X$ separated of finite type and of dimension $\le1$ over a finite field $k$, $\Lambda$ finite of order prime to $|k|$ and $K\in D_{ctf}(X,\Lambda)$, $\mathrm{Tr}(\pi_X^*|R\Gamma_c(X_{\bar k},K))=\sum_{x\in X(k)}\mathrm{Tr}(\pi_x|K_{\bar x})$, p. 19. Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Definition 10.1 and Proposition 10.2 (tags 03TH, 03TI): perfect complexes and the alternating trace of an endomorphism, p. 10. SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.1.9: complexes of finite Tor-dimension, characterized by vanishing of $\mathcal Tor_k(K,L)$ or by flat representatives, p. 211 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e6.hex_d0.Def_WeilConjectures_CurveTrace_TraceFrobeniusGeometricOpen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The terms of the trace formula -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

universe u v

section Algebra

variable {R : Type u} [Ring R] [HasDerivedCategory (ModuleCat.{v} R)]

/-- An endomorphism in the derived category has a given trace on a perfect representative. -/
def HasDerivedTrace (A : DerivedCategory (ModuleCat.{v} R)) (φ : A ⟶ A)
    (t : TraceQuot (R := R)) : Prop :=
  ∃ (P : CochainComplex (ModuleCat.{v} R) ℤ) (_ : ∀ q, Module.Finite R (P.X q))
    (_ : ∀ q, Module.Projective R (P.X q)) (_ : IsBounded P)
    (e : DerivedCategory.Q.obj P ≅ A) (c : P ⟶ P),
    DerivedCategory.Q.map c ≫ e.hom = e.hom ≫ φ ∧ altTrace c = t

open Classical in

/-- The trace of an endomorphism of a perfect object of the derived category. -/
def derivedTrace (A : DerivedCategory (ModuleCat.{v} R)) (φ : A ⟶ A) : TraceQuot (R := R) :=
  if h : ∃ t, HasDerivedTrace A φ t then h.choose else 0

end Algebra

/-- A finite extension of a field of characteristic `p` has characteristic `p`. Registered as an instance. -/
instance charP_extension (κ : Type) [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    (r : ℕ) [NeZero r] : CharP (FiniteField.Extension κ p r) p :=
  charP_of_injective_algebraMap (algebraMap κ (FiniteField.Extension κ p r)).injective p

section Sheaves

variable {U : Scheme.{0}} (n : ℕ)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves

/-- Constructible cohomology sheaves, bounded above, with stalks of bounded Tor-amplitude. -/
def IsCtf (K : DerivedCategory.Plus (Sheaves U n)) : Prop :=
  (∀ i : ℤ, IsConstructibleTorsion ((forgetFunctor U n).obj
    ((DerivedCategory.homologyFunctor (Sheaves U n) i).obj (DerivedCategory.Plus.ι.obj K)))) ∧
  ∃ (bound a b : ℤ) (_ : (DerivedCategory.Plus.ι.obj K).IsLE bound), a ≤ b ∧
    ResolutionChart.DerivedStalkHasTorAmplitude (DerivedCategory.Plus.ι.obj K) bound a b

/-- The constant sheaf `ZMod n`. -/
def constSheaf (X : Scheme.{0}) : Sheaves X n :=
  (equivalence X n).inverse.obj
    ⟨const X (AddCommGrpCat.of (ModuleCat.of (ZMod n) (ULift.{1} (ZMod n)))),
      constantModuleKilled n (ModuleCat.of (ZMod n) (ULift.{1} (ZMod n))) X⟩

/-- The constant sheaf `ZMod n` in the bounded-below derived category. -/
def constPlus (X : Scheme.{0}) : DerivedCategory.Plus (Sheaves X n) :=
  ((DerivedCategory.Plus.singleFunctors (Sheaves X n)).functor 0).obj (constSheaf n X)

end Sheaves

section Terms

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

/-- Pullback on bounded-below derived categories. -/
abbrev pullbackPlus {Y Y' : Scheme.{0}} (f : Y' ⟶ Y) :
    DerivedCategory.Plus (Sheaves Y n) ⥤ DerivedCategory.Plus (Sheaves Y' n) :=
  exactDerivedPlusFunctor (coefficientPullback n f)

/-- A sheaf in degree zero in the bounded-below derived category. -/
abbrev singlePlus {Y : Scheme.{0}} (F : Sheaves Y n) : DerivedCategory.Plus (Sheaves Y n) :=
  ((DerivedCategory.Plus.singleFunctors (Sheaves Y n)).functor 0).obj F

/-- Compactly supported cohomology over the algebraic closure. -/
abbrev compactSections (K : DerivedCategory.Plus (Sheaves U n)) :
    DerivedCategory (ModuleCat.{1} (ZMod n)) :=
  DerivedCategory.Plus.ι.obj ((nativeDerivedCompactSections (compactGeometricInclusion c j) n).obj
    ((exactDerivedPlusFunctor (coefficientPullback n (compactGeometricProjection c j))).obj K))

/-- A power of Frobenius on compactly supported cohomology. -/
abbrev compactFrobenius (K : DerivedCategory.Plus (Sheaves U n)) (r : ℕ) :
    compactSections n c j K ⟶ compactSections n c j K :=
  DerivedCategory.Plus.ι.map ((nativeOriginalCompactFrobenius n p c j K) ^ r)

/-- The trace of a power of Frobenius on compactly supported cohomology. -/
def compactTrace (K : DerivedCategory.Plus (Sheaves U n)) (r : ℕ) : TraceQuot (R := ZMod n) :=
  derivedTrace (compactSections n c j K) (compactFrobenius n p c j K r)

/-- The points of the open over a finite extension of the base field. -/
def RatPt (r : ℕ) [NeZero r] : Type :=
  {x : Spec (.of (FiniteField.Extension κ p r)) ⟶ U //
    x ≫ j ≫ c = Spec.map (CommRingCat.ofHom (algebraMap κ (FiniteField.Extension κ p r)))}

/-- The trace of Frobenius on the stalk at a point over a finite extension. -/
def localTrace (r : ℕ) [NeZero r] (K : DerivedCategory.Plus (Sheaves U n))
    (x : RatPt (κ := κ) p c j r) : TraceQuot (R := ZMod n) :=
  compactTrace n p (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
    (𝟙 (Spec (.of (FiniteField.Extension κ p r))))
    ((exactDerivedPlusFunctor (coefficientPullback n x.1)).obj K) 1

/-- The sum of the local traces over the points. -/
def fixedPointTrace (K : DerivedCategory.Plus (Sheaves U n)) (r : ℕ) [NeZero r] :
    TraceQuot (R := ZMod n) :=
  ∑ᶠ x : RatPt (κ := κ) p c j r, localTrace n p c j r K x

/-- The trace formula for one power of Frobenius. -/
def TraceIdentityAt (K : DerivedCategory.Plus (Sheaves U n)) (r : ℕ) [NeZero r] : Prop :=
  HasDerivedTrace (compactSections n c j K) (compactFrobenius n p c j K r)
    (fixedPointTrace n p c j K r)

/-- The trace formula for all powers of Frobenius. -/
def TraceIdentity (K : DerivedCategory.Plus (Sheaves U n)) : Prop :=
  ∀ (r : ℕ) [NeZero r], TraceIdentityAt n p c j K r

end Terms

end WeilConjectures.CurveTrace.Trace


