-- Prove2me | Definitions.hex_20.hex_e4.Def_P06_InertPaddingModel
-- name    : P06_InertPaddingModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:40:38.498034+00:00
-- url     : https://prove2.me/theorems/20e4223b-36a0-56c4-9fda-5f3121b959d3
-- title:
--   Ordinary IPS certificates and inert fresh-variable extensions
-- statement:
--   Model ordinary multivariate polynomial IPS certificates over F₂, their zero and native source substitutions, fresh-variable restriction, extension and minimum total degree. Certificates may be nonlinear in their source slots.
-- source:
--   P06 research archive, exact-four occurrence padding and IPS preservation; standalone algebraic lemma; no originality claim.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Inert padding for polynomial-calculus/IPS source identities.  Old variables and
new variables are separated by `Sum`; restriction sends each fresh variable to
one and fixes every old variable.  Extra sources are required to vanish under
that restriction, as do fresh Boolean equations and clauses with a positive
fresh literal.
-/
namespace InertIPS

open scoped BigOperators
noncomputable section

variable {Old Fresh : Type*}

abbrev Poly (V : Type*) := MvPolynomial V (ZMod 2)

/-- Include a polynomial in the old variables into the old-plus-fresh ring. -/
def includeOld (p : Poly Old) : Poly (Sum Old Fresh) :=
  MvPolynomial.rename Sum.inl p

/-- Restrict the extended ring by setting every fresh variable to one. -/
def freshOne (p : Poly (Sum Old Fresh)) : Poly Old :=
  MvPolynomial.aeval (fun v : Sum Old Fresh =>
    match v with
    | Sum.inl i => MvPolynomial.X i
    | Sum.inr _ => (1 : Poly Old)) p

def zeroSubstitution {V I : Type*} : Sum V I → Poly V
  | Sum.inl x => MvPolynomial.X x
  | Sum.inr _ => 0

def nativeSubstitution {V I : Type*} (src : I → Poly V) : Sum V I → Poly V
  | Sum.inl x => MvPolynomial.X x
  | Sum.inr i => src i

def semanticZero {V I : Type*} (C : Poly (Sum V I)) : Prop :=
  MvPolynomial.aeval zeroSubstitution C = 0

/-- Native IPS identity is `C(x,f(x))=1`. -/
def semanticNative {V I : Type*} (src : I → Poly V)
    (C : Poly (Sum V I)) : Prop :=
  MvPolynomial.aeval (nativeSubstitution src) C = 1

def semanticCert {V I : Type*} (src : I → Poly V)
    (C : Poly (Sum V I)) : Prop :=
  semanticZero C ∧ semanticNative src C

abbrev ExtendedVar := Sum Old Fresh
abbrev OldCertVar (V I : Type*) := Sum V I
abbrev NewCertVar (V F I J : Type*) := Sum (Sum V F) (Sum I J)

def embedSemanticCert {I J : Type*} (C : Poly (OldCertVar Old I)) :
    Poly (NewCertVar Old Fresh I J) :=
  MvPolynomial.rename
    (fun v : Sum Old I =>
      match v with
      | Sum.inl x => Sum.inl (Sum.inl x)
      | Sum.inr i => Sum.inr (Sum.inl i)) C

def restrictSemanticCert {I J : Type*}
    (C : Poly (NewCertVar Old Fresh I J)) :
    Poly (OldCertVar Old I) :=
  MvPolynomial.aeval (fun v : NewCertVar Old Fresh I J =>
    match v with
    | Sum.inl (Sum.inl x) => MvPolynomial.X (Sum.inl x)
    | Sum.inl (Sum.inr f) => (1 : Poly (OldCertVar Old I))
    | Sum.inr (Sum.inl i) => MvPolynomial.X (Sum.inr i)
    | Sum.inr (Sum.inr _) => 0) C

def extendedSources {I J : Type*} (old : I → Poly Old)
    (added : J → Poly (Sum Old Fresh)) : Sum I J → Poly (Sum Old Fresh)
  | Sum.inl i => includeOld (old i)
  | Sum.inr j => added j

def newZeroSubstitution {I J : Type*} :
    NewCertVar Old Fresh I J → Poly (Sum Old Fresh) :=
  zeroSubstitution (V := Sum Old Fresh) (I := Sum I J)

def newNativeSubstitution {I J : Type*}
    (old : I → Poly Old) (added : J → Poly (Sum Old Fresh)) :
    NewCertVar Old Fresh I J → Poly (Sum Old Fresh) :=
  nativeSubstitution (extendedSources old added)

def restrictSubstitution {I J : Type*} :
    NewCertVar Old Fresh I J → Poly (OldCertVar Old I)
  | Sum.inl (Sum.inl x) => MvPolynomial.X (Sum.inl x)
  | Sum.inl (Sum.inr _) => 1
  | Sum.inr (Sum.inl i) => MvPolynomial.X (Sum.inr i)
  | Sum.inr (Sum.inr _) => 0

def liftedOldZeroSubstitution {I : Type*} :
    OldCertVar Old I → Poly (Sum Old Fresh)
  | Sum.inl x => MvPolynomial.X (Sum.inl x)
  | Sum.inr _ => 0

def liftedOldNativeSubstitution {I : Type*} (old : I → Poly Old) :
    OldCertVar Old I → Poly (Sum Old Fresh)
  | Sum.inl x => MvPolynomial.X (Sum.inl x)
  | Sum.inr i => includeOld (old i)

def newExtendedZero {I J : Type*} (C : Poly (NewCertVar Old Fresh I J)) :
    Poly (Sum Old Fresh) :=
  MvPolynomial.aeval (newZeroSubstitution (Old := Old) (Fresh := Fresh)) C

def newExtendedNative {I J : Type*} (old : I → Poly Old)
    (added : J → Poly (Sum Old Fresh)) (C : Poly (NewCertVar Old Fresh I J)) :
    Poly (Sum Old Fresh) :=
  MvPolynomial.aeval (newNativeSubstitution old added) C

def oldRestrictedZero {I : Type*} (C : Poly (OldCertVar Old I)) : Poly Old :=
  MvPolynomial.aeval (zeroSubstitution (V := Old) (I := I)) C

def oldRestrictedNative {I : Type*} (old : I → Poly Old)
    (C : Poly (OldCertVar Old I)) : Poly Old :=
  MvPolynomial.aeval (nativeSubstitution old) C


noncomputable def minimumSemanticDegree {V I : Type*}
    (src : I → Poly V)
    (hex : ∃ C : Poly (Sum V I), semanticCert src C) : ℕ := by
  classical
  exact Nat.find (show ∃ n, ∃ C : Poly (Sum V I),
      semanticCert src C ∧ C.totalDegree ≤ n from by
    obtain ⟨C, hC⟩ := hex
    exact ⟨C.totalDegree, C, hC, le_rfl⟩)


end
end InertIPS


