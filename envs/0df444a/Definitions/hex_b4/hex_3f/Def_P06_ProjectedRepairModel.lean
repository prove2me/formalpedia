-- Prove2me | Definitions.hex_b4.hex_3f.Def_P06_ProjectedRepairModel
-- name    : P06_ProjectedRepairModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T22:39:55.082109+00:00
-- url     : https://prove2.me/theorems/b43f4e77-a9d0-541c-a5ad-f1856d3ad82c
-- title:
--   Bad-state polynomials, Boolean-slot repairs and projected IPS
-- statement:
--   For a finite indexed family p of ordinary polynomials over F₂, the bad-state polynomial is I = ∏ᵢ(1+pᵢ). An IPS certificate in raw variables X, projected slots Y and Boolean slots Z must give zero at Y=Z=0 and one at Y=p, Z=B, where Bⱼ=Xⱼ²+Xⱼ. A repair uses only X and Z and must give zero at Z=0 and I at Z=B. Linear repairs have the form ∑ mⱼ(X)Zⱼ. A matrix over F₂ may project a separate original generator family to p.
-- source:
--   Algebraic transport from candidate P06:v3:20261218T044545Z:01 (2774332e, 2026-12-18), strengthened to a homogeneous Boolean-slot repair with a semantic degree estimate. Distinct from the uniform DAG equivalence BooleanCorrectionIPSUniform.boolean_correction_iff_cnf_ips (https://prove2.me/theorems/0eb16c2d-bebf-5dd5-b33d-75de969fd49c).

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace ProjectedRepair
open MvPolynomial

abbrev K := ZMod 2
abbrev Poly (V : Type) := MvPolynomial V K
abbrev Cert (V I : Type) := Poly (V ⊕ I ⊕ V)
abbrev FixPoly (V : Type) := Poly (V ⊕ V)
variable {V I J : Type}

def boolGen (i : V) : Poly V := X i ^ 2 + X i

def slots (p : I → Poly V) (on : Bool) : V ⊕ I ⊕ V → Poly V
  | .inl x => X x
  | .inr (.inl i) => if on then p i else 0
  | .inr (.inr x) => if on then boolGen x else 0

def Valid (p : I → Poly V) (c : Cert V I) : Prop :=
  aeval (slots p false) c = 0 ∧ aeval (slots p true) c = 1

def fixSlots (on : Bool) : V ⊕ V → Poly V := Sum.elim X (fun i => if on then boolGen i else 0)

def Repairs (u : Poly V) (r : FixPoly V) : Prop :=
  aeval (fixSlots false) r = 0 ∧ aeval (fixSlots true) r = u

def LinearFix [Fintype V] (r : FixPoly V) : Prop :=
  ∃ m : V → Poly V, r = ∑ i, rename Sum.inl (m i) * X (.inr i)

def bad [Fintype I] (p : I → Poly V) : Poly V := ∏ i, (1 + p i)

def project [Fintype J] (A : I → J → K) (f : J → Poly V) (i : I) : Poly V :=
  ∑ j, C (A i j) * f j

def source (i : I) : Cert V I := X (.inr (.inl i))

def embed (r : FixPoly V) : Cert V J :=
  rename (Sum.elim Sum.inl (fun i => .inr (.inr i))) r

def assemble [Fintype I] (y : I → Cert V J) (r : FixPoly V) : Cert V J :=
  1 + bad y + embed r

def Statement : Prop := ∀ {V I : Type} [Fintype V] [Fintype I] (p : I → Poly V),
  ((∃ c, Valid p c) ↔ ∃ r, Repairs (bad p) r) ∧
  (∀ r, Repairs (bad p) r → Valid p (assemble source r) ∧
    (assemble (source (I := I)) r).totalDegree ≤ max (Fintype.card I) r.totalDegree) ∧
  (∀ (q : ℕ), 2 ≤ q → (∀ i, (p i).totalDegree ≤ q) → ∀ c, Valid p c →
    ∃ r, LinearFix r ∧ Repairs (bad p) r ∧
      r.totalDegree ≤ Fintype.card I * q + q * c.totalDegree) ∧
  (∀ {J : Type} [Fintype J] (A : I → J → K) (f : J → Poly V), p = project A f →
    ∀ r, Repairs (bad p) r → Valid f (assemble (project A source) r) ∧
      (assemble (project A source) r).totalDegree ≤ max (Fintype.card I) r.totalDegree)

end ProjectedRepair


