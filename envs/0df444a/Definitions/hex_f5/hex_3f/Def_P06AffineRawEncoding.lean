-- Prove2me | Definitions.hex_f5.hex_3f.Def_P06AffineRawEncoding
-- name    : P06AffineRawEncoding
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T07:12:55.675484+00:00
-- url     : https://prove2.me/theorems/f53fcce6-1587-5060-95b0-b72057bf0223
-- title:
--   P06 raw affine-translation encoding
-- statement:
--   The original P06 raw-clause product model together with the named proposition P06_AffineRawEncoding, retaining the P06AffineTranslation namespace and all literal occurrences and auxiliary variables.
-- source:
--   Local formalization from p06-affine-translation/Definitions/Def_P06AffineRaw.lean and the checked proof in p06-affine-translation/PlatformSolution.lean; this package isolates the raw-clause affine-translation result.

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Ring

open scoped BigOperators
open Polynomial

namespace P06AffineTranslation

noncomputable section

variable {R : Type*} [CommRing R] [IsDomain R]

/-- A clause retains repeated factors and marks those shifted by the parameter. -/
structure Clause (R : Type*) where
  width : ℕ
  constant : Fin width → R
  active : Fin width → Bool

def factor (c : Clause R) (i : Fin c.width) : R[X] :=
  if c.active i then X + C (c.constant i) else C (c.constant i)

def inner (c : Clause R) : R[X] := ∏ i : Fin c.width, factor c i

def outer (c : Clause R) : R[X] := 1 + inner c

def activeCount (c : Clause R) : ℕ :=
  ∑ i : Fin c.width, if c.active i then 1 else 0

def rawProduct {m : ℕ} (cs : Fin m → Clause R) : R[X] :=
  ∏ j : Fin m, outer (cs j)

abbrev F2 := ZMod 2

variable {V : Type*} [AddCommGroup V] [Module F2 V]

structure RowClause (R V : Type*) [AddCommGroup V] [Module F2 V] where
  width : ℕ
  constant : Fin width → R
  row : Fin width → V →ₗ[F2] F2

def directionClause (c : RowClause R V) (v : V) : Clause R where
  width := c.width
  constant := c.constant
  active := fun i => decide (c.row i v ≠ 0)

def rowSpace {m : ℕ} (cs : Fin m → RowClause R V) :
    Submodule F2 (V →ₗ[F2] F2) :=
  Submodule.span F2 (Set.range fun p : Σ j : Fin m, Fin (cs j).width =>
    (cs p.1).row p.2)

abbrev RawPoly (n u : ℕ) := MvPolynomial (Fin n ⊕ Fin u) F2
abbrev Direction (n : ℕ) := Fin n → F2

/-- A literal is affine in shifted coordinates and unshifted auxiliary variables. -/
structure RawLiteral (n u : ℕ) where
  const : F2
  xCoeff : Fin n → F2
  uCoeff : Fin u → F2

def literalPoly {n u : ℕ} (l : RawLiteral n u) : RawPoly n u :=
  MvPolynomial.C l.const +
    (∑ i : Fin n, MvPolynomial.C (l.xCoeff i) * MvPolynomial.X (Sum.inl i)) +
    ∑ i : Fin u, MvPolynomial.C (l.uCoeff i) * MvPolynomial.X (Sum.inr i)

def literalRow {n u : ℕ} (l : RawLiteral n u) : Direction n →ₗ[F2] F2 where
  toFun v := ∑ i : Fin n, l.xCoeff i * v i
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def shiftVariables {n u : ℕ} (v : Direction n) :
    Fin n ⊕ Fin u → Polynomial (RawPoly n u) :=
  Sum.elim
    (fun i => Polynomial.C (MvPolynomial.X (Sum.inl i)) +
      Polynomial.C (MvPolynomial.C (v i)) * Polynomial.X)
    (fun i => Polynomial.C (MvPolynomial.X (Sum.inr i)))

def shiftMap {n u : ℕ} (v : Direction n) :
    RawPoly n u →+* Polynomial (RawPoly n u) :=
  MvPolynomial.eval₂Hom
    ((Polynomial.C : RawPoly n u →+* Polynomial (RawPoly n u)).comp
      (MvPolynomial.C : F2 →+* RawPoly n u))
    (shiftVariables v)

structure RawClause (n u : ℕ) where
  width : ℕ
  literal : Fin width → RawLiteral n u

def asRowClause {n u : ℕ} (c : RawClause n u) : RowClause (RawPoly n u) (Direction n) where
  width := c.width
  constant := fun i => literalPoly (c.literal i)
  row := fun i => literalRow (c.literal i)

def rawCNF {n u m : ℕ} (cs : Fin m → RawClause n u) : RawPoly n u :=
  ∏ j : Fin m, (1 + ∏ i : Fin (cs j).width, literalPoly ((cs j).literal i))

def interfaceVariables {n u k : ℕ} (interface : Fin k → RawLiteral n u) :
    Fin k ⊕ Fin u → RawPoly n u :=
  Sum.elim (fun i => literalPoly (interface i))
    (fun i => MvPolynomial.X (Sum.inr i))

def interfaceSubst {n u k : ℕ} (interface : Fin k → RawLiteral n u) :
    RawPoly k u →+* RawPoly n u :=
  MvPolynomial.eval₂Hom MvPolynomial.C (interfaceVariables interface)

def P06_AffineRawEncoding {n u m : ℕ} (cs : Fin m → RawClause n u)
    (hfactor : ∀ j i, literalPoly ((cs j).literal i) ≠ 0)
    (houter : ∀ j, 1 + ∏ i, literalPoly ((cs j).literal i) ≠ 0) : Prop :=
    (∀ v : Direction n, (shiftMap v (rawCNF cs)).natDegree =
      ∑ j, ∑ i, if literalRow ((cs j).literal i) v ≠ 0 then 1 else 0) ∧
    (∀ (k : ℕ) (interface : Fin k → RawLiteral n u),
      (∃ q : RawPoly k u, rawCNF cs = interfaceSubst interface q) →
      Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) ≤
        Module.finrank F2
          (Submodule.span F2 (Set.range fun i => literalRow (interface i)))) ∧
    (∀ (k : ℕ) (interface : Fin k → RawLiteral n u),
      (∃ q : RawPoly k u, rawCNF cs = interfaceSubst interface q) →
      Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) ≤ k) ∧
    (∃ (interface : Fin (Module.finrank F2 (rowSpace (fun j => asRowClause (cs j)))) →
        RawLiteral n u)
      (q : RawPoly (Module.finrank F2 (rowSpace (fun j => asRowClause (cs j)))) u),
      rawCNF cs = interfaceSubst interface q ∧
      Module.finrank F2
        (Submodule.span F2 (Set.range fun i => literalRow (interface i))) =
          Module.finrank F2 (rowSpace (fun j => asRowClause (cs j))) ∧
      ∀ i j, (interface i).uCoeff j = 0)

end
end P06AffineTranslation


