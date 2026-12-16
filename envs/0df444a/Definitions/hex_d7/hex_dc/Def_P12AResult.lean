-- Prove2me | Definitions.hex_d7.hex_dc.Def_P12AResult
-- name    : P12AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:19:48.994296+00:00
-- url     : https://prove2.me/theorems/d7dc33d9-4bf7-53cb-b5dd-54bda7c2260b
-- title:
--   Low-polarization exact counting and sharp common-isotropic dimension — model
-- statement:
--   Polarization is a vector-valued bilinear map. Its image-span rank is the row rank of the list of polar matrices. Quotienting output space by this span leaves an affine system. A tag selects a character on the span, and the adapted subspace and linear consistency test specify the term without enumerating the input space. Explicit paired-coordinate forms supply sharp examples.
-- source:
--   P12, 20261206T123245Z.

module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.Nat.Find
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Abel
@[expose] public section
set_option Elab.async false

namespace Polar
open Finset Module Classical
noncomputable section
abbrev F := ZMod 2
abbrev Form (V : Type) [AddCommGroup V] [Module F V] := LinearMap.BilinForm F V
variable {V W : Type} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

def Alt (B : Form V) := ∀ x, B x x = 0
def Iso (B : Form V) (X : Submodule F V) := ∀ x ∈ X, ∀ y ∈ X, B x y = 0

structure System (V W : Type) [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] where
  q : V → W
  B : V →ₗ[F] V →ₗ[F] W
  add : ∀ x y, q (x+y) = q x + q y - q 0 + B x y
  alt : ∀ x, B x x = 0

namespace System
variable (Q : System V W)
/-- Column rank of the vector-valued polarization, equal to its row rank. -/
def P := Submodule.span F (Set.range fun z : V × V => Q.B z.1 z.2)
def d := finrank F Q.P
def linearPart : V →ₗ[F] W ⧸ Q.P :=
  AddMonoidHom.toZModLinearMap 2 {
    toFun := fun x => Q.P.mkQ (Q.q x - Q.q 0)
    map_zero' := by simp
    map_add' := by
      intro x y
      have z : Q.P.mkQ (Q.B x y) = 0 := (Submodule.Quotient.mk_eq_zero Q.P).mpr
        (Submodule.subset_span ⟨(x,y),rfl⟩)
      rw [Q.add];simp only [map_add,map_sub,z];abel }
def T := Q.linearPart.ker

def retract : W →ₗ[F] Q.P := Classical.choose (LinearMap.exists_extend (LinearMap.id : Q.P →ₗ[F] Q.P))
variable [Module.Finite F W]
abbrev Tags := Fin Q.d → F

def character (t : Q.Tags) : W →ₗ[F] F := ((finBasis F Q.P).constr F t).comp Q.retract

def form (t : Q.Tags) : Form V := Q.B.compr₂ (Q.character t)
/-- A maximal isotropic space inside the direction space of the affine cut. -/
def Adapted (t : Q.Tags) (L : Submodule F V) := L ≤ Q.T ∧ Iso (Q.form t) L ∧
  ∀ x ∈ Q.T, (∀ w ∈ L, Q.form t w x = 0) → x ∈ L

/-- Linear conditions on x, restricted to a basis of L by linearity in w. -/
def Good (t : Q.Tags) (L : Submodule F V) (x : V) := Q.q x ∈ Q.P ∧
  ∀ w ∈ L, Q.character t (Q.q w - Q.q 0) + Q.form t w x = 0

def sign (x : F) : ℤ := if x=0 then 1 else -1

def solve (t : Q.Tags) (L : Submodule F V) : ℤ :=
  if h : ∃ x, Q.Good t L x then (2:ℤ)^finrank F L * sign (Q.character t (Q.q h.choose)) else 0

def solutions := Nat.card {x // Q.q x=0}
end System

def Counting := ∀ (V W : Type) [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup W] [Module F W] [Module.Finite F W] (Q : System V W),
  Fintype.card Q.Tags = 2^Q.d ∧
  (∀ t, ∃ L, Q.Adapted t L) ∧
  ∀ L : Q.Tags → Submodule F V, (∀ t, Q.Adapted t (L t)) →
    (∑ t, Q.solve t (L t)) = (2:ℤ)^Q.d * Q.solutions

/-- Explicit extremal models of dimension 2m+e, e in {0,1}. -/
abbrev Model (m e : ℕ) := (Fin m → F) × (Fin m → F) × (Fin e → F)
def Geometry :=
  (∀ (V : Type) [AddCommGroup V] [Module F V] [Module.Finite F V] (B C : Form V),
    Alt B → Alt C → ∃ L : Submodule F V, Iso B L ∧ Iso C L ∧ finrank F V ≤ 2*finrank F L) ∧
  (∀ m e, e≤1 → ∃ B : Form (Model m e), Alt B ∧ finrank F (Model m e)=2*m+e ∧
    ∀ L : Submodule F (Model m e), Iso B L → finrank F L ≤ m+e)
end
end Polar


