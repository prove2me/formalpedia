-- Prove2me | Definitions.hex_b4.hex_bf.Def_P12BResult
-- name    : P12BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:21:23.127263+00:00
-- url     : https://prove2.me/theorems/b4bf70ba-006b-522a-b799-f910419b4a39
-- title:
--   Disjoint affine regions: exact counting with per-region rank selection — model
-- statement:
--   The input is in split coordinates x,r after separating a common polar radical. Projection by the range of each composed linear displacement gives a new quadratic system. Its direct count or character calculation is chosen using actual dimensions, without requesting Fourier coefficients of the downstream acceptance set.
-- source:
--   P12, 20261206T132245Z.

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

namespace Region
variable {I R Y Z : Type} [Fintype I] [Fintype V] [AddCommGroup R] [Module F R] [Fintype R]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z] [Module.Finite F Z]

/-- Q(x)+A(r) is the split input after a common polar radical has been separated. -/
def quotient (Q : System V Y) (A : R →ₗ[F] Y) (M : Y →ₗ[F] Z) (b : Z) :
    System V (Z ⧸ (M.comp A).range) where
  q x := (M.comp A).range.mkQ (M (Q.q x) - b)
  B := Q.B.compr₂ ((M.comp A).range.mkQ.comp M)
  add x y := by simp only [Q.add,map_add,map_sub,LinearMap.compr₂_apply,LinearMap.comp_apply];abel
  alt x := by simp [Q.alt]

def disjoint (M : I → Y →ₗ[F] Z) (b : I → Z) :=
  ∀ i j, i≠j → (b i,b j) ∉ ((M i).prod (M j)).range

def accepts (Q : System V Y) (A : R →ₗ[F] Y) (M : I → Y →ₗ[F] Z) (b : I → Z) :=
  Nat.card {x : V × R // ∃ i, M i (Q.q x.1 + A x.2) = b i}

def algorithm (S : System V Z) (ok : ∀ t, ∃ L, S.Adapted t L) : ℕ :=
  if finrank F V ≤ S.d then
    (univ.filter fun x => S.q x=0).card
  else
    (∑ t : S.Tags, S.solve t (Classical.choose (ok t))).toNat / 2^S.d

def work (S : System V Z) := if finrank F V ≤ S.d then Fintype.card V else Fintype.card S.Tags

def Complete := ∀ (I V R Y Z : Type) [Fintype I] [AddCommGroup V] [Module F V] [Fintype V]
  [AddCommGroup R] [Module F R] [Fintype R] [AddCommGroup Y] [Module F Y]
  [AddCommGroup Z] [Module F Z] [Module.Finite F Z] (Q : System V Y) (A : R →ₗ[F] Y)
  (M : I → Y →ₗ[F] Z) (b : I → Z),
    (disjoint M b ↔ ∀ i j, i≠j → ∀ y, M i y=b i → M j y=b j → False) ∧
    (∀ i t, ∃ L, (quotient Q A (M i) (b i)).Adapted t L) ∧
    (disjoint M b → ∀ ok : ∀ i t, ∃ L, (quotient Q A (M i) (b i)).Adapted t L,
      accepts Q A M b = ∑ i, 2^(finrank F R - finrank F ((M i).comp A).range) *
        algorithm (quotient Q A (M i) (b i)) (ok i)) ∧
    (∑ i, work (quotient Q A (M i) (b i))) =
      ∑ i, 2^min (finrank F V) (quotient Q A (M i) (b i)).d
end Region
end
end Polar


