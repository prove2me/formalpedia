-- Prove2me | Definitions.hex_8c.hex_3c.Def_AlpogePlane
-- name    : AlpogePlane
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T16:00:27.237155+00:00
-- url     : https://prove2.me/theorems/8c3c6de5-8024-5ba1-b196-5ee3e7d43cbc
-- title:
--   Polynomial graph slices of the Alpöge map and their planar Jacobians
-- statement:
--   Polynomial expressions over $\mathbb C$ in three variables are built from constants, variables, addition and multiplication. The operations include substitution, evaluation and formal directional differentiation. For the Alpöge map $F$, the predicate $\mathrm{Keller}(g,p,q)$ means that applying the polynomials $p,q$ to $F(x,y,g(x))$ gives a plane map whose Jacobian determinant is a nonzero constant. Univariate expressions are evaluated at $(x,0,0)$.
-- source:
--   Alpöge map and collision points, https://mathworld.wolfram.com/JacobianConjecture.html, equations (1)–(6). The quadratic obstruction and local row method appear in https://github.com/nasqret/jacobian-counterexample/blob/main/knowledge/plane-descent-obstructions.md under “Arbitrary target polynomials on the collision graph”. Here the graph varies over even polynomials.

import Mathlib

noncomputable section
namespace AlpogePlane
set_option autoImplicit false
structure V where
  x : ℂ
  y : ℂ
  z : ℂ

/-- Polynomial expressions in three variables over the complex numbers. -/
inductive E where
  | X | Y | Z
  | C (a : ℂ)
  | plus (p q : E)
  | times (p q : E)

namespace E
instance : Add E := ⟨plus⟩
instance : Mul E := ⟨times⟩

def val (u : V) : E → ℂ
  | X => u.x
  | Y => u.y
  | Z => u.z
  | C a => a
  | plus p q => val u p + val u q
  | times p q => val u p * val u q

def D (u v : V) : E → ℂ
  | X => v.x
  | Y => v.y
  | Z => v.z
  | C _ => 0
  | plus p q => D u v p + D u v q
  | times p q => D u v p * val u q + val u p * D u v q

def dot (l v : V) := l.x*v.x + l.y*v.y + l.z*v.z

end E
open E

structure Map3 where
  a : E
  b : E
  c : E

def image (f : Map3) (u : V) : V := ⟨val u f.a,val u f.b,val u f.c⟩
def tangent (f : Map3) (u v : V) : V := ⟨D u v f.a,D u v f.b,D u v f.c⟩

def comp (f : Map3) : E → E
  | X => f.a
  | Y => f.b
  | Z => f.c
  | C a => C a
  | plus p q => plus (comp f p) (comp f q)
  | times p q => times (comp f p) (comp f q)

def F : Map3 :=
  let u := C 1 + X*Y
  let w := C 4 + C 3*X*Y
  ⟨u*u*u*Z + Y*Y*u*w, Y + C 3*X*u*u*Z + C 3*X*Y*Y*w,
   C 2*X + C (-3)*X*X*Y + C (-1)*X*X*X*Z⟩

def O : V := ⟨0,0,-1/4⟩
def A : V := ⟨1,-3/2,13/2⟩
def B : V := ⟨-1,3/2,13/2⟩
def W : V := ⟨-1/4,0,0⟩
def ex : V := ⟨1,0,0⟩
def ey : V := ⟨0,1,0⟩
def dir (d : ℂ) : V := ⟨1,0,d⟩

def area (l r u v : V) := dot l u * dot r v - dot l v * dot r u
def J (l r p : V) (d : ℂ) :=
  area l r (tangent F p (dir d)) (tangent F p ey)

def base (x : ℂ) : V := ⟨x,0,0⟩
def at2 (x y : ℂ) : V := ⟨x,y,0⟩
def graph (g : E) : Map3 := ⟨X,Y,comp ⟨X,C 0,C 0⟩ g⟩
def output (g p : E) := comp (graph g) (comp F p)
def jac (a b : E) (x y : ℂ) :=
  D (at2 x y) ex a * D (at2 x y) ey b - D (at2 x y) ey a * D (at2 x y) ex b

/-- The nonzero constant Jacobian condition for the proposed plane map. -/
def Keller (g p q : E) : Prop :=
  ∃ k : ℂ, k ≠ 0 ∧ ∀ x y, jac (output g p) (output g q) x y = k

/-- Every even polynomial over ℂ has the form h(x²). -/
def evenGraph (h : E) := comp ⟨X*X,C 0,C 0⟩ h

def quartic (a b : ℂ) : E := C (-1/4) + C a*X*X + C b*X*X*X*X

end AlpogePlane
end


