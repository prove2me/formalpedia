-- Prove2me | Definitions.hex_e9.hex_cc.Def_LeeFormsOne
-- name    : LeeFormsOne
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T20:06:42.905198+00:00
-- url     : https://prove2.me/theorems/e9cc748b-8f80-5643-ac5f-b3fdd6d45a1d
-- title:
--   Real singular path chains and smooth closed one-forms
-- statement:
--   For a space $M$, let $C_1$ be the free real vector space on continuous paths. A continuous square supplies a triangle by restriction to $0\le t\le s\le1$. Its oriented boundary runs along the bottom, up the right edge, and back along the diagonal. Every triangle extends to the square by retraction. With $B_1$ the span of these boundaries, define
--   $$ H_1(M;\mathbb R)=\ker(\partial:C_1/B_1\longrightarrow\mathbb R^{(M)}). $$
--   Here $\partial$ takes endpoint differences. On a real smooth manifold, a one-form is a field of continuous linear functionals on tangent spaces. Closedness is expressed by smooth local coefficients with symmetric derivative. A cochain represents the form when locally its value on each path equals the increment of a smooth primitive. The comparison structure records the induced quotient equivalence and its action on representatives.
-- source:
--   John M. Lee, Introduction to Smooth Manifolds, 2nd ed. (2012), Ch. 18, Theorem 18.14, p. 484, https://doi.org/10.1007/978-1-4419-9982-5. Degree-one dual formulation for manifolds without boundary using continuous paths and triangles.

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Abel
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

noncomputable section
open Filter Set Topology
open scoped unitInterval ContDiff Manifold
namespace LeeDeRham.Manifold
variable {M : Type*} [TopologicalSpace M]
structure Arc (M : Type*) [TopologicalSpace M] where
  f : I → M
  cont : Continuous f

/-- The ordered triangle 0 ≤ t ≤ s ≤ 1 is the lower half of the square.
Every continuous map on it extends by the retraction (s,t) ↦ (s,min s t). -/
structure Face (M : Type*) [TopologicalSpace M] where
  f : I × I → M
  cont : Continuous f

def Face.row (F : Face M) (v : I) : Arc M :=
  ⟨fun u => F.f (u,v), F.cont.comp (by fun_prop)⟩
def Face.col (F : Face M) (u : I) : Arc M :=
  ⟨fun v => F.f (u,v), F.cont.comp (by fun_prop)⟩
def Face.diag (F : Face M) : Arc M :=
  ⟨fun u => F.f (u,u), F.cont.comp (by fun_prop)⟩

abbrev SC (M : Type*) [TopologicalSpace M] := Arc M →₀ ℝ
def gen (p : Arc M) : SC M := Finsupp.single p 1
def faceBoundary (F : Face M) := gen (F.row 0) + gen (F.col 1) - gen F.diag
def SB (M : Type*) [TopologicalSpace M] := Submodule.span ℝ (range (faceBoundary (M := M)))
abbrev SQ (M : Type*) [TopologicalSpace M] := SC M ⧸ SB M
def cls (p : Arc M) : SQ M := (SB M).mkQ (gen p)

def ends (M : Type*) [TopologicalSpace M] : SC M →ₗ[ℝ] (M →₀ ℝ) :=
  Finsupp.lift _ ℝ _ fun p => Finsupp.single (p.f 1) 1 - Finsupp.single (p.f 0) 1

def endQ (M : Type*) [TopologicalSpace M] : SQ M →ₗ[ℝ] (M →₀ ℝ) :=
  (SB M).liftQ (ends M) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨F,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,faceBoundary,map_sub,map_add]
    simp [ends, gen, Face.row, Face.col, Face.diag])


abbrev HOne (M : Type*) [TopologicalSpace M] := LinearMap.ker (endQ M)
abbrev Cochain (M : Type*) [TopologicalSpace M] := SQ M →ₗ[ℝ] ℝ
def restrict (M : Type*) [TopologicalSpace M] : Cochain M →ₗ[ℝ] (HOne M →ₗ[ℝ] ℝ) :=
  { toFun := fun L => L.comp (HOne M).subtype
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def Reads (L : Cochain M) (V : Set M) (f : M → ℝ) :=
  ∀ p : Arc M, (∀ t, p.f t ∈ V) → L (cls p) = f (p.f 1) - f (p.f 0)

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E M]

abbrev Smooth (f : M → ℝ) (x : M) := ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f x
abbrev Form (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :=
  (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ
def differential (f : M → ℝ) : Form E M :=
  fun x => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x

def Primitive (a : Form E M) (V : Set M) (f : M → ℝ) :=
  ∀ x ∈ V, Smooth E f x ∧ differential E f x = a x

/-- In a chart the coefficients are smooth with symmetric derivative.
The final identity specifies the pullback on each tangent space. -/
def ChartClosed (a : Form E M) : Prop :=
  ∀ x : M, let e := chartAt E x
    ∃ (V : Set E) (w : E → E →L[ℝ] ℝ), IsOpen V ∧ Convex ℝ V ∧ e x ∈ V ∧ V ⊆ e.target ∧
      ContDiffOn ℝ ∞ w V ∧ (∀ z ∈ V, ∀ u v, fderiv ℝ w z u v = fderiv ℝ w z v u) ∧
      ∀ y ∈ e.source, e y ∈ V → ∀ v, a y v =
        w (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e y v)

def Represents (a : Form E M) (L : Cochain M) :=
  ∀ x : M, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ f, Primitive E a V f ∧ Reads L V f

/-- A quotient equivalence together with its value on every representative. -/
structure Comparison {W Y : Type*} [AddCommGroup W] [Module ℝ W]
    [AddCommGroup Y] [Module ℝ Y] (B : Submodule ℝ W) (p : W →ₗ[ℝ] Y) where
  equiv : (W ⧸ B) ≃ₗ[ℝ] Y
  onClass : ∀ a : W, equiv (Submodule.Quotient.mk a) = p a
  sameClass : ∀ a b : W, (Submodule.Quotient.mk a : W ⧸ B) = Submodule.Quotient.mk b ↔
    a - b ∈ B

end LeeDeRham.Manifold
end


