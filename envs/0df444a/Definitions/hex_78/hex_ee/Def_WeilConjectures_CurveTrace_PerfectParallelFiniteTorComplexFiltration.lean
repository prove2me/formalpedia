-- Prove2me | Definitions.hex_78.hex_ee.Def_WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltration
-- name    : WeilConjectures_CurveTrace_PerfectParallelFiniteTorComplexFiltration
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:00.304714+00:00
-- url     : https://prove2.me/theorems/78eed615-8640-580d-be94-2fde5d65b2d4
-- title:
--   Removing the lowest degree of a bounded-below complex: short exact sequence and distinguished triangle
-- statement:
--   Let $K$ be a cochain complex (indexed by $\mathbb Z$) in an abelian category, strictly concentrated in degrees $\ge m$.
--   - `bottomProjection K m`: the epimorphism from $K$ to its term $K^m$ placed in degree $m$ (instance `bottomProjection_epi`); its kernel `next K m` is strictly concentrated in degrees $\ge m+1$ (instance `next_strictlyGE`) and agrees with $K$ in those degrees.
--   - `shortComplex K m`: $0\to\mathrm{next}\to K\to K^m[-m]\to0$, short exact; `triangle K m` is the corresponding distinguished triangle in $D(\mathcal C)$, identified with the image of the mapping-cone triangle (`triangleConeIso`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Removing the lowest degree of a bounded-below complex: short exact sequence and distinguished triangle -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated HomologicalComplex
namespace WeilConjectures.CurveTrace.CoefficientFiltration
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
  (K : CochainComplex C ℤ) (m : ℤ) [K.IsStrictlyGE m]

/-- The projection from `K` to its lowest term `K.X m`, placed in degree `m`. -/
def bottomProjection : K ⟶ (CochainComplex.singleFunctor C m).obj (K.X m) :=
  HomologicalComplex.mkHomToSingle (𝟙 (K.X m)) (by
    intro i hi
    have hz := K.isZero_of_isStrictlyGE m i (by change i + 1 = m at hi; omega)
    exact hz.eq_of_src _ _)

/-- The projection to the lowest term is an epimorphism. -/
instance bottomProjection_epi : Epi (bottomProjection K m) := by
  apply HomologicalComplex.epi_of_epi_f
  intro i
  by_cases hi : i = m
  · subst i
    change Epi ((HomologicalComplex.mkHomToSingle (𝟙 (K.X m)) _).f m)
    rw [HomologicalComplex.mkHomToSingle_f, Category.id_comp]
    infer_instance
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) m (K.X m) i hi).epi _

/-- The kernel of the projection to the lowest term: `K` with degree `m` removed. -/
abbrev next := kernel (bottomProjection K m)

/-- The short complex `next K m → K → K.X m[-m]`. -/
def shortComplex : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (kernel.ι (bottomProjection K m)) (bottomProjection K m) (kernel.condition _)

theorem shortExact : (shortComplex K m).ShortExact :=
  { exact := ShortComplex.exact_kernel (bottomProjection K m)
    mono_f := by change Mono (kernel.ι (bottomProjection K m)); infer_instance
    epi_g := by change Epi (bottomProjection K m); infer_instance }

/-- `next K m` is strictly concentrated in degrees `≥ m + 1`. -/
instance next_strictlyGE : (next K m).IsStrictlyGE (m + 1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  by_cases him : i < m
  · exact IsZero.of_mono ((kernel.ι (bottomProjection K m)).f i)
      (K.isZero_of_isStrictlyGE m i him)
  · have him' : i = m := by omega
    subst i
    have hp : IsIso ((bottomProjection K m).f m) := by
      change IsIso ((HomologicalComplex.mkHomToSingle (𝟙 (K.X m)) _).f m)
      rw [HomologicalComplex.mkHomToSingle_f, Category.id_comp]
      infer_instance
    exact IsZero.of_mono_eq_zero ((kernel.ι (bottomProjection K m)).f m) (by
      apply (cancel_mono ((bottomProjection K m).f m)).1
      rw [← HomologicalComplex.comp_f, kernel.condition, HomologicalComplex.zero_f, zero_comp])

theorem next_inclusion_isIso (i : ℤ) (hi : m < i) :
    IsIso ((kernel.ι (bottomProjection K m)).f i) := by
  have hs := (HomologicalComplex.shortExact_iff_degreewise_shortExact (shortComplex K m)).1
    (shortExact K m) i
  exact hs.isIso_f_iff.2
    (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) m (K.X m) i (by omega))

local instance derived : HasDerivedCategory C := HasDerivedCategory.standard _

/-- The distinguished triangle in the derived category given by `shortComplex K m`. -/
def triangle : Triangle (DerivedCategory C) := DerivedCategory.triangleOfSES (shortExact K m)

theorem triangle_distinguished : triangle K m ∈ distTriang (DerivedCategory C) :=
  DerivedCategory.triangleOfSES_distinguished (shortExact K m)

/-- `triangle K m` is isomorphic to the image of the mapping-cone triangle of the inclusion. -/
def triangleConeIso : triangle K m ≅ DerivedCategory.Q.mapTriangle.obj
    (CochainComplex.mappingCone.triangle (kernel.ι (bottomProjection K m))) :=
  DerivedCategory.triangleOfSESIso (shortExact K m)

end WeilConjectures.CurveTrace.CoefficientFiltration


