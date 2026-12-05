-- Prove2me | Definitions.hex_33.hex_72.Def_FiniteFields_Etale_HenselianEtaleEquivalence_StandardEtale
-- name    : FiniteFields_Etale_HenselianEtaleEquivalence_StandardEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:21.392804+00:00
-- url     : https://prove2.me/theorems/3372088f-3288-5e9f-89a8-c920a773b19a
-- title:
--   In a henselian pair, a unit plus an element of the ideal is a unit
-- statement:
--   Let $(A,I)$ be a henselian pair (Mathlib's `HenselianRing A I`). If $x\in A$ is a unit and $y\in I$, then $x+y$ is a unit (`isUnitAddMemHenselianIdeal`), because $I$ is contained in the Jacobson radical of $A$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Definition 11.1 (tag 09XE), condition (1), p. 28. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_28.hex_36.Def_FiniteFields_Etale_HenselianEtaleEquivalence_IntegralClosureComponent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # In a henselian pair, a unit plus an element of the ideal is a unit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial Set Topology
open scoped TensorProduct

namespace WeilConjectures.Etale

universe u

variable {A : Type u} [CommRing A]

theorem isUnitAddMemHenselianIdeal
    (I : Ideal A) [HenselianRing A I] {x y : A}
    (hx : IsUnit x) (hy : y ∈ I) : IsUnit (x + y) := by
  letI : IsLocalHom (Ideal.Quotient.mk I) :=
    isLocalHom_of_le_jacobson_bot I HenselianRing.jac
  apply IsUnit.of_map (Ideal.Quotient.mk I)
  have hyzero : Ideal.Quotient.mk I y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  simpa [hyzero] using hx.map (Ideal.Quotient.mk I)

end WeilConjectures.Etale


