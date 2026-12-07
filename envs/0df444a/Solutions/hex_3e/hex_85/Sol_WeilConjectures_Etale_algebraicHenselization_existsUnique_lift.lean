-- Prove2me | solution 1 for WeilConjectures.Etale.algebraicHenselization_existsUnique_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:56:05.781442+00:00
-- url     : https://prove2.me/submissions/5f2fd85b-dbb9-4990-8493-f9a504f38236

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
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.algebraicHenselization_existsUnique_lift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale

open private henselizationToTarget coreHenselizationHomEquivAtAlgebraMap
  QuotientImplementation.algebraicHenselizationCounit_surjective
  QuotientImplementation.algebraicHenselizationCounit_ker
  from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

variable {A C : Type u} [CommRing A] [CommRing C]

/-- Universal property of the algebraic henselization for ind-étale algebras -/
theorem _root_.solution (f : A →+* C) {D : Type u} [CommRing D]
    [Algebra A D] (hD : (algebraMap A D).IsIndEtale) (g : D →+* C)
    (hg : g.comp (algebraMap A D) = f) :
    ∃! h : D →ₐ[A] algebraicHenselization f,
      (algebraicHenselizationCounit f).comp h.toRingHom = g := by
  letI := f.toAlgebra
  let g' : D →ₐ[A] C := { g with commutes' := fun a ↦ RingHom.congr_fun hg a }
  let e := coreHenselizationHomEquivAtAlgebraMap (D := D) f hD
  have hsymm : ∀ h : D →ₐ[A] algebraicHenselization f,
      e.symm h = { (algebraicHenselizationCounit f).comp h.toRingHom with
        commutes' := (e.symm h).commutes' } := fun h ↦ rfl
  refine ⟨e g', ?_, fun h hh ↦ ?_⟩
  · have h1 : e.symm (e g') = g' := e.symm_apply_apply g'
    rw [hsymm] at h1
    exact RingHom.ext fun x ↦ DFunLike.congr_fun h1 x
  · have h1 : e.symm h = g' := by
      rw [hsymm]
      exact AlgHom.ext fun x ↦ RingHom.congr_fun hh x
    rw [← h1, e.apply_symm_apply]

end WeilConjectures.Etale
end

end
