-- Prove2me | Definitions.hex_09.hex_3c.Def_WeilConjectures_Etale_HenselizationPairHeavy
-- name    : WeilConjectures_Etale_HenselizationPairHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:57.148374+00:00
-- url     : https://prove2.me/theorems/093cc3d3-6da6-5a78-8565-27c58c891995
-- title:
--   The henselization of a pair is henselian
-- statement:
--   For a ring $A$ and an ideal $I$, let $A^h$ be the henselization of the pair (the algebraic henselization of $A\to A/I$, `pairHenselization I`). Algebra endomorphisms of $A^h$ agreeing after the counit to $A/I$ are equal; $IA^h$ lies in the Jacobson radical; $(A^h,IA^h)$ is a henselian pair (`henselianRing_algebraicHenselization`, registered as an instance). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02): henselization of a pair as a filtered colimit of étale algebras, p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Theorems.hex_3e.hex_85.Thm_WeilConjectures_Etale_algebraicHenselization_existsUnique_lift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The henselization of a pair is henselian -/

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

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

universe u

section AlgebraicHenselization

variable {A : Type u} [CommRing A] (I : Ideal A)

lemma algebraicHenselization_algHom_ext
    {h₁ h₂ : algebraicHenselization (henselizationQuotientMap I) →ₐ[A]
      algebraicHenselization (henselizationQuotientMap I)}
    (h : (algebraicHenselizationCounit (henselizationQuotientMap I)).comp h₁.toRingHom =
      (algebraicHenselizationCounit (henselizationQuotientMap I)).comp h₂.toRingHom) :
    h₁ = h₂ := by
  have hg : ((algebraicHenselizationCounit (henselizationQuotientMap I)).comp h₁.toRingHom).comp
      (algebraMap A (algebraicHenselization (henselizationQuotientMap I))) =
        henselizationQuotientMap I := by
    refine RingHom.ext fun a ↦ ?_
    change algebraicHenselizationCounit (henselizationQuotientMap I)
      (h₁ (algebraMap A _ a)) = _
    rw [AlgHom.commutes]
    exact RingHom.congr_fun (algebraicHenselizationCounit_comp_algebraMap _) a
  exact (algebraicHenselization_existsUnique_lift _ (algebraicHenselization_isIndEtale _) _
    hg).unique rfl h.symm

theorem map_le_jacobson_algebraicHenselization :
    I.map (algebraMap A (algebraicHenselization (henselizationQuotientMap I))) ≤
      Ring.jacobson (algebraicHenselization (henselizationQuotientMap I)) := by
  let H := algebraicHenselization (henselizationQuotientMap I)
  let c := algebraicHenselizationCounit (henselizationQuotientMap I)
  rw [← algebraicHenselizationCounit_quotient_ker, ← Ideal.jacobson_bot]
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  have hcu : c (x * y + 1) = 1 := by
    rw [map_add, map_mul, RingHom.mem_ker.mp hx, zero_mul, zero_add, map_one]
  let D := Localization.Away (x * y + 1)
  have hD : (algebraMap A D).IsIndEtale := by
    rw [IsScalarTower.algebraMap_eq A H D]
    exact (algebraicHenselization_isIndEtale _).comp
      (RingHom.Etale.isIndEtale (RingHom.etale_algebraMap.mpr inferInstance))
  let g : D →+* A ⧸ I :=
    IsLocalization.Away.lift (x * y + 1) (g := c) (by rw [hcu]; exact isUnit_one)
  have hgc : g.comp (algebraMap H D) = c := IsLocalization.Away.lift_comp _ _
  have hg : g.comp (algebraMap A D) = henselizationQuotientMap I := by
    rw [IsScalarTower.algebraMap_eq A H D, ← RingHom.comp_assoc, hgc,
      algebraicHenselizationCounit_comp_algebraMap]
  obtain ⟨s, hs, -⟩ := algebraicHenselization_existsUnique_lift _ hD g hg
  have key : s.comp (IsScalarTower.toAlgHom A H D) = AlgHom.id A H := by
    apply algebraicHenselization_algHom_ext
    refine RingHom.ext fun z ↦ ?_
    exact (RingHom.congr_fun hs _).trans (RingHom.congr_fun hgc z)
  have hu : IsUnit (s (algebraMap H D (x * y + 1))) :=
    (IsLocalization.Away.algebraMap_isUnit (x * y + 1)).map s
  rwa [show s (algebraMap H D (x * y + 1)) = x * y + 1 from AlgHom.congr_fun key _] at hu

theorem henselianRing_algebraicHenselization :
    HenselianRing (algebraicHenselization (henselizationQuotientMap I))
      (I.map (algebraMap A (algebraicHenselization (henselizationQuotientMap I)))) := by
  let H := algebraicHenselization (henselizationQuotientMap I)
  let c := algebraicHenselizationCounit (henselizationQuotientMap I)
  let J := I.map (algebraMap A H)
  have hker : RingHom.ker c = J := algebraicHenselizationCounit_quotient_ker I
  apply henselian_if_exists_section _ _ (map_le_jacobson_algebraicHenselization I)
  intro S _ _ _ g
  let q : H ⧸ J →+* A ⧸ I := Ideal.Quotient.lift J c fun x hx ↦ by
    rw [← RingHom.mem_ker, hker]
    exact hx
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.lift_mk] at hz
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hker]
    exact hz
  let _ : Algebra A S := ((algebraMap H S).comp (algebraMap A H)).toAlgebra
  have hS : (algebraMap A S).IsIndEtale :=
    (algebraicHenselization_isIndEtale _).comp
      (RingHom.Etale.isIndEtale (RingHom.etale_algebraMap.mpr inferInstance))
  let gbar : S →+* A ⧸ I := q.comp g.toRingHom
  have hgbar_alg : gbar.comp (algebraMap H S) = c := by
    refine RingHom.ext fun z ↦ ?_
    change q (g (algebraMap H S z)) = c z
    rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.lift_mk]
  have hgbar : gbar.comp (algebraMap A S) = henselizationQuotientMap I := by
    change gbar.comp ((algebraMap H S).comp (algebraMap A H)) = _
    rw [← RingHom.comp_assoc, hgbar_alg, algebraicHenselizationCounit_comp_algebraMap]
  obtain ⟨τ, hτ, -⟩ := algebraicHenselization_existsUnique_lift _ hS gbar hgbar
  let ι : H →ₐ[A] S := { algebraMap H S with commutes' := fun _ ↦ rfl }
  have key : τ.comp ι = AlgHom.id A H := by
    apply algebraicHenselization_algHom_ext
    refine RingHom.ext fun z ↦ ?_
    exact (RingHom.congr_fun hτ _).trans (RingHom.congr_fun hgbar_alg z)
  refine ⟨{ τ.toRingHom with commutes' := fun z ↦ AlgHom.congr_fun key z }, ?_⟩
  refine RingHom.ext fun s ↦ hq ?_
  change q (Ideal.Quotient.mk J (τ s)) = q (g s)
  rw [Ideal.Quotient.lift_mk]
  exact RingHom.congr_fun hτ s

/-- The henselization of a pair is a henselian pair. Registered as an instance. -/
instance henselianRing_pairHenselization :
    HenselianRing (pairHenselization I) (I.map (algebraMap A (pairHenselization I))) :=
  henselianRing_algebraicHenselization I

end AlgebraicHenselization

end WeilConjectures.Etale.Henselization


