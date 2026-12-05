-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_away_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:51.641581+00:00
-- url     : https://prove2.me/submissions/3c285de2-39e0-4825-bdab-a5490616599a

import Mathlib
import Definitions.hex_d4.hex_ff.Def_WeilConjectures_TraceFormula_FinitenessDevissageMidCoeff
import Theorems.hex_24.hex_4a.Thm_Algebra_Smooth_isIntegrallyClosed_of_isDomain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_away_isIntegrallyClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

/-- Generic smoothness and normality of a domain of finite type -/
theorem _root_.solution (K : Type) [Field K] [PerfectField K] (A : Type)
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] :
    ∃ a : A, a ≠ 0 ∧ Algebra.Smooth K (Localization.Away a) ∧
      IsIntegrallyClosed (Localization.Away a) := by
  let f : Spec (.of A) ⟶ Spec (.of K) := Spec.map (CommRingCat.ofHom (algebraMap K A))
  have : Algebra.FinitePresentation K A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : LocallyOfFinitePresentation f := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  have hg := f.genericPoint_mem_smoothLocus_of_perfectField
  obtain ⟨_, ⟨a, rfl⟩, hga, hsub⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp (PrimeSpectrum.isBasis_basic_opens (R := A))) hg
  have ha : a ≠ 0 := by
    rintro rfl
    exact hga (zero_mem _)
  refine ⟨a, ha, ?_⟩
  have hsm : Smooth (ιAway a ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    intro x _
    apply hsub
    change a ∉ Ideal.comap (algebraMap A (Localization.Away a)) x.asIdeal
    intro hx
    exact x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx
      (IsLocalization.Away.algebraMap_isUnit a))
  have he : ιAway a ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away a))) := by
    rw [ιAway, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  rw [he, HasRingHomProperty.Spec_iff (P := @Smooth)] at hsm
  have hS : Algebra.Smooth K (Localization.Away a) := RingHom.smooth_algebraMap.mp hsm
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  exact ⟨hS, Algebra.Smooth.isIntegrallyClosed_of_isDomain K (Localization.Away a)⟩

end WeilConjectures.TraceFormula.Finiteness
end

end
