-- Prove2me | Definitions.hex_0e.hex_e7.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFunctionFieldFinite
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormFunctionFieldFinite
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:26.523951+00:00
-- url     : https://prove2.me/theorems/0ee76ef5-2b03-5d57-980a-5074a1922bfa
-- title:
--   The generic fibre of a finite map of curves
-- statement:
--   For finite $f$, the map of function fields is compatible with germs, and the square of generic points is a pullback.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6e.hex_ea.Def_WeilConjectures_Etale_IntegralMultiplesRelativeSpec
import Definitions.hex_02.hex_d2.Def_WeilConjectures_PoincareDuality_TraceFKChartNormFraction
import Definitions.hex_69.hex_19.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The generic fibre of a finite map of curves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.Etale (genericMap genericMap_eq)
open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f]

theorem chartFunctionFieldMap_germ (U : Y.Opens) [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] :
    Y.germToFunctionField U ≫ chartFunctionFieldMap f =
      f.app U ≫ X.germToFunctionField (f ⁻¹ᵁ U) := by
  unfold chartFunctionFieldMap Scheme.germToFunctionField
  rw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]

private theorem chartFunctionField_data [IsFinite f] :
    (chartFunctionFieldMap f).hom.Finite ∧
      IsPullback (genericMap X) (Spec.map (chartFunctionFieldMap f)) f (genericMap Y) := by
  obtain ⟨U, hU, hη, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y)
    (x := genericPoint Y) (U := ⊤) trivial
  let V := f ⁻¹ᵁ U
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  have : Nonempty V := by
    obtain ⟨_, hu, x, rfl⟩ :=
      f.denseRange.inter_open_nonempty (U : Set Y) U.isOpen ⟨_, hη⟩
    exact ⟨⟨x, hu⟩⟩
  let A := Γ(Y, U)
  let B := Γ(X, V)
  let F := Y.functionField
  let L := X.functionField
  let m := chartFunctionFieldMap f
  let : Algebra A B := (f.app U).hom.toAlgebra
  let : Algebra F L := m.hom.toAlgebra
  let : Algebra A L := ((X.germToFunctionField V).hom.comp (f.app U).hom).toAlgebra
  have hAB : Module.Finite A B := f.finite_app U hU
  have hcomm : m.hom.comp (Y.germToFunctionField U).hom =
      (X.germToFunctionField V).hom.comp (f.app U).hom :=
    congrArg CommRingCat.Hom.hom (chartFunctionFieldMap_germ f U)
  have : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' hcomm.symm
  have hA : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen Y U hU
  have hB : IsFractionRing B L := functionField_isFractionRing_of_isAffineOpen X V (hU.preimage f)
  have hfaithful : FaithfulSMul A B := by
    apply (faithfulSMul_iff_algebraMap_injective A B).mpr
    have h := m.hom.injective.comp (Y.germToFunctionField_injective U)
    change Function.Injective (m.hom.comp (Y.germToFunctionField U).hom) at h
    rw [hcomm] at h
    intro a b hab
    exact h (congrArg (X.germToFunctionField V).hom hab)
  have : IsLocalization (Algebra.algebraMapSubmonoid B A⁰) L :=
    chartFraction_isLocalization (A := A)
  have hfin : (chartFunctionFieldMap f).hom.Finite := Module.Finite.of_isLocalization A B A⁰
  have hAlgebra : Algebra.IsPushout A B F L := chartFraction_isPushout
  have hpo : IsPushout (f.app U) (Y.germToFunctionField U)
      (X.germToFunctionField V) m := by
    change IsPushout (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A F)) (CommRingCat.ofHom (algebraMap B L))
      (CommRingCat.ofHom (algebraMap F L))
    exact CommRingCat.isPushout_iff_isPushout.mpr hAlgebra
  let hV : IsAffineOpen V := hU.preimage f
  have hleft := isPullback_SpecMap_of_isPushout _ _ _ _ hpo
  have hright := WeilConjectures.Etale.EmbedGlobal.isPullback_source f hU hV
  have hp := hleft.paste_horiz hright
  have hgX : Spec.map (X.germToFunctionField V) ≫ hV.fromSpec = genericMap X :=
    (genericMap_eq hV).symm
  have hgY : Spec.map (Y.germToFunctionField U) ≫ hU.fromSpec = genericMap Y :=
    (genericMap_eq hU).symm
  exact ⟨hfin, hgX ▸ hgY ▸ hp⟩

theorem chartGenericMap_isPullback [IsFinite f] :
    IsPullback (genericMap X) (Spec.map (chartFunctionFieldMap f)) f (genericMap Y) :=
  (chartFunctionField_data f).2

end WeilConjectures.PoincareDuality.TraceFK


