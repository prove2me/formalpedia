-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isFunctionField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:08.595683+00:00
-- url     : https://prove2.me/submissions/f2b12964-9447-4a16-b225-ce35f7668bf0

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_e4.hex_9d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveFunctionField
import Theorems.hex_7b.hex_40.Thm_GroundTheory_Arith_SchemeCoh_isFunctionField_of_ringKrullDim_eq_one
import Theorems.hex_c9.hex_50.Thm_GroundTheory_Arith_SchemeCoh_exists_ne_genericPoint
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {k : Type u} [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [IsIntegral X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X = 1) :
    GroundTheory.FunctionField.IsFunctionField k X.functionField := by
  obtain ⟨x, hx⟩ := exists_ne_genericPoint X hX
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  let : Algebra k Γ(X, U) :=
    ((X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom.comp (scalarRingHom X)).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := by
    have h := (X ↘ Spec (.of k)).finiteType_appLE (isAffineOpen_top (Spec (.of k))) hU le_top
    have e : algebraMap k Γ(X, U) = ((X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.comp
        (Scheme.ΓSpecIso (.of k)).inv.hom := rfl
    rw [← RingHom.finiteType_algebraMap, e]
    refine h.comp (RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, ?_⟩)
    simp
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have : IsScalarTower k Γ(X, U) X.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun c => ?_
    rw [algebraMap_functionField]
    change X.germToFunctionField ⊤ (scalarRingHom X c) = X.germToFunctionField U
      (X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (scalarRingHom X c))
    simp only [Scheme.germToFunctionField, TopCat.Presheaf.germ_res_apply]
  have hdim : ringKrullDim Γ(X, U) = 1 := by
    have hle : ringKrullDim Γ(X, U) ≤ 1 := by
      rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
      change topologicalKrullDim (Spec Γ(X, U)) ≤ 1
      rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
      exact (topologicalKrullDim_subspace_le X U).trans hX.le
    have hηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
    have hnf : ¬ IsField Γ(X, U) := by
      intro hF
      let := hF.toField
      have h2 := hU.isoSpec.hom.homeomorph.injective
        (Subsingleton.elim (α := PrimeSpectrum Γ(X, U)) (hU.isoSpec.hom.homeomorph ⟨x, hxU⟩)
          (hU.isoSpec.hom.homeomorph ⟨genericPoint X, hηU⟩))
      exact hx (congrArg Subtype.val h2)
    have h0 : ringKrullDim Γ(X, U) ≠ 0 := fun h => hnf (by
      have : Ring.KrullDimLE 0 Γ(X, U) := by
        rw [Ring.krullDimLE_iff, h]
        rfl
      exact Ring.KrullDimLE.isField_of_isDomain)
    have hnn : 0 ≤ ringKrullDim Γ(X, U) := ringKrullDim_nonneg_of_nontrivial
    generalize ringKrullDim Γ(X, U) = d at hle h0 hnn ⊢
    induction d using WithBot.recBotCoe with
    | bot => exact absurd hnn (by simp)
    | coe n =>
      have h1 : n ≤ 1 := by exact_mod_cast hle
      have h2 : n ≠ 0 := by exact_mod_cast h0
      rw [le_antisymm h1 (Order.one_le_iff_ne_zero.mpr h2)]
      rfl
  exact isFunctionField_of_ringKrullDim_eq_one k Γ(X, U) X.functionField hdim
end GroundTheory.Arith.SchemeCoh
