-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.BT.FinFlat.bijective_of_lTensor
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T20:29:58.872468+00:00
-- url     : https://prove2.me/submissions/e77afc1c-acf4-425d-9a39-5f9c0e191f0e

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOfFlatSpecialFibreStatement
import Definitions.hex_cb.hex_46.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSchemeMapFromSpecialFibreStatement
import Definitions.hex_0d.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveLeftOfFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.FinFlat
theorem _root_.solution (R M N : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Finite R N] [Module.Flat R N] (f : M →ₗ[R] N)
    (h : Function.Bijective (f.lTensor (IsLocalRing.ResidueField R))) : Function.Bijective f := by
  haveI : Module.Free R N := Module.free_of_flat_of_isLocalRing
  refine ⟨?_, ?_⟩
  · obtain ⟨l', hl⟩ := (IsLocalRing.split_injective_iff_lTensor_residueField_injective f).2 h.1
    exact Function.HasLeftInverse.injective ⟨l', LinearMap.congr_fun hl⟩
  · rw [← LinearMap.range_eq_top, ← IsLocalRing.map_tensorProduct_mk_eq_top, eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := h.2 y
    obtain ⟨m, rfl⟩ := TensorProduct.mk_surjective R M (IsLocalRing.ResidueField R)
      Ideal.Quotient.mk_surjective x
    exact ⟨f m, LinearMap.mem_range_self f m, by simp⟩
