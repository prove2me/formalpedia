-- Prove2me | solution 1 for N25.unitPlaneToXH25_surjective
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:10:26.097198+00:00
-- url     : https://prove2.me/submissions/5e66379e-7ca3-4a0e-815c-8ba98d893f45

import Mathlib
import Definitions.hex_8a.hex_ba.Def_N25_UnitPlaneModularMap
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Theorems.hex_c8.hex_3c.Thm_N25_unitRelation25_qExpansion_certificate
import Definitions.hex_c8.hex_15.Def_N25_UnitRelation
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Theorems.hex_08.hex_8c.Thm_ModularCurve_qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit
import Definitions.hex_a9.hex_6d.Def_N25_UnitRelationCertificate
import Definitions.hex_8b.hex_c4.Def_Polynomial_BinomialResidue
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_c1.hex_33.Def_N25
import Theorems.hex_5e.hex_24.Thm_ModularForm_sturm_bound_of_isArithmetic
import Definitions.hex_48.hex_ce.Def_N25_UnitPlaneFunctionCoordinates
import Definitions.hex_e8.hex_6b.Def_N25_UnitPlaneFieldPointLift
import Theorems.hex_94.hex_84.Thm_N25_xH25_eq_adjoin_units
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Theorems.hex_9f.hex_bf.Thm_ModularCurve_ord_qInftyPlaceBar
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_2a.hex_4e.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.hex_35.hex_92.Thm_AlgebraicCurve_Place_exists_comap_algebraMap_eq_of_constantFieldExtension
import Definitions.hex_24.hex_b0.Def_ModularCurve_ComplexPlaceDictionaryOf
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_b7.hex_6d.Thm_ModularCurve_exists_ringHom_place_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_27.hex_02.Thm_ModularCurve_ord_eq_neg_width_of_order_eq_mul_ord_of_qExpansion_slash
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_8a.hex_b9.Thm_ModularCurve_exists_tendsto_realizeOf_mul_exp_of_not_mem_toValuationSubring
import Definitions.hex_33.hex_e4.Def_ModularCurve_SiegelFunction
import Theorems.hex_18.hex_9c.Thm_ModularCurve_realizeOf_eq_div
import Theorems.hex_8e.hex_86.Thm_ModularCurve_exists_complexPlaceDictionaryOf
import Theorems.hex_fe.hex_bd.Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_pt_eq_of_mem
import Definitions.hex_07.hex_39.Def_AlgebraicCurve_RatFuncPlaces
import Definitions.hex_ec.hex_76.Def_AlgebraicCurve_ConstantFieldPullback
import Definitions.hex_16.hex_da.Def_FieldTheory_RatAlgClosureGalois
import Definitions.hex_74.hex_45.Def_ModularCurve_GeometricBaseChange
import Theorems.hex_f0.hex_dd.Thm_AlgebraicCurve_Place_ord_eq_zero_of_isAlgebraic
import Theorems.hex_0f.hex_6e.Thm_AlgebraicCurve_Place_exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_5d.hex_81.Thm_AlgebraicCurve_Place_transcendental_of_ord_ne_zero
import Theorems.hex_57.hex_d2.Thm_AlgebraicCurve_Divisor_degree_eq_finrank_adjoin_of_eq_max_neg_ord
import Theorems.hex_dd.hex_a9.Thm_AlgebraicCurve_IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType
import Theorems.hex_bf.hex_33.Thm_N25_U25_zero_transcendental
import Theorems.hex_80.hex_73.Thm_N25_unitPlaneToXH25_coordinates

/-! The specified modular units generate the image of the plane function field. -/
namespace N25

/-- Generation by the two specified units makes their plane evaluation surjective. -/
theorem _root_.solution :
    Function.Surjective (unitPlaneFieldPointLift25 (U25 0) (U25 0 / U25 1)
      (unitRelation25_qExpansion_certificate ℚ) U25_zero_transcendental) := by
  let φ : UnitPlaneFF25 →ₐ[ℚ] N25.Endgame.FQ :=
    unitPlaneFieldPointLift25 (U25 0) (U25 0 / U25 1)
      (unitRelation25_qExpansion_certificate ℚ) U25_zero_transcendental
  change Function.Surjective φ
  let L : IntermediateField ℚ N25.Endgame.FQ :=
    { φ.toRingHom.fieldRange with
      algebraMap_mem' := fun a => ⟨algebraMap ℚ UnitPlaneFF25 a, φ.commutes a⟩ }
  have hgen : IntermediateField.adjoin ℚ
      ({U25 0, U25 0 / U25 1} : Set N25.Endgame.FQ) ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ⟨unitPlaneFunctionU25, unitPlaneToXH25_coordinates.1⟩
    · have hy' : y = U25 0 / U25 1 := Set.mem_singleton_iff.mp hy
      subst y
      exact ⟨unitPlaneFunctionV25, unitPlaneToXH25_coordinates.2⟩
  rw [xH25_eq_adjoin_units] at hgen
  intro y
  exact hgen (show y ∈ (⊤ : IntermediateField ℚ N25.Endgame.FQ) from trivial)

end N25
