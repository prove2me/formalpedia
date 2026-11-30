-- Prove2me | solution 1 for N25.Endgame.five_frobenius_fixed_places
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-16T19:24:30.341189+00:00
-- url     : https://prove2.me/submissions/4399091d-5ed9-4374-9b7f-5e1d191b4ca8

import Theorems.hex_71.hex_b8.Thm_N25_Endgame_frobenius_fixedPlaces_card_eq_finiteField25
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_2e.hex_46.Def_N25_UnitLaurentField
import Definitions.hex_85.hex_90.Def_N25_CoefficientMap
import Theorems.hex_61.hex_46.Thm_ModularCurve_qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_af.hex_36.Thm_AlgebraicCurve_finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
import Theorems.hex_09.hex_e0.Thm_ValuationSubring_isAlgClosed_residueField
import Theorems.hex_4c.hex_d8.Thm_N25_Endgame_xHF2_degreeOnePlace_count25
import Definitions.hex_19.hex_e6.Def_N25_FiniteBaseFunctionFields
import Definitions.hex_67.hex_f0.Def_N25_CanonicalModularDictionaryGoodCharacteristic
import Definitions.hex_ad.hex_73.Def_AlgebraicCurve_PlaceFieldEquiv
import Definitions.hex_70.hex_66.Def_N25_CanonicalPointPlaces
import Definitions.hex_20.hex_8f.Def_N25_CanonicalNormalizedPoints
import Definitions.hex_06.hex_2a.Def_N25_NormalizedPointPivot
import Definitions.hex_0d.hex_28.Def_N25_ExplicitBinaryFieldSemantics
import Definitions.hex_4d.hex_07.Def_N25_ExplicitSmallThreeSemantic
import Definitions.hex_0b.hex_1f.Def_N25_ExplicitF16Field
import Definitions.hex_a1.hex_da.Def_N25_NormalizedPointPredicates
import Definitions.hex_e8.hex_ff.Def_N25_CanonicalThreeNormalization
import Definitions.hex_40.hex_77.Def_N25_ExplicitSmallThreeFields
import Definitions.hex_0f.hex_10.Def_N25_ExplicitKummerThreeProjective
import Definitions.hex_d3.hex_c8.Def_N25_ExplicitWeilThreeLinear
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81

namespace N25.Endgame

/-- The five degree-one places of the binary form are precisely the fixed
geometric places of Frobenius. -/
theorem _root_.solution (D₂ : RedDatum25 2) :
    (Function.fixedPoints (frobPlace25 D₂)).Finite ∧
      Nat.card (Function.fixedPoints (frobPlace25 D₂)) = 5 := by
  let : IsAlgClosed (κ D₂.A) := ValuationSubring.isAlgClosed_residueField D₂.A
  have hc := frobenius_fixedPlaces_card_eq_finiteField25
    2 (ZMod 2) (κ D₂.A) 1 (by decide) (by simp)
  simp only [Function.iterate_one] at hc
  have hcard : Nat.card (Function.fixedPoints (frobPlace25 D₂)) = 5 :=
    hc.trans xHF2_degreeOnePlace_count25
  let : Finite (Function.fixedPoints (frobPlace25 D₂)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  exact ⟨Set.toFinite _, hcard⟩

end N25.Endgame
