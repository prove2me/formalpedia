-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.haarGL_restrict
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:53:57.08333+00:00
-- url     : https://prove2.me/submissions/69682827-2190-4798-93b8-0ece95a70f61

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_f6.hex_fe.Thm_GlobalTheory_FlagBase_LeviInt_measurable_detNorm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_DetSlab_measurable_detNorm
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution (hj : 1 ≤ j) : (haarGL E j).restrict {g | 0 < detNorm E j g} = haarGL E j := by
  have hm : MeasurableSet {g : MatInf E j | ¬ 0 < detNorm E j g} :=
    (measurableSet_lt measurable_const measurable_detNorm).compl
  refine Measure.restrict_eq_self_of_ae_mem ?_
  rw [ae_iff]
  show haarGL E j {g | ¬ 0 < detNorm E j g} = 0
  have key : (volume : Measure (InfinitePlace E → Fin j → Fin j → ℂ)).withDensity
      (fun x => ENNReal.ofReal ((∏ w, ‖(Matrix.of (x w)).det‖ ^ 2)⁻¹ ^ j))
      {x | ¬ 0 < ∏ w, ‖(Matrix.of (x w)).det‖ ^ 2} = 0 := by
    have hm2 : MeasurableSet
        {x : InfinitePlace E → Fin j → Fin j → ℂ | ¬ 0 < ∏ w, ‖(Matrix.of (x w)).det‖ ^ 2} := hm
    rw [withDensity_apply _ hm2, ← lintegral_indicator hm2]
    have hz : {x : InfinitePlace E → Fin j → Fin j → ℂ | ¬ 0 < ∏ w, ‖(Matrix.of (x w)).det‖ ^ 2}.indicator
        (fun x => ENNReal.ofReal ((∏ w, ‖(Matrix.of (x w)).det‖ ^ 2)⁻¹ ^ j)) = 0 := by
      funext x
      refine Set.indicator_apply_eq_zero.2 fun hx => ?_
      have h0 : ∏ w, ‖(Matrix.of (x w)).det‖ ^ 2 = 0 :=
        le_antisymm (not_lt.1 hx) (Finset.prod_nonneg fun w _ => sq_nonneg _)
      rw [h0, _root_.inv_zero, zero_pow (by omega), ENNReal.ofReal_zero]
    rw [hz]
    exact lintegral_zero
  exact key
end GlobalTheory.FlagBase.LeviInt
