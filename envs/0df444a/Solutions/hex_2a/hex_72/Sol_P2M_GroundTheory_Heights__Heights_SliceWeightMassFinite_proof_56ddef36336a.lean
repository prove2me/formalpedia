-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceWeightMassFinite_proof_56ddef36336a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:45:17.699132+00:00
-- url     : https://prove2.me/submissions/122e84af-777a-4a4b-96d7-ee8b22ae8c94

import Mathlib
import Definitions.hex_ba.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceWeightMassFinite
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_66.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceWeightMassFinite
import Theorems.hex_52.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_SliceWeightMassFinite_exists_bound_030440dce30c
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
import Theorems.hex_eb.hex_90.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_isClosed_zeroSet_b1e5ce62660e
import Theorems.hex_7b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_measurable_sheetSum_0ce06e8414ea
import Theorems.hex_92.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_sheetSum_le_mul_0df1d0f6a4b5
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SliceWeightMassFinite
theorem _root_.solution (h₁ : SliceMassFinite.Statement) : SliceWeightMassFinite.Statement := by
  classical
  intro n d h I ℓ A a hI hℓ hdim hA hdeg ha
  set φ : Fin d → (Fin n → ℂ) → ℝ := fun _ x => Real.log (h.dualNorm x) with hφ
  have h0 : ∀ x ∈ zeroSet I, x ≠ 0 := by
    rintro x hx rfl
    have := hx _ hℓ
    simp [linForm] at this
  obtain ⟨M, hM⟩ := SliceWeightMassFinite.exists_bound a hdeg ha
  set g : (Fin n → ℂ) → ℝ := (zeroSet I).piecewise a 0 with hgdef
  have hg : Measurable g :=
    (ha.mono fun x hx => h0 x hx).measurable_piecewise continuousOn_const
      (SheetSumMeasurable.isClosed_zeroSet I).measurableSet
  have heq : chartAbsDens I A a φ = chartAbsDens I A g φ := by
    funext y
    unfold chartAbsDens sheetSum
    refine finsum_congr fun x => finsum_congr fun hx => ?_
    simp only [hgdef, Set.piecewise_eq_of_mem _ _ _ hx.1]
  have hmeas : Measurable (chartAbsDens I A a φ) := by
    rw [heq]
    exact SheetSumMeasurable.measurable_sheetSum hA (fun u v => |u * v|)
      (continuous_fst.mul continuous_snd).abs.measurable hg φ
  refine ((h₁ n d h I ℓ A hI hℓ hdim hA).const_mul M).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hnn : 0 ≤ chartAbsDens I A a φ y :=
    finsum_nonneg fun _ => finsum_nonneg fun _ => by split_ifs <;> positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  refine sheetSum_le_mul (IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hA y) M _ _ fun x hx s _ => ?_
  rw [abs_mul, one_mul]
  exact mul_le_mul_of_nonneg_right (hM x (h0 x hx.1)) (abs_nonneg _)
end SliceWeightMassFinite
end GroundTheory.Heights₂.Heights
