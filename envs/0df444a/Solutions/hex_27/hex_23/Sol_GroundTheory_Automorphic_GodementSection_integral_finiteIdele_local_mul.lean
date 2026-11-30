-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.integral_finiteIdele_local_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:10:34.596806+00:00
-- url     : https://prove2.me/submissions/a0675cae-25cc-4878-b74b-7157722e1f4f

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Theorems.hex_b9.hex_76.Thm_GroundTheory_Automorphic_GodementSection_measurable_finUnitsAt
import Theorems.hex_5c.hex_07.Thm_GroundTheory_Automorphic_GodementSection_apply_finUnitsSingle_mul
import Theorems.hex_18.hex_36.Thm_GroundTheory_Automorphic_GodementSection_measurableSet_intUnitsAtS
import Theorems.hex_a7.hex_e2.Thm_GroundTheory_Automorphic_GodementSection_integral_comp_finUnitsAt_mul_nnreal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable {S : Finset (HeightOneSpectrum (𝓞 K))}
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution {F : ((v : S) → (v.1.adicCompletion K)ˣ) → ℂ}
    (hF : Integrable F (multHaarS S)) {G : (FiniteAdeleRing (𝓞 K) K)ˣ → ℂ} (hGm : Measurable G)
    (hG : ∀ b b', (∀ w ∉ S, finUnitAt w b = finUnitAt w b') → G b = G b')
    (hGi : Integrable ((finUnitsAt S ⁻¹' intUnitsAtS S).indicator G) (finiteIdeleMeasure K)) :
    Integrable (fun b ↦ F (finUnitsAt S b) * G b) (finiteIdeleMeasure K) ∧
      ∫ b, F (finUnitsAt S b) * G b ∂finiteIdeleMeasure K =
        (∫ a, F a ∂multHaarS S) *
          ∫ b, (finUnitsAt S ⁻¹' intUnitsAtS S).indicator G b ∂finiteIdeleMeasure K := by
  set U := finUnitsAt S ⁻¹' intUnitsAtS S with hUdef
  have hUm : MeasurableSet U := measurable_finUnitsAt S (measurableSet_intUnitsAtS S)
  have key : ∀ p : ℂ → ℝ, Measurable p → (∀ z, |p z| ≤ ‖z‖) →
      Integrable (U.indicator fun b ↦ (((p (G b)).toNNReal : ℝ))) (finiteIdeleMeasure K) ∧
      Integrable (fun b ↦ F (finUnitsAt S b) * (((p (G b)).toNNReal : ℝ) : ℂ)) (finiteIdeleMeasure K) ∧
      ∫ b, F (finUnitsAt S b) * (((p (G b)).toNNReal : ℝ) : ℂ) ∂finiteIdeleMeasure K =
        (∫ a, F a ∂multHaarS S) *
          ((∫ b, U.indicator (fun b ↦ (((p (G b)).toNNReal : ℝ))) b ∂finiteIdeleMeasure K : ℝ) : ℂ) := by
    intro p hp hpz
    have hgm : Measurable fun b ↦ (p (G b)).toNNReal := (hp.comp hGm).real_toNNReal
    have hinv : ∀ a b, (p (G (finUnitsSingle S a * b))).toNNReal = (p (G b)).toNNReal :=
      fun a b ↦ by rw [apply_finUnitsSingle_mul S hG a b]
    have hgi : Integrable (U.indicator fun b ↦ (((p (G b)).toNNReal : ℝ))) (finiteIdeleMeasure K) := by
      refine hGi.norm.mono' ((measurable_coe_nnreal_real.comp hgm).indicator hUm).aestronglyMeasurable
        (Eventually.of_forall fun b ↦ ?_)
      classical
      simp only [Set.indicator_apply]
      split_ifs
      · rw [Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal']
        exact max_le ((le_abs_self _).trans (hpz _)) (norm_nonneg _)
      · simp
    obtain ⟨h1, h2⟩ := integral_comp_finUnitsAt_mul_nnreal hgm hinv hgi hF
    exact ⟨hgi, h1, h2⟩
  obtain ⟨i1, j1, e1⟩ := key (fun z ↦ z.re) Complex.measurable_re fun z ↦ Complex.abs_re_le_norm z
  obtain ⟨i2, j2, e2⟩ := key (fun z ↦ -z.re) Complex.measurable_re.neg fun z ↦ by
    rw [abs_neg]; exact Complex.abs_re_le_norm z
  obtain ⟨i3, j3, e3⟩ := key (fun z ↦ z.im) Complex.measurable_im fun z ↦ Complex.abs_im_le_norm z
  obtain ⟨i4, j4, e4⟩ := key (fun z ↦ -z.im) Complex.measurable_im.neg fun z ↦ by
    rw [abs_neg]; exact Complex.abs_im_le_norm z
  have hsplit : ∀ z : ℂ, z = ((((z.re).toNNReal : ℝ) - ((-z.re).toNNReal : ℝ) : ℝ) : ℂ) +
      ((((z.im).toNNReal : ℝ) - ((-z.im).toNNReal : ℝ) : ℝ) : ℂ) * Complex.I := fun z ↦ by
    simp only [Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
    exact (Complex.re_add_im z).symm
  have hL : ∀ b, F (finUnitsAt S b) * G b =
      (F (finUnitsAt S b) * ((((G b).re).toNNReal : ℝ) : ℂ) -
        F (finUnitsAt S b) * (((-(G b).re).toNNReal : ℝ) : ℂ)) +
      (F (finUnitsAt S b) * ((((G b).im).toNNReal : ℝ) : ℂ) -
        F (finUnitsAt S b) * (((-(G b).im).toNNReal : ℝ) : ℂ)) * Complex.I := fun b ↦ by
    conv_lhs => rw [hsplit (G b)]
    push_cast
    ring
  have hR : ∀ b, U.indicator G b =
      (((U.indicator (fun b ↦ (((G b).re).toNNReal : ℝ)) b -
        U.indicator (fun b ↦ ((-(G b).re).toNNReal : ℝ)) b : ℝ) : ℂ)) +
      (((U.indicator (fun b ↦ (((G b).im).toNNReal : ℝ)) b -
        U.indicator (fun b ↦ ((-(G b).im).toNNReal : ℝ)) b : ℝ) : ℂ)) * Complex.I := fun b ↦ by
    classical
    simp only [Set.indicator_apply]
    split_ifs
    · exact hsplit (G b)
    · simp
  set f1 := fun b ↦ F (finUnitsAt S b) * ((((G b).re).toNNReal : ℝ) : ℂ)
  set f2 := fun b ↦ F (finUnitsAt S b) * (((-(G b).re).toNNReal : ℝ) : ℂ)
  set f3 := fun b ↦ F (finUnitsAt S b) * ((((G b).im).toNNReal : ℝ) : ℂ)
  set f4 := fun b ↦ F (finUnitsAt S b) * (((-(G b).im).toNNReal : ℝ) : ℂ)
  set r1 := U.indicator (fun b ↦ (((G b).re).toNNReal : ℝ))
  set r2 := U.indicator (fun b ↦ ((-(G b).re).toNNReal : ℝ))
  set r3 := U.indicator (fun b ↦ (((G b).im).toNNReal : ℝ))
  set r4 := U.indicator (fun b ↦ ((-(G b).im).toNNReal : ℝ))
  have k12 : Integrable (fun b ↦ f1 b - f2 b) (finiteIdeleMeasure K) := j1.sub j2
  have k34 : Integrable (fun b ↦ (f3 b - f4 b) * Complex.I) (finiteIdeleMeasure K) :=
    (j3.sub j4).mul_const _
  have l12 : Integrable (fun b ↦ ((r1 b - r2 b : ℝ) : ℂ)) (finiteIdeleMeasure K) := (i1.sub i2).ofReal
  have l34 : Integrable (fun b ↦ ((r3 b - r4 b : ℝ) : ℂ) * Complex.I) (finiteIdeleMeasure K) :=
    (i3.sub i4).ofReal.mul_const _
  have hL' : (fun b ↦ F (finUnitsAt S b) * G b) = fun b ↦ (f1 b - f2 b) + (f3 b - f4 b) * Complex.I :=
    funext hL
  have hR' : U.indicator G = fun b ↦ ((r1 b - r2 b : ℝ) : ℂ) + ((r3 b - r4 b : ℝ) : ℂ) * Complex.I :=
    funext hR
  refine ⟨?_, ?_⟩
  · rw [hL']
    exact k12.add k34
  · rw [hL', hR', integral_add k12 k34, integral_add l12 l34, integral_sub j1 j2, integral_mul_const,
      integral_sub j3 j4, e1, e2, e3, e4, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_sub i1 i2, integral_sub i3 i4]
    push_cast
    ring
end GroundTheory.Automorphic.GodementSection
