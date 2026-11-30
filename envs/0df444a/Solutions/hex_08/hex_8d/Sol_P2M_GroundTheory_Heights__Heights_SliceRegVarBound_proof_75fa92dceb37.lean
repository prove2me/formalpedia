-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceRegVarBound_proof_75fa92dceb37
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:44:47.909815+00:00
-- url     : https://prove2.me/submissions/d5f076d5-2e80-479a-a284-c708a0dce824

import Mathlib
import Definitions.hex_87.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegVarBound
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Definitions.hex_24.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetLogNormDens
import Definitions.hex_ff.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegVarBound
import Theorems.hex_25.hex_35.Thm_P2M_GroundTheory_Heights__Heights_SliceRegVarBound_abs_chartDens_le_mul_6b8b5878f955
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_64.Thm_P2M_GroundTheory_Heights__Heights_ConeLogBound_proof_ab4a666aa1df
import Theorems.hex_56.hex_df.Thm_P2M_GroundTheory_Heights__Heights_CutOff_proof_fa25535eea0a
import Theorems.hex_fb.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_FormIntPos_proof_e8b316c8120e
import Theorems.hex_b4.hex_66.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_dens_sum_nonneg_ea8411436d13
import Theorems.hex_b9.hex_58.Thm_P2M_GroundTheory_Heights__Heights_FourB_FubiniStudyChartDensity_proof_879e708d5273
import Theorems.hex_c8.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FsLogSmul_proof_706c8ded022f
import Theorems.hex_7d.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_contDiffOn_fsLogReg_1721299e7b32
import Theorems.hex_a0.hex_99.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_fsLogReg_smul_28823a5d6dcc
import Theorems.hex_08.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_log_dualNorm_eq_818304009a5a
import Theorems.hex_1a.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_FubiniStudyLogRegularization_regMat_mulVec_ne_zero_94fc18949b0a
import Theorems.hex_e3.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_ComplexSets_fibre_finite_20785c71949c
import Theorems.hex_b9.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_Inter_TorusInvLevi_proof_7fb2d2bd56ad
import Theorems.hex_c5.hex_01.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_proof_6799f6abdb38
import Theorems.hex_8c.hex_18.Thm_P2M_GroundTheory_Heights__Heights_SheetLogNormDens_proof_dc9f6fff1bc6
import Theorems.hex_7b.hex_77.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_measurable_sheetSum_0ce06e8414ea
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_62.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SliceCut_measurable_f92e47842fbb
import Theorems.hex_b6.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_SliceSectionMass_proof_139e377538c6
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ContDiff
noncomputable section
open SliceRegVarBound FormIntegralPositivity
namespace GroundTheory.Heights₂.Heights
namespace SliceRegVarBound
theorem _root_.solution (hM : SliceFormMass.Statement) : SliceRegVarBound.Statement := by
  intro n e h W F u' ℓ ε C b₁ b₂ w hW hF hℓ hε hb₁ hb₂ hw hb₁C hb₂C hwI hbw
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb₁C 0)
  set J := W ⊔ Ideal.span {linForm ℓ - 1}
  unfold varInt
  split_ifs with hA
  swap
  · simp
  have hAfin := hA.choose_spec
  unfold chartInt
  set A := hA.choose
  set φ : Fin (e + 1) → (Fin n → ℂ) → ℝ := vecCons (fsLogReg h u' ε) fun _ x => Real.log (h.dualNorm x)
  set ψ : Fin (e + 1) → (Fin n → ℂ) → ℝ := fun _ x => Real.log (h.dualNorm x)
  have hfin : ∀ y, (fibre J A y).Finite := IndefiniteRowSideFullHecke.ComplexSets.fibre_finite hAfin

  have hMφ : Integrable (chartAbsDens J A (fun _ => 1) φ) := by
    have e1 : (fun (k : Fin (e + 1)) x => (vecCons 0 fun _ => 1 : Fin (e + 1) → ℝ) k *
        Real.log (h.dualNorm x) + (vecCons (fsLogReg h u' ε) fun _ _ => 0 :
          Fin (e + 1) → (Fin n → ℂ) → ℝ) k x) = φ := by
      funext k x
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp [φ]
    rw [← e1]
    refine hM n e h W F ℓ A _ _ _ hW hF hℓ hAfin (fun _ _ _ => rfl) continuousOn_const
      (fun k t x ht => ?_) fun k => ?_
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · exact FubiniStudyLogRegularization.fsLogReg_smul h u' ε ht x
      · rfl
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · exact FubiniStudyLogRegularization.contDiffOn_fsLogReg h u' hε
      · exact contDiffOn_const
  have hMψ : Integrable (chartAbsDens J A (fun _ => 1) ψ) := by
    have := hM n e h W F ℓ A (fun _ => 1) (fun _ => 1) (fun _ _ => 0) hW hF hℓ hAfin
      (fun _ _ _ => rfl) continuousOn_const (fun _ _ _ _ => rfl) fun _ => contDiffOn_const
    simpa [ψ] using this

  have hint : ∀ (f : (Fin n → ℂ) → ℝ) (K : ℝ) (Φ : Fin (e + 1) → (Fin n → ℂ) → ℝ), Measurable f →
      (∀ x, |f x| ≤ K) → Integrable (chartAbsDens J A (fun _ => 1) Φ) → Integrable (chartDens J A f Φ) :=
    fun f K Φ hfm hfK hΦ => (hΦ.const_mul K).mono'
      (SheetSumMeasurable.measurable_sheetSum hAfin (fun a b => a * b)
        (continuous_fst.mul continuous_snd).measurable hfm Φ).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact abs_chartDens_le_mul hfin f K hfK Φ y)
  have hw1 : ∀ x, |w x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hwI x).1], (hwI x).2⟩
  have i₁ := hint b₁ C φ hb₁ hb₁C hMφ
  have i₂ := hint b₂ C φ hb₂ hb₂C hMφ
  have iw := hint w 1 φ hw hw1 hMφ
  have iq := hint w 1 ψ hw hw1 hMψ

  have hpt : ∀ y, ‖chartDens J A b₁ φ y - chartDens J A b₂ φ y‖ ≤
      C * (chartDens J A w φ y + 2 * chartDens J A w ψ y) := by
    intro y
    rw [Real.norm_eq_abs]
    simp only [chartDens, sheetSum, finsum_mem_eq_finite_toFinset_sum _ (hfin y)]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨hxZ, rfl⟩ := hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      have := hxZ _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      simp [linForm] at this
    split_ifs with hs
    · have hsx := hs.choose_spec
      have hmq := dens_sum_nonneg SheetLogNormDens.proof h u' hε hsx hx0
      have hq : 0 ≤ maDens (fun k => ψ k ∘ hs.choose) (A *ᵥ x) := by
        have hpot : (fun k => ψ k ∘ hs.choose) = fun (_ : Fin (e + 1)) =>
            (fun z => Real.log √(∑ i, ‖(FubiniStudyLogRegularization.regMat h 0 1 *ᵥ z) i‖ ^ 2)) ∘ hs.choose := by
          funext k z
          exact FubiniStudyLogRegularization.log_dualNorm_eq h _
        rw [hpot]
        exact SheetLogNormDens.proof n (e + 1) (n + 1) J A x hs.choose
          (fun _ => FubiniStudyLogRegularization.regMat h 0 1) hsx fun _ =>
            FubiniStudyLogRegularization.regMat_mulVec_ne_zero h 0 one_pos hx0
      set m := maDens (fun k => φ k ∘ hs.choose) (A *ᵥ x)
      set q := maDens (fun k => ψ k ∘ hs.choose) (A *ᵥ x)
      have habs : |m| ≤ m + 2 * q := abs_le.2 ⟨by linarith, by linarith⟩
      have hw0 : 0 ≤ w x := (hwI x).1
      rw [← sub_mul, abs_mul]
      calc |b₁ x - b₂ x| * |m| ≤ (C * w x) * (m + 2 * q) :=
            mul_le_mul (hbw x) habs (abs_nonneg _) (mul_nonneg hC hw0)
        _ = C * (w x * m + 2 * (w x * q)) := by ring
    · simp
  calc |(∫ y, chartDens J A b₁ φ y) - ∫ y, chartDens J A b₂ φ y|
      = ‖∫ y, (chartDens J A b₁ φ y - chartDens J A b₂ φ y)‖ := by
        rw [integral_sub i₁ i₂, Real.norm_eq_abs]
    _ ≤ ∫ y, C * (chartDens J A w φ y + 2 * chartDens J A w ψ y) :=
        norm_integral_le_of_norm_le ((iw.add (iq.const_mul 2)).const_mul C) (Eventually.of_forall hpt)
    _ = C * ((∫ y, chartDens J A w φ y) + 2 * ∫ y, chartDens J A w ψ y) := by
        rw [integral_const_mul, integral_add iw (iq.const_mul 2), integral_const_mul]
end SliceRegVarBound
end GroundTheory.Heights₂.Heights
