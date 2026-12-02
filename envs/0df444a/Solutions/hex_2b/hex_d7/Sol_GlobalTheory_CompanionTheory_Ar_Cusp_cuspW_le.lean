-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.cuspW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:27:50.838464+00:00
-- url     : https://prove2.me/submissions/8ae96e4c-56f0-4196-bd96-a61b632e73f1

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminantStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_b0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_LinearIndependentRealOfIntOfDiscrete
import Definitions.hex_d6.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PMinkowskiCovolumeBound
import Definitions.hex_76.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_PCuspWeightBound
import Definitions.hex_f0.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBounds
import Theorems.hex_e3.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_lam1_le_alt
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_firstMinimum_pos_ter
import Theorems.hex_6e.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_RiemLat_neg_log_covolume_le
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_24.hex_09.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_Heights__Heights_NineStatements_FullerData_hodgeAdd_apply_ea5c448a954c
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open scoped MatrixOrder InnerProductSpace
open RiemLat
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (R : RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (m : ℕ), IsCMFam σ → R.HasRank σ m → 1 ≤ m → 0 < R.lam1 ∧ (∀ v : Λ, v ≠ 0 → R.lam1 ≤ Real.sqrt (R.normSq v)) ∧ (∀ I, R.IsCusp I → -Real.log (R.nz σ I) ≤ R.cuspW σ ∧ Module.finrank (𝓞 E) I ≤ m) ∧ 0 ≤ R.cuspW σ ∧ R.cuspW σ ≤ Fintype.card Ψ * m * (2 * max 0 (Real.log (1 / R.lam1)) + Real.log (2 * Fintype.card Ψ * m * (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ))))) := by
  intro E _ _ _ g Λ _ _ Ψ _ R σ m hσ hm hm1
  obtain ⟨τ⟩ : Nonempty Ψ := by
    obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := Fintype.card_pos_iff.mp (by rw [Embeddings.card]; exact Module.finrank_pos)
    by_contra hΨ
    rw [not_nonempty_iff] at hΨ
    have h := hσ.2 (φ.comp (algebraMap (𝓞 E) E))
    simp only [IsEmpty.exists_iff, not_false_eq_true, iff_true] at h
  have hg : g ≠ 0 := by
    rintro rfl
    have h := hm τ
    rw [Module.finrank_zero_of_subsingleton] at h
    omega
  haveI : Nontrivial Λ := by
    haveI := R.free
    haveI := R.fin
    exact Module.nontrivial_of_finrank_pos (R := ℤ) (by rw [R.rank]; omega)
  have hlam := R.firstMinimum_pos_ter
  set bound : ℝ := Fintype.card Ψ * m * (2 * max 0 (Real.log (1 / R.lam1)) + Real.log (2 * Fintype.card Ψ * m * (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ))))) with hbound
  have hterm : ∀ x ∈ {x | ∃ I, R.IsCusp I ∧ x = -Real.log (R.nz σ I)}, x ≤ bound := by
    rintro x ⟨I, hI, rfl⟩
    exact (R.neg_log_covolume_le hσ hm hm1 τ hlam hI.2.2 hI.1).1
  have hbdd : BddAbove {x | ∃ I, R.IsCusp I ∧ x = -Real.log (R.nz σ I)} := ⟨bound, hterm⟩
  have hb0 : 0 ≤ bound := by
    have hrd1 : 1 ≤ |(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ)) := by
      refine Real.one_le_rpow ?_ (by positivity)
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero E)
    have hf1 : (1 : ℝ) ≤ Fintype.card Ψ := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨τ⟩
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have h1 : 0 ≤ Real.log (2 * Fintype.card Ψ * m * (|(discr E : ℝ)| ^ (1 / (Module.finrank ℚ E : ℝ)))) := by
      refine Real.log_nonneg ?_
      have h2 : (1 : ℝ) ≤ Fintype.card Ψ * m := one_le_mul_of_one_le_of_one_le hf1 hm1'
      have h3 := one_le_mul_of_one_le_of_one_le h2 hrd1
      nlinarith
    have h4 : 0 ≤ max 0 (Real.log (1 / R.lam1)) := le_max_left _ _
    rw [hbound]
    positivity
  refine ⟨hlam, R.lam1_le_alt, fun I hI => ⟨?_, (R.neg_log_covolume_le hσ hm hm1 τ hlam hI.2.2 hI.1).2⟩, le_max_left _ _, ?_⟩
  · exact (le_csSup hbdd ⟨I, hI, rfl⟩).trans (le_max_right _ _)
  · refine max_le hb0 ?_
    by_cases hne : {x | ∃ I, R.IsCusp I ∧ x = -Real.log (R.nz σ I)}.Nonempty
    · exact csSup_le hne hterm
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
      exact hb0
end GlobalTheory.CompanionTheory.Ar.Cusp
