-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.contDiffAt_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:37:56.680733+00:00
-- url     : https://prove2.me/submissions/1d2f44b4-ec3e-41cd-bb95-164ddfce6e4d

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
import Theorems.hex_cf.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_entry_eq
import Theorems.hex_7b.hex_aa.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_contDiffAt_inv
import Theorems.hex_db.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_exists_section
import Theorems.hex_af.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_exists_basis
import Theorems.hex_67.hex_6c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_contDiffAt_realPeriods
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
theorem _root_.solution {n a : ℕ} {Λ : Type} [AddCommGroup Λ] (L : Flat.LogPeriods n a g Λ)
    {u₀ : Fin n → ℂ} (hu : u₀ ∈ Flat.punct n a 1) (k l : Fin g) :
    ContDiffAt ℝ ∞ (fun u => L.H u k l) u₀ := by
  obtain ⟨b, hb⟩ := exists_basis L
  obtain ⟨σ, hσ, hev⟩ := exists_section L.a_le hu
  have hw₀ : σ u₀ ∈ logCover L.a_le := hev.self_of_nhds.1
  let Em : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ := Matrix.of fun i j => ((L.E (b i) (b j) : ℤ) : ℝ)
  let p : (Fin n → ℂ) → Fin g ⊕ Fin g → Fin g → ℂ := fun w i => L.P w (b i)
  have hall : ∀ w ∈ logCover L.a_le, (realPeriods (p w)).det ≠ 0 ∧ ∀ k l, L.H (expCover a w) k l =
      (coordForm (p w) Em (.inr k) (.inl l) : ℂ) + Complex.I * (coordForm (p w) Em (.inl k) (.inl l) : ℂ) :=
    fun w hw => entry_eq _ (p w) Em hb fun i j => L.im w hw (b i) (b j)
  have hA : ∀ s i, ContDiffAt ℝ ∞ (fun w => realPeriods (p w) s i) (σ u₀) :=
    fun s i => contDiffAt_realPeriods L b hw₀ s i
  have hB := contDiffAt_inv hA (hall _ hw₀).1
  have hC : ∀ s t, ContDiffAt ℝ ∞ (fun w => coordForm (p w) Em s t) (σ u₀) := by
    intro s t
    simp only [coordForm, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffAt.sum fun j _ => (ContDiffAt.sum fun i _ => (hB i s).mul contDiffAt_const).mul (hB j t)
  have hc : ∀ s t, ContDiffAt ℝ ∞ (fun w => (coordForm (p w) Em s t : ℂ)) (σ u₀) := fun s t =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hC s t)
  have hF : ContDiffAt ℝ ∞ (fun w => (coordForm (p w) Em (.inr k) (.inl l) : ℂ) +
      Complex.I * (coordForm (p w) Em (.inl k) (.inl l) : ℂ)) (σ u₀) :=
    (hc _ _).add (contDiffAt_const.mul (hc _ _))
  refine (ContDiffAt.comp u₀ hF hσ).congr_of_eventuallyEq ?_
  filter_upwards [hev] with u hu'
  have h1 := (hall _ hu'.1).2 k l
  rw [hu'.2] at h1
  exact h1
end GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
