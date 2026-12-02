-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol.prod_det_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:31:59.690473+00:00
-- url     : https://prove2.me/submissions/1a0f5986-6938-47ca-a187-20c2dfd3cc41

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7f.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_CardZBasisEqMulFinrank
import Definitions.hex_27.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspDataOfFamily
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_2f.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeGramDeterminant
import Theorems.hex_63.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoCovol_conj_extEmb_comp
import Theorems.hex_30.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_IsoCovol_cmSum_bijective
import Theorems.hex_4a.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_FamEx_Lin_extEmb_comp
import Theorems.hex_8f.hex_87.Thm_GlobalTheory_CompanionTheory_Relay_isotropic_eigencomponent_conjugate_form
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_58.hex_57.Thm_GlobalTheory_T_isotropic_eigencomponent_conjugate_form
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b2.hex_23.Thm_LevelTowerAlt_ip_conj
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
open NumberField.ComplexEmbedding GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.Lin
open scoped Kronecker ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {Ψ : Type} [Fintype Ψ]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol
theorem _root_.solution (R : RiemLat E g Λ) {σ : Ψ → (𝓞 E →+* ℂ)} (hσ : IsCMFam σ) {I : Submodule (𝓞 E) Λ}
    (hI : IsIsoSub R.form I) {ρ : ℕ} {v : Fin ρ → Λ} (hv : ∀ a, v a ∈ I) :
    ∏ s : E →+* ℂ, (R.gram fun a => eigComp R.B (s.comp (algebraMap (𝓞 E) E)) (R.P (v a))).det =
      ((∏ τ, ((R.gram fun a => eigComp R.B (σ τ) (R.P (v a))).det.re) ^ 2 : ℝ) : ℂ) := by
  classical
  rw [← (Equiv.ofBijective _ (cmSum_bijective hσ)).prod_comp, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl fun τ _ => ?_
  simp only [Equiv.ofBijective_apply, cmSum, Sum.elim_inl, Sum.elim_inr, extEmb_comp, conj_extEmb_comp]
  set G := R.gram fun a => eigComp R.B (σ τ) (R.P (v a)) with hGdef
  have hconj : (R.gram fun a => eigComp R.B ((starRingEnd ℂ).comp (σ τ)) (R.P (v a))) = G.map (starRingEnd ℂ) := by
    ext a b
    exact (GlobalTheory.T.isotropic_eigencomponent_conjugate_form E g Λ Ψ R I hI (σ τ)).1 _ (hv a) _ (hv b)
  have htr : G.map (starRingEnd ℂ) = Gᵀ := by
    ext a b
    exact ip_conj R _ _
  have hdet : starRingEnd ℂ G.det = G.det := by
    have h1 := RingHom.map_det (starRingEnd ℂ) G
    rw [RingHom.mapMatrix_apply, htr, det_transpose] at h1
    exact h1
  have hre : (G.det.re : ℂ) = G.det := Complex.conj_eq_iff_re.1 hdet
  rw [hconj, htr, det_transpose, hre]
  ring
end GlobalTheory.CompanionTheory.Ar.Cusp.IsoCovol
