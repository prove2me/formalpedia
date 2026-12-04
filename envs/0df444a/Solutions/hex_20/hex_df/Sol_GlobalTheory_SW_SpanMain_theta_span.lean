-- Prove2me | solution 1 for GlobalTheory.SW.SpanMain.theta_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:51:13.901212+00:00
-- url     : https://prove2.me/submissions/ff660ae9-1a48-4471-afc5-dab07f9b08ac

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_0a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianKernelIntegrableOnThinSlab
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SetIntegralCompOfStable
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodsLactSymplectic
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFamilyInvariantOfFockInner
import Definitions.hex_83.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatticeOperatorCoefficients
import Definitions.hex_e1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsFundamentalDomain
import Definitions.hex_3a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernelIdentity
import Definitions.hex_13.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableSetIntegralOfSummableNorm
import Definitions.hex_e9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsOpenFrames
import Definitions.hex_ef.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IntegrableTsumOfSummableIntegralNorm
import Definitions.hex_c4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSeriesSpanBoundedForms
import Theorems.hex_03.hex_22.Thm_GlobalTheory_SW_SpanMain_summable_of_ne
import Theorems.hex_c5.hex_bb.Thm_GlobalTheory_SW_SpanMain_bound_on
import Theorems.hex_e0.hex_69.Thm_GlobalTheory_SW_SpanMain_unfold_frames
import Theorems.hex_81.hex_2e.Thm_GlobalTheory_SW_SpanMain_mp_restrict
import Theorems.hex_d2.hex_c4.Thm_GlobalTheory_CuspFormEvaluationComplement_main
import Theorems.hex_6c.hex_57.Thm_GlobalTheory_DoubledSpace_reducedForm_mk
import Theorems.hex_ec.hex_f1.Thm_GlobalTheory_FJZero_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_c2.hex_04.Thm_GlobalTheory_PerMove_hermC_unitary
import Theorems.hex_c9.hex_64.Thm_GlobalTheory_PosSemidefShiftByScalar_main
import Theorems.hex_b5.hex_75.Thm_GlobalTheory_SW_IsUn_lact_mem
import Theorems.hex_12.hex_09.Thm_GlobalTheory_SW_Neumann_main
import Theorems.hex_db.hex_e0.Thm_GlobalTheory_SW_exists_invFam_rowHighest
import Theorems.hex_3f.hex_12.Thm_GlobalTheory_SW_finite_cls_and_stab
import Theorems.hex_6e.hex_c4.Thm_GlobalTheory_SW_kern_integrableOn_slab
import Theorems.hex_81.hex_fc.Thm_GlobalTheory_SW_kern_reproducing
import Theorems.hex_5a.hex_b8.Thm_GlobalTheory_SW_kernel_identity
import Theorems.hex_b5.hex_87.Thm_GlobalTheory_SW_lattice_operator_coefficients
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_c6.hex_53.Thm_GlobalTheory_SW_thin_slab
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_1f.hex_f6.Thm_GlobalTheory_Up_FreeBall_mono
import Theorems.hex_64.hex_f7.Thm_GlobalTheory_Up_IsPole_mono
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_isoTransvection_conj
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.DoubledSpace.reducedForm_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.spanCovol_bot
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.SpanMain
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.SW.SpanMain
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → 4 * r < n → ∀ (M : ℕ) (Δ : Subgroup (GL (Fin r) E)) (𝓛 : Set (Lt E r)) (Φ : Lt E r → Lt E n → TF n g) (μ : GL (Fin r) E → Lt E r → ℂ), 0 < M → IsSystem X bas idx M Δ 𝓛 Φ μ → ∀ (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (F : Lt E r → Frame X.Ψ r → ℂ), IsForm X Δ 𝓛 μ (wtOf X hr c c' n) F → InSpan X hr bas idx M 𝓛 Φ (Harm.rowHighest ℂ c c' : Submodule ℂ (Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n))) F := by
  intro E _ _ _ r X g q0 hr bas idx n hs hn hrn M Δ 𝓛 Φ μ hM hS c c' F hF
  obtain ⟨m, P, hP, hP0, hPi⟩ := exists_invFam_rowHighest X.Ψ q0 X.p0 n c c' (by omega)
  obtain ⟨a, θ, ha, hθ, hC1, hC2⟩ := lattice_operator_coefficients E r X g bas idx n hs hn M Δ 𝓛 Φ μ hM hS
  obtain ⟨κ, hκ, hker⟩ := kernel_identity E r X g q0 hr bas idx n hs hn hrn M Δ 𝓛 Φ μ hM hS
  replace hker := hker c c' m P hP hPi
  obtain ⟨C, hC⟩ : ∃ C : Lt E r → Lt E r → ℂ,
      ∀ L L', classSum M (fun Λ => ip (Φ L Λ) (Φ L' Λ)) = C L L' := ⟨_, fun _ _ => rfl⟩
  simp only [hC] at hC1 hC2 hker
  obtain ⟨F', hF', hFF⟩ := Neumann.main E r X Δ 𝓛 μ (wtOf X hr c c' n) C a θ ha hθ
    (fun γ hγ L hL => ⟨hS.stab γ hγ L hL, (hS.mu γ hγ L hL).1⟩)
    (fun γ hγ x hx => (hS.un γ hγ).lact_mem hx) hC1 hC2 F hF
  obtain ⟨δ₀, hδ₀, hslab⟩ := thin_slab E r X
  obtain ⟨δ₁, hδ₁, hint⟩ := kern_integrableOn_slab E r X g q0 hr idx n c c' m P hn hP (by omega)
  obtain ⟨δ₂, hδ₂, hrep⟩ := kern_reproducing E r X g q0 hr idx n c c' m P hn hP (by omega) hP0
  obtain ⟨δ, hδ, h0, h1, h2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ :=
    ⟨min δ₀ (min δ₁ δ₂), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨hopen, hsub, horth, -, hun, ⟨K, hK⟩, -⟩ := hslab δ hδ h0
  replace hint := hint δ hδ h1
  obtain ⟨ρ, hρ, hrep⟩ := hrep δ hδ h2
  have hmeas : MeasurableSet (slab X δ) := hopen.measurableSet
  obtain ⟨B, hB⟩ := hF'.bdd
  obtain ⟨B', hB0⟩ := bound_on X (wtOf X hr c c' n) (slab X δ) K B
    (fun x hx => hsub (horth x hx)) hK
  have hB' : ∀ L ∈ 𝓛, ∀ x ∈ slab X δ, ‖F' L x‖ ≤ B' := fun L hL =>
    hB0 _ (hF'.bor L hL) (hB L hL)
  have : Finite (Cls E n M) := (finite_cls_and_stab E n M hM).1
  letI : Fintype (Cls E n M) := Fintype.ofFinite _
  have hae : ∀ᵐ y ∂(volume.restrict (slab X δ)), y ∈ slab X δ := ae_restrict_mem hmeas
  have hi : ∀ x₁ ∈ X.dom, ∀ L ∈ 𝓛, Integrable (fun y => kern X hr idx P x₁ y * F' L y)
      (volume.restrict (slab X δ)) := fun x₁ hx₁ L hL =>
    Integrable.mul_bdd (c := B') (hint x₁ hx₁).1
      (((hF'.hol L hL).continuousOn.mono hsub).aestronglyMeasurable hmeas)
      (hae.mono fun y hy => hB' L hL y hy)
  have hmp : ∀ γ ∈ Δ, MeasurePreserving (lact γ : Frame X.Ψ r → Frame X.Ψ r)
      (volume.restrict (slab X δ)) (volume.restrict (slab X δ)) := fun γ hγ => by
    have e : (lact γ : Frame X.Ψ r → Frame X.Ψ r) =
        X.lmulC fun τ => (γ : Matrix (Fin r) (Fin r) E).map τ.1 := rfl
    have h3 := hun (fun τ => (γ : Matrix (Fin r) (Fin r) E).map τ.1)
      fun τ v w => by rw [PerMove.hermC_unitary _ _ _ (hS.un γ hγ)]
    rw [e]
    exact mp_restrict _ hmeas _ h3.1 h3.2.1
  generalize kern X hr idx P = Kr at hker hint hrep hi
  have hsum : ∀ p ∈ 𝓛 ×ˢ X.dom,
      Summable fun L : 𝓛 => ∫ y in slab X δ, ‖C p.1 L * (Kr p.2 y * F' L y)‖ := fun p hp => by
    refine Summable.of_nonneg_of_le (fun L => integral_nonneg fun y => norm_nonneg _)
      (fun L => ?_) ((summable_of_ne 𝓛 p.1 (fun L => ‖C p.1 L‖) (hC1 p.1 hp.1).2.1).mul_right
        (∫ y in slab X δ, ‖Kr p.2 y‖ * B'))
    simp only [norm_mul]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae ?_ ((hint p.2 hp.2).1.norm.mul_const _)
      (hae.mono fun y hy => ?_)) (norm_nonneg _)
    · simpa only [norm_mul] using (hi p.2 hp.2 L L.2).norm
    · exact mul_le_mul_of_nonneg_left (hB' L L.2 y hy) (norm_nonneg _)
  obtain ⟨th, hth⟩ : ∃ th : Lt E r → Lt E n → Fin m → Frame X.Ψ r → ℂ,
      ∀ L Λ j x, thP X hr bas idx (Φ L Λ) (P j) x = th L Λ j x := ⟨_, fun _ _ _ _ => rfl⟩
  simp only [hth] at hker
  obtain ⟨N, k, b, hb⟩ := unfold_frames X Δ 𝓛 hS.un hS.lat hS.stab (slab X δ) hmeas hsub hmp
    (Lt E r × Frame X.Ψ r) (Cls E n M × Fin m)
    (𝓛 ×ˢ X.dom) (fun p L y => C p.1 L * (Kr p.2 y * F' L y))
    (fun p hp L hL => (hi p.2 hp.2 L hL).const_mul _) hsum
    (fun j p => th p.1 (Quot.out j.1).1 j.2 p.2)
    (fun j L y => κ⁻¹ * (wt M (Quot.out j.1).1 : ℂ) *
      conj (th L (Quot.out j.1).1 j.2 y) * F' L y)
    (fun p hp L hL y hy => by
      have h3 := ((hker p.1 hp.1 L hL p.2 hp.2 y (hsub hy)).mul_left κ⁻¹).mul_right (F' L y)
      refine Eq.trans (tsum_congr fun γ => ?_) (h3.tsum_eq.trans ?_)
      · rw [hF'.aut γ γ.2 L hL y (hsub hy), Complex.inv_eq_conj (hS.mu γ γ.2 L hL).1]
        field_simp
      · rw [classSum, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        ring)
  refine ⟨N, fun i => (Quot.out (k i).1).1, fun i => P (k i).2, fun i => (ρ : ℂ)⁻¹ * b i,
    fun i => ⟨(Quot.out (k i).1).2, hP _⟩, fun L hL x hx => ?_⟩
  have h3 := hb (L, x) ⟨hL, hx⟩
  have hρ' : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ.ne'
  have h4 : ∀ L' : 𝓛, ∫ y in slab X δ, C L L' * (Kr x y * F' L' y) =
      ρ * (C L L' * F' L' x) := fun L' => by
    rw [integral_const_mul, hrep (F' L') (hF'.hol _ L'.2) (hF'.bor _ L'.2)
      ⟨B, hB _ L'.2⟩ x hx]
    ring
  simp only [h4] at h3
  rw [tsum_mul_left, ← hFF L hL x hx] at h3
  simp only [mul_assoc, hth]
  rw [← Finset.mul_sum, ← h3, inv_mul_cancel_left₀ hρ']
end GlobalTheory.SW.SpanMain
