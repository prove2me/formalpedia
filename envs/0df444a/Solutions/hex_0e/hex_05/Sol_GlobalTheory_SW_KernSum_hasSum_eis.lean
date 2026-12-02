-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.hasSum_eis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:45:21.981678+00:00
-- url     : https://prove2.me/submissions/2661d8ab-596f-4b7c-bca2-2dbb8de90f26

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_fa.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MapConjInv
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_2d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisAutomorphyLinear
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MaximalIsotropicDoubledGraphOrIsotropicStatement
import Definitions.hex_ac.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EisensteinSeriesTermUnitaryGraphStatement
import Definitions.hex_fc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilDoubledTestFunctionZeroEqZeroStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_d1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeightStatement
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionSiegelParabolicExplicitStatement
import Definitions.hex_7b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsHeatSwdStatement
import Definitions.hex_47.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_InvariantPolyDerivKillsDoubledHeatSolutionStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDefiniteHermitianOfFourMulLtStatement
import Definitions.hex_3a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernelIdentity
import Theorems.hex_e6.hex_c5.Thm_GlobalTheory_SW_KernSum_isSB_wG
import Theorems.hex_f6.hex_80.Thm_GlobalTheory_SW_KernSum_ip_smul_right
import Theorems.hex_6c.hex_57.Thm_GlobalTheory_DoubledSpace_reducedForm_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_92.hex_f8.Thm_GlobalTheory_SW_DblPair_iota_mem
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
import Theorems.hex_61.hex_13.Thm_GlobalTheory_SW_eis_automorphy_linear
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_T_doubledHermitianTestFunction_spec
import Theorems.hex_87.hex_50.Thm_GlobalTheory_T_eisensteinSeries_term_unitary_graph
import Theorems.hex_0a.hex_90.Thm_GlobalTheory_T_hermitianWeilAction_siegelParabolic_explicit
import Theorems.hex_0b.hex_4e.Thm_GlobalTheory_T_maximalIsotropic_doubled_graph_or_isotropic
import Theorems.hex_1e.hex_ea.Thm_GlobalTheory_T_weil_doubledTestFunction_zero_eq_zero
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_isoTransvection_conj
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
open GlobalTheory GlobalTheory.SW
open GlobalTheory.SW.KernSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r}
namespace GlobalTheory.SW.KernSum
theorem _root_.solution (hb : IsSympl X bas) (hn : Even n) (h4 : 4 * r < n) {M : ℕ}
    {Δ : Subgroup (GL (Fin r) E)} {𝓛 : Set (Lt E r)} {Φ : Lt E r → Lt E n → TF n g}
    {μ : GL (Fin r) E → Lt E r → ℂ} (hS : IsSystem X bas idx M Δ 𝓛 Φ μ) {a : ℂ}
    (ha : ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ → dbl X bas idx φ₁ φ₂ 0 = a * ip φ₁ φ₂)
    {L₁ L₂ : Lt E r} (h₁ : L₁ ∈ 𝓛) (h₂ : L₂ ∈ 𝓛) {x₁ x₂ : Frame X.Ψ r} (hx₁ : x₁ ∈ X.dom)
    (hx₂ : x₂ ∈ X.dom) {Λ : Lt E n} (hΛ : Λ ∈ Vset E n M) (z w : Fin n → Fin g → ℂ) :
    HasSum (fun γ : Δ => a * ip (Φ L₁ Λ) (Φ (mapL γ L₂) Λ) * conj (μ γ L₂) *
        kZero X idx x₁ (lact γ x₂) z w)
      (kZero X idx x₁ x₂ z w * eis X.Ψ (dbl X bas idx (Φ L₁ Λ) (Φ L₂ Λ)) (dblZ X x₁ x₂)
        (dblz X idx x₁ x₂ z w) (dblz' X idx x₁ x₂ z w)) := by
  set φ₁ := Φ L₁ Λ with hφ₁def
  set φ₂ := Φ L₂ Λ with hφ₂def
  have hφ₁ : IsSB φ₁ := hS.sb L₁ h₁ Λ hΛ
  have hφ₂ : IsSB φ₂ := hS.sb L₂ h₂ Λ hΛ
  have hψ : IsSB (dbl X bas idx φ₁ φ₂) := (GlobalTheory.T.doubledHermitianTestFunction_spec E r X g bas idx n hb hn φ₁ φ₂ hφ₁ hφ₂).1
  obtain ⟨hT, hZ, -⟩ := GlobalTheory.SW.dblZ_mem_Hn E r X x₁ hx₁ x₂ hx₂
  have hsum := (GlobalTheory.SW.eis_automorphy_linear E X.Ψ hT n r hn h4 _ hψ _ hZ).1
    (dblz X idx x₁ x₂ z w) (dblz' X idx x₁ x₂ z w)
  have hU := (hsum.of_norm.hasSum).mul_left (kZero X idx x₁ x₂ z w)
  have hun1 : IsUn X (1 : GL (Fin r) E) := by
    intro u v
    simp
  let lagOf : Δ → Lag E r := fun γ =>
    ⟨botSpan (iota X 1 γ), iota X 1 γ, DblPair.iota_mem X hun1 (hS.un γ γ.2), rfl⟩
  have hinj : Function.Injective lagOf := by
    intro γ γ' h
    have h' : botSpan (iota X 1 (γ : GL (Fin r) E)) = botSpan (iota X 1 (γ' : GL (Fin r) E)) :=
      congrArg Subtype.val h
    exact Subtype.ext ((GlobalTheory.T.maximalIsotropic_doubled_graph_or_isotropic E r X).1 γ γ' (hS.un γ γ.2) (hS.un γ' γ'.2) h')
  have hterm : ∀ γ : GL (Fin r) E, IsUn X γ → ∀ U : Lag E r, botSpan (iota X 1 γ) = U.1 →
      kZero X idx x₁ x₂ z w * eisTerm X.Ψ U.2.choose (dbl X bas idx φ₁ φ₂) (dblZ X x₁ x₂)
        (dblz X idx x₁ x₂ z w) (dblz' X idx x₁ x₂ z w) =
      a * ip φ₁ (wG X bas idx γ φ₂) * kZero X idx x₁ (lact γ x₂) z w := by
    intro γ hγ U hUγ
    have e1 := (GlobalTheory.T.hermitianWeilAction_siegelParabolic_explicit E X.Ψ hT n r hn _ hψ).2 U.2.choose U.2.choose_spec.1 (iota X 1 γ)
      (DblPair.iota_mem X hun1 hγ) (U.2.choose_spec.2.trans hUγ.symm) _ hZ
      (dblz X idx x₁ x₂ z w) (dblz' X idx x₁ x₂ z w)
    have e2 := GlobalTheory.T.eisensteinSeries_term_unitary_graph E r X g bas idx n hb hn γ hγ φ₁ φ₂ hφ₁ hφ₂ x₁ hx₁ x₂ hx₂ z w
    have e3 := ha φ₁ _ hφ₁ (isSB_wG (X := X) (bas := bas) (idx := idx) γ φ₂)
    rw [e1, e2, e3]
  have hzero : ∀ U ∉ Set.range lagOf, kZero X idx x₁ x₂ z w * eisTerm X.Ψ U.2.choose
      (dbl X bas idx φ₁ φ₂) (dblZ X x₁ x₂) (dblz X idx x₁ x₂ z w) (dblz' X idx x₁ x₂ z w) = 0 := by
    intro U hU'
    rcases (GlobalTheory.T.maximalIsotropic_doubled_graph_or_isotropic E r X).2 U with ⟨γ, hγ, hUγ⟩ | ⟨ξ, hξ0, hξ, hmem⟩
    · have hγΔ : γ ∉ Δ := fun hΔ => hU' ⟨⟨γ, hΔ⟩, Subtype.ext hUγ⟩
      have e1 := hterm γ hγ U hUγ
      have e2 := hS.supp γ hγ hγΔ L₁ h₁ L₂ h₂ Λ hΛ
      rw [e1, e2]
      ring
    · have hw : weil X.Ψ U.2.choose (dbl X bas idx φ₁ φ₂) 0 = 0 :=
        GlobalTheory.T.weil_doubledTestFunction_zero_eq_zero E r X g bas idx n hb hn φ₁ φ₂ hφ₁ hφ₂ ξ (hS.cusp ξ hξ0 hξ L₁ h₁ Λ hΛ)
          U.2.choose U.2.choose_spec.1 (by rw [U.2.choose_spec.2]; exact hmem)
      unfold eisTerm
      rw [hw]
      ring
  have hmain := (hinj.hasSum_iff hzero).2 hU
  unfold eis
  convert hmain using 1
  funext γ
  have hΦ' : IsSB (Φ (mapL γ L₂) Λ) := hS.sb _ (hS.stab γ γ.2 L₂ h₂) Λ hΛ
  have e1 := hterm γ (hS.un γ γ.2) (lagOf γ) rfl
  have e2 := (hS.mu γ γ.2 L₂ h₂).2 Λ hΛ
  have e3 := ip_smul_right hφ₁ hΦ' (μ γ L₂)
  simp only [Function.comp_apply]
  rw [e1, e2, e3]
  ring
end GlobalTheory.SW.KernSum
