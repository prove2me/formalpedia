-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.EpsteinMain.Hd.isEpCont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:13:57.96472+00:00
-- url     : https://prove2.me/submissions/7e6dfec2-f16b-4d93-81c4-4e3567fef73b

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_7c.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchExponentEqZeroOfMulSelf
import Definitions.hex_2c.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationPairEntirePartBound
import Definitions.hex_c7.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSetIntegralIoiOne
import Definitions.hex_23.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsSide
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntNeg
import Definitions.hex_8d.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntSmul
import Definitions.hex_9d.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPi
import Definitions.hex_b4.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_MeasurePreservingCompEquiv
import Definitions.hex_40.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCIntegrandMulDiagonalToNormOne
import Definitions.hex_48.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousTranslatedIntegrand
import Definitions.hex_78.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntLtrSubThetaCConst
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Definitions.hex_c3.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolCharOneEq
import Definitions.hex_83.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ContinuousOnThetaCFunLtr
import Theorems.hex_73.hex_6c.Thm_GlobalTheory_CompanionTheory_EpsteinMain_Hd_entireForm_eq
import Theorems.hex_81.hex_41.Thm_GlobalTheory_CompanionTheory_EpsteinMain_Hd_differentiable_entireForm
import Theorems.hex_be.hex_49.Thm_GlobalTheory_CompanionTheory_EpsteinMain_Hd_pairAt_bound
import Theorems.hex_9d.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt_f__ba1a39507ea5
import Theorems.hex_d8.hex_62.Thm_P2M_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_pairAt_g__96af27136220
import Theorems.hex_07.hex_fd.Thm_GlobalTheory_CompanionTheory_EpsteinMain_Hd_continuous_entireForm_inv
import Theorems.hex_0f.hex_9b.Thm_GlobalTheory_CompanionTheory_EisRk1_archExponent_eq_zero_of_mul_self
import Theorems.hex_3d.hex_bc.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_epstein_eq_mellin
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_44.hex_26.Thm_GroundTheory_Global_HeckeCharacter_coeffTerm_bot
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_26.hex_8e.Thm_P2M_GlobalTheory_CompanionTheory_EisRk1_weakFEPair_norm____le_87242b20429a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.coeffTerm_bot
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_circleToUnits
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk



set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinMain GlobalTheory.CompanionTheory.EpsteinMain.Hd
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
  GroundTheory.Automorphic.GodementSection IdeleGroup PositivityTheory.RgEis Set Asymptotics
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Nonempty ι] (w : InfinitePlace k) {Ψ : (ι → 𝔸[k]) → ℂ}
  (hΨ : Ψ ∈ schwartzBruhatPi k ι) {ω : HeckeCharacter k} (hω : ω * ω = 1)
namespace GlobalTheory.CompanionTheory.EpsteinMain.Hd
theorem _root_.solution : IsEpCont Ψ ω fun z m ↦ entireForm (pairAt w hΨ hω m⁻¹) z where
  entire m := differentiable_entireForm _
  cont := continuous_entireForm_inv w hΨ hω
  eq := by
    intro z hz m
    have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp only [Complex.zero_re] at hz
      linarith
    have hzk : z ≠ (((pairAt w hΨ hω m⁻¹).k : ℝ) : ℂ) := by
      intro h
      have h2 : z.re = (Fintype.card ι : ℝ) := by
        rw [h]
        exact Complex.ofReal_re _
      linarith
    have hm := ((pairAt w hΨ hω m⁻¹).hasMellin (s := z) hz).2
    have he := (GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.epstein_eq_mellin w ω hΨ hz m).2
    rw [GlobalTheory.CompanionTheory.EisRk1.archExponent_eq_zero_of_mul_self w hω] at he
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at he
    show entireForm (pairAt w hΨ hω m⁻¹) z = _
    rw [entireForm_eq _ hz0 hzk, he]
    have hk : (((pairAt w hΨ hω m⁻¹).k : ℝ) : ℂ) = (Fintype.card ι : ℂ) := by
      show (((Fintype.card ι : ℝ)) : ℂ) = _
      simp
    rw [hk, ← hm]
    rfl
  strip := by
    intro a b C hC
    have hC' : IsCompact ((fun m : GL ι 𝔸[k] ↦ m⁻¹) '' C) := hC.image continuous_inv
    set N : ℝ := (Fintype.card ι : ℝ) with hNdef
    have hN : 0 ≤ N := Nat.cast_nonneg _
    obtain ⟨M, hM0, hM⟩ := pairAt_bound w hΨ hω hC' (|a| + |b| + N + 1)
    obtain ⟨B₁, hB₁⟩ := hC'.exists_bound_of_continuousOn
      (continuous_pairAt_f₀ w hΨ hω).continuousOn
    obtain ⟨B₂, hB₂⟩ := hC'.exists_bound_of_continuousOn
      (continuous_pairAt_g₀ w hΨ hω).continuousOn
    set B : ℝ := max 0 (max B₁ B₂) with hBdef
    have hB0 : 0 ≤ B := le_max_left _ _
    refine ⟨(N + 1) * (2 * M) + (N + 2) * B, fun z hza hzb m hm ↦ ?_⟩
    have hA : m⁻¹ ∈ (fun m : GL ι 𝔸[k] ↦ m⁻¹) '' C := ⟨m, hm, rfl⟩
    set P := pairAt w hΨ hω m⁻¹ with hP
    have hPk : P.k = N := rfl
    have hPε : P.ε = 1 := rfl
    have ha := neg_abs_le a
    have hb := le_abs_self b
    have habs := abs_nonneg a
    have habs' := abs_nonneg b
    have h1 : 1 ≤ (|a| + |b| + N + 1) - z.re := by linarith
    have h2 : 1 ≤ (|a| + |b| + N + 1) - (P.k - z.re) := by rw [hPk]; linarith
    have hΛ := GlobalTheory.CompanionTheory.EisRk1.weakFEPair_norm_Λ₀_le P (r := |a| + |b| + N + 1) (M := M)
      (fun x hx ↦ (hM _ hA x hx).1) (fun x hx ↦ (hM _ hA x hx).2) z (by linarith) (by linarith)
    have hΛ' : ‖P.Λ₀ z‖ ≤ 2 * M := by
      rw [hPε, norm_one, one_mul] at hΛ
      have e1 := div_le_self hM0 h1
      have e2 := div_le_self hM0 h2
      linarith
    have hf₀ : ‖P.f₀‖ ≤ B := (hB₁ _ hA).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hg₀ : ‖P.g₀‖ ≤ B := (hB₂ _ hA).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hzn : ‖z - ((N : ℝ) : ℂ)‖ ≤ ‖z‖ + N := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_of_nonneg hN]
    show ‖entireForm P z‖ ≤ _
    have hnorm : ‖entireForm P z‖ ≤ ‖z‖ * (‖z‖ + N) * (2 * M) + (‖z‖ + N) * B + ‖z‖ * B := by
      have e : entireForm P z = z * (z - ((N : ℝ) : ℂ)) * P.Λ₀ z - (z - ((N : ℝ) : ℂ)) * P.f₀ +
          z * P.g₀ := by
        simp only [entireForm, hPk, hPε, mul_one]
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hzn (norm_nonneg _)) hΛ' (norm_nonneg _)
          (by positivity)
      · rw [norm_mul]
        exact mul_le_mul hzn hf₀ (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left hg₀ (norm_nonneg _)
    refine hnorm.trans ?_
    set s : ℝ := ‖z‖ with hs
    have hs0 : 0 ≤ s := norm_nonneg _
    have hL : 0 ≤ 2 * M := by positivity
    have t1 : s * (s + N) * (2 * M) ≤ (N + 1) * (2 * M) * (1 + s) ^ 2 := by
      have : s * (s + N) ≤ (N + 1) * (1 + s) ^ 2 := by nlinarith [mul_nonneg hN hs0, mul_nonneg hs0 hs0, mul_nonneg hN (mul_nonneg hs0 hs0)]
      nlinarith
    have t2 : (s + N) * B + s * B ≤ (N + 2) * B * (1 + s) ^ 2 := by
      have : (s + N) + s ≤ (N + 2) * (1 + s) ^ 2 := by nlinarith [mul_nonneg hN hs0, mul_nonneg hs0 hs0, mul_nonneg hN (mul_nonneg hs0 hs0)]
      nlinarith
    nlinarith
end GlobalTheory.CompanionTheory.EpsteinMain.Hd
