-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.dens_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:03:37.234548+00:00
-- url     : https://prove2.me/submissions/3a4167b4-4f41-4e18-b4bb-2a9ad28b69ac

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_ef.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PluckerNonvanishingOrbitInvariant
import Definitions.hex_69.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PlkFlagPt
import Definitions.hex_f2.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbitStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirstStatement
import Definitions.hex_27.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietySecondStatement
import Definitions.hex_f7.hex_33.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseMetricVectorLogResolutionStatement
import Definitions.hex_82.hex_03.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionSixth
import Theorems.hex_ac.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_fst_orbit
import Theorems.hex_e6.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_snd_orbit
import Theorems.hex_53.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_same_block
import Theorems.hex_a5.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_blockDiag_transv
import Theorems.hex_c7.hex_0f.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_lowerUni_transv
import Theorems.hex_3f.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_minor_analytic
import Theorems.hex_2d.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_mul_analytic
import Theorems.hex_de.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_wVec_some
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_plk_ne_zero
import Theorems.hex_46.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_DensW_not_mem_top
import Theorems.hex_e7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_det
import Theorems.hex_6b.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_An_LocAn_mul
import Theorems.hex_61.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibreCount_basePart_orbit
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_00.hex_6f.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_symm
import Theorems.hex_40.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_trans
import Theorems.hex_22.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_basePart_flagPt
import Theorems.hex_0a.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_bvec_good
import Theorems.hex_b8.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_flagPt_step
import Theorems.hex_96.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_plk_ne_zero_iff_of_sameOrbit
import Theorems.hex_0e.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_FC_re_pi_bijective
import Theorems.hex_83.hex_58.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_symm
import Theorems.hex_d6.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_orbit_trans
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_59.hex_03.Thm_GlobalTheory_T_base_chart_holomorphic_composition
import Theorems.hex_42.hex_3d.Thm_GlobalTheory_T_base_metric_vector_log_resolution
import Theorems.hex_56.hex_1a.Thm_GlobalTheory_T_flag_adjacent_arith_variety_first
import Theorems.hex_a3.hex_ab.Thm_GlobalTheory_T_flag_adjacent_arith_variety_second
import Theorems.hex_67.hex_d2.Thm_GlobalTheory_T_flag_adjacent_plucker_orbit
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j) (n d : ℕ) (BM : BaseMetric M n) (FA : FlagAn BM d) (τ : Ψ) (a b : Fin N) (k₀ : K) (ca cb : Fin N), (b : ℕ) = a + 1 → ((b : ℕ) < j ∨ j ≤ (a : ℕ)) → M.blk (τ, a) = some k₀ → (ca : ℕ) = lastCol N j a → (cb : ℕ) = ca + 1 → ∀ (RW : AnLogRes (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)) ⊤ (d + 2)) (q : Fin 2 → RW.X → FA.S.X), (∀ i, HoloMap RW.A FA.S.A (q i)) → (∀ x x₀, FA.Re.π x₀ = q 0 x → SameOrbit (FA.Re.R.lift x₀ x₀) (fstPt k₀ (RW.lift x x))) → (∀ x x₀, FA.Re.π x₀ = q 1 x → SameOrbit (FA.Re.R.lift x₀ x₀) (sndPt k₀ (RW.lift x x))) → (Function.Injective fun w => (q 0 w, q 1 w)) → ∀ (l : Fin BM.q) (x : RW.X), FA.pr (q 0 x) ∈ BM.O l → ∀ V, IsOpen V → x ∈ V → ∃ x' ∈ V, FA.pr (q 0 x') ∈ BM.O l \ bdry BM.s ∧ ∀ p, FC.plk M (BM.F l) (FC.bvec BM l (FA.pr (q 0 x'))) (fstPt k₀ (RW.lift x' x')) p ≠ 0 ∧ FC.plk M (BM.F l) (FC.bvec BM l (FA.pr (q 0 x'))) (sndPt k₀ (RW.lift x' x')) p ≠ 0 := by
  intro K _ ι _ Φ _ y Ψ _ _ N j M n d BM FA τ a b k₀ ca cb hb hab hblk hca hcb RW q _ h0 _ _ l x hx V hV hxV
  have harith : IsArithVar (mCoordIdeal y) (d + 2) := FA.Re.arith
  have hsb := FC.DensW.same_block M.j_le hb hab hca hcb
  have hlt : ca < cb := Fin.lt_def.2 (by omega)
  have hbase : ∀ w : RW.X, SameOrbit (basePart M.blk (fstPt k₀ (RW.lift w w)))
      (BM.Rb.lift (FA.pr (q 0 w)) (FA.pr (q 0 w))) := by
    intro w
    obtain ⟨x₀, hx₀⟩ := (FC.re_pi_bijective K ι Φ y Ψ N j M n d BM FA).2 (q 0 w)
    have e1 := h0 w x₀ hx₀
    have e2 := FA.pr_eq x₀
    rw [hx₀] at e2
    exact orbit_trans (orbit_symm (FibreCount.basePart_orbit M.blk e1)) e2
  obtain ⟨h₀, t, hh₀, ho⟩ := GlobalTheory.T.flag_adjacent_arith_variety_second K ι Φ y Ψ N j M n BM d τ a b k₀ ca cb hb hab hblk hca hcb harith l _ hx _
    (RW.mem x x (RW.mem_U x)) (hbase x)
  have hT : ∀ τ', IsLowerUni ((Function.update (fun _ => (1 : Matrix (Fin N) (Fin N) ℂ)) τ
      (1 + Matrix.single cb ca t)) τ') := by
    intro τ'
    by_cases e : τ' = τ
    · subst e
      rw [Function.update_self]
      exact FC.DensW.lowerUni_transv hlt t
    · rw [Function.update_of_ne e]
      exact ⟨fun r => Matrix.one_apply_eq r, fun r s h => Matrix.one_apply_ne h.ne⟩
  have han : ∀ (m : ℕ) (V : Set (Fin m → ℂ)) (bp : (Fin m → ℂ) → BM.Rb.X) (hh : Ψ → (Fin m → ℂ) → Matrix (Fin N) (Fin N) ℂ),
      IsOpen V → ContinuousOn bp V → (∀ k, AnalyticOnNhd ℂ (BM.Rb.A.chart k ∘ bp) (V ∩ bp ⁻¹' (BM.Rb.A.chart k).source)) →
      (∀ u ∈ V, bp u ∈ BM.O l) → (∀ τ' r s, AnalyticOnNhd ℂ (fun u => hh τ' u r s) V) →
      (∀ u ∈ V, ∀ τ', IsBlockDiag j (hh τ' u) ∧ (hh τ' u).det ≠ 0) →
      ∀ q, AnalyticOnNhd ℂ (fun u => FC.wVec M (BM.F l) (FC.bvec BM l (bp u)) (fun τ' => hh τ' u) τ a k₀ ca cb t q) V := by
    intro m V bp hh hV hc hch hO hhan _ qq
    obtain ⟨hbv, hval⟩ := GlobalTheory.T.base_chart_holomorphic_composition K ι Φ y Ψ N j M n BM l m V bp hV hc hch hO
    have hreg : ∀ qq I, AnalyticOnNhd ℂ (fun u => valAt M.x ((BM.F l).u qq I) (FC.bvec BM l (bp u))) V := fun qq I =>
      hval _ fun c hcO => ((FC.bvec_good K ι Φ y Ψ N j M n BM l c hcO).2.1.2.1 qq I).1
    obtain ⟨o, mm⟩ := qq
    cases o with
    | none =>
      exact Finset.analyticOnNhd_fun_sum _ fun I _ => (hreg _ I).mul
        (FC.DensW.minor_analytic (FC.DensW.mul_analytic (hhan τ) _) _ _)
    | some k =>
      by_cases hk : ∀ p, M.blk p ≠ some k
      · have e : ∀ u, FC.wVec M (BM.F l) (FC.bvec BM l (bp u)) (fun τ' => hh τ' u) τ a k₀ ca cb t ⟨some k, mm⟩ =
            FC.bvec BM l (bp u) ⟨⟨k, hk⟩, mm⟩ := fun u => (FC.DensW.wVec_some M (BM.F l) _ _ τ a k₀ ca cb t k mm).trans (dif_pos hk)
        simp only [e]
        exact hbv _
      · obtain ⟨p, hp⟩ := not_forall.1 hk
        have hp' : M.blk p = some k := not_not.1 hp
        have e : ∀ u, FC.wVec M (BM.F l) (FC.bvec BM l (bp u)) (fun τ' => hh τ' u) τ a k₀ ca cb t ⟨some k, mm⟩ =
            ∑ I, valAt M.x ((BM.F l).u ⟨k, mm⟩ I) (FC.bvec BM l (bp u)) * minorIJ (hh p.1 u) I (stepCols N j p.2) :=
          fun u => (FC.DensW.wVec_some M (BM.F l) _ _ τ a k₀ ca cb t k mm).trans (FC.flagPt_step M (BM.F l) (FC.bvec BM l (bp u)) (fun τ' => hh τ' u) hp' mm)
        simp only [e]
        exact Finset.analyticOnNhd_fun_sum _ fun I _ => (hreg _ I).mul (FC.DensW.minor_analytic (hhan p.1) _ _)
  obtain ⟨x', hx'V, b', hb', h', hh', ho', hmin⟩ := GlobalTheory.T.base_metric_vector_log_resolution K ι Φ y Ψ N j M n BM (Option K)
    (fun o => ι (o.getD k₀)) _ ⊤ (d + 2) RW rfl l
    (fun c h => FC.wVec M (BM.F l) (FC.bvec BM l c) h τ a k₀ ca cb t) _ hT han
    (fun c hc h hh => GlobalTheory.T.flag_adjacent_arith_variety_first K ι Φ y Ψ N j M n BM d τ a b k₀ ca cb hb hab hblk hca hcb harith l c hc h t hh)
    x _ hx h₀ hh₀ ho V hV hxV
  have hw := GlobalTheory.T.flag_adjacent_plucker_orbit K ι Φ y Ψ N j M τ a b k₀ ca cb hb hab hblk hca hcb (BM.F l) (FC.bvec BM l b') h' t
  have hb'O : b' ∈ BM.O l := hb'.1
  have hg := FC.bvec_good K ι Φ y Ψ N j M n BM l b' hb'O
  have o₀ := FC.DensW.fst_orbit ho'
  have o₁ := FC.DensW.snd_orbit ho'
  rw [hw.1] at o₀
  rw [hw.2] at o₁
  have hpr : FA.pr (q 0 x') = b' := by
    refine BM.Rb.inj _ _ (GlobalTheory.CompanionTheory.Ar.PB.WSq.FC.DensW.not_mem_top _) (orbit_trans (orbit_symm (hbase x')) ?_)
    have o₂ := FibreCount.basePart_orbit M.blk o₀
    rw [FC.basePart_flagPt] at o₂
    exact orbit_trans o₂ hg.2.2.2
  refine ⟨x', hx'V, by rw [hpr]; exact hb', fun p => ?_⟩
  rw [hpr]
  refine ⟨(FC.plk_ne_zero_iff_of_sameOrbit K ι Φ y Ψ N j M (BM.F l) _ _ _ p o₀).2
    (FC.DensW.plk_ne_zero M BM l hb'O h' (fun τ' => (hh' τ').1) (fun τ' i hi => (hmin τ' i hi).1) p),
    (FC.plk_ne_zero_iff_of_sameOrbit K ι Φ y Ψ N j M (BM.F l) _ _ _ p o₁).2
    (FC.DensW.plk_ne_zero M BM l hb'O _ (fun τ' => ?_) (fun τ' i hi => ?_) p)⟩
  · by_cases e : τ' = τ
    · subst e
      rw [Function.update_self]
      exact (hh' τ').1.mul (FC.DensW.blockDiag_transv hsb t)
    · rw [Function.update_of_ne e]
      exact (hh' τ').1
  · have hm := (hmin τ' i hi).2
    by_cases e : τ' = τ
    · subst e
      rw [Function.update_self] at hm ⊢
      exact hm
    · rw [Function.update_of_ne e] at hm ⊢
      rwa [Matrix.mul_one] at hm
end GlobalTheory.CompanionTheory.Ar.PB.WSq.FC
