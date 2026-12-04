-- Prove2me | Definitions.hex_57.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifiedDerivedActionIsLieAction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T08:36:42.645482+00:00
-- url     : https://prove2.me/theorems/57000515-fedb-5898-8e58-1b633bef1722
-- title:
--   Complexified Derived Action Is Lie Action
-- statement:
--   Definitions and structural lemmas for Complexified Derived Action Is Lie Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexifiedDerivedActionIsLieAction.lean

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjInvol
import Definitions.hex_13.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfInnerSmooth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_7e.hex_5a.Thm_Formalism_L2_DIV_ChainTie_chain
import Theorems.hex_8c.hex_28.Thm_Formalism_L2_DIV_FirstCols_chain
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3b.hex_a1.Thm_GlobalTheory_HolDict_Chart_adj_anti
import Theorems.hex_97.hex_82.Thm_GlobalTheory_HolDict_Chart_adj_invol
import Theorems.hex_7c.hex_6b.Thm_GlobalTheory_HolDict_Chart_adj_one
import Theorems.hex_8c.hex_4a.Thm_GlobalTheory_HolDict_Chart_chain
import Theorems.hex_36.hex_7f.Thm_GlobalTheory_HolDict_Chart_exp_alg
import Theorems.hex_3e.hex_06.Thm_GlobalTheory_HolDict_Chart_mem_skew
import Theorems.hex_7d.hex_53.Thm_GlobalTheory_HolDict_Chart_skew_iff
import Theorems.hex_00.hex_fa.Thm_GlobalTheory_HolDict_Chart_unit_iff
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_f9.hex_ba.Thm_GlobalTheory_SmVec_expProd_mem_UH
import Theorems.hex_48.hex_e9.Thm_GlobalTheory_SmVec_hasDerivAt_dRep
import Theorems.hex_4d.hex_b1.Thm_GlobalTheory_SmVec_parts_mem
import Theorems.hex_f0.hex_f6.Thm_GlobalTheory_SmVec_rep_mul
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_7d.hex_0a.Thm_GlobalTheory_SmoothAutCheck_parts_mem
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HolDict.LieAct
section
open Matrix Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.HolDict
open scoped InnerProductSpace ContDiff Topology
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {G : Mt n} {π : Mt n → (H →L[ℂ] H)}
theorem unit_of (hd : G.det ≠ 0) : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).2 hd.isUnit
theorem exists_coef (hh : G.IsHermitian) (hd : G.det ≠ 0) (hπ : IsURepOn (Formalism.QuantumDeterminants.UH G) π) {v : H}
    (hv : v ∈ SmVec.smSub G π) (y : H) :
    ∃ D : Mt n →ₗ[ℝ] ℂ, ∀ X ∈ SmVec.lieG G, ⟪y, dRep π X v⟫_ℂ = D X := by
  have hG := unit_of hd
  have hH : ∀ τ : Unit, ((fun _ => G : Unit → Mt n) τ).IsHermitian ∧ ((fun _ => G : Unit → Mt n) τ).det ≠ 0 :=
    fun _ => ⟨hh, hd⟩
  let ev : Chart.Alg n Unit →* Mt n := Pi.evalMonoidHom (fun _ : Unit => Mt n) ()
  have hev : ∀ (t : ℝ) (Y : Chart.Alg n Unit), ev (NormedSpace.exp (t • Y)) = NormedSpace.exp (t • Y ()) :=
    fun t Y => Chart.exp_alg _ _
  obtain ⟨-, D, h1, -⟩ := Chart.chain (Chart.adj_anti hH) (Chart.adj_one hH) (Chart.adj_invol hH) Set.univ
    (by simp) (fun u => ⟪y, π (ev u) v⟫_ℂ)
    (fun k Y _ u hu => by
      have hY : ∀ i, (Y i : Chart.Alg n Unit) () ∈ SmVec.lieG G := fun i =>
        (Chart.skew_iff hH _).1 ((Chart.mem_skew _).1 (Y i).2) ()
      have hu' : ev u ∈ Formalism.QuantumDeterminants.UH G := (Chart.unit_iff hH _).1 hu ()
      simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, hev,
        SmVec.rep_mul hπ hu' (SmVec.expProd_mem_UH hG hY _)]
      exact contDiff_const.inner ℂ (((π (ev u)).restrictScalars ℝ).contDiff.comp (hv k _ hY)))
    (E := ℝ) (γ := fun _ => 1) (x := 0) contDiffAt_const
    (Filter.Eventually.of_forall fun _ => by rw [Chart.adj_one hH, mul_one])
  let c : Mt n →ₗ[ℝ] Chart.Alg n Unit := LinearMap.pi fun _ : Unit => (LinearMap.id : Mt n →ₗ[ℝ] Mt n)
  refine ⟨D.toLinearMap ∘ₗ c, fun X hX => ?_⟩
  have h2 := h1 (c X) ((Chart.skew_iff hH _).2 fun _ => hX)
  simp only [one_mul, hev] at h2
  have h3 := (hasDerivAt_const (0 : ℝ) y).inner ℂ (SmVec.hasDerivAt_dRep hv hX)
  rw [inner_zero_left, add_zero] at h3
  exact h3.deriv.symm.trans h2
theorem add_mem_lie {X Y : Mt n} (hX : X ∈ SmVec.lieG G) (hY : Y ∈ SmVec.lieG G) : X + Y ∈ SmVec.lieG G := by
  have h1 : Xᴴ * G + G * X = 0 := hX
  have h2 : Yᴴ * G + G * Y = 0 := hY
  show (X + Y)ᴴ * G + G * (X + Y) = 0
  rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm, h1, h2, add_zero]
theorem smul_mem_lie (c : ℝ) {X : Mt n} (hX : X ∈ SmVec.lieG G) : c • X ∈ SmVec.lieG G := by
  have h1 : Xᴴ * G + G * X = 0 := hX
  show (c • X)ᴴ * G + G * (c • X) = 0
  rw [conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, ← smul_add, h1, smul_zero]
theorem dRep_lin (hh : G.IsHermitian) (hd : G.det ≠ 0) (hπ : IsURepOn (Formalism.QuantumDeterminants.UH G) π) {v : H}
    (hv : v ∈ SmVec.smSub G π) (a : ℝ) {X Y : Mt n} (hX : X ∈ SmVec.lieG G) (hY : Y ∈ SmVec.lieG G) :
    dRep π (a • X + Y) v = (a : ℂ) • dRep π X v + dRep π Y v := by
  refine ext_inner_left ℂ fun y => ?_
  obtain ⟨D, hD⟩ := exists_coef hh hd hπ hv y
  rw [inner_add_right, inner_smul_right, hD _ (add_mem_lie (smul_mem_lie a hX) hY), hD _ hX, hD _ hY, map_add,
    map_smul, Complex.real_smul]
theorem conjH_parts (hd : G.det ≠ 0) {X Y : Mt n} (hX : X ∈ SmVec.lieG G) (hY : Y ∈ SmVec.lieG G) :
    conjH G (X + Complex.I • Y) = X + Complex.I • (-Y) := by
  have h : ∀ W ∈ SmVec.lieG G, G⁻¹ * Wᴴ * G = -W := fun W hW => by
    have h1 : Wᴴ * G + G * W = 0 := hW
    rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h1, Matrix.mul_neg,
      nonsing_inv_mul_cancel_left _ _ hd.isUnit]
  rw [conjH, conjTranspose_add, conjTranspose_smul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, h X hX, h Y hY]
  simp [add_comm]
theorem dRepC_parts (hd : G.det ≠ 0) {X Y : Mt n} (hX : X ∈ SmVec.lieG G) (hY : Y ∈ SmVec.lieG G) (v : H) :
    dRepC G π (X + Complex.I • Y) v = dRep π X v + Complex.I • dRep π Y v := by
  have e1 : (1 / 2 : ℂ) • (X + Complex.I • Y + (X + Complex.I • (-Y))) = X := by module
  have e2 : (1 / (2 * Complex.I)) • (X + Complex.I • Y - (X + Complex.I • (-Y))) = Y := by
    have : X + Complex.I • Y - (X + Complex.I • (-Y)) = (2 * Complex.I) • Y := by module
    rw [this, smul_smul, one_div_mul_cancel (by simp), one_smul]
  rw [dRepC, conjH_parts hd hX hY, e1, e2]
theorem exists_parts (hh : G.IsHermitian) (hd : G.det ≠ 0) (Z : Mt n) :
    ∃ X ∈ SmVec.lieG G, ∃ Y ∈ SmVec.lieG G, Z = X + Complex.I • Y := by
  refine ⟨_, (SmVec.parts_mem (unit_of hd) hh Z).1, _, (SmVec.parts_mem (unit_of hd) hh Z).2, ?_⟩
  have : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by field_simp
  rw [smul_smul, this]
  module
theorem zero_mem_lie : (0 : Mt n) ∈ SmVec.lieG G := by simp [SmVec.lieG]
theorem dRepC_real (hd : G.det ≠ 0) {X : Mt n} (hX : X ∈ SmVec.lieG G) (v : H) : dRepC G π X v = dRep π X v := by
  have := dRepC_parts (π := π) hd hX zero_mem_lie v
  simpa [dRep] using this
theorem dRepC_lin (hh : G.IsHermitian) (hd : G.det ≠ 0) (hπ : IsURepOn (Formalism.QuantumDeterminants.UH G) π) {v : H}
    (hv : v ∈ SmVec.smSub G π) (a : ℂ) (Z Z' : Mt n) :
    dRepC G π (a • Z + Z') v = a • dRepC G π Z v + dRepC G π Z' v := by
  obtain ⟨X, hX, Y, hY, rfl⟩ := exists_parts hh hd Z
  obtain ⟨X', hX', Y', hY', rfl⟩ := exists_parts hh hd Z'
  obtain ⟨p, q, rfl⟩ : ∃ p q : ℝ, a = p + q * Complex.I := ⟨a.re, a.im, (Complex.re_add_im a).symm⟩
  have e : ((p : ℂ) + q * Complex.I) • (X + Complex.I • Y) + (X' + Complex.I • Y') =
      (p • X + ((-q) • Y + X')) + Complex.I • (q • X + (p • Y + Y')) := by
    simp only [← Complex.coe_smul]
    match_scalars <;> first | ring1 | (push_cast; linear_combination (q : ℂ) * Complex.I_mul_I)
  have m1 := add_mem_lie (smul_mem_lie (-q) hY) hX'
  have m2 := add_mem_lie (smul_mem_lie p hY) hY'
  rw [e, dRepC_parts hd (add_mem_lie (smul_mem_lie p hX) m1) (add_mem_lie (smul_mem_lie q hX) m2),
    dRepC_parts hd hX hY, dRepC_parts hd hX' hY', dRep_lin hh hd hπ hv p hX m1, dRep_lin hh hd hπ hv q hX m2,
    dRep_lin hh hd hπ hv _ hY hX', dRep_lin hh hd hπ hv _ hY hY']
  match_scalars <;> first | ring1 | (push_cast; linear_combination (-q : ℂ) * Complex.I_mul_I)
def lin (hh : G.IsHermitian) (hd : G.det ≠ 0) (hπ : IsURepOn (Formalism.QuantumDeterminants.UH G) π) {v : H}
    (hv : v ∈ SmVec.smSub G π) : Mt n →ₗ[ℂ] H where
  toFun Z := dRepC G π Z v
  map_add' Z Z' := by simpa using dRepC_lin hh hd hπ hv 1 Z Z'
  map_smul' a Z := by
    have h0 : dRepC G π 0 v = 0 := by rw [dRepC_real hd zero_mem_lie]; simp [dRep]
    simpa [h0] using dRepC_lin hh hd hπ hv a Z 0
end
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.HolDict.LieAct


