-- Prove2me | solution 2 for Formalism.L2.Col.max_slope_summand_of_fock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:06:27.674647+00:00
-- url     : https://prove2.me/submissions/70049e95-315d-43c4-a930-95860aa383fd

import Mathlib
import Definitions.hex_bf.hex_59.Def_Formalism_LocalToGlobal_Columns_MultiFactorialEqTripleProd
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_e2.hex_1b.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuB
import Definitions.hex_e1.hex_12.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ColumnParametrizationOffDiagonal
import Definitions.hex_82.hex_54.Def_Formalism_LocalToGlobal_Columns_MaxSlopeSummandOfFock
import Theorems.hex_f0.hex_9a.Thm_Formalism_L2_Col_mean_over_places_comap
import Theorems.hex_a8.hex_46.Thm_Formalism_L2_Col_log_four_pow_identity
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_5d.hex_7a.Thm_Formalism_HermitianLattices_ExplicitEstimates_mean_log_explicit
import Theorems.hex_c4.hex_38.Thm_Formalism_L2_Col_EEC_isLattice
import Theorems.hex_ef.hex_df.Thm_Formalism_L2_Col_brz_N_zero
import Theorems.hex_4c.hex_28.Thm_Formalism_L2_Col_brz_plus_nonneg
import Theorems.hex_fc.hex_f9.Thm_Formalism_L2_Col_colValH_eq_tenH
import Theorems.hex_91.hex_a2.Thm_Formalism_L2_Col_det_shift_eq_last_weight
import Theorems.hex_d3.hex_03.Thm_Formalism_L2_Col_eeSlope
import Theorems.hex_3f.hex_ba.Thm_Formalism_L2_Col_kap_cast
import Theorems.hex_a4.hex_b9.Thm_Formalism_L2_Col_lamZ_anti
import Theorems.hex_5e.hex_c7.Thm_Formalism_L2_Col_max_slope_twisted_general
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.HermitianLattices.TraceIntegrality
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hv : 0 < vC X) (hS : FockSubNorm) (hC : HwNormBound) (hTw : TwistDeg X.K) (u : Pr.Word)
    (hT : ShortC W Ch u) : MaxSlopeSummandExplicitForm W Ch u := by
  intro d
  have := hX.cplxK
  have := hX.cplxE
  rw [colValH_eq_tenH]
  obtain ⟨y, hyL, hyli, hyb⟩ := hT d
  have hn0 : 0 < R.N 0 := R.N_pos 0
  have hdet : IsUnit (Matrix.of y).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 ((Matrix.linearIndependent_rows_iff_isUnit (A := Matrix.of y)).1 hyli)
  have hdetτ : ∀ τ : X.Tau, IsUnit ((Matrix.of y).map (X.emb τ)).det := fun τ => by
    have : ((Matrix.of y).map (X.emb τ)).det = X.emb τ (Matrix.of y).det := by
      rw [RingHom.map_det]; rfl
    rw [this]
    exact hdet.map _
  set g : X.Tau → GL (Fin (R.N 0)) X.K := fun τ => Matrix.nonsingInvUnit _ (hdetτ τ) with hgdef
  have hgc : ∀ τ c a, (g τ : Matrix (Fin (R.N 0)) (Fin (R.N 0)) X.K) c a = X.emb τ (y c a) := fun τ c a => rfl
  have hg : ∀ τ, ∀ x ∈ EEC W Ch u d τ, ∀ c, ((g τ : Matrix (Fin (R.N 0)) (Fin (R.N 0)) X.K) *ᵥ x) c ∈ (1 : Submodule (𝓞 X.K) X.K) := by
    intro τ x hx c
    have h1 := hx (fun a => X.emb τ (y c a)) (Submodule.subset_span ⟨y c, hyL c, rfl⟩)
    have e : ((g τ : Matrix (Fin (R.N 0)) (Fin (R.N 0)) X.K) *ᵥ x) c = x ⬝ᵥ fun a => X.emb τ (y c a) := by
      simp only [Matrix.mulVec, dotProduct, hgc]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [e]
    exact h1

  set hh : InfinitePlace X.E → Fin (R.N 0) → ℝ := fun w c => ∑ a, (w (y c a)) ^ 2 with hhdef
  have hhpos : ∀ w c, 0 < hh w c := by
    intro w c
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (hyli.ne_zero c)
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨a, Finset.mem_univ _, ?_⟩
    have : 0 < w (y c a) := (InfinitePlace.pos_iff).2 ha
    positivity
  have hgN : ∀ v τ, gN X.K g v τ = ∑ c, hh (v.comap (X.emb τ)) c := by
    intro v τ
    unfold gN hsN
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, hgc, InfinitePlace.comap_apply, ← InfinitePlace.norm_embedding_eq]
  have hpos : ∀ v τ, 0 < gN X.K g v τ := by
    intro v τ
    rw [hgN]
    exact Finset.sum_pos' (fun c _ => (hhpos _ c).le) ⟨⟨0, hn0⟩, Finset.mem_univ _, hhpos _ _⟩
  have hk : (R.N 0 : ℝ) = (R.k : ℝ) := by rw [brz_N_zero]
  have hk1 : (1 : ℝ) ≤ (R.k : ℝ) := by rw [← kap_cast]; have := (Nat.cast_nonneg (kap R) : (0 : ℝ) ≤ _); linarith
  have hmean : ∀ τ, (1 / (nPl X.K : ℝ)) * ∑ v, Real.log (gN X.K g v τ) ≤ Real.log ((R.k : ℝ) ^ 3 * (2 * vC X) ^ 2) := by
    intro τ
    simp only [hgN]
    rw [mean_over_places_comap X.E X.K (X.emb τ) fun w => Real.log (∑ c, hh w c)]
    let e : InfinitePlace X.E ≃ Fin (nPl X.E) := Fintype.equivFin _
    have hz := Formalism.HermitianLattices.ExplicitEstimates.mean_log_explicit (nPl X.E) (R.N 0) (fun i c => hh (e.symm i) c) (vC X)
      (Fintype.card_pos) hn0 hv (fun i c => hhpos _ c) (fun c => by
        rw [Equiv.sum_comp e.symm (fun w => hh w c), hk]
        exact hyb c)
    rw [Equiv.sum_comp e.symm (fun w => Real.log (∑ c, hh w c)), hk] at hz
    exact hz
  obtain ⟨I, hI0, hI, hN⟩ := hTw X.Tau (R.N 0) (W.lamTrue u 0) (EEC W Ch u d) hn0 (EEC_isLattice W Ch u d)
  have hmain := max_slope_twisted_general X.K hS hC (kap_succ R) (W.lamTrue u 0) (EEC W Ch u d) (EEC_isLattice W Ch u d) g hg hpos I hI0 hI
  have hee := eeSlope W Ch hX hPr u d
  rw [sub_eq_add_neg, hN, ← Finset.sum_add_distrib] at hmain
  refine hmain.trans (Finset.sum_le_sum fun τ _ => ?_)
  have hwp : (0 : ℝ) ≤ (wt (plus (lamZ W u τ)) : ℝ) := by
    unfold wt
    exact_mod_cast Finset.sum_nonneg fun i _ => brz_plus_nonneg _ (lamZ_anti W u τ) i
  have e1 : Real.log ((kap R : ℝ) + 1) + (1 / (nPl X.K : ℝ)) * ∑ v, Real.log (gN X.K g v τ) ≤
      Real.log (4 * (R.k : ℝ) ^ 4 * vC X ^ 2) := by
    rw [← log_four_pow_identity (R.k : ℝ) (vC X) (by linarith) hv, kap_cast]
    linarith [hmean τ]
  have e2 := mul_le_mul_of_nonneg_left e1 hwp
  have e3 : ((W.lamTrue u 0 τ).detShift : ℝ) * ((R.N 0 : ℝ) * (latK X.K (EEC W Ch u d τ)).mu) =
      -((lamZ W u τ (Fin.last (kap R)) : ℝ) * logTC Pr u) := by
    rw [hee τ, det_shift_eq_last_weight (kap_succ R), hk]
    show ((lamZ W u τ (Fin.last (kap R)) : ℤ) : ℝ) * _ = _
    field_simp
  rw [e3]
  have e4 : ((kap R : ℝ) + 1) * (kap R : ℝ) / 2 = (R.k : ℝ) * ((R.k : ℝ) - 1) / 2 := by rw [← kap_cast]; ring
  have e5 : (plus (castW (kap_succ R) (W.lamTrue u 0 τ)) 0 : ℝ) + (kap R : ℝ) + 1 = (plus (lamZ W u τ) 0 : ℝ) + (R.k : ℝ) := by
    rw [← kap_cast]
    show (plus (lamZ W u τ) 0 : ℝ) + (kap R : ℝ) + 1 = _
    ring
  rw [e4, e5]
  have e6 : (wt (plus (castW (kap_succ R) (W.lamTrue u 0 τ))) : ℝ) = (wt (plus (lamZ W u τ)) : ℝ) := rfl
  rw [e6]
  linarith
end Formalism.L2.Col
