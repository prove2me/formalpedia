-- Prove2me | Definitions.hex_d8.hex_ff.Def_Formalism_LocalToGlobal_Columns_RecChainCUnfPol
-- name    : Formalism_LocalToGlobal_Columns_RecChainCUnfPol
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T00:17:47.150248+00:00
-- url     : https://prove2.me/theorems/d8ff485a-40eb-56ad-b44c-19539d251150
-- title:
--   Rec Chain CUnf Pol
-- statement:
--   Definitions and structural lemmas for Rec Chain CUnf Pol, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecChainCUnfPol.lean

import Definitions.hex_08.hex_6a.Def_Formalism_LocalToGlobal_Columns_RecChainUnfOne
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_df.hex_59.Thm_Formalism_ELL_CubeThreeAlt_pair
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_bc.Thm_Formalism_L2_Col_dGamAut_pos
import Theorems.hex_8c.hex_43.Thm_Formalism_L2_Col_dga_N_mono
import Theorems.hex_f3.hex_08.Thm_Formalism_L2_Col_formGSD_stab_dvd_dGamAut
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_33.hex_c0.Thm_Formalism_L2_Ker_jet_in_weight_space_chain
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField IsDedekindDomain Module Matrix MvPolynomial
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Forms Formalism.L2.Ker
structure LevCh (X : Fields) (Pr : Primes X) (R : Ranks) where
  β : ℕ → Type
  [finβ : ∀ j, Fintype (β j)]
  [decβ : ∀ j, DecidableEq (β j)]
  lev : ∀ j, β j → LevFam X.E X.K (R.N j) Pr.vGs
attribute [instance] LevCh.finβ LevCh.decβ
def LevCh.one {X : Fields} {Pr : Primes X} {R : Ranks} (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs) : LevCh X Pr R where
  β _ := Unit
  lev j _ := Λ j
section Step
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R)
@[reducible] def stepF (u : Pr.Word) (j : ℕ) : GFam X.K where
  β := Λ.β j
  V := (colVal W u j (Pr.vT u) Pr.vGs).V
  ιV := VVIdx (colVal W u j (Pr.vT u) Pr.vGs).lam
  bV := (colVal W u j (Pr.vT u) Pr.vGs).bV
  pair := (colVal W u j (Pr.vT u) Pr.vGs).pair
  G b := FormG (Λ.lev j b)
  D _ := DecoSet X.E (R.N j) (Pr.vT u) Pr.vGs
  actD b := formAct (Λ.lev j b)
  ρ b := formRho (colVal W u j (Pr.vT u) Pr.vGs) (Λ.lev j b)
  Nab _ := (colVal W u j (Pr.vT u) Pr.vGs).Nab
  Del _ := (colVal W u j (Pr.vT u) Pr.vGs).Del
theorem stepFOk (hX : X.Ok) (u : Pr.Word) (j : ℕ) : (stepF W Λ u j).Ok :=
  fun _ => formGSD_ok _ _ hX (colVal_eqv W hX u j _ _)
abbrev StClC (u : Pr.Word) (j : ℕ) : Type := (stepF W Λ u j).Cl
variable {W Λ} in

def repC {u : Pr.Word} {j : ℕ} (c : StClC W Λ u j) : DecoSet X.E (R.N j) (Pr.vT u) Pr.vGs :=
  ((stepF W Λ u j).mem c.1).outSec.rep c.2
open Classical in

def recDGamC (hX : X.Ok) : ℕ :=
  Finset.univ.lcm fun u : Pr.Word => (Finset.range (R.m + 1)).lcm fun j => famLcm (stepF W Λ u j) (stepFOk W Λ hX u j)
@[irreducible] def recDGamAllC (Λ : LevCh X Pr R) {σ₀ : X.K →+* ℂ} (hX : X.Ok) (G : ChainGlob W σ₀) : ℕ := dGamAut X R
theorem recDGamAllC_eq {σ₀ : X.K →+* ℂ} (hX : X.Ok) (G : ChainGlob W σ₀) : recDGamAllC W Λ hX G = dGamAut X R := by
  unfold recDGamAllC
  rfl
theorem recDGamAllC_pos {σ₀ : X.K →+* ℂ} (hX : X.Ok) (G : ChainGlob W σ₀) : 0 < recDGamAllC W Λ hX G := by
  rw [recDGamAllC_eq]
  exact dGamAut_pos hX
theorem recDGamAllC_dvd {σ₀ : X.K →+* ℂ} (hX : X.Ok) (G : ChainGlob W σ₀) (u : Pr.Word) (j : ℕ) (hj : j ≤ R.m)
    (c : StClC W Λ u j) : Nat.card (FamStab (stepF W Λ u j) c) ∣ recDGamAllC W Λ hX G := by
  rw [recDGamAllC_eq]
  exact formGSD_stab_dvd_dGamAut hX (dga_N_mono R hj) (colVal W u j (Pr.vT u) Pr.vGs) (Λ.lev j c.1) (repC c)
end Step
section RhoPt
variable {X : Fields} {Pr : Primes X} {R : Ranks}
open Classical in

def rhoPt (Dc : DetChr X R.m) {u : Pr.Word} (i : ℕ) (p : DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs) : X.Kˣ :=
  if hc : Formalism.BasicNotions.CMData X.F X.E then
    letI : NeZero (R.N i) := ⟨(R.N_pos i).ne'⟩
    (Formalism.L2.DIV.detTw hc.sig (Dc.muAt i) (ptOf hc (R.N i) (Pr.vT u) Pr.vGs p : GL (Fin (R.N i)) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)))⁻¹ *
      (Formalism.L2.DIV.detTw hc.sig Dc.chi (ptOf hc (R.N i) (Pr.vT u) Pr.vGs p : GL (Fin (R.N i)) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F))) ^
        (-((R.N (i + 1) / 2 : ℕ) : ℤ))
  else 1
open Classical in

def rhoPt' (Dc : DetChr X R.m) {u : Pr.Word} (i : ℕ) (p : DecoSet X.E (R.N (i + 1)) (Pr.vT u) Pr.vGs) : X.Kˣ :=
  if hc : Formalism.BasicNotions.CMData X.F X.E then
    letI : NeZero (R.N (i + 1)) := ⟨(R.N_pos (i + 1)).ne'⟩
    Formalism.L2.DIV.detTw hc.sig (Dc.muAt i)
              (ptOf hc (R.N (i + 1)) (Pr.vT u) Pr.vGs p : GL (Fin (R.N (i + 1))) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F)) *
      (Formalism.L2.DIV.detTw hc.sig Dc.chi
        (ptOf hc (R.N (i + 1)) (Pr.vT u) Pr.vGs p : GL (Fin (R.N (i + 1))) (X.E ⊗[X.F] Formalism.L2.Herm.Af X.F))) ^ (((R.N i / 2 : ℕ) : ℤ))
  else 1
theorem rhoPt_norm {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) {u : Pr.Word} (i : ℕ)
    (p : DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs) : ‖σ₀ (rhoPt G.chr i p : X.K)‖ = 1 := by
  unfold rhoPt
  split_ifs with hc
  · exact (rec_norm_units σ₀ (rec_norm_detTw σ₀ (G.chr.muAt_unit G.chr_unit i) _ _) (rec_norm_detTw σ₀ G.chr_unit.2 _ _) _).1
  · simp
theorem rhoPt'_norm {W : Wts X Pr.Word R} {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) {u : Pr.Word} (i : ℕ)
    (p : DecoSet X.E (R.N (i + 1)) (Pr.vT u) Pr.vGs) : ‖σ₀ (rhoPt' G.chr i p : X.K)‖ = 1 := by
  unfold rhoPt'
  split_ifs with hc
  · exact (rec_norm_units σ₀ (rec_norm_detTw σ₀ (G.chr.muAt_unit G.chr_unit i) _ _) (rec_norm_detTw σ₀ G.chr_unit.2 _ _) _).2
  · simp
end RhoPt
section Chain
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R)
structure ChainArgC {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) (u : Pr.Word) where
  kk : ∀ i, GFam.Mat (stepF W Λ u i) (stepF W Λ u (i + 1))
  unf : ∀ i, StClC W Λ u i → StClC W Λ u (i + 1) → ((FrS X σ₀ (R.N i) → ℂ) →ₗ[ℂ] (FrS X σ₀ (R.N (i + 1)) → ℂ))
  unf_ev : ∀ i (c : StClC W Λ u i) (c' : StClC W Λ u (i + 1)) (x : VV X.K (W.lamTrue u i)),
    mulFun (fun y' => (dePow σ₀ (R.N (i + 1)) (sDivC W u i) y')⁻¹)
        (unf i c c' (mulFun (dePow σ₀ (R.N i) (sSharpC W u i)) (evV X.emb 1 (W.lamTrue u i) σ₀ x))) =
      (σ₀ (rhoPt G.chr i (repC c) : X.K) * σ₀ (rhoPt' G.chr i (repC c') : X.K))⁻¹ •
        evV X.emb 1 (W.lamTrue u (i + 1)) σ₀ ((kk i c.1 c'.1).k (repC c) (repC c') x)
variable {W Λ}
def ChainArgC.toF {σ₀ : X.K →+* ℂ} {G : ChainGlob W σ₀} {u : Pr.Word} (A : ChainArgC W Λ G u) : ChainArgF R (stepF W Λ u) σ₀ where
  rhoDet i c := σ₀ (rhoPt G.chr i (repC c) : X.K)
  rhoDet' i c := σ₀ (rhoPt' G.chr i (repC c) : X.K)
  rho_norm i _ c := rhoPt_norm G i (repC c)
  rho'_norm i _ c := rhoPt'_norm G i (repC c)
  unf := A.unf
def recChainC (hX : X.Ok) (σ₀ : X.K →+* ℂ) (G : ChainGlob W σ₀) (u : Pr.Word) (A : ChainArgC W Λ G u) : ColumnChain R X.Tau (W.hc u) :=
  recChainF (W.hc u) (stepF W Λ u) (stepFOk W Λ hX u) σ₀ (recDGamAllC W Λ hX G) (recDGamAllC_pos W Λ hX G)
    (fun j hj c => recDGamAllC_dvd W Λ hX G u j hj c) A.toF
end Chain
section Xi
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : LevCh X Pr R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (Am : Amb X) (u : Pr.Word)
abbrev XiFamC (Λ : LevCh X Pr R) (u : Pr.Word) : Type :=
  ∀ i, Λ.β i → Λ.β (i + 1) → DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs → DecoSet X.E (R.N (i + 1)) (Pr.vT u) Pr.vGs →
    HomE X.E (R.N i) (R.N (i + 1)) → X.K
variable (Ξ : XiFamC Λ u)
def xiKerC (i : ℕ) (b : Λ.β i) (b' : Λ.β (i + 1)) (p : DecoSet X.E (R.N i) (Pr.vT u) Pr.vGs) (p' : DecoSet X.E (R.N (i + 1)) (Pr.vT u) Pr.vGs) :
    VV X.K (W.lamTrue u i) →ₗ[X.K] VV X.K (W.lamTrue u (i + 1)) :=
  kerOf (stepC W Ch sel mu cst Am u i (W.lamTrue u (i + 1))) (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u)
    p.1.N (frsD sel mu p) p'.1.N (frsD sel mu p') (Ξ i b b' p p')
def XiEquivC : Prop :=
  ∀ i (b : Λ.β i) (b' : Λ.β (i + 1)),
    ClsEq (S := (stepF W Λ u i).mem b) (S' := (stepF W Λ u (i + 1)).mem b') (xiKerC W Λ Ch sel mu cst Am u Ξ i b b')
variable {W Λ Ch sel mu cst Am u Ξ} in

def xiKKC (h : XiEquivC W Λ Ch sel mu cst Am u Ξ) : ∀ i, GFam.Mat (stepF W Λ u i) (stepF W Λ u (i + 1)) :=
  fun i b b' => ⟨xiKerC W Λ Ch sel mu cst Am u Ξ i b b', h i b b'⟩
def xiThC (i : ℕ) (c : StClC W Λ u i) (c' : StClC W Λ u (i + 1)) : VCx X.Tau (R.N i) (R.N (i + 1)) → ℂ :=
  Am.thDat (Sall sel mu u) (cAof sel mu cst) (cBof sel mu cst u) (repC c).1.N (repC c').1.N (Ξ i c.1 c'.1 (repC c) (repC c'))
def RhoScalC {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) : Prop :=
  ∀ i, i < R.m → ∀ (c : StClC W Λ u i) (c' : StClC W Λ u (i + 1)),
    σ₀ (rhoPt G.chr i (repC c) : X.K) * σ₀ (rhoPt' G.chr i (repC c') : X.K) * Am.chiF (R.N i) (R.N (i + 1)) (repC c).1.N (repC c').1.N =
      σ₀ (scalK Ch sel mu cst i (repC c).1.N (frsD sel mu (repC c)) (repC c').1.N (frsD sel mu (repC c')))
structure XiHypC {σ₀ : X.K →+* ℂ} (G : ChainGlob W σ₀) : Prop where
  sig : Am.σ₀ = σ₀
  T_pos : 0 < Pr.T u
  smooth : ∀ i, i < R.m → Am.ESmooth (R.N i) (R.N (i + 1))
  rat : ∀ i, i < R.m → Am.JetsRat (R.N i) (R.N (i + 1)) (Sall sel mu u) (cAof sel mu cst * cBof sel mu cst u)
  chi_ne : ∀ i, i < R.m → ∀ (c : StClC W Λ u i) (c' : StClC W Λ u (i + 1)), Am.chiF (R.N i) (R.N (i + 1)) (repC c).1.N (repC c').1.N ≠ 0
  rho : RhoScalC W Λ Ch sel mu cst Am u G
  above : ∀ i, R.m ≤ i → ∀ b b' p p' x, Ξ i b b' p p' x = 0
variable {W Λ Ch sel mu cst Am u Ξ}
def ChainArgC.ofXi {σ₀ : X.K →+* ℂ} {G : ChainGlob W σ₀} (hE : XiEquivC W Λ Ch sel mu cst Am u Ξ) (H : XiHypC W Λ Ch sel mu cst Am u Ξ G) :
    ChainArgC W Λ G u where
  kk := xiKKC hE
  unf i c c' := unfTh σ₀ Am.cD (xiThC W Λ sel mu cst Am u Ξ i c c')
  unf_ev i c c' x := by
    by_cases hi : i < R.m
    · have hp := (repC c).2
      have hp' := (repC c').2
      have h := unfTh_stepC W Ch sel mu cst Am σ₀ H.sig u H.T_pos hi (jet_in_weight_space_chain W u hi) (H.smooth i hi) (H.rat i hi)
        (repC c).1.N (frsD sel mu (repC c)) (repC c').1.N (frsD sel mu (repC c')) ⟨hp.lat, hp.uni⟩ ⟨hp'.lat, hp'.uni⟩
        (Ξ i c.1 c'.1 (repC c) (repC c')) x
      have hr := H.rho i hi c c'
      have hx := H.chi_ne i hi c c'
      set r := σ₀ (rhoPt G.chr i (repC c) : X.K) * σ₀ (rhoPt' G.chr i (repC c') : X.K) with hrdef
      have h0 : r ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · intro h; have := rhoPt_norm G i (repC c); rw [h, norm_zero] at this; exact zero_ne_one this
        · intro h; have := rhoPt'_norm G i (repC c'); rw [h, norm_zero] at this; exact zero_ne_one this
      have hs : σ₀ (scalK Ch sel mu cst i (repC c).1.N (frsD sel mu (repC c)) (repC c').1.N (frsD sel mu (repC c'))) *
          (Am.chiF (R.N i) (R.N (i + 1)) (repC c).1.N (repC c').1.N)⁻¹ = r := by
        rw [← hr, mul_assoc, mul_inv_cancel₀ hx, mul_one]
      rw [hs] at h
      funext (y' : FrS X σ₀ (R.N (i + 1)))
      have hy := congrFun h y'
      refine Eq.trans ?_ (congrArg (fun z : ℂ => r⁻¹ * z) hy).symm
      show _ = r⁻¹ * (r * _)
      rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
      rfl
    · have hi' : R.m ≤ i := Nat.le_of_not_lt hi
      have hk : (xiKKC hE i c.1 c'.1).k (repC c) (repC c') = 0 := kerOf_zero _ _ _ _ _ _ _ _ _ (H.above i hi' _ _ _ _)
      have ht : xiThC W Λ sel mu cst Am u Ξ i c c' = fun _ => 0 := thDat_zero Am _ _ _ _ _ _ (H.above i hi' _ _ _ _)
      rw [hk, ht, unfTh_zero, LinearMap.zero_apply, map_zero]
      have h0 : evV X.emb 1 (W.lamTrue u (i + 1)) σ₀ ((0 : VV X.K (W.lamTrue u i) →ₗ[X.K] VV X.K (W.lamTrue u (i + 1))) x) = 0 := by
        rw [LinearMap.zero_apply, map_zero]
      exact ((congrArg (fun f : FrS X σ₀ (R.N (i + 1)) → ℂ =>
        (σ₀ (rhoPt G.chr i (repC c) : X.K) * σ₀ (rhoPt' G.chr i (repC c') : X.K))⁻¹ • f) h0).trans (smul_zero _)).symm
end Xi
end Formalism.L2.Col


