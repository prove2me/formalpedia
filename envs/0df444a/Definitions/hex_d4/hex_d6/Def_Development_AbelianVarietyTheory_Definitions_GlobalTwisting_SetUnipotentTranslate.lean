-- Prove2me | Definitions.hex_d4.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
-- name    : Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SetUnipotentTranslate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:02:59.552951+00:00
-- url     : https://prove2.me/theorems/d4d607c6-4cb0-548f-aff2-51c1d9cc62a5
-- title:
--   Set Unipotent Translate
-- statement:
--   Definitions and structural lemmas for Set Unipotent Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/SetUnipotentTranslate.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_dc.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRanksRankValFrame
import Definitions.hex_85.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsHcParamOfCode
import Definitions.hex_7f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MPowFiveMulFMulLLe
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_06.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsWeightsInWindows
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
noncomputable section
namespace GlobalTheory.EX.OB
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.Mem NumberField
@[reducible] def setDiv (D : D7) (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ) : D7 :=
  { D with
    div := { D.div with
      Nu := fun u => { D.div.Nu u with L := N u }
      h := h
      HH := max 1 (sFrame (fun u => { D.div.Nu u with L := N u }) h + D.div.RR.muMax)
      HH_ge := le_max_right _ _ } }
def leastOff (M : ℕ) : ℕ := sInf {r | r.Prime ∧ ¬ r ∣ M}
def GamS (C : FC) (s : Scale) (R : Ranks) : ℝ := Real.exp (C.CGam * (R.m : ℝ) ^ 5 * R.f * s.L)
structure ChOK (s : Scale) (C : FC) (cD ch : ℝ) (P : PreCh) (q1 : ℕ) (a b : P.R.A → ℤ)
    (c : P.Word → Fin (P.R.k - 2) → Bool) : Prop where
  rank : RankVal s P.R
  ct2 : P.H.CT2 = C.CT2
  val : HostVal s C.P.Cpde P.H
  arith : HostArith P.H
  thick : P.H.secondSet_card_lower_bound ∧ 4 * P.H.Lw * P.H.T2.card ≤ P.R.n0
  dlog : |dlogH P.H| ≤ s.x ^ s.eps
  gnorm : ∀ i, ∃ π : 𝓞 P.H.E, (π : P.H.E) ∈ P.H.K ∧ (π : P.H.E) * P.H.conj (π : P.H.E) = (P.H.g i : P.H.E) ∧
    (π - 1) ∈ Ideal.span {((P.H.QS * P.H.q * P.H.d : ℕ) : 𝓞 P.H.E)}
  pde : P.H.pde % Nat.lcm 15 (P.H.QS * P.H.q * P.H.d) = 1 ∧ P.H.pde' % Nat.lcm 15 (P.H.QS * P.H.q * P.H.d) = 1
  small : q1 ∈ P.H.levelPrimes ∧ q1 ≠ P.H.pde ∧ q1 ≠ P.H.pde' ∧ (∀ i, q1 ≠ P.H.g i) ∧
    q1 % (leastOff (P.H.QS * P.H.q * P.H.d * (P.H.pde - 1) * (P.H.pde' - 1)) * (P.H.QS * P.H.q * P.H.d)) = 1
  lev : ∀ p ∈ P.H.levelPrimes, (∃ i, p = P.H.g i) ∨ (p : ℝ) < s.X'
  win : WinOK s C.GK P.H a b
  card : Fintype.card P.Word = ⌈3 * GamS C s P.R ^ 2 * s.x ^ C.P.CF⌉₊
  inj : Function.Injective c
  hc : ∀ u, HCVal s cD ch P.H (fun τ : Tau P.R => (τ : P.R.GG)) (P.hcW u) (fun t => b t)
  code : ∀ u τ (l : ℕ) (h : l < P.R.k - 2), (P.hcW u τ).u ⟨l + 1, by omega⟩ =
    (P.hcW u τ).v ⟨l, by omega⟩ - 1 / 2 - (if c u ⟨l, h⟩ then (Delv s cD : ℚ) else 0)
  top : ∀ u (τ : Tau P.R) (t : P.H.TT) (h : 0 < P.R.k), (τ : P.R.GG) = P.R.tau1 t →
    (P.hcW u τ).u ⟨0, h⟩ = (a t : ℚ) + ((P.R.k : ℚ) - 1) / 2 ∧
      (P.hcW u τ).u ⟨P.R.k - 1, by omega⟩ = -(b t : ℚ) - ((P.R.k : ℚ) - 1) / 2
structure ChGood (s : Scale) (C : FC) (C5 c6 Cb cD ch : ℝ) (P : PreCh) (a b : P.R.A → ℤ)
    (c : P.Word → Fin (P.R.k - 2) → Bool) : Prop where
  ok : ChOK s C cD ch P (DC.q0H P.H) a b c
  host : HostGood s C.P.Cpde C5 c6 Cb P.H (DC.q0H P.H)
def Over (D : D7) (P : PreCh) (Lv : LevCh P) : Prop :=
  ∃ (sp : @Spaces P.R Lv.host.F Lv.host.E _ _ _ _ Lv.host.cmStar _) (hT : _) (hY : _) (hA : _) (hV : _) (hz : _) (X : Stages),
    X.B.toPre = Pre.ofCh P Lv sp hT hY hA hV hz ∧ D = X.toD7
structure Lay (D : D7) : Type 1 where
  gatT : GatTies D
  ties : Formalism.BasicNotions.Ties D
  X : DivX D
  rrDef : DV.RRDef D
  lev : LevelData D
  th : ThetaX D
  th_io : th.TieIo
  cmp : LatCmp D
  tw : TwForms D
  Gy : G.LatInst D
  vram : cmp.VramDef Gy
  fills_all : FillsAll gatT Gy
  ker : ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
    haveI : Fact (D.what₂.places.resChar w).Prime := ⟨D.what₂.places.resChar_prime w⟩
    LocalToGlobal₂ D gatT cmp tw u w h (Gy.Ch u w h)
  idx : IdxDefs D X
  kap_def : DV.KapDef D
  lam_def : DV.LamDef D
  kapR_def : DV.KapRBase X
  errX : ErrX D
  piG_lev : PiGLevel D lev errX
  piT_lev : PiTLevel D lev errX
  seen : SeenDef D errX
  tauOf : TauOfDef D errX
  dgam : DGamDef D
  nch : NChoice D
  nch_tie : NChTie D nch
  xd : ThData D
  p0 : BaseLevelRowSide D
  rationalRoots_def : p0.s.RRDef
  amb : AmbForm D (RowSide.sharp D)
  amb0 : AmbForm D p0.s
  duStar_def : ∀ u, ((D.mem u).A.duStar : ℝ) = StandardLattice.duStarU D u
  Dstar_def : D.what₂.Dstar = StandardLattice.DstarD D
  gauge : letI := D.host.cmStar; GlobalTheoryTheory.GenusMassVolumes.GaugeFam D.host.F D.host.E D.sp.cm.sig
  gauge_def : letI := D.host.cmStar; gauge.IsGauge
structure RecOK (s : Scale) (C : FC) (cD : ℝ) (D : D7) : Prop where
  del : D.s.Del = (Delv s cD : ℚ)
  etaF : D.div.etaF = 6 * s.x ^ (-C.P.CF)
  untw : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → D.what₂.Aj j w = 0
  fin : {w | D.what₂.muAt w ≠ D.what₂.mu0}.Finite
  dgam : ∀ u, 0 < (D.mem u).C.DGam
  full : ∀ u (x : (D.div.Nu u).V), ∃ n : ℕ, n ≠ 0 ∧ n • x ∈ DV.MramL D u
  tame : ∀ (k : Fin 2) (v : D.nd.PlG k), haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
    DC.TameDistinct D.R.r (D.host.g k) (D.nd.chiT k v)
  mink : DGamChoice_at D
  atT : ∀ u (w : D.what₂.places.Pl), D.what₂.places.resChar w = (D.mem u).A.T → ∃ n : ℕ, n ≠ 0 ∧
    (∀ x ∈ DV.MramL D u, D.nuIn u (n • x) ∈ LT.Nlam D u w) ∧
    ∀ x, D.nuIn u x ∈ LT.Nlam D u w → InLoc (D.plEq w) (DV.MramL D u) (n • x)
def WtEq {D : D7} (L : SizeData₂ D) {φ : Formalism.HC.Frame} (a b : φ.A → ℤ) : Prop :=
  ∀ (t : D.host.TT) (t' : φ.A), (t : D.R.A).val = t'.val → L.aT t = a t' ∧ L.bT t = b t'
def LedOK (s : Scale) (C : FC) (cD ch : ℝ) {D : D7} (Y : Lay D) {φ : Formalism.HC.Frame} (a b : φ.A → ℤ) : Prop :=
  ∀ L : SizeData₂ D, L.sc = s → WtEq L a b → Val C cD ch L →
    (∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j ∈ SizeData₂.lifts D, Fval L j w = 0) ∧
    ∀ X : G.Inst D L, CanonInst X → G.EpDef X C.cX.Ce → G.KapIDef X C.GK → (∀ w, G.ParametersFill X C.GK w) →
      G.LatTied Y.gatT X Y.Gy ∧ EpTie X ∧
      ∀ u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)),
        G.VV X C.GK (G.aL L) (G.bL L) (D.what₂.places.resChar w) ≠ ∅ →
        (∀ x, Y.cmp.cmp u w hg (D.nuIn u x) ∈ G.NP X Y.Gy C.GK u w hg → InLoc (D.plEq w) (DV.MramL D u) x) ∧
        ∃ n : ℕ, n ≠ 0 ∧ ∀ x ∈ DV.MramL D u, Y.cmp.cmp u w hg (D.nuIn u (n • x)) ∈ G.NP X Y.Gy C.GK u w hg
structure LedPart (C : FC) {D : D7} (Y : Lay D) where
  L : SizeData₂ D
  ta : TiesAt C L Y.gatT
  Gy_eq : ta.Gy = Y.Gy
  nuDef : DV.NuDef D L
  lat : LatDefs D L ta.Gx Y.Gy C.GK Y.cmp
  ep_def : G.EpDef ta.Gx C.cX.Ce
  ep_tie : EpTie ta.Gx
  kapI_def : G.KapIDef ta.Gx C.GK
  nu_unserved : NuUnserved ta.Gx C.GK
  err : ErrDefs D L Y.errX Y.lev C.GK C.cX.err
  fdef : L.FDef
structure Obj (D : D7) : Type 1 where
  L : SizeData₂ D
  gatT : GatTies D
  Gx : G.Inst D L
  Gy : G.LatInst D
  K : G.Consts
  X : DivX D
  cX : ExtraC
  ex : Extra D L gatT Gx Gy K X cX
namespace Obj
variable {D : D7} (O : Obj D)
abbrev lev : LevelData D := O.ex.lev
abbrev th : ThetaX D := O.ex.th
abbrev cmp : LatCmp D := O.ex.cmp
abbrev tw : TwForms D := O.ex.tw
abbrev errX : ErrX D := O.ex.errX
abbrev nch : NChoice D := O.ex.nch
abbrev xd : ThData D := O.ex.xd
abbrev p0 : BaseLevelRowSide D := O.ex.p0
end Obj
section Transport
variable {D : D7} (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ)
@[reducible] def ledTr (L : SizeData₂ D) : SizeData₂ (setDiv D N h) := { L with }
@[reducible] def instTr {L : SizeData₂ D} (X : G.Inst D L) : G.Inst (setDiv D N h) (ledTr N h L) := { X with }
@[reducible] def gatTr (x : GatTies D) : GatTies (setDiv D N h) := { x with }
@[reducible] def latTr (x : G.LatInst D) : G.LatInst (setDiv D N h) := { x with }
@[reducible] def cmpTr (x : LatCmp D) : LatCmp (setDiv D N h) := { x with }
@[reducible] def twTr (x : TwForms D) : TwForms (setDiv D N h) := { x with }
@[reducible] def thTr (x : ThetaX D) : ThetaX (setDiv D N h) := { x with }
@[reducible] def errTr (x : ErrX D) : ErrX (setDiv D N h) := { x with }
@[reducible] def nchTr (x : NChoice D) : NChoice (setDiv D N h) := { x with }
@[reducible] def xdTr (x : ThData D) : ThData (setDiv D N h) := { x with }
open DivX (md) in

@[reducible] def divTr (X : DivX D) : DivX (setDiv D N h) := { X with md := fun S κ p _ la z => { md X S κ p la z with } }
@[reducible] def sideTr {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (S : RowSide D EE) :
    RowSide (setDiv D N h) EE := { S with }
section Side
variable {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (S : RowSide D EE)
theorem downTo_tr (μ : D.what₂.Tup) (j : ℕ) : (sideTr N h S).downTo μ j = S.downTo μ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [RowSide.downTo, RowSide.downTo, ih]
theorem iota_tr (μ : D.what₂.Tup) : (sideTr N h S).iota μ = S.iota μ := by
  unfold RowSide.iota; rw [downTo_tr]
theorem Qsp_tr (μ : D.what₂.Tup) : (sideTr N h S).Qsp μ = S.Qsp μ := by
  unfold RowSide.Qsp RowSide.Usp; rw [iota_tr]; rfl
theorem RRset_tr (μ : D.what₂.Tup) : (sideTr N h S).RRset μ = S.RRset μ := by
  unfold RowSide.RRset RowSide.LamSet; rw [iota_tr]; simp only [Qsp_tr]; rfl
theorem iiStar_tr : (sideTr N h S).iiStar = S.iiStar := by
  have key : ∀ (f f' : S.Amb D.what₂.mu0 →ₗ[ℂ] EE) (Q Q' : Submodule ℂ (S.Amb D.what₂.mu0)), f = f' → Q = Q' →
      f.domRestrict Q ∘ₗ LinearMap.adjoint (f.domRestrict Q) = f'.domRestrict Q' ∘ₗ LinearMap.adjoint (f'.domRestrict Q') := by
    rintro _ _ _ _ rfl rfl; rfl
  exact key _ _ _ _ (iota_tr N h S _) (Qsp_tr N h S _)
theorem kapOf_tr {n : ℕ} (ty : Fin n → D.what₂.FT) : (sideTr N h S).kapOf ty = S.kapOf ty := by
  unfold RowSide.kapOf RowSide.kapRatio; rw [iiStar_tr]; rfl
theorem rrDef_tr (H : S.RRDef) : (sideTr N h S).RRDef := by
  unfold RowSide.RRDef; simp only [RRset_tr]; exact H
end Side
theorem kapSharp_tr : kapSharp (setDiv D N h) = kapSharp D := kapOf_tr N h (RowSide.sharp D) _
section Local
variable {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ) (p j : ℕ)
theorem VV_tr : G.VV (instTr N h X) K a b p = G.VV X K a b p := by
  have e1 : G.Cand _ (ledTr N h L) K p = G.Cand D L K p := rfl
  have e2 : G.goodReps (instTr N h X) p = G.goodReps X p := rfl
  have e3 : G.Sig (instTr N h X) K a b p = G.Sig X K a b p := rfl
  unfold G.VV; rw [e1, e2, e3]
theorem tau_translate : G.tauP (instTr N h X) K a b p = G.tauP X K a b p := by
  unfold G.tauP; rw [VV_tr]; rfl
theorem ioP_instTr : G.ioP (instTr N h X) K a b p = G.ioP X K a b p := by
  unfold G.ioP; rw [VV_tr]; rfl
theorem gainP_instTr : G.gainP (instTr N h X) K a b p j = G.gainP X K a b p j := by
  unfold G.gainP; rw [VV_tr]; rfl
theorem TTP_tr : G.TTP (instTr N h X) K a b p = G.TTP X K a b p := by
  unfold G.TTP; rw [VV_tr]; rfl
theorem fills_tr (w : D.what₂.places.Pl) (H : G.ParametersFill X K w) : G.ParametersFill (instTr N h X) K w :=
  ⟨H.1, H.2.1, H.2.2.1.trans (TTP_tr N h X K _ _ _).symm,
    fun h1 h2 j hj => (H.2.2.2.1 h1 h2 j hj).trans (gainP_instTr N h X K _ _ _ _).symm,
    H.2.2.2.2.1.trans (tau_translate N h X K _ _ _).symm, H.2.2.2.2.2.1.trans (ioP_instTr N h X K _ _ _).symm, H.2.2.2.2.2.2⟩
theorem NP_tr (Y : G.LatInst D) (u : D.what₂.Word) (w : D.what₂.places.Pl)
    (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    G.NP (instTr N h X) (latTr N h Y) K u w hg = G.NP X Y K u w hg := by
  have e0 : G.aL (ledTr N h L) = G.aL L := rfl
  have e1 : G.bL (ledTr N h L) = G.bL L := rfl
  have e2 : ∀ a b p t, G.Sv (instTr N h X) K a b p t = G.Sv X K a b p t := fun _ _ _ _ => rfl
  unfold G.NP
  simp only [e0, e1, e2, VV_tr, tau_translate]
  rfl
end Local
def extraTr {L : SizeData₂ D} {gatT : GatTies D} {Gx : G.Inst D L} {Gy : G.LatInst D} {K : G.Consts} {X : DivX D} {cX : ExtraC}
    (ex : Extra D L gatT Gx Gy K X cX) :
    Extra (setDiv D N h) (ledTr N h L) (gatTr N h gatT) (instTr N h Gx) (latTr N h Gy) K (divTr N h X) cX where
  lev := ex.lev
  th := thTr N h ex.th
  th_io := ex.th_io
  cmp := cmpTr N h ex.cmp
  lat := ⟨ex.lat.vram, fun u w hg hv x => by
    rw [NP_tr]; exact ex.lat.served u w hg (by rw [← VV_tr N h]; exact hv) x, ex.lat.atT⟩
  tw := twTr N h ex.tw
  ker := fun u w g => { ex.ker u w g with }
  ep_def := ex.ep_def
  ep_tie := ex.ep_tie
  kapI_def := ex.kapI_def
  fills_all := ex.fills_all
  nu_unserved := fun u w h1 h2 => ex.nu_unserved u w h1 (by rw [← VV_tr N h]; exact h2)
  idx := { ex.idx with }
  kap_def := ex.kap_def
  lam_def := ex.lam_def
  kapR_def := ex.kapR_def.trans (kapSharp_tr N h).symm
  errX := errTr N h ex.errX
  err := { ex.err with }
  nch := nchTr N h ex.nch
  nch_tie := { ex.nch_tie with }
  xd := xdTr N h ex.xd
  p0 := ⟨sideTr N h ex.p0.s⟩
  rationalRoots_def := rrDef_tr N h _ ex.rationalRoots_def
  amb := { ex.amb with }
  amb0 := { ex.amb0 with }
  fdef := ex.fdef
  duStar_def := ex.duStar_def
  Dstar_def := ex.Dstar_def
  gauge := ex.gauge
  gauge_def := ex.gauge_def
end Transport
def Obj.tr {D : D7} (O : Obj D) (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ) : Obj (setDiv D N h) :=
  ⟨ledTr N h O.L, gatTr N h O.gatT, instTr N h O.Gx, latTr N h O.Gy, O.K, divTr N h O.X, O.cX, extraTr N h O.ex⟩
def Obj.ofPt {C : FC} (p : Pt C) : Obj p.D := ⟨p.L, p.gatT, p.ta.Gx, p.ta.Gy, C.GK, p.xa.X, C.cX, p.xa.ex⟩
def ptO (QO : ∀ D : D7, Obj D → Prop) : PtProp := fun D L gatT Gx Gy K X cX ex => QO D ⟨L, gatT, Gx, Gy, K, X, cX, ex⟩
def objO (Q : PtProp) : ∀ D : D7, Obj D → Prop := fun D O => Q D O.L O.gatT O.Gx O.Gy O.K O.X O.cX O.ex
def LedPart.extra {C : FC} {D : D7} {Y : Lay D} (p : LedPart C Y) : Extra D p.L Y.gatT p.ta.Gx Y.Gy C.GK Y.X C.cX :=
  { Y with
    lat := p.lat, ep_def := p.ep_def, ep_tie := p.ep_tie, kapI_def := p.kapI_def, nu_unserved := p.nu_unserved, err := p.err,
    fdef := p.fdef }
def Lay.obj {C : FC} {D : D7} (Y : Lay D) (p : LedPart C Y) : Obj D := ⟨p.L, Y.gatT, p.ta.Gx, Y.Gy, C.GK, Y.X, C.cX, p.extra⟩
def nPrime {D : D7} (L : SizeData₂ D) (u : D.what₂.Word) : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V :=
  Submodule.span (𝓞 D.what₂.LL) {x | ∃ a ∈ DV.Iu D L u, ∃ y ∈ L.NuLat u, x = (a : D.what₂.LL) • y}
namespace LedPart
variable {C : FC} {D : D7} {Y : Lay D} (p : LedPart C Y)
def ht : D.what₂.Word → ℝ := DV.hExpl6 D p.L Y.X C.Csz
def pt : Pt C where
  D := setDiv D (nPrime p.L) p.ht
  L := ledTr (nPrime p.L) p.ht p.L
  gatT := gatTr (nPrime p.L) p.ht Y.gatT
  ta :=
    { Gx := instTr (nPrime p.L) p.ht p.ta.Gx
      Gy := latTr (nPrime p.L) p.ht Y.Gy
      supp_sat := p.ta.supp_sat
      tw_supp := p.ta.tw_supp
      fills := fun w => fills_tr (D := D) (nPrime p.L) p.ht p.ta.Gx C.GK w (p.ta.fills w)
      lats0 := fun w u h1 h2 => p.ta.lats0 w u (by rw [← VV_tr (nPrime p.L) p.ht]; exact h1) h2
      latTied := (p.Gy_eq ▸ p.ta.latTied : G.LatTied Y.gatT p.ta.Gx Y.Gy)
      drop_iff := p.ta.drop_iff }
  xa :=
    { ties := { Y.ties with }
      X := divTr (nPrime p.L) p.ht Y.X
      nuDef := p.nuDef
      nprimeDef := fun _ => rfl
      rrDef := Y.rrDef
      h_eq := fun _ => rfl
      ex := extraTr (nPrime p.L) p.ht p.extra }
end LedPart
def RecEx (QO : ∀ D : D7, Obj D → Prop) : Prop :=
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ eps C8 C5 c6 Cb : ℝ, 0 < eps → eps ≤ ε0 → eps < 1 / 52 → 1 ≤ C8 → ∃ K0 : TransportedAlt,
    ∀ C : FC, Std C → C.P.Cpde = C8 → C.Large K0 C.P.CF → ∃ c1 : ℝ, ∀ cD ≥ c1, ∃ c2 : ℝ, ∀ ch ≥ c2, ∃ cs x0 : ℝ, 0 < cs ∧
      ∀ (s : Scale) (P : PreCh) (a b : P.R.A → ℤ) (c : P.Word → Fin (P.R.k - 2) → Bool),
        s.eps = eps → x0 ≤ s.x → ChGood s C C5 c6 Cb cD ch P a b c →
        ∃ (du : P.Word → ℕ) (Ds : ℝ), (∀ u, 0 < du u) ∧ 0 < Ds ∧
          (∀ u, cs * P.R.m * s.L ≤ Real.log ((Ds / du u) ^ ((1 : ℝ) / (P.R.f * P.R.k)) *
            GamS C s P.R ^ (-(2 : ℝ) / (P.R.f * P.R.k)))) ∧
          ∀ Lv : LevCh P, Lv.duStar = du → Lv.Dstar = Ds → Lv.GamP = GamS C s P.R →
            ∃ (D : D7) (Y : Lay D), Over D P Lv ∧ RecOK s C cD D ∧ LedOK s C cD ch Y a b ∧ LocalQuadraticParts.TWAt D Y.nch Y.xd ∧
              ∀ p : LedPart C Y, p.L.sc = s → WtEq p.L a b → Val C cD ch p.L → CanonInst p.ta.Gx →
                QO p.pt.D (Obj.ofPt p.pt)
def Lay.ofPt {C : FC} (p : Pt C) : Lay p.D :=
  { p.xa.ex with
    gatT := p.gatT, ties := p.xa.ties, X := p.xa.X, rrDef := p.xa.rrDef, Gy := p.ta.Gy, vram := p.xa.ex.lat.vram,
    piG_lev := p.xa.ex.err.piG_lev, piT_lev := p.xa.ex.err.piT_lev, seen := p.xa.ex.err.seen, tauOf := p.xa.ex.err.tauOf,
    dgam := p.xa.ex.err.dgam }
def LedPart.ofPt {C : FC} (p : Pt C) : LedPart C (Lay.ofPt p) :=
  { p.xa.ex with L := p.L, ta := p.ta, Gy_eq := rfl, nuDef := p.xa.nuDef }
@[reducible] def setUnipotentTranslate {R : Ranks} (H : Host R) (u0 : ℕ) : Host R := { H with u0 := R.ofNat u0 }
example (D : D7) (N : ∀ u, Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) (h : D.what₂.Word → ℝ) : 1 ≤ (setDiv D N h).div.HH :=
  le_max_left _ _
example {C : FC} (p : Pt C) (A : ∀ D : D7, LevelData D → DivX D → Scale → Prop) :
    p.Has (ptO fun D O => A D O.lev O.X O.L.sc) ↔ A p.D p.xa.ex.lev p.xa.X p.L.sc := Iff.rfl
example : leastOff 6 = 5 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by norm_num⟩
  · refine le_csInf ⟨5, by norm_num, by norm_num⟩ ?_
    rintro r ⟨h1, h2⟩
    by_contra h
    have : r < 5 := by omega
    interval_cases r <;> simp_all (config := {decide := true})
end GlobalTheory.EX.OB
end


