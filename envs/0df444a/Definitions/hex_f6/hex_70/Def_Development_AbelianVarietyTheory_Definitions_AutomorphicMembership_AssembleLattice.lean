-- Prove2me | Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:00:39.371592+00:00
-- url     : https://prove2.me/theorems/f6705155-4c2c-5e3f-9eaa-d26d02a9e077
-- title:
--   Assemble Lattice
-- statement:
--   Definitions and structural lemmas for Assemble Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/AssembleLattice.lean

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_02.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SCuIsom
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ResCharThetaJetPlaceDegOne
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7b.hex_68.Thm_GlobalTheory_Mem_Base_O_contains
import Theorems.hex_95.hex_89.Thm_GlobalTheory_Mem_Base_O_int
import Theorems.hex_6f.hex_da.Thm_GlobalTheory_Mem_Base_embE_conj
import Theorems.hex_bf.hex_1d.Thm_GlobalTheory_Mem_Base_hostField_le_fixedField
import Theorems.hex_f1.hex_bc.Thm_GlobalTheory_Mem_Pre_conjF_eq
import Theorems.hex_ae.hex_be.Thm_P2M_Formalism_BasicNotions_Examples__placesOf_conj_val_2dcd27a70c74
import Theorems.hex_58.hex_78.Thm_P2M_Formalism_BasicNotions_Examples__placesOf_ram_eq_3d0cf30d488e
import Theorems.hex_3b.hex_09.Thm_P2M_Formalism_BasicNotions_Examples__placesOf_val_eq_3e0aa8fce33c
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
def assemble (B : Base) (C : Cols B) (W : RowsRest B C) (V : DivStage B C W) (S : SStage B C W) (N : NStage B C W)
    (G : GJStage B C) : D7 where
  R := B.R
  host := B.host
  sp := B.sp
  vol := G.vol
  vol_pos := G.vol_pos
  what₂ := W.what₂
  eTau := Equiv.refl _
  hc := B.hc
  wordFin := B.wordFin
  u₀ := B.u₀
  hcW := B.hcW
  hcW_base := B.hcW_base
  hcW_v := B.hcW_v
  hcW_b := B.hcW_b
  hcW_e := B.hcW_e
  hcW_first := B.hcW_first
  hcW_last := B.hcW_last
  mem := C.mem
  nfLL := B.nfLL
  starLL := B.starLL
  tcLL := B.tcLL
  galLL := B.galLL
  starLL_cx := B.starLL_cx
  div := V.div
  div_good := V.div_good
  embE := B.embE
  embE_φ₀ := B.embE_φ₀
  conjF := B.toPre.conjF
  conjF_eq := B.toPre.conjF_eq
  embE_conj := B.embE_conj
  LL0 := B.LL0
  hostField_le_fixedField := B.hostField_le_fixedField
  O_int := B.O_int
  O_contains := B.O_contains
  plEq := Equiv.refl _
  val_eq := Formalism.BasicNotions.Examples₂.placesOf_val_eq B.LL
  ram_eq := Formalism.BasicNotions.Examples₂.placesOf_ram_eq B.LL
  conj_val := Formalism.BasicNotions.Examples₂.placesOf_conj_val B.LL
  T_level := fun u => by rw [C.A_T]; exact B.T_level u
  T_norm := fun u => by rw [C.A_T]; exact B.T_norm u
  sp_T := by rw [C.A_T]; exact B.sp_T
  cOf := B.cOf
  cOf_ne := B.cOf_ne
  cOf_eq := fun u => by rw [C.A_T, C.A_T]; exact B.cOf_eq u
  T_win := fun u => by
    simp only [ColumnsAtT.Tstar, ColumnsAtT.Xu, C.A_T, C.A_duStar, C.A_Dstar, C.A_GamP]
    exact B.T_win u
  GamP_eq := fun u => (C.A_GamP u).trans (C.A_GamP B.u₀).symm
  T_ne_pde := fun u => by rw [C.A_T]; exact B.T_ne_pde u
  Dstar_eq := C.A_Dstar
  clsLat := C.clsLat
  clsLat_lat := C.clsLat_lat
  eMu := W.eMu
  eMt := W.eMt0
  perCol_base_eq_PtilCol := W.perCol_base_eq_PtilCol
  Bu_linL := W.Bu_linL
  Bu_linR := W.Bu_linR
  chTw := C.chTw
  memberColumns_twistedChain_base := C.memberColumns_twistedChain_base
  e0Tw := C.e0Tw
  PTw := C.PTw
  eMtTw := W.eMtTw
  perCol_tie := W.perCol_tie
  jEE := V.jEE
  jEE_basis := V.jEE_basis
  jN := V.jN
  jN_basis := V.jN_basis
  Dall_eq := V.Dall_eq
  delP_eq := V.delP_eq
  Dt := C.Dt
  instDt := C.instDt
  detCls := C.detCls
  muTil := C.muTil
  chiD := C.chiD
  UO := C.UO
  chiD_UO := C.chiD_UO
  e1Dt := C.e1Dt
  rest_detCharacter_on_unitary_eq := C.rest_detCharacter_on_unitary_eq
  relDet := C.relDet
  relDet_self := C.relDet_self
  relDet_mul := C.relDet_mul
  relDet_smul := C.relDet_smul
  rhoDet_eq_inv_muTilde_chiD_pow := C.rhoDet_eq_inv_muTilde_chiD_pow
  rhoDetPrime_eq_muTilde_mul_chi_pow := C.rhoDetPrime_eq_muTilde_mul_chi_pow
  dsig := S.dsig
  dsig_pos := S.dsig_pos
  s := S.s
  s_split := S.s_split
  s_HH := S.s_HH
  s_Cu := S.s_Cu
  s_PlF := S.s_PlF
  loc := N.loc
  locA := N.locA
  locT := N.locT
  nd := N.nd
  ntw := N.ntw
  naut := N.naut
  nbc := N.nbc
  nexp := N.nexp
  ntypes := N.ntypes
  nStage_trivialCharacter_compat := N.nStage_trivialCharacter_compat
  nStage_trivialCharacter_coeff_eq := N.nStage_trivialCharacter_coeff_eq
  nth := N.nth
  nbr := N.nbr
  nbr_ind := N.nbr_ind
  self_good := N.self_good
  ntwbr := N.ntwbr
  ntwbr_ind := N.ntwbr_ind
  loc_tie := N.loc_tie
  bc_tie := N.bc_tie
  rbar_tie := N.rbar_tie
  mtpar_tie := N.mtpar_tie
  Z_tie := N.Z_tie
  Zgood_tie := N.Zgood_tie
  etaJ_tie := N.etaJ_tie
  fm := C.fm
  eMu_isom := W.eMu_isom
  nuIn := V.nuIn
  nuIn_inj := V.nuIn_inj
  nuIn_range := V.nuIn_range
  nuIn_jN := V.nuIn_jN
  nuIn_norm := V.nuIn_norm
  jEE_norm := V.jEE_norm
  s_Cu_isom := S.s_Cu_isom
  sEE := S.sEE
  cd := G.cd
  jet := G.jet
  jetU := G.jetU
  jetL := G.jetL
  jetL' := G.jetL'
  jetW := G.jetW
  jetW_l := G.jetW_l
  jetTau := G.jetTau
  jetW1 := G.jetW1
  resChar_thetaJetPlaceDegOne := G.resChar_thetaJetPlaceDegOne
  jetTau1 := G.jetTau1
  jetU1 := G.jetU1
  jetL1 := G.jetL1
  jetL1' := G.jetL1'
  gx := G.gx
  gat := G.gat
  gat_d := G.gat_d
  Y_sigval := B.Y_sigval
section
variable (B : Base) (C : Cols B) (W : RowsRest B C) (V : DivStage B C W) (S : SStage B C W) (N : NStage B C W)
    (G : GJStage B C)
end
structure Stages where
  B : Base
  C : Cols B
  W : RowsRest B C
  V : DivStage B C W
  S : SStage B C W
  N : NStage B C W
  G : GJStage B C
def Stages.toD7 (X : Stages) : D7 := assemble X.B X.C X.W X.V X.S X.N X.G
end GlobalTheory.Mem
end


