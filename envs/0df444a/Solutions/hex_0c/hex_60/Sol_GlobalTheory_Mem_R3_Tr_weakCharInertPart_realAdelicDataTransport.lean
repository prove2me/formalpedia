-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.weakCharInertPart_realAdelicDataTransport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T23:39:29.598881+00:00
-- url     : https://prove2.me/submissions/547253ed-456e-4eff-a604-a6305ce0aaa0

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OmPinsTr
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Theorems.hex_bb.hex_66.Thm_GlobalTheory_Mem_R3_Tr_baseW_tr
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_46.hex_46.Thm_GlobalTheory_Mem_R3_Tr_isInert_tr
import Theorems.hex_09.hex_38.Thm_GlobalTheory_Mem_R3_Tr_isScal_tr
import Theorems.hex_eb.hex_de.Thm_GlobalTheory_Mem_R3_Tr_isTup_tr
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.L2.Pj Formalism.L2.Host
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Tr
variable {B : Base} {C : Cols B}
open GlobalTheory.Mem.R3.Tr
variable {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m}
variable {R : RealDat3 a.D A Ks} {F : Face3 a.D A}
set_option maxHeartbeats 800000
namespace GlobalTheory.Mem.R3.Tr
theorem _root_.solution (s : SameGrp a b) (h : R.WeakCharacterisation F) : letI := alg b iK; (real3 b R).WeakCharacterisation (face3 b F) := by
  letI := alg b iK
  constructor
  case base => exact (by with_unfolding_all exact ((baseW_tr b s h.base) :))
  case inert => exact (by with_unfolding_all exact ((isInert_tr b h.inert) :))
  case fullY => (((try
    delta
      RealDat.chain_vY RealDat.models_HE RealDat.thP_vP RealDat.cw_ItX RealDat.cw_ItY RealDat.chain_vX IsStepVecOf
      RealDat.models_HW RealDat.EEat RealDat.ex_ItX RealDat.ex_ItY RealDat3.full_P RealDat3.full_X
      WeilFull.RealAtO WeilFull.SphInertAtO RealDat3.full_Y RealDat3.in_tie RealDat.thP_pt_theta IsThPVecOf
      RealDat.thP_ωP RealDat.PItX RealDat.PItY RealDat.chain_ptX RealDat.chain_ptY IsThetaAt IsVacO
      RealDat.chain_ωX RealDat.chain_ωY RealDat.Wall Mult.goodPart RealDat.fam_tie); ((
      (try rewrite [mult_eq a b])
      (try rewrite [thetaFun_eq a b])
      (try rewrite [vacuum_eq a b])
      (try rewrite [placeModel_eq a b])
      (try rewrite [itW_eq a b])
      (try rewrite [pairSetup_eq a b])
      (try rewrite [inertTie_eq a b])
      (try rewrite [famTie_eq a b])
      (try rewrite [weilDatum_eq a b])
      (try rewrite [weilFull_eq a b]))); (with_unfolding_all exact (h.fullY :))))
  case fullX => (((try
    delta
      RealDat.chain_vY RealDat.models_HE RealDat.thP_vP RealDat.cw_ItX RealDat.cw_ItY RealDat.chain_vX IsStepVecOf
      RealDat.models_HW RealDat.EEat RealDat.ex_ItX RealDat.ex_ItY RealDat3.full_P RealDat3.full_X
      WeilFull.RealAtO WeilFull.SphInertAtO RealDat3.full_Y RealDat3.in_tie RealDat.thP_pt_theta IsThPVecOf
      RealDat.thP_ωP RealDat.PItX RealDat.PItY RealDat.chain_ptX RealDat.chain_ptY IsThetaAt IsVacO
      RealDat.chain_ωX RealDat.chain_ωY RealDat.Wall Mult.goodPart RealDat.fam_tie); ((
      (try rewrite [mult_eq a b])
      (try rewrite [thetaFun_eq a b])
      (try rewrite [vacuum_eq a b])
      (try rewrite [placeModel_eq a b])
      (try rewrite [itW_eq a b])
      (try rewrite [pairSetup_eq a b])
      (try rewrite [inertTie_eq a b])
      (try rewrite [famTie_eq a b])
      (try rewrite [weilDatum_eq a b])
      (try rewrite [weilFull_eq a b]))); (with_unfolding_all exact (h.fullX :))))
  case fullP => (((try
    delta
      RealDat.chain_vY RealDat.models_HE RealDat.thP_vP RealDat.cw_ItX RealDat.cw_ItY RealDat.chain_vX IsStepVecOf
      RealDat.models_HW RealDat.EEat RealDat.ex_ItX RealDat.ex_ItY RealDat3.full_P RealDat3.full_X
      WeilFull.RealAtO WeilFull.SphInertAtO RealDat3.full_Y RealDat3.in_tie RealDat.thP_pt_theta IsThPVecOf
      RealDat.thP_ωP RealDat.PItX RealDat.PItY RealDat.chain_ptX RealDat.chain_ptY IsThetaAt IsVacO
      RealDat.chain_ωX RealDat.chain_ωY RealDat.Wall Mult.goodPart RealDat.fam_tie); ((
      (try rewrite [mult_eq a b])
      (try rewrite [thetaFun_eq a b])
      (try rewrite [vacuum_eq a b])
      (try rewrite [placeModel_eq a b])
      (try rewrite [itW_eq a b])
      (try rewrite [pairSetup_eq a b])
      (try rewrite [inertTie_eq a b])
      (try rewrite [famTie_eq a b])
      (try rewrite [weilDatum_eq a b])
      (try rewrite [weilFull_eq a b]))); (with_unfolding_all exact (h.fullP :))))
  case scal => exact (by with_unfolding_all exact ((isScal_tr b h.scal) :))
  case tup => exact (by with_unfolding_all exact ((isTup_tr b h.tup) :))
  case phase => exact (by with_unfolding_all exact (h.phase :))
  case allPl => exact (by with_unfolding_all exact (h.allPl :))
end GlobalTheory.Mem.R3.Tr
