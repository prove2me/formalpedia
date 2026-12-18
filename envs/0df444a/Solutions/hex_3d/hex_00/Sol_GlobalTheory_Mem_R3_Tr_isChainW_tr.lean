-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.isChainW_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T12:15:37.890097+00:00
-- url     : https://prove2.me/submissions/bcff6e42-76de-4db3-8135-3a849eb7e64a

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealIoX
import Definitions.hex_c9.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartEq
import Theorems.hex_45.hex_92.Thm_GlobalTheory_Mem_R3_Tr_io_congr
import Theorems.hex_2a.hex_fe.Thm_GlobalTheory_Mem_R3_Tr_pTh_eq
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (b : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
set_option linter.style.haveILetI false
variable {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} {R : RealDat a.D A Ks} {F : Face a.D A}
set_option maxHeartbeats 800000
namespace GlobalTheory.Mem.R3.Tr
set_option maxHeartbeats 4000000 in
theorem _root_.solution (h : R.IsChainW) : letI := alg b iK; (real b R).IsChainW := by
  set_option backward.isDefEq.lazyProjDelta false in
  letI := alg b iK
  constructor
  case ωY => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.ωY))))
  case ωX => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.ωX))))
  case vY => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.vY))))
  case vX => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.vX))))
  case ptY => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.ptY))))
  case ptX => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.ptX))))
  case ItY => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.ItY))))
  case ItX => (((try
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
      (try rewrite [weilFull_eq a b]))); (exact (h.ItX))))
  case ioY => exact (by with_unfolding_all exact ((cast (io_congr R (multT_eq b a)
      (fun m y _ => ∀ t k, k + 1 < a.D.R.m → OrZero (pIoYW (@m) R t k) (y t k)) ((R.ioY)) ((R.ioX))) ((h.ioY))) : _))
  case ioX => (with_unfolding_all exact ((cast (io_congr R (multT_eq b a) (fun m _ x => ∀ t, OrZero (pIoXW (@m) R t) (x t)) ((R.ioY)) ((R.ioX))) ((h.ioX))) : _))
  case Th => ((exact ((cast (congrArg (fun p : type_of% R.PTh => ∀ t, OrZero (p t) (R.Th t)) (pTh_eq b R)) (((by (exact (h.Th)))))))))
end GlobalTheory.Mem.R3.Tr
