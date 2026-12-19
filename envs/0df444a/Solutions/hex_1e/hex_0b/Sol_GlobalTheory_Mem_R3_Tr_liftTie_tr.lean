-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Tr.liftTie_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:07:02.669668+00:00
-- url     : https://prove2.me/submissions/95842bd4-e377-45f7-a69d-ac19b724e2e3

import Mathlib
import Definitions.hex_e5.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseLevelRowSideTransport
import Definitions.hex_8e.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ValTransOfEq
import Theorems.hex_55.hex_52.Thm_GlobalTheory_Mem_R3_Tr_hilbTie_ofEq
import Theorems.hex_30.hex_04.Thm_GlobalTheory_Mem_R3_Tr_spMultW_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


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
open Formalism.IndefR.RecTie Formalism.L2.Rows GlobalTheory.RealGeo
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B} {a : Late B C} (c : Refill a) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
variable {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL]
variable {A : FamIn a.D.what₂.LL G Pl0 T a.D.R.m} {R : RealDat a.D A Ks} {F : Face a.D A} {tupT : a.D.what₂.Tup → T}
  {hm : 0 < a.D.R.m} {hTop : TopMultH R}
variable {hinj : ∀ i t, Function.Injective (R.extV i t)}
namespace GlobalTheory.Mem.R3.Tr
theorem val_trans_ofEq_aux {X N : Type} [AddCommMonoid X] [Module ℂ X] [AddCommMonoid N] [Module ℂ N] {P P' : Submodule ℂ N}
    (j : X ≃ₗ[ℂ] P) (e : P = P') (x : X) : ((j.trans (LinearEquiv.ofEq _ _ e)) x).1 = (j x).1 := rfl
theorem _root_.solution {I : LiftIds (toLiftReal R F tupT hm hTop hinj)} (H : LiftTie (toLiftReal R F tupT hm hTop hinj) I) :
    LiftTie (liftB c.to F tupT hm hTop hinj) (liftIds c I) := by
  have key : ∀ (i : Fin a.D.R.m) (y : a.D.what₂.Mj ((i : ℕ) + 1)),
      (((liftIds c I).jMj i y : (liftB c.to F tupT hm hTop hinj).Wc i) : (liftB c.to F tupT hm hTop hinj).AmbW i) = ((I.jMj i y : (toLiftReal R F tupT hm hTop hinj).Wc i) : (toLiftReal R F tupT hm hTop hinj).AmbW i) :=
    fun i y => val_trans_ofEq_aux (I.jMj i) (congrFun (spWc_eq c F tupT hm hTop hinj) i) y
  refine @LiftTie.mk _ _ _ _ ?hol ?mj ?mt ?theta ?isot ?disj ?lam
  case hol => exact (H.hol :)
  case mj =>
    intro i
    exact (hilbTie_ofEq (congrFun (spWc_eq c F tupT hm hTop hinj) i) (H.mj i) :)
  case mt =>
    intro μ hμ i
    exact (H.mt μ hμ i :)
  case theta =>
    intro μ hμ i x w hP hM hE hW
    have eE : (liftB c.to F tupT hm hTop hinj).eW i = (toLiftReal R F tupT hm hTop hinj).eW i := (rfl : (liftB c.to F tupT hm hTop hinj).eW i = (liftB c.to F tupT hm hTop hinj).eW i)
    have hM' : w ∈ (toLiftReal R F tupT hm hTop hinj).MultW i := by rw [spMultW_eq c]; exact (hM :)
    rw [eE] at hW
    have hW' : (toLiftReal R F tupT hm hTop hinj).eW i ∘ₗ w ∈ (toLiftReal R F tupT hm hTop hinj).Wc i := by rw [spWc_eq c]; exact (hW :)
    have q1 := H.theta μ hμ i x w
    have q2 := q1 (hP :)
    have q4 := q2 hM' (hE :)
    have q5 := q4 hW'
    refine (key i _).trans ?_
    refine q5.trans ?_
    rw [eE]
    rfl
  case isot =>
    intro i π y
    have hi := H.isot i π y
    rw [key i y]
    exact (hi :)
  case disj => exact (H.prtW_disj :)
  case lam => exact (H.lamP :)
end GlobalTheory.Mem.R3.Tr
