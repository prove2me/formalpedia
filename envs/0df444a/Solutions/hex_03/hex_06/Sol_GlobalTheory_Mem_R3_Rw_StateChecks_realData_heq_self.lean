-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.StateChecks.realData_heq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T12:35:54.250812+00:00
-- url     : https://prove2.me/submissions/e979095b-30b0-414a-b45c-9ebcad1f3204

import Mathlib
import Definitions.hex_ab.hex_5f.Def_P2M_NonzeroPlacesLifts_435d0cd3ea15
import Definitions.hex_04.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinTypRepCast
import Definitions.hex_7b.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_IrrationalRotationBk
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_ca.hex_51.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimesOfLifts
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_c6.hex_d5.Thm_GlobalTheory_Mem_R3_Tr_real_ioX
import Theorems.hex_da.hex_f4.Thm_GlobalTheory_Mem_R3_Tr_real_ioY


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3.Tr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.StateChecks
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Wt : Set B.places.Pl}
namespace GlobalTheory.Mem.R3.Rw.StateChecks
theorem _root_.solution {C : Cols B} (a : Late B C) {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
   {Ks : Type} [Field Ks] [NumberField Ks] [iK : Algebra Ks a.D.what₂.LL] {A : FamIn3 a.D.what₂.LL G Pl0 I0 (List ℕ) T a.D.R.m} (R : RealDat3 a.D A Ks) :
   HEq R (real3 (a := a) a R) := by
  have eY : R.ioY = ((by with_unfolding_all exact ((@RealDat.ioY a.D G _ _ Pl0 T (famM a A.A) Ks _ _ (alg a iK) (real a R.toRealDat)) :)) : type_of% R.ioY) :=
    eq_of_heq ((by with_unfolding_all exact ((real_ioY (a := a) a R.toRealDat) :)))
  have eX : R.ioX = ((by with_unfolding_all exact ((@RealDat.ioX a.D G _ _ Pl0 T (famM a A.A) Ks _ _ (alg a iK) (real a R.toRealDat)) :)) : type_of% R.ioX) :=
    eq_of_heq ((by with_unfolding_all exact ((real_ioX (a := a) a R.toRealDat) :)))
  exact (by with_unfolding_all exact ((heq_of_eq (congrArg₂ (fun (y : type_of% R.ioY) (x : type_of% R.ioX) =>
    ({ R with toRealDat := { R.toRealDat with ioY := y, ioX := x } } : RealDat3 a.D A Ks)) eY eX)) :))
end GlobalTheory.Mem.R3.Rw.StateChecks
