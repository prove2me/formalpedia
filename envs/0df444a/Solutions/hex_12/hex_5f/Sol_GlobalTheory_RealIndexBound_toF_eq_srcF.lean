-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.toF_eq_srcF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:19:10.396842+00:00
-- url     : https://prove2.me/submissions/a84df4d7-b82f-45b4-b53b-65bc29056f7b

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_d9.hex_cf.Thm_Formalism_L2_DIV_BlockDat_lf_lvlE_lE
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
import Theorems.hex_a1.hex_3b.Thm_GlobalTheory_OntoChain_blockHyp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
open GlobalTheory.OnTies Formalism.IndefR.Mult Formalism.IndefR.FWT
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.RealIndexBound
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (i : Fin D.R.m) (t : T0)
    (y : Fin ((A.fam.L i t).dZ (liftLvl F) (liftSub R F i t)) → D.what₂.LL) :
    (A.fam.L i t).toF (liftLvl F) (liftSub R F i t) y =
      srcF F i t (((A.fam.L i t).lE (liftLvl F) (liftSub R F i t)).mulVec y) := by
  have := BlockDat.lf_lvlE_lE (Z := liftSub R F i t) (blockHyp (F := F) hOk i t)
  show (A.fam.L i t).S.basis.equivFun.symm (((A.fam.L i t).vE (liftLvl F)).mulVec
    (((A.fam.L i t).zE (liftLvl F) (liftSub R F i t)).mulVec y)) = (A.fam.L i t).S.basis.equivFun.symm
    (((A.fam.L i t).S.lvlE (A.fam.L i t).r (liftLvl F).P (liftLvl F).ψ).mulVec
      (((A.fam.L i t).lE (liftLvl F) (liftSub R F i t)).mulVec y))
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, this]
  rfl
end GlobalTheory.RealIndexBound
