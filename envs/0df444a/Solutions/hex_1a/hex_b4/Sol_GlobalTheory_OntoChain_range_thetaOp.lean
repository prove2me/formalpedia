-- Prove2me | solution 1 for GlobalTheory.OntoChain.range_thetaOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:22:19.296855+00:00
-- url     : https://prove2.me/submissions/0ea7b9ff-7e45-4ce0-aee0-c8b4e7011a00

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_3b.hex_4d.Thm_GlobalTheory_OntoChain_range_coordMap
import Theorems.hex_a1.hex_3b.Thm_GlobalTheory_OntoChain_blockHyp
import Theorems.hex_f9.hex_4b.Thm_Formalism_L2_DIV_BlockDat_lf_lPr_surj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.OntoChain
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (j : Fin D.R.m) (t : T)
    (hb : Function.Surjective (thetaMat R F j t).mulVec) : LinearMap.range (thetaOp R F j t) = R.WL F false j := by
  rw [← range_coordMap]
  unfold thetaOp
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun z => ?_)
  obtain ⟨y, rfl⟩ := hb z
  obtain ⟨x, rfl⟩ := BlockDat.lf_lPr_surj (Z := liftSub R F j t) (blockHyp (F := F) hOk j t) y
  exact ⟨x, by rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
end GlobalTheory.OntoChain
