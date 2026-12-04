-- Prove2me | solution 1 for GlobalTheory.OntoChain.tjId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:50:29.15631+00:00
-- url     : https://prove2.me/submissions/6b6bb8ea-3a8b-46aa-a008-d2e94e9716a7

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_cc.hex_0e.Thm_GlobalTheory_OntoChain_thetaOp_srcGood
import Theorems.hex_bb.hex_e3.Thm_GlobalTheory_OntoChain_thetaOp_srcProj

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
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
variable {R F}
variable {s : ℕ}
namespace GlobalTheory.OntoChain
theorem _root_.solution (hOk : A.fam.Ok s) (j : Fin D.R.m) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) :
    (onOf R F c a).TjId j v (R.mu v) := by
  have h1 := thetaOp_srcGood (R := R) (F := F) hOk j (R.mu v)
  have h2 := thetaOp_srcProj (R := R) (F := F) hOk j (R.mu v)
  have h3 : ∀ x, thetaOp R F j (R.mu v) (srcProj R F j (R.mu v) (srcGood F j (R.mu v) x)) = thetaOp R F j (R.mu v) x :=
    fun x => (LinearMap.congr_fun h2 _).trans (LinearMap.congr_fun h1 x)
  have h4 : ∀ x, thetaOp R F j (R.mu v) x = coordMap R F j ((thetaMat R F j (R.mu v)).mulVec
      (((A.fam.L j (R.mu v)).lPr (liftLvl F) (liftSub R F j (R.mu v))).mulVec x)) := fun x => by
    rw [Matrix.mulVec_mulVec]; rfl
  apply le_antisymm
  · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, (h3 x).trans (h4 x)⟩
  · rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, ((h3 x).trans (h4 x)).symm⟩
end GlobalTheory.OntoChain
