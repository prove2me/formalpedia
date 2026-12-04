-- Prove2me | solution 1 for GlobalTheory.OntoChain.psi_mul_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:05:50.831182+00:00
-- url     : https://prove2.me/submissions/030a6a9a-ad79-4e2b-9836-9e6bf74c542c

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_90.hex_d2.Thm_GlobalTheory_OntoChain_levelChar_spec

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
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
namespace GlobalTheory.OntoChain
theorem _root_.solution (h : R.grp_levels F) (u : Mir R) (hu : u ∈ (onOf R F c a).U) (hm : mirIncl R u ∈ F.P0) :
    (((onOf R F c a).ψ u : 𝓞 D.what₂.LL) : D.what₂.LL) * ((F.ψ0 ⟨mirIncl R u, hm⟩ : D.what₂.LLˣ) : D.what₂.LL) = 1 := by
  have := (levelChar_spec h).val u hu hm
  exact (congrArg (· * _) this).trans (Units.inv_mul _)
end GlobalTheory.OntoChain
