-- Prove2me | solution 1 for GlobalTheory.UnitaryActionTest.actsUnitarily_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:19:54.747992+00:00
-- url     : https://prove2.me/submissions/734114eb-8e80-4a69-84fd-1da1cb484e77

import Mathlib
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DefiniteUnitaryAction
import Definitions.hex_e6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarily
import Definitions.hex_35.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_ActsUnitarilyOfClauses
import Theorems.hex_62.hex_7e.Thm_GlobalTheory_FiniteGroupUnitary_definiteUnitary
import Theorems.hex_18.hex_72.Thm_GlobalTheory_FiniteGroupUnitary_isUnitaryRep_of_norm
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_T_norm_goodRows_finiteGroup_action
import Theorems.hex_f9.hex_ae.Thm_GlobalTheory_T_norm_liftForms_finiteGroup_action


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.DefiniteUnitaryAction
open scoped ComplexOrder
open GlobalTheory GlobalTheory.UnitaryActionTest
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.UnitaryActionTest
theorem _root_.solution (R : RealDat D A Ks) (hE : R.models_HE) (gE : R.models_gE) (h0 : R.models_ν0)
    (hW : R.models_HW) (gW : R.models_gW) (hν : R.models_νW) (ht : R.fam_tie) (hX : R.models_cX) (hV : R.models_cV) :
    ActsUnitarily R :=
  have h := GlobalTheory.FiniteGroupUnitary.definiteUnitary R ht hX hV
  ⟨GlobalTheory.FiniteGroupUnitary.isUnitaryRep_of_norm _ (GlobalTheory.T.norm_goodRows_finiteGroup_action R hE gE h0),
    fun i σ => GlobalTheory.FiniteGroupUnitary.isUnitaryRep_of_norm _ (GlobalTheory.T.norm_liftForms_finiteGroup_action R hW gW hν i σ),
    fun t σ => h.1 t σ, fun i t σ => h.2 i t σ⟩
end GlobalTheory.UnitaryActionTest
