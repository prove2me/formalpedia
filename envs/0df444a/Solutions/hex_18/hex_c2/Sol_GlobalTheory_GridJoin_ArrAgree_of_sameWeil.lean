-- Prove2me | solution 1 for GlobalTheory.GridJoin.ArrAgree.of_sameWeil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T04:33:31.905785+00:00
-- url     : https://prove2.me/submissions/ec2c3878-e1c0-4c00-ae6f-b7d26ef8e437

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ReLatSelf
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridJoin
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {sc : GlobalTheory.ChiGrid.Consts}
namespace GlobalTheory.GridJoin
namespace ArrAgree
theorem _root_.solution {G₀ : GlobalTheory.Grid.GridPre R} {G G' : GlobalTheory.ChiGrid.GridData R.toLevCh sc} {W : G.Weil} {W₁ W₂ : G'.Weil}
    (h : SameWeil W W₁) (ho : W₂.om = W₁.om) (hv : W₂.vac = W₁.vac) (hc : W₂.cosVec = W₁.cosVec) (a : ArrAgree G₀ W₂) :
    ArrAgree G₀ W := by
  refine ⟨fun i j hi hj => (a.omX i j hi hj).trans ((heq_of_eq (congrFun ho _)).trans (h.om _)),
    fun t i j hi hj => (a.omT t i j hi hj).trans ((heq_of_eq (congrFun ho _)).trans (h.om _)),
    fun t j hj => (a.omC t j hj).trans ((heq_of_eq (congrFun ho _)).trans (h.om _)),
    fun i hi => (a.omD i hi).trans ((heq_of_eq (congrFun ho _)).trans (h.om _)),
    fun i hi => (a.vacX i hi).trans ((heq_of_eq (congrFun hv i)).trans (h.vac i)),
    fun i hi => ⟨fun c => ?_, fun κ => ?_⟩⟩
  · obtain ⟨κ', hκ'⟩ := (a.cos i hi).1 c
    obtain ⟨κ, hκ⟩ := (h.cos i).1 κ'
    exact ⟨κ, (hκ'.trans (heq_of_eq (congrFun (congrFun hc i) κ'))).trans hκ⟩
  · obtain ⟨κ', hκ'⟩ := (h.cos i).2 κ
    obtain ⟨c, hc'⟩ := (a.cos i hi).2 κ'
    exact ⟨c, (hc'.trans (heq_of_eq (congrFun (congrFun hc i) κ'))).trans hκ'⟩
end ArrAgree
end GlobalTheory.GridJoin
