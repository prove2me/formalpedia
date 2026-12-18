-- Prove2me | solution 1 for UpperTheory.TNZ.Grp.P_spCount.cellRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T11:35:24.786288+00:00
-- url     : https://prove2.me/submissions/b30b88e5-10ac-4206-953c-651a9b25ea46

import Definitions.hex_5d.hex_05.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroBasicTwistOfSpecialForm
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_a5.hex_29.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_PSpCount
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_df.hex_67.Thm_GlobalTheory_GLm_Cell_Ov_bb
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.P_spCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ}
variable (G : Grp k n)
namespace UpperTheory.TNZ.Grp.P_spCount
theorem _root_.solution (c : Fin n → kˣ →* ℂˣ)
    (bb : SizeMatrix (fun _ : Fin n => Unit) (fun a : Fin G.s => Fin (G.d a)))
    (f : ∀ i, (Σ j, Fin (bb.1 i j)) ≃ (fun _ : Fin n => Unit) i)
    (g : ∀ j, (Σ i, Fin (bb.1 i j)) ≃ (fun a : Fin G.s => Fin (G.d a)) j) (p : relParab k g)
    (v : Jacquet (ρc c) (relUnip k f)) :
    cellRep G c bb f g p v = ((relDeltaHalf k (fun j i => Fin (bb.1 i j)) (relProj k g p) : ℂˣ) : ℂ) •
      relJac f (ρc c) (swapBlocks k (fun i j => Fin (bb.1 i j)) (relProj k g p)) v := rfl
end UpperTheory.TNZ.Grp.P_spCount
