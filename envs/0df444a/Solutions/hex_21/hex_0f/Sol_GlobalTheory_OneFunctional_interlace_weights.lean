-- Prove2me | solution 1 for GlobalTheory.OneFunctional.interlace_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:41:38.119726+00:00
-- url     : https://prove2.me/submissions/a241e00b-0800-48a5-8b7e-e1b503c5dd59

import Mathlib
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BranchesAlongOfIrreducible
import Definitions.hex_5a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqRepTopVecOfUnitriangular
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_9f.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorShuffleEquivStatement
import Definitions.hex_10.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiTensorMapSurjectiveAndKerStatement
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChainStatement
import Definitions.hex_6b.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorRepresentationIntertwinerCompatStatement
import Definitions.hex_fe.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsOfIsoDirectSumStatement
import Definitions.hex_a5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunDualTprodEquivStatement
import Definitions.hex_08.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoOuterDualStatement
import Definitions.hex_44.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoTwistDetIrrShiftStatement
import Definitions.hex_3f.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoUnitaryIrrepConjDualStatement
import Definitions.hex_42.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryIrrepCompConjIsoDualStatement
import Definitions.hex_d8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockOnePlaceIsoDirectSumPartitionsStatement
import Definitions.hex_d3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorFockOnePlaceIsoUnitaryFockStatement
import Definitions.hex_5e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterIrrIsoWeylRepStatement
import Definitions.hex_5c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeightsStatement
import Definitions.hex_de.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadColumnWeightsStatement
import Definitions.hex_e5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StrictInterlaceGanGrossPrasadBigSmallStatement
import Definitions.hex_77.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinrankInvFunBranch
import Theorems.hex_b9.hex_21.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MinorOrderedEntries_hw_big
import Theorems.hex_03.hex_c2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MinorOrderedEntries_hw_small
import Theorems.hex_b1.hex_99.Thm_GlobalTheory_IndefiniteRowSideFullHecke_MinorOrderedEntries_length_small
import Theorems.hex_b8.hex_60.Thm_GlobalTheory_T_strictInterlace_ganGrossPrasad_big_small


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
noncomputable section
open GlobalTheory GlobalTheory.OneFunctional
namespace GlobalTheory.OneFunctional
theorem _root_.solution (S : Sizes) (Q : Entries S) (hQ : Q.Good) (lam : DomWeight (S.nR S.m)) (mu : DomWeight (S.nC S.m))
    (h1 : ∀ i, lam.w i = hw Q.bigPar i) (h2 : ∀ i, mu.w i = hw Q.smallPar i) :
    Formalism.MainNotions.PrimeDegreeVariant.Interlace S.nC_succ lam mu := by
  intro i
  obtain ⟨hl, hI⟩ := GlobalTheory.T.strictInterlace_ganGrossPrasad_big_small S Q hQ
  have hi : i.1 < Q.smallPar.length := by rw [length_small]; exact i.2
  have hi' : i.1 + 1 < Q.bigPar.length := by omega
  obtain ⟨a1, a2⟩ := hI i hi hi'
  have b1 := hw_small Q i hi
  have b2 := hw_big Q hQ i (by omega)
  have b3 := hw_big Q hQ (i + 1) hi'
  have hl' : (Q.bigPar.length : ℚ) = Q.smallPar.length + 1 := by exact_mod_cast hl
  rw [hl'] at b2 b3
  push_cast at b3
  rw [h1, h1, h2]
  constructor
  · have : (hw Q.smallPar i : ℚ) < hw Q.bigPar i + 1 := by linarith
    have : hw Q.smallPar i < hw Q.bigPar i + 1 := by exact_mod_cast this
    exact Int.lt_add_one_iff.1 this
  · have : (hw Q.bigPar (i + 1) : ℚ) < hw Q.smallPar i + 1 := by linarith
    have : hw Q.bigPar (i + 1) < hw Q.smallPar i + 1 := by exact_mod_cast this
    exact Int.lt_add_one_iff.1 this
end GlobalTheory.OneFunctional
