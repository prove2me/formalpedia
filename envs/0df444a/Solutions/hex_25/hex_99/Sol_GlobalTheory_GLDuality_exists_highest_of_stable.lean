-- Prove2me | solution 1 for GlobalTheory.GLDuality.exists_highest_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:25:22.860942+00:00
-- url     : https://prove2.me/submissions/f257f2e8-ebe1-4b4f-8bf6-99994d24fa29

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Definitions.hex_8c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyDirectSumEquivOfFinrankLe
import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GenericSubmoduleMonomials
import Definitions.hex_93.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairingEquivariantAndNeZero
import Definitions.hex_e5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMapNablaSqPad
import Definitions.hex_c7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemDualWeylOfUnitriangularFixed
import Definitions.hex_0f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowDivEqZeroOfMatRepUnipotentFixed
import Definitions.hex_3c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightMapDomain
import Definitions.hex_22.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsStableDisjoint
import Definitions.hex_44.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleOuterTprod
import Definitions.hex_96.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorIntertwiningEqZeroOfLeft
import Definitions.hex_34.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsColAddFixedOfStable
import Definitions.hex_cc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedHomogeneousComponentColWMem
import Definitions.hex_5a.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqRepTopVecOfUnitriangular
import Theorems.hex_0e.hex_77.Thm_GlobalTheory_GLDuality_exists_mem_dualWeyl_of_stable
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_51.hex_16.Thm_GlobalTheory_Branching_exists_killed_of_rowDivClosed
import Theorems.hex_cd.hex_85.Thm_GlobalTheory_Branching_rowAct_mem_of_unitary_stable
import Theorems.hex_d9.hex_9b.Thm_GlobalTheory_Branching_rowDivClosed_of_rowAct_stable
import Theorems.hex_62.hex_95.Thm_GlobalTheory_GLDuality_matRep_one_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching GlobalTheory.GLDuality
open Formalism.REAL (fockF)
open scoped DirectSum TensorProduct Kronecker Matrix
open GlobalTheory GlobalTheory.GLDuality
namespace GlobalTheory.GLDuality
theorem _root_.solution (n n' : ℕ) (N : Submodule ℂ (MvPolynomial (Fin n' × Fin n) ℂ)) (hN : N ≠ ⊥)
    (hst : ∀ p : GL (Fin n) ℂ × GL (Fin n') ℂ, ∀ v ∈ N, matRep n n' p v ∈ N) :
    ∃ (ν : Fin n → ℕ) (v : MvPolynomial (Fin n' × Fin n) ℂ), v ∈ N ∧ v ≠ 0 ∧ v ∈ dualWeyl ℂ n' n ν ∧
      ∀ i j : Fin n', i < j → ∀ k : ℕ, 1 ≤ k → rowDiv ℂ i j k v = 0 := by
  obtain ⟨ν, v, hv, hv0, hvd⟩ := exists_mem_dualWeyl_of_stable n n' N hN fun g => hst (g, 1)
  have hU : ∀ u ∈ Matrix.unitaryGroup (Fin n') ℂ, ∀ f ∈ N ⊓ dualWeyl ℂ n' n ν,
      rowAct ℂ u f ∈ N ⊓ dualWeyl ℂ n' n ν := by
    intro u hu f hf
    refine ⟨?_, dualWeylRowStable ℂ n' n ν u f hf.2⟩
    have h1 := hst (1, unitaryIncl n' (Matrix.UnitaryGroup.transpose ⟨u, hu⟩)) f hf.1
    rw [matRep_one_left] at h1
    exact h1
  obtain ⟨w, hw, hw0, hk⟩ := exists_killed_of_rowDivClosed _
    (rowDivClosed_of_rowAct_stable _ (rowAct_mem_of_unitary_stable _ hU))
    (fun e => hv0 ((Submodule.eq_bot_iff _).1 e v ⟨hv, hvd⟩))
  exact ⟨ν, w, hw.1, hw0, hw.2, hk⟩
end GlobalTheory.GLDuality
