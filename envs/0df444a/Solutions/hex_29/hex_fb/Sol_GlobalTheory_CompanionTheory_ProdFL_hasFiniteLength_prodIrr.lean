-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ProdFL.hasFiniteLength_prodIrr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:27:43.160542+00:00
-- url     : https://prove2.me/submissions/3078db42-0fc1-40d6-b945-c69d5d9a695a

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_db.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLengthStatement
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Theorems.hex_d0.hex_4b.Thm_GlobalTheory_CompanionTheory_FrobJm_piTensor_rep_isIrreducible
import Theorems.hex_bb.hex_5e.Thm_GlobalTheory_SmGL_isSmooth_piTensor
import Theorems.hex_6a.hex_46.Thm_GlobalTheory_T_parabolic_induction_finite_length
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_hasFiniteLength_of_isIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdFL
theorem solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {h N : ℕ} (x : Fin h → IrrGL k)
    (hd : ∑ a, (x a).1 = N) : HasFiniteLength (prodIrr x hd) := by
  have finiteIrred {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V} (h : ρ.IsIrreducible) : GlobalTheory.SmGL.HasFiniteLength ρ := by
    letI : ρ.IsIrreducible := h
    exact GroundTheory.Automorphic.hasFiniteLength_of_isIrreducible (ρ := ρ)
  exact GlobalTheory.T.parabolic_induction_finite_length k _ _ _ _ _ _ (isSmooth_piTensor fun a => (x a).2.rep.smooth)
    (finiteIrred (GlobalTheory.CompanionTheory.FrobJm.piTensor_rep_isIrreducible hA x))
