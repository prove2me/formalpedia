-- Prove2me | solution 1 for GlobalTheory.T.cuspidal_cell_multiplicity_of_colouring
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:51:17.350389+00:00
-- url     : https://prove2.me/submissions/ee1bedeb-f60a-4a0e-8e4b-68ce99be7fd9

import Mathlib
import Definitions.hex_f4.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCellMultiplicityOfColouring
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ef.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSingleNonzeroFactorEquivStatement
import Definitions.hex_cb.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySublistPaddingStatement
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SubsingletonIrrClZero
import Definitions.hex_d8.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCellMultiplicityOfColouringStatement
import Theorems.hex_f9.hex_78.Thm_GlobalTheory_CompanionTheory_FineProdCell_jhMult_cell_colour
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
set_option maxHeartbeats 1000000
theorem solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {h : ℕ} (x : Fin h → IrrGL k) (W : List (IrrGL k)) (b : Fin h → Fin W.length → ℕ) (hrow : ∀ i, ∑ j, b i j = (x i).1) (hcol : ∀ j, ∑ i, b i j = (W.get j).1) (c : Fin W.length → Fin h), (∀ i j, b i j = if c j = i then (W.get j).1 else 0) → jhMult (piTensor fun j => (W.get j).rep) (cellFunctor (c := fun i j => Fin (b i j)) (fun i => stdBlocks (b i) (hrow i)) (fun j => stdBlocks (fun i => b i j) (hcol j)) (piTensor fun i => (x i).rep)) = ∏ i, jmL (sub W c i) (x i).rep := by
  first | exact @GlobalTheory.CompanionTheory.FineProdCell.jhMult_cell_colour | exact GlobalTheory.CompanionTheory.FineProdCell.jhMult_cell_colour | (intros; apply GlobalTheory.CompanionTheory.FineProdCell.jhMult_cell_colour <;> assumption)
