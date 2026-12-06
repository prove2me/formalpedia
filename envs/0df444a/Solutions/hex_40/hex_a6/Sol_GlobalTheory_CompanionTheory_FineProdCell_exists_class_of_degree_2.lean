-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.FineProdCell.exists_class_of_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T18:46:19.092606+00:00
-- url     : https://prove2.me/submissions/cace29a4-5cf9-47ef-aa3e-f60cb6654fed

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ef.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSingleNonzeroFactorEquivStatement
import Definitions.hex_cb.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySublistPaddingStatement
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SubsingletonIrrClZero
import Definitions.hex_f4.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCellMultiplicityOfColouring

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FineProdCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.FineProdCell
theorem _root_.solution (n : ℕ) (t : IrrGL k) (h : t.1 = n) :
    ∃ u : IrrCl (GL (Fin n) k), (⟨n, u⟩ : IrrGL k) = t := by
  subst h
  exact ⟨t.2, rfl⟩
end GlobalTheory.CompanionTheory.FineProdCell
