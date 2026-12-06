-- Prove2me | solution 2 for GlobalTheory.T.segment_rep_jacquet_word_multiplicity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:46:00.074554+00:00
-- url     : https://prove2.me/submissions/29ce9a48-1757-4d93-a286-85ba472d5d39

import Mathlib
import Definitions.hex_61.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepJacquetWordMultiplicity
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_03.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepJacquetWordMultiplicityStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_c1.hex_cf.Thm_GlobalTheory_CompanionTheory_FineL_jmL_cusp_word
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → LSegJacquet k → ∀ (Γ : Segment k) {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsLSeg Γ π → ∀ W : List (IrrGL k), (∀ w ∈ W, w.IsCusp) → (W = decWord Γ → jmL W π = 1) ∧ (W ≠ decWord Γ → jmL W π = 0) := by
  first | exact @GlobalTheory.CompanionTheory.FineL.jmL_cusp_word | exact GlobalTheory.CompanionTheory.FineL.jmL_cusp_word | (intros; apply GlobalTheory.CompanionTheory.FineL.jmL_cusp_word <;> assumption)
end _root_.GlobalTheory.T
