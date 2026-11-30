-- Prove2me | solution 1 for GlobalTheory.T.jacquet_fixed_first_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:52:29.773753+00:00
-- url     : https://prove2.me/submissions/48a1da34-0743-4e5b-b31b-b85cff275157

import Mathlib
import Definitions.hex_76.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedFirstCondition
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_08.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedFirstConditionStatement
import Theorems.hex_71.hex_cc.Thm_GlobalTheory_CompanionTheory_Lbc_hecke_dominant_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.C1 k := by
  first | exact @GlobalTheory.CompanionTheory.Lbc.hecke_dominant_mul | exact GlobalTheory.CompanionTheory.Lbc.hecke_dominant_mul | (intros; apply GlobalTheory.CompanionTheory.Lbc.hecke_dominant_mul <;> assumption)
end _root_.GlobalTheory.T
