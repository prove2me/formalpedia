-- Prove2me | solution 1 for GlobalTheory.T.jacquet_hecke_compat_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:10:01.476034+00:00
-- url     : https://prove2.me/submissions/164d5189-02d1-40ae-9928-b869742f2b11

import Mathlib
import Definitions.hex_37.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeCompatHolds
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_e1.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeCompatHoldsStatement
import Theorems.hex_04.hex_c2.Thm_GlobalTheory_CompanionTheory_Lbc_jacquet_hecke_operator_compat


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.C2 k := by
  first | exact @GlobalTheory.CompanionTheory.Lbc.jacquet_hecke_operator_compat | exact GlobalTheory.CompanionTheory.Lbc.jacquet_hecke_operator_compat | (intros; apply GlobalTheory.CompanionTheory.Lbc.jacquet_hecke_operator_compat <;> assumption)
end _root_.GlobalTheory.T
