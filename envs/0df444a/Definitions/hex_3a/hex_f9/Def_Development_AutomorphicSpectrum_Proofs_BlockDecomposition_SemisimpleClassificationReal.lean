-- Prove2me | Definitions.hex_3a.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemisimpleClassificationReal
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemisimpleClassificationReal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:31:58.085002+00:00
-- url     : https://prove2.me/theorems/3af9750d-2eac-598d-bcb9-3aac01d2fd48
-- title:
--   Semisimple Classification Real
-- statement:
--   Definitions and structural lemmas for Semisimple Classification Real, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemisimpleClassificationReal.lean

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_c1.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreqAnnqTopqSame
import Theorems.hex_f1.hex_ef.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_K_act
import Theorems.hex_a6.hex_36.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_adC_diag_ne
import Theorems.hex_09.hex_95.Thm_GlobalTheory_CompanionTheory_PairMult_TopK_sum_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open CompanionTheory.D.LK (Pos)
open CompanionTheory.RgExh.U (adC)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
noncomputable section
namespace GlobalTheory.CompanionTheory.SemiClass
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.CompanionTheory.SemiClass
namespace GlobalTheory.CompanionTheory.SemiClass
open GlobalTheory.CompanionTheory.PairMult.TopK (K_act sum_diag adC_diag_ne)
end GlobalTheory.CompanionTheory.SemiClass


