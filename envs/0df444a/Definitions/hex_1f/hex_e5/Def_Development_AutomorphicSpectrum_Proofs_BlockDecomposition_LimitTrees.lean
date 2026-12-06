-- Prove2me | Definitions.hex_1f.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTrees
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitTrees
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:57:35.387046+00:00
-- url     : https://prove2.me/theorems/1fe5e43f-1071-5d98-acac-dd7c8780a1b3
-- title:
--   Limit Trees
-- statement:
--   Definitions and structural lemmas for Limit Trees, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitTrees.lean

import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.EGlue
namespace GlobalTheory.CompanionTheory.EGlue.LimT
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def lr : {N : ℕ} → Tr E N → ℕ
  | _, .leaf _ _ => 0
  | _, @Tr.node _ _ _ _ r _ _ _ => r
end GlobalTheory.CompanionTheory.EGlue.LimT
end


