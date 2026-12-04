-- Prove2me | Definitions.hex_5f.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumProdEqPow
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumProdEqPow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T13:55:35.56491+00:00
-- url     : https://prove2.me/theorems/5f2b266d-54c2-564c-a2a7-aa242e04b064
-- title:
--   Tsum Prod Eq Pow
-- statement:
--   Definitions and structural lemmas for Tsum Prod Eq Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TsumProdEqPow.lean

import Mathlib
import Definitions.hex_10.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ThetaBasic
import Definitions.hex_db.hex_b4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.LatticeSum
def wt (k : ℤ) : ℝ := ((1 + |(k : ℝ)|) ^ 2)⁻¹
end GlobalTheory.CompanionTheory.LatticeSum
end


