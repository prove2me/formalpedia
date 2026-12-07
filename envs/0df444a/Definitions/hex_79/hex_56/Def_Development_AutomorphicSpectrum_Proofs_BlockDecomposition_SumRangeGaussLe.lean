-- Prove2me | Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumRangeGaussLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:12.247205+00:00
-- url     : https://prove2.me/theorems/7956ac25-cf38-5896-9aae-1db90e1aba0e
-- title:
--   Sum Range Gauss Le
-- statement:
--   Definitions and structural lemmas for Sum Range Gauss Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumRangeGaussLe.lean

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open UpperHalfPlane hiding I
open Complex MeasureTheory Filter Topology
open scoped Real
noncomputable section
namespace GlobalTheory.CompanionTheory.ThetaBound
def dom (ν : ℕ) (y : ℝ) (n : ℤ) : ℝ :=
  if n = 0 then 0 else y ^ (-(ν : ℝ) / 2) * Real.exp (-(π * y) * (n : ℝ) ^ 2)
end GlobalTheory.CompanionTheory.ThetaBound


