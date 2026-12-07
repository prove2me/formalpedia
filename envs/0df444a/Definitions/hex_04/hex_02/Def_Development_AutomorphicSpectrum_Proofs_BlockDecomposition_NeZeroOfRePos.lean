-- Prove2me | Definitions.hex_04.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:55.230795+00:00
-- url     : https://prove2.me/theorems/0402db2e-c054-5bcc-a8b3-c629011734c9
-- title:
--   Ne Zero Of Re Pos
-- statement:
--   Definitions and structural lemmas for Ne Zero Of Re Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean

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
noncomputable section
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Real
open Ad3 Ad3.S
namespace GlobalTheory.CompanionTheory.HalfWeightUnfold
def kap (k ν : ℕ) (ω u : ℂ) : ℂ :=
  u ^ k * conj (u ^ ν * (-I * u) ^ (1 / 2 : ℂ)) * ((normSq u : ℝ) : ℂ) ^ (-ω)
end GlobalTheory.CompanionTheory.HalfWeightUnfold
end


