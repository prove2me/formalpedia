-- Prove2me | Definitions.hex_c6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvEqOfCentral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvEqOfCentral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:35:28.079837+00:00
-- url     : https://prove2.me/theorems/c69928d8-b13e-55de-848c-6fd71d1720c8
-- title:
--   Mul Inv Eq Of Central
-- statement:
--   Definitions and structural lemmas for Mul Inv Eq Of Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvEqOfCentral.lean

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep
open scoped Pointwise
noncomputable section
namespace GlobalTheory.CompanionTheory.CentralMult
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
end GlobalTheory.CompanionTheory.CentralMult
end


