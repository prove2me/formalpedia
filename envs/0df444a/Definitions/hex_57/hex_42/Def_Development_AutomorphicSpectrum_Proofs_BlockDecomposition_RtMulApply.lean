-- Prove2me | Definitions.hex_57.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RtMulApply
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RtMulApply
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:55:56.414291+00:00
-- url     : https://prove2.me/theorems/57423bff-8663-5264-acec-c2215c9db27f
-- title:
--   Rt Mul Apply
-- statement:
--   Definitions and structural lemmas for Rt Mul Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RtMulApply.lean

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory.jumpWindows
namespace GlobalTheory.CompanionTheory.SmoReg
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
end GlobalTheory.CompanionTheory.SmoReg
end


