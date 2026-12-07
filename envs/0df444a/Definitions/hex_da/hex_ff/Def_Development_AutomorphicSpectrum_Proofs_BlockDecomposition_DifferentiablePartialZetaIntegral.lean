-- Prove2me | Definitions.hex_da.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiablePartialZetaIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiablePartialZetaIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:39.282399+00:00
-- url     : https://prove2.me/theorems/daffd907-1fb6-5798-bd4a-5f1b6af25859
-- title:
--   Differentiable Partial Zeta Integral
-- statement:
--   Definitions and structural lemmas for Differentiable Partial Zeta Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DifferentiablePartialZetaIntegral.lean

import Mathlib
import Definitions.hex_83.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleCpowDetInverseTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
namespace GlobalTheory.CompanionTheory.RSZeta
end GlobalTheory.CompanionTheory.RSZeta


