-- Prove2me | Definitions.hex_54.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGlobalIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGlobalIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:04.164431+00:00
-- url     : https://prove2.me/theorems/54ae12bc-e6fd-5e10-823b-0bdb03da13e1
-- title:
--   Rankin Selberg Global Identity
-- statement:
--   Definitions and structural lemmas for Rankin Selberg Global Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGlobalIdentity.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
namespace GlobalTheory.CompanionTheory.RankinSelberg
open Ad3 Ad3.R
end GlobalTheory.CompanionTheory.RankinSelberg
end


