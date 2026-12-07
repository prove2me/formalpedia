-- Prove2me | Definitions.hex_62.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalZetaIntegralUnfolded
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:27.256714+00:00
-- url     : https://prove2.me/theorems/624cdb75-63a5-5325-b0b6-83611833f5c1
-- title:
--   Global Zeta Integral Unfolded
-- statement:
--   Definitions and structural lemmas for Global Zeta Integral Unfolded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GlobalZetaIntegralUnfolded.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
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
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
namespace GlobalTheory.CompanionTheory.RankinUnfold
open Ad3 Ad3.R
end GlobalTheory.CompanionTheory.RankinUnfold
end


