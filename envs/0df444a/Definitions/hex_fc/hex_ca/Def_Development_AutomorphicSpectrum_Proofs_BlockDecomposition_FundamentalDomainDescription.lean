-- Prove2me | Definitions.hex_fc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainDescription
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainDescription
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:47.285478+00:00
-- url     : https://prove2.me/theorems/fccaa906-3a1a-5438-b514-5d866b55aeac
-- title:
--   Fundamental Domain Description
-- statement:
--   Definitions and structural lemmas for Fundamental Domain Description, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainDescription.lean

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_53.hex_76.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain
open Ad3.R
def fundD (w : InfinitePlace ℚ) : Set Jd :=
  (fun a => (normOneSplitting w a).1) ⁻¹' normOneFundamentalDomain ℚ
end GlobalTheory.CompanionTheory.RankinSelberg.IdeleDomain
end


