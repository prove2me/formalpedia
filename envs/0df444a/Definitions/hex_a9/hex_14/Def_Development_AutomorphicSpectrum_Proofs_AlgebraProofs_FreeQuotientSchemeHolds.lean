-- Prove2me | Definitions.hex_a9.hex_14.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FreeQuotientSchemeHolds
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FreeQuotientSchemeHolds
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:30:39.580055+00:00
-- url     : https://prove2.me/theorems/a9149579-f505-4d62-ae45-da0e3d4940df
-- title:
--   Free Quotient Scheme Holds
-- statement:
--   Definitions and structural lemmas for Free Quotient Scheme Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FreeQuotientSchemeHolds.lean

import Mathlib
import Definitions.hex_a9.hex_d1.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__RegularHypothesesAndConclusion_0659ccbe52365dd5
import Definitions.hex_0c.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HasAffineChartId
import Definitions.hex_20.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuotientOfAffineChartCoverStatement
import Definitions.hex_ea.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FreeActionAffineChartStatement
import Definitions.hex_3a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitAffineNeighbourhoodStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CompanionTheory.Hypotheses₂
open FreeQuot GlobalTheory.CompanionTheory.FreeQuotProof
end GlobalTheory.CompanionTheory.Hypotheses₂


