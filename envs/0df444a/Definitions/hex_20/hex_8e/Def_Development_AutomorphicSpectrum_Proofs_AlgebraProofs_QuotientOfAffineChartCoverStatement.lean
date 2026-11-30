-- Prove2me | Definitions.hex_20.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuotientOfAffineChartCoverStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuotientOfAffineChartCoverStatement
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T16:57:27.379802+00:00
-- url     : https://prove2.me/theorems/208ef3d7-94b8-4315-ac4f-5392db466bc0
-- title:
--   Quotient Of Affine Chart Cover Statement
-- statement:
--   Definitions and structural lemmas for Quotient Of Affine Chart Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/QuotientOfAffineChartCoverStatement.lean

import Mathlib
import Definitions.hex_cb.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_QuotientOfAffineChartCover
import Mathlib
import Definitions.hex_a9.hex_d1.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__RegularHypothesesAndConclusion_0659ccbe52365dd5
import Definitions.hex_0c.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HasAffineChartId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.FreeQuot


