-- Prove2me | Definitions.hex_85.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionCmNumberField
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionCmNumberField
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:36:49.72452+00:00
-- url     : https://prove2.me/theorems/85637c26-b5b8-5d1f-80a3-d05e64f81f64
-- title:
--   Frame Function Cm Number Field
-- statement:
--   Definitions and structural lemmas for Frame Function Cm Number Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameFunctionCmNumberField.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_7d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCmPeriodEmbeddingStatement
import Definitions.hex_6d.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ExistsExtensionEmbeddingAlgClosedStatement
import Definitions.hex_eb.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameOpenStatement
import Definitions.hex_4d.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorsBaseChangeStatement
import Definitions.hex_88.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPeriodProductStatement
import Definitions.hex_9d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveZNeZeroStatement
import Definitions.hex_3d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGramStatement
import Definitions.hex_ba.hex_42.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GramDetNeZeroLocalBasisCofiniteStatement
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonalStatement
import Definitions.hex_8f.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Fl.InfPlace
end GlobalTheory.CompanionTheory.Ar.Fl.InfPlace


