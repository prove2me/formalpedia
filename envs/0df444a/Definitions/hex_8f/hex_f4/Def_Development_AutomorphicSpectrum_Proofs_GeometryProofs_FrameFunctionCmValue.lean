-- Prove2me | Definitions.hex_8f.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionCmValue
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameFunctionCmValue
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T18:36:38.931012+00:00
-- url     : https://prove2.me/theorems/8ff4eab1-e7cc-520d-897e-7728c8965d28
-- title:
--   Frame Function Cm Value
-- statement:
--   Definitions and structural lemmas for Frame Function Cm Value, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FrameFunctionCmValue.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_7d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCmPeriodEmbeddingStatement
import Definitions.hex_3d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTransitionMatrixGramStatement
import Definitions.hex_eb.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrameOpenStatement
import Definitions.hex_6e.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalBasisGramDetLogNormStatement
import Definitions.hex_45.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PureTypeLatticesOrthogonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Fl.ConstAlg
end GlobalTheory.CompanionTheory.Ar.Fl.ConstAlg


