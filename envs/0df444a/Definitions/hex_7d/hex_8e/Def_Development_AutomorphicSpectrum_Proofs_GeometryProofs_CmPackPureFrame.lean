-- Prove2me | Definitions.hex_7d.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrame
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackPureFrame
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T04:45:00.944847+00:00
-- url     : https://prove2.me/theorems/7d8e7466-52fb-5c2b-b1cf-a3f9b6c65fb4
-- title:
--   Cm Pack Pure Frame
-- statement:
--   Definitions and structural lemmas for Cm Pack Pure Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmPackPureFrame.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_8c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmLieModelActionStatement
import Definitions.hex_d6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmPackEigenPeriod
import Definitions.hex_01.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TangentVectorsBaseChange
import Definitions.hex_ce.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelWithCmAction
import Definitions.hex_52.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsAction
import Definitions.hex_39.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PureTypeProjectionIndependent
import Definitions.hex_1d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CurveZNeZero
import Definitions.hex_ec.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExponentialDerivativeAtZeroIsTangent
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
namespace GlobalTheory.CompanionTheory.Ar.Fl
end GlobalTheory.CompanionTheory.Ar.Fl
namespace GlobalTheory.CompanionTheory.Ar.Fl.Frames
end GlobalTheory.CompanionTheory.Ar.Fl.Frames


