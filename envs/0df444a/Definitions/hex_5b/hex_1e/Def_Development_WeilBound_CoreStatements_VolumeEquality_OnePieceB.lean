-- Prove2me | Definitions.hex_5b.hex_1e.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceB
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_OnePieceB
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:46:14.468646+00:00
-- url     : https://prove2.me/theorems/5b1e4cb1-91df-5d1e-a6ad-c9ed83281eaa
-- title:
--   One Piece B
-- statement:
--   Definitions and structural lemmas for One Piece B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/OnePieceB.lean

import Definitions.hex_ed.hex_3c.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceA
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition.One
open AlgebraicGeometry CategoryTheory Filter Topology Metric TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
end SheetDecomposition.One


