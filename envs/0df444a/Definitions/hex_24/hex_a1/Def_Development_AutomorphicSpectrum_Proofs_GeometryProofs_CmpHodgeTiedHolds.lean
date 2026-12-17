-- Prove2me | Definitions.hex_24.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpHodgeTiedHolds
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpHodgeTiedHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:09:10.809384+00:00
-- url     : https://prove2.me/theorems/24a1d750-6d98-5762-bb8f-a45d78df4c8c
-- title:
--   Cmp Hodge Tied Holds
-- statement:
--   Definitions and structural lemmas for Cmp Hodge Tied Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmpHodgeTiedHolds.lean

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_dd.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistAutomorphismStatement
import Definitions.hex_0a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelTwistedComparisonStatement
import Definitions.hex_14.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistFrameCompatStatement
import Definitions.hex_08.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistEigenCompatStatement
import Definitions.hex_d8.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeComponentTwistLatticeCompatStatement
import Definitions.hex_80.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeIsoCompatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.CmpTied
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar.CmpTied


