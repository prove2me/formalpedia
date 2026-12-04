-- Prove2me | Definitions.hex_36.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelCoverStHolds
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LevelCoverStHolds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T04:37:17.402623+00:00
-- url     : https://prove2.me/theorems/36ac9eca-8085-50c4-8483-842dc7e637b6
-- title:
--   Level Cover St Holds
-- statement:
--   Definitions and structural lemmas for Level Cover St Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LevelCoverStHolds.lean

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_83.hex_16.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LevelCoverSt
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_f2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointNormalCoordsStatement
import Definitions.hex_66.hex_be.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFullLevelFiniteExtensionStatement
import Definitions.hex_e2.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFiniteNormalModelOfResidueFiniteStatement
import Definitions.hex_3a.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullLevelGenericCoverStatement
import Definitions.hex_fe.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveOverRestrictIntStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.XR
end GlobalTheory.CompanionTheory.Ar.XR


