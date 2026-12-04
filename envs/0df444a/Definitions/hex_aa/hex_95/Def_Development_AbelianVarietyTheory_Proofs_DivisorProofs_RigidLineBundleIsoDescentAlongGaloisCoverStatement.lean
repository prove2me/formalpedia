-- Prove2me | Definitions.hex_aa.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidLineBundleIsoDescentAlongGaloisCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidLineBundleIsoDescentAlongGaloisCoverStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:34:48.543235+00:00
-- url     : https://prove2.me/theorems/aa95d04d-18a3-5011-bdec-71ea6b886588
-- title:
--   Rigid Line Bundle Iso Descent Along Galois Cover Statement
-- statement:
--   Definitions and structural lemmas for Rigid Line Bundle Iso Descent Along Galois Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidLineBundleIsoDescentAlongGaloisCoverStatement.lean

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidLineBundleIsoDescentAlongGaloisCover
import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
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


