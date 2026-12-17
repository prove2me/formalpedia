-- Prove2me | Definitions.hex_95.hex_2c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PowerProjectorExists
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_PowerProjectorExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:42:41.227486+00:00
-- url     : https://prove2.me/theorems/952c3d56-c3bd-5559-aeaf-034a12834fc4
-- title:
--   Power Projector Exists
-- statement:
--   Definitions and structural lemmas for Power Projector Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/PowerProjectorExists.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRelDimAndDiagonalIsLineBundleStatement
import Definitions.hex_03.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowerOfAbelianSchemeProjective
import Definitions.hex_c1.hex_74.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IteratedFiberPowerZeroIsIsoAndSuccIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open UpperTheory.Gal.Int.Geo


