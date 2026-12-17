-- Prove2me | Definitions.hex_1e.hex_1c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_TraceEtaIdentity
-- name    : Development_AutomorphicArithmetic_CommutativeAlgebra_TraceEtaIdentity
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:19.854103+00:00
-- url     : https://prove2.me/theorems/1e1cf780-6d1f-5c84-82b2-41e673d53120
-- title:
--   Trace Eta Identity
-- statement:
--   Definitions and structural lemmas for Trace Eta Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/TraceEtaIdentity.lean

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_be.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSimilitudeOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo
open scoped TensorProduct


