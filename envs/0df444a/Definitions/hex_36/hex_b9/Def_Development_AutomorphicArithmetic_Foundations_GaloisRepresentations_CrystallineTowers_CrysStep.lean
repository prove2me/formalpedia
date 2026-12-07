-- Prove2me | Definitions.hex_36.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrysStep
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrysStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:33:38.681012+00:00
-- url     : https://prove2.me/theorems/36b9d298-8d37-54c3-b0df-1b1badba3a5e
-- title:
--   Crys Step
-- statement:
--   Definitions and structural lemmas for Crys Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/CrysStep.lean

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain GlobalTheory.EtC TensorProduct
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N GlobalTheory.Pst CrystallineSemistableComparison UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.Seam


