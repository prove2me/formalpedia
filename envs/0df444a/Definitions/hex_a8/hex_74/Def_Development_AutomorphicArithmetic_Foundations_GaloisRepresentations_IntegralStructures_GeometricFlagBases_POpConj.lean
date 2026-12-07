-- Prove2me | Definitions.hex_a8.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_POpConj
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_POpConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:36:31.358706+00:00
-- url     : https://prove2.me/theorems/a8749a36-16c3-5bd9-97fe-f74a1c219859
-- title:
--   POp Conj
-- statement:
--   Definitions and structural lemmas for POp Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/POpConj.lean

import Mathlib
import Definitions.hex_33.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FlagBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField GlobalTheory.EtC GlobalTheory.Et TensorProduct Polynomial
open GlobalTheory.GalV (HTower Htot hop galV galTot)
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N
open UpperTheory.Gal UpperTheory.Gal.Int.Geo


