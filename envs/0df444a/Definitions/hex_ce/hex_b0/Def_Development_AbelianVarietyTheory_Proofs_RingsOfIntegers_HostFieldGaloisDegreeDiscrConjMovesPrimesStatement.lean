-- Prove2me | Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimesStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:10:10.73394+00:00
-- url     : https://prove2.me/theorems/ceb04511-6ec6-5997-8a17-83cdb3bc3b2a
-- title:
--   Host Field Galois Degree Discr Conj Moves Primes Statement
-- statement:
--   Definitions and structural lemmas for Host Field Galois Degree Discr Conj Moves Primes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HostFieldGaloisDegreeDiscrConjMovesPrimesStatement.lean

import Mathlib
import Definitions.hex_66.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimes
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open Formalism.BasicNotions Formalism.MainNotions IsDedekindDomain


