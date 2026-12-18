-- Prove2me | Definitions.hex_9e.hex_e8.Def_Development_AutomorphicArithmetic_DivisorFrames_PullbackDegreeGenericResidue
-- name    : Development_AutomorphicArithmetic_DivisorFrames_PullbackDegreeGenericResidue
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T06:58:32.077929+00:00
-- url     : https://prove2.me/theorems/9ee8a0e6-3c8f-5f57-8895-fe93dc124d24
-- title:
--   Pullback Degree Generic Residue
-- statement:
--   Definitions and structural lemmas for Pullback Degree Generic Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PullbackDegreeGenericResidue.lean

import Mathlib
import Definitions.hex_02.hex_ac.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmp
import Definitions.hex_65.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderCodimOneFiniteMap
import Definitions.hex_73.hex_54.Def_Development_AutomorphicArithmetic_DivisorFrames_ValuationNormSumExtensions
import Definitions.hex_cf.hex_77.Def_Development_AutomorphicArithmetic_DivisorFrames_OrderEqValuationCodimOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.CovCmp
open scoped Classical


