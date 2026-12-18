-- Prove2me | Definitions.hex_b8.hex_f4.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsSphericallyCompleteIsometric
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsSphericallyCompleteIsometric
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T06:46:37.117388+00:00
-- url     : https://prove2.me/theorems/b8f4471b-ed4d-51a6-bb5b-da6b22d25370
-- title:
--   Exists Spherically Complete Isometric
-- statement:
--   Definitions and structural lemmas for Exists Spherically Complete Isometric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsSphericallyCompleteIsometric.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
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
open GlobalTheory.VertCmp
open scoped Classical


