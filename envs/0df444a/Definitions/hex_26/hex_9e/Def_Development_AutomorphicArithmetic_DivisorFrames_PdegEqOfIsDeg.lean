-- Prove2me | Definitions.hex_26.hex_9e.Def_Development_AutomorphicArithmetic_DivisorFrames_PdegEqOfIsDeg
-- name    : Development_AutomorphicArithmetic_DivisorFrames_PdegEqOfIsDeg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T06:54:23.384457+00:00
-- url     : https://prove2.me/theorems/269e6dfa-9909-5449-88c3-6880cb684157
-- title:
--   Pdeg Eq Of Is Deg
-- statement:
--   Definitions and structural lemmas for Pdeg Eq Of Is Deg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/PdegEqOfIsDeg.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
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


