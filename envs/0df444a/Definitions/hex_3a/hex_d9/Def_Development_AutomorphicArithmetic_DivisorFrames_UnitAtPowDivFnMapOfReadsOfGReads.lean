-- Prove2me | Definitions.hex_3a.hex_d9.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitAtPowDivFnMapOfReadsOfGReads
-- name    : Development_AutomorphicArithmetic_DivisorFrames_UnitAtPowDivFnMapOfReadsOfGReads
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T06:55:06.583265+00:00
-- url     : https://prove2.me/theorems/3ad937f4-ba1a-5c7a-88ca-07d5fbdaa940
-- title:
--   Unit At Pow Div Fn Map Of Reads Of GReads
-- statement:
--   Definitions and structural lemmas for Unit At Pow Div Fn Map Of Reads Of GReads, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnitAtPowDivFnMapOfReadsOfGReads.lean

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_c1.hex_4e.Def_Development_AutomorphicArithmetic_DivisorFrames_RegularAtPointExtension
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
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
namespace UpperTheory.UnitAtPowers
end UpperTheory.UnitAtPowers


