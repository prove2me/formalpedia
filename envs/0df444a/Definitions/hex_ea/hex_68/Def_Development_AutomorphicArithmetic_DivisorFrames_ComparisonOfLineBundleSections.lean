-- Prove2me | Definitions.hex_ea.hex_68.Def_Development_AutomorphicArithmetic_DivisorFrames_ComparisonOfLineBundleSections
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ComparisonOfLineBundleSections
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T06:56:20.777157+00:00
-- url     : https://prove2.me/theorems/ea68f932-56be-55b8-86ee-6999ee182b80
-- title:
--   Comparison Of Line Bundle Sections
-- statement:
--   Definitions and structural lemmas for Comparison Of Line Bundle Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ComparisonOfLineBundleSections.lean

import Mathlib
import Definitions.hex_02.hex_ac.Def_Development_AutomorphicArithmetic_LocalEmbeddings_CovCmp
import Definitions.hex_d3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularLocalStatementStatement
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
namespace UpperTheory.SpecialPointValuations
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
end UpperTheory.SpecialPointValuations


