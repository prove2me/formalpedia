-- Prove2me | Definitions.hex_7c.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalTrivialisationSplitTorusField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalTrivialisationSplitTorusField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:24:08.93532+00:00
-- url     : https://prove2.me/theorems/7cc81b1c-8a45-5bce-98c1-b03b14af1d6e
-- title:
--   Exists Cubical Trivialisation Split Torus Field
-- statement:
--   Definitions and structural lemmas for Exists Cubical Trivialisation Split Torus Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCubicalTrivialisationSplitTorusField.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubTriv
import Definitions.hex_b9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftOneParameterQuotientTorus
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.TorusCubTriv
open GlobalTheory GlobalTheory.UU GlobalTheory.EvenGenTorus TorusCube
end GlobalTheory.Mum.TorusCubTriv


