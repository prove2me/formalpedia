-- Prove2me | Definitions.hex_9c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupGaloisMapUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:10:46.221485+00:00
-- url     : https://prove2.me/theorems/9c2e0906-c118-5c64-b172-5946cf5070ab
-- title:
--   Uniformised Group Galois Map Unique
-- statement:
--   Definitions and structural lemmas for Uniformised Group Galois Map Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupGaloisMapUnique.lean

import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_2b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickenedUniformisedGroupPointExtStatement
import Definitions.hex_f4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusCoordinateValueEqOfMapsStatement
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
namespace GlobalTheory.Mum.GalUniq
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
end GlobalTheory.Mum.GalUniq
namespace GlobalTheory.Mum.GalUniq
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
end GlobalTheory.Mum.GalUniq


