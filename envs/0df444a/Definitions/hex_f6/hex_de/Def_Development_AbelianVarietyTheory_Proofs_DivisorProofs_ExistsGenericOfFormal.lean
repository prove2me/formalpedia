-- Prove2me | Definitions.hex_f6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericOfFormal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericOfFormal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:53:35.040662+00:00
-- url     : https://prove2.me/theorems/f6de9733-3daa-51c2-b6a8-4e7680c6985b
-- title:
--   Exists Generic Of Formal
-- statement:
--   Definitions and structural lemmas for Exists Generic Of Formal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericOfFormal.lean

import Mathlib
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusEndOfPadd
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_76.hex_a0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SplitsAt
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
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
namespace GlobalTheory.Mum.GenericEnd
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
end GlobalTheory.Mum.GenericEnd


