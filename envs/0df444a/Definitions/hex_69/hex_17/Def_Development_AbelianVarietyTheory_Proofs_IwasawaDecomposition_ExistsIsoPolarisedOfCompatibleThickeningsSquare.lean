-- Prove2me | Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsoPolarisedOfCompatibleThickeningsSquare
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsoPolarisedOfCompatibleThickeningsSquare
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T11:43:01.320346+00:00
-- url     : https://prove2.me/theorems/69176584-5878-5441-b05f-933304f9b3c6
-- title:
--   Exists Iso Polarised Of Compatible Thickenings Square
-- statement:
--   Definitions and structural lemmas for Exists Iso Polarised Of Compatible Thickenings Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsoPolarisedOfCompatibleThickeningsSquare.lean

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_2c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfCompatibleAbelianThickenings
import Definitions.hex_d7.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueSectionCompatibleSquareThickeningStatement
import Definitions.hex_c6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineCoverSquarePolarisationSectionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AlgebraiseGen
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
variable {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) [IsAdicComplete I R]
end GlobalTheory.AlgebraiseGen
namespace GlobalTheory.AlgebraiseGen
open GlobalTheory.Algebraise GlobalTheory.SectionRingIso ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
end GlobalTheory.AlgebraiseGen


