-- Prove2me | Definitions.hex_ef.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfThickeningsLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOfThickeningsLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:05:49.371554+00:00
-- url     : https://prove2.me/theorems/ef064311-4bc8-5459-8e1f-eb6504593874
-- title:
--   Is Abelian Scheme Of Thickenings Local
-- statement:
--   Definitions and structural lemmas for Is Abelian Scheme Of Thickenings Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsAbelianSchemeOfThickeningsLocal.lean

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_9c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAbelianSchemeOfAbelianThickenings
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AlgGroup
open GlobalTheory.LN GlobalTheory.UU GlobalTheory.AbLaw.Seesaw
end GlobalTheory.AlgGroup
end


