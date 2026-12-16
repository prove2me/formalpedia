-- Prove2me | Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianVarietyDescendsOfRationalThetaPo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianVarietyDescendsOfRationalThetaPo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:25:56.583538+00:00
-- url     : https://prove2.me/theorems/0f799448-4b05-5c8b-8dd4-80168a74330d
-- title:
--   Polarised Abelian Variety Descends Of Rational Theta Po
-- statement:
--   Definitions and structural lemmas for Polarised Abelian Variety Descends Of Rational Theta Po, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedAbelianVarietyDescendsOfRationalThetaPo.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_23.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAlgHomOfFiniteTypeOfIsAlgClosed
import Definitions.hex_73.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadPolarisedAbelianVarietyFinitelyManyPStatement
import Definitions.hex_cd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureRationalThetaPointSubfieldStatement
import Definitions.hex_67.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpreadModelFibreAtPointIsGivenVarietyStatement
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
namespace GlobalTheory.ThetaDescent
end GlobalTheory.ThetaDescent


