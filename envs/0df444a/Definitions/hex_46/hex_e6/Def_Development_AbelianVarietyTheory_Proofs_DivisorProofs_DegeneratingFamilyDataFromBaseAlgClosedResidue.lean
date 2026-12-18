-- Prove2me | Definitions.hex_46.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegeneratingFamilyDataFromBaseAlgClosedResidue
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegeneratingFamilyDataFromBaseAlgClosedResidue
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:00:24.501203+00:00
-- url     : https://prove2.me/theorems/46e63886-7f3c-54b7-bdcd-7313da337f61
-- title:
--   Degenerating Family Data From Base Alg Closed Residue
-- statement:
--   Definitions and structural lemmas for Degenerating Family Data From Base Alg Closed Residue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegeneratingFamilyDataFromBaseAlgClosedResidue.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_18.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTailExtra
import Definitions.hex_19.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeModuleActionHomomorphismStatement
import Definitions.hex_b2.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerDatumObjectComesFromBaseOfLinearPointsStatement
import Definitions.hex_68.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeriodsMonomialFamilyCoordsOverBaseStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.VData
end GlobalTheory.VData


