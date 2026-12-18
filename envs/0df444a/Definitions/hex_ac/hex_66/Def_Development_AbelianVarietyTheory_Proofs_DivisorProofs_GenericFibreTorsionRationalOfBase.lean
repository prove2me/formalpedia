-- Prove2me | Definitions.hex_ac.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreTorsionRationalOfBase
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreTorsionRationalOfBase
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T02:35:46.339337+00:00
-- url     : https://prove2.me/theorems/ac6603bc-1dd4-51bd-a31d-d9bab9a7d44c
-- title:
--   Generic Fibre Torsion Rational Of Base
-- statement:
--   Definitions and structural lemmas for Generic Fibre Torsion Rational Of Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericFibreTorsionRationalOfBase.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_81.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionRationalOfRetractGaloisFixedPoints
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionClause
import Definitions.hex_68.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GaloisHolds
import Definitions.hex_1b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QkPointGaloisFixedUpToEquivDividedDataStatement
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
noncomputable section
namespace GlobalTheory.UCanon
end GlobalTheory.UCanon


