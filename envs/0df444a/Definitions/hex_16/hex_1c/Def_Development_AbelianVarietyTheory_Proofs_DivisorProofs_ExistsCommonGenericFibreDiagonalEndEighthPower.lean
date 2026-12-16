-- Prove2me | Definitions.hex_16.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonGenericFibreDiagonalEndEighthPower
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonGenericFibreDiagonalEndEighthPower
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:52:41.011175+00:00
-- url     : https://prove2.me/theorems/161cb502-b421-5607-af75-a48303481aa4
-- title:
--   Exists Common Generic Fibre Diagonal End Eighth Power
-- statement:
--   Definitions and structural lemmas for Exists Common Generic Fibre Diagonal End Eighth Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCommonGenericFibreDiagonalEndEighthPower.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpPolarizationUniquePullback
import Definitions.hex_d9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEndOfEighthPowerOfPolAVPullback
import Definitions.hex_2c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagEndIsMonHom
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj Classical
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.GenCmp
end GlobalTheory.Poinc.GenCmp
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


