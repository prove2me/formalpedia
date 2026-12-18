-- Prove2me | Definitions.hex_7b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEighthPowerDataEquivariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationEighthPowerDataEquivariant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:50:12.856056+00:00
-- url     : https://prove2.me/theorems/7bd3f08c-a566-558e-8edc-c3b6e370f1ce
-- title:
--   Uniformisation Eighth Power Data Equivariant
-- statement:
--   Definitions and structural lemmas for Uniformisation Eighth Power Data Equivariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationEighthPowerDataEquivariant.lean

import Mathlib
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
import Definitions.hex_85.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegenerationEndomorphismOfAdmissibleBase
import Definitions.hex_15.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianUniformisingEighthPowerIsPowerModelStatement
import Definitions.hex_a7.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerDegDataLatticeIsoEquivariantStatement
import Definitions.hex_56.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedEighthPowerEndomorphismActsByIntMatriStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.Poinc.Sep.PowEq
end GlobalTheory.Poinc.Sep.PowEq


