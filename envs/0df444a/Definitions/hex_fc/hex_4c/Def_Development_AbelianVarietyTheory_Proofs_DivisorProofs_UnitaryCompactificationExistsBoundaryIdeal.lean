-- Prove2me | Definitions.hex_fc.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactificationExistsBoundaryIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCompactificationExistsBoundaryIdeal
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T04:54:07.748355+00:00
-- url     : https://prove2.me/theorems/fc4c9806-4810-58e5-958b-a27f03d80ff2
-- title:
--   Unitary Compactification Exists Boundary Ideal
-- statement:
--   Definitions and structural lemmas for Unitary Compactification Exists Boundary Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCompactificationExistsBoundaryIdeal.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_91.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleComponentsClopenPartition
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryThetaSetupIdealOverComponentStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentToComponentCompactificationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical
namespace GlobalTheory.UPoinc
end GlobalTheory.UPoinc


