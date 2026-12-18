-- Prove2me | Definitions.hex_0f.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteThetaTuplesLeastOrdersUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteThetaTuplesLeastOrdersUnitary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T03:39:22.21621+00:00
-- url     : https://prove2.me/theorems/0f0ac965-a6af-5baa-a9e6-90693e56bda3
-- title:
--   Exists Finite Theta Tuples Least Orders Unitary
-- statement:
--   Definitions and structural lemmas for Exists Finite Theta Tuples Least Orders Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteThetaTuplesLeastOrdersUnitary.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
import Definitions.hex_30.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingEqUniformiserZpowMulUnitStatement
import Definitions.hex_db.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserZpowMulUnitExponentUniqueStatement
import Definitions.hex_93.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModelValueProdZpowLocalUnitsStatement
import Definitions.hex_d4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryComparisonLatticePeriodsAtPointStatement
import Definitions.hex_c8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeastIntCombinationMinimiserCellUnitaryStatement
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


