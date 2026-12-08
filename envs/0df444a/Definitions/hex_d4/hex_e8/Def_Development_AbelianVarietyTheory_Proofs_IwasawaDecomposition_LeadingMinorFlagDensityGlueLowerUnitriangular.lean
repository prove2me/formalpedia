-- Prove2me | Definitions.hex_d4.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorFlagDensityGlueLowerUnitriangular
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorFlagDensityGlueLowerUnitriangular
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T01:30:32.579623+00:00
-- url     : https://prove2.me/theorems/d4e8e44d-2510-59dc-b83e-a3c8a76cd2eb
-- title:
--   Leading Minor Flag Density Glue Lower Unitriangular
-- statement:
--   Definitions and structural lemmas for Leading Minor Flag Density Glue Lower Unitriangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LeadingMinorFlagDensityGlueLowerUnitriangular.lean

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_eb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorBlockDecompositionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.HodgeDomain GlobalTheory.TrueCx GlobalTheory.FlagFibre
open scoped ComplexOrder ENNReal
namespace GlobalTheory.FlagFibre
variable {r p q : ℕ}
end GlobalTheory.FlagFibre


