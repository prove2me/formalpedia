-- Prove2me | Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCurry
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingCurry
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T17:24:43.134079+00:00
-- url     : https://prove2.me/theorems/03f6d044-9e9e-56f3-807b-4f77f1170514
-- title:
--   Measure Preserving Curry
-- statement:
--   Definitions and structural lemmas for Measure Preserving Curry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MeasurePreservingCurry.lean

import Mathlib
import Definitions.hex_c4.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBlockOrderedSumEquivTrueIndex
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingGlueLowerUnitriangularBlocksStatement
import Definitions.hex_3c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralFlagDensityFibreBoundedDomainStatement
import Definitions.hex_76.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LeadingMinorSignsOverBoundedFlagDomainStatement
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralPiFibreMeasurePreservingStatement
import Definitions.hex_67.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurePreservingFlagFibreChartCoordinatesStatement
import Definitions.hex_34.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DomainPointStabilizerTrivialStatement
import Definitions.hex_95.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFundamentalSetChartPreimageFundamentalDomainStatement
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
noncomputable section
namespace GlobalTheory.FlagFibre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r j : ℕ} (X : Data E r) (hj : j ≤ r) {Tau : Type}
  [Fintype Tau] (κ : Tau ≃ X.Ψ)
end GlobalTheory.FlagFibre


