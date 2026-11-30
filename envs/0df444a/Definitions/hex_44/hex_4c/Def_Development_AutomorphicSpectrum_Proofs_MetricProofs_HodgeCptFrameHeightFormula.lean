-- Prove2me | Definitions.hex_44.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameHeightFormula
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameHeightFormula
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:52:21.174649+00:00
-- url     : https://prove2.me/theorems/444cc718-cee7-4645-9961-119a4491333c
-- title:
--   Hodge Cpt Frame Height Formula
-- statement:
--   Definitions and structural lemmas for Hodge Cpt Frame Height Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameHeightFormula.lean

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_ee.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfInverseStatement
import Definitions.hex_d7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdIicBlockDiagDetFactorsStatement
import Definitions.hex_19.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqNegSumIicDifferencesStatement
import Definitions.hex_ad.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RatioSuccessiveNonzeroRegularStatement
import Definitions.hex_97.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ModelMonomialWeightProductStatement
import Definitions.hex_9e.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistCompatStatement
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots
section Units
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : Cpt ξ}
end Units
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Roots


