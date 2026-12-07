-- Prove2me | Definitions.hex_87.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeRegular
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameChangeRegular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:16:17.61858+00:00
-- url     : https://prove2.me/theorems/87957722-e165-5a73-941e-8fd75edf7c7e
-- title:
--   Hodge Cpt Frame Change Regular
-- statement:
--   Definitions and structural lemmas for Hodge Cpt Frame Change Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HodgeCptFrameChangeRegular.lean

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_16.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsComponentInChartRegularStatement
import Definitions.hex_bd.hex_91.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalFrameOfTwistGenerationStatement
import Definitions.hex_46.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorRatioRegularOfMatrixIdentityStatement
import Definitions.hex_c5.hex_46.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorExpansionOfScaledProductStatement
import Definitions.hex_22.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CauchyBinetSumPositionedMinorsStatement
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TMatBlockDiagDetFactorsStatement
import Definitions.hex_98.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ProdXbPowEqXcOfPowStatement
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
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
section Pure
variable {Ψ : Type} [Fintype Ψ] {p q : ℕ} {Ω : Type} [Field Ω] {n : Ψ ⊕ Ψ → ℕ}
  {K₀ : Type} [Fintype K₀] {J₀ : K₀ → Type} [∀ k, Fintype (J₀ k)]
end Pure
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm


