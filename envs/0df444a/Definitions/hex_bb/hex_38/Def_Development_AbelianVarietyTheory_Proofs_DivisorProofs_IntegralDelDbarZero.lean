-- Prove2me | Definitions.hex_bb.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelDbarZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelDbarZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:59:49.705493+00:00
-- url     : https://prove2.me/theorems/bb3838fc-745e-58be-844e-d4419b81a5c6
-- title:
--   Integral Del Dbar Zero
-- statement:
--   Definitions and structural lemmas for Integral Del Dbar Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDelDbarZero.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_e3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteSmoothPartitionUnityHolAtlasStatement
import Definitions.hex_8a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasIntegralFinSumCompactStatement
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelChartSupportedMulFormEqZeroStatement
import Definitions.hex_ef.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasDelFinsetSumStatement
import Definitions.hex_ef.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
namespace GlobalTheory.CxFormStokesBoth
open Set
section
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
end
end GlobalTheory.CxFormStokesBoth


