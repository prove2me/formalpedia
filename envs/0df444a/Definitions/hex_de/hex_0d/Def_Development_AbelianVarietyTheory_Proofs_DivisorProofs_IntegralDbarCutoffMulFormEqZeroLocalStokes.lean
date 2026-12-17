-- Prove2me | Definitions.hex_de.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarCutoffMulFormEqZeroLocalStokes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:58:21.741169+00:00
-- url     : https://prove2.me/theorems/de0d277a-3f29-5baf-bec1-2bfcbdb773ef
-- title:
--   Integral Dbar Cutoff Mul Form Eq Zero Local Stokes
-- statement:
--   Definitions and structural lemmas for Integral Dbar Cutoff Mul Form Eq Zero Local Stokes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarCutoffMulFormEqZeroLocalStokes.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_a3.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqEuclideanIntegralOfSupportInChartStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralReTopDegreeDensityDbarEqZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexOrder ContDiff
namespace GlobalTheory.CxForm.DbarLocStokes
open GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
end GlobalTheory.CxForm.DbarLocStokes
namespace GlobalTheory.CxForm.DbarLocStokes
open GlobalTheory.CxForm GlobalTheory.CxForm.HolAtlas
end GlobalTheory.CxForm.DbarLocStokes


