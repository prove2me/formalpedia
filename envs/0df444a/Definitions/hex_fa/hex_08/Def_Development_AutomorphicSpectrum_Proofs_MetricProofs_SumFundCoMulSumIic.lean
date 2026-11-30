-- Prove2me | Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:04.952382+00:00
-- url     : https://prove2.me/theorems/fa083d3e-f41b-55b1-811e-7d29ac14cfb2
-- title:
--   Sum Fund Co Mul Sum Iic
-- statement:
--   Definitions and structural lemmas for Sum Fund Co Mul Sum Iic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SumFundCoMulSumIic.lean

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Small.Fund
def fundCo {N : ℕ} (f : Fin N → ℝ) (i : Fin N) : ℝ :=
  f i - if h : (i : ℕ) + 1 < N then f ⟨i + 1, h⟩ else 0
end GlobalTheory.CompanionTheory.Ar.Small.Fund


