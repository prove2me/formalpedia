-- Prove2me | Definitions.hex_05.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinear
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonGaugeBiadditiveOfLogSumActionLinear
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:22:53.339133+00:00
-- url     : https://prove2.me/theorems/05aedbf2-97c5-5552-ac70-51db35e5fc82
-- title:
--   Canon Gauge Biadditive Of Log Sum Action Linear
-- statement:
--   Definitions and structural lemmas for Canon Gauge Biadditive Of Log Sum Action Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonGaugeBiadditiveOfLogSumActionLinear.lean

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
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
namespace GlobalTheory.IsoTriv.GaugeBiadd
open MvPowerSeries
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.LawLog
open ReciprocityTheory.ChartRestriction.G.TB (dAct)
section
variable {C : Type} [Field C] {d : ℕ} {σ : Type}
def famPt {n : ℕ} (x : Fin n → Fin d → MvPowerSeries σ C) : Fin n × Fin d → MvPowerSeries σ C :=
  fun q => x q.1 q.2
end
end GlobalTheory.IsoTriv.GaugeBiadd


