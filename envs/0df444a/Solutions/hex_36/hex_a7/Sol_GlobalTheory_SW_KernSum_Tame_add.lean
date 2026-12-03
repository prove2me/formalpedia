-- Prove2me | solution 1 for GlobalTheory.SW.KernSum.Tame.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:12:07.087315+00:00
-- url     : https://prove2.me/submissions/838697bc-f5e6-4da8-8b33-6de1b8456f79

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_86.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_KernInvariantSymmPos
import Definitions.hex_fb.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PolyDerivConstMul
import Theorems.hex_ca.hex_d7.Thm_GlobalTheory_SW_KernSum_Tame_of_le_max

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate Real Topology
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.KernSum
variable {ι : Type} {a : ι → ℝ}
namespace GlobalTheory.SW.KernSum
namespace Tame
theorem _root_.solution (ha : ∀ i, 0 ≤ a i) {x y : ι → ℝ} (hx : Tame a x) (hy : Tame a y) :
    Tame a fun i => x i + y i :=
  hx.of_le_max ha hy zero_le_two fun i => by
    rcases le_total (x i) (y i) with h | h
    · right; linarith
    · left; linarith
end Tame
end GlobalTheory.SW.KernSum
