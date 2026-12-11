-- Prove2me | solution 1 for GlobalTheory.CubeSeries.linSub_eq_blin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:55:45.852201+00:00
-- url     : https://prove2.me/submissions/caefd701-448c-48f8-bf37-20e6d1c3da65

import Mathlib
import Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CubeRatio
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalLogEqSumOfMultiplicativeParam
import Definitions.hex_8c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPderivOfBlinKill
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
open GlobalTheory GlobalTheory.CubeSeries
open MvPowerSeries GlobalTheory.RayHoriz.CubeNorm
variable {S : Type} [CommRing S] {ρ : Type} [Finite ρ]
variable {K K' K'' : Type} [Fintype K'] [Fintype K'']
theorem solution [Finite K] [DecidableEq K'] (a : K → Finset K') (F : MvPowerSeries (K × ρ) S) :
    linSub a F = blin (fun k i => if i ∈ a k then 1 else 0) F := by 
  unfold linSub blin blinV
  congr 1
  funext p
  simp [ite_smul, Finset.sum_ite_mem]

