-- Prove2me | solution 1 for GlobalTheory.CubeSeries.blin_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T21:35:23.681808+00:00
-- url     : https://prove2.me/submissions/43e6c4ff-0052-434f-993a-ecbaf3ec6d72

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
variable {S : Type} [CommRing S] {ρ : Type}
variable {K K' K'' : Type} [Fintype K'] [Fintype K'']
variable [Finite ρ]
variable [Finite K] (M : K → K' → ℤ) (v : K' → ℤ)
theorem solution (n : ℤ) (F : MvPowerSeries (K × ρ) S) : blin M (n • F) = n • blin M F := by
  unfold blin
  have h := MvPowerSeries.substAlgHom_apply (R := S) (S := S) (hasSubst_blinV M) F
  have h2 := MvPowerSeries.substAlgHom_apply (R := S) (S := S) (hasSubst_blinV M) (n • F)
  rw [← h, ← h2]; exact map_zsmul _ n F
