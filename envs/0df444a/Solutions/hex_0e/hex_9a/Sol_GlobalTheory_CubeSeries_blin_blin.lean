-- Prove2me | solution 1 for GlobalTheory.CubeSeries.blin_blin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:56:08.809583+00:00
-- url     : https://prove2.me/submissions/7d2b84c9-0557-434a-aff5-04f5c0ff8a7e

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
theorem solution [Finite K] [Finite K'] (M : K → K' → ℤ) (N : K' → K'' → ℤ) (F : MvPowerSeries (K × ρ) S) :
    blin N (blin M F) = blin (fun k j => ∑ i, M k i * N i j) F := by 
  unfold blin
  rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_blinV M) (hasSubst_blinV N)]
  congr 1
  funext p
  simp only [blinV]
  have hs : ∀ (f : MvPowerSeries (K' × ρ) S → MvPowerSeries (K'' × ρ) S), True := fun _ => trivial
  rw [← MvPowerSeries.substAlgHom_apply (hasSubst_blinV N)]
  simp only [map_sum, map_zsmul, MvPowerSeries.substAlgHom_apply, MvPowerSeries.subst_X (hasSubst_blinV N)]
  simp only [blinV, Finset.smul_sum, smul_smul, Finset.sum_comm (γ := K'')]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_smul, mul_comm]

