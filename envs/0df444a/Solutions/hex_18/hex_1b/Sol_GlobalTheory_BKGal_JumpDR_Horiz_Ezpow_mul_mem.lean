-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.Ezpow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:21:03.277497+00:00
-- url     : https://prove2.me/submissions/8a5f5ab8-98da-4cbb-8cbe-f5efdde48bed

import Mathlib
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Definitions.hex_33.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHorizontalVectorOfBreuilKisinJump
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_BK_Ezpow_add
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_e9.hex_28.Thm_GlobalTheory_BK_hat_E_pow_mul
import Theorems.hex_80.hex_f3.Thm_GlobalTheory_BK_hat_mem_range_iff
import Theorems.hex_70.hex_cf.Thm_GlobalTheory_BK_invE_le_RpiE
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution {j : ℤ} {N : ℕ} (hN : 0 ≤ j + N) {f : K⟦X⟧} (hf : f ∈ invE l e (invL l (A O K)))
    {x : Ahat O K l e} (hx : algebraMap _ (AhatE O K l e) (Ehat O K l e ^ (j + N).toNat * x) =
      algebraMap _ _ (Ehat O K l e ^ N) * hat O l e f) :
    Ezpow K l e (-j) * f ∈ invL l (A O K) := by
  set p := (j + N).toNat
  have h1 : E K l e ^ p * (Ezpow K l e (-j) * f) = E K l e ^ N * f := by
    rw [← mul_assoc, ← Ezpow_natCast, ← Ezpow_natCast, ← Ezpow_add]
    congr 2
    omega
  have hf' : f ∈ RpiE O K l e := invE_le_RpiE l e (invL_A_le_Rpi l e) hf
  obtain ⟨n, hn⟩ := hf
  rw [coe_EIn] at hn
  have h2 : E K l e ^ (n + p) * (Ezpow K l e (-j) * f) ∈ invL l (A O K) := by
    rw [pow_add, mul_assoc, h1, mul_left_comm]
    exact mul_mem (pow_mem (E_mem l e _) N) hn
  have h3 : Ezpow K l e (-j) * f ∈ RpiE O K l e := ⟨n + p, invL_A_le_Rpi l e h2⟩
  refine mem_invL_A_of_E_pow_mul l e _ ((hat_mem_range_iff l e h3).1 ⟨x, ?_⟩) h2
  rw [← hat_E_pow_mul l e N hf', ← h1, hat_E_pow_mul l e p h3, map_mul, map_pow] at hx
  exact ((IsLocalization.Away.algebraMap_isUnit (Ehat O K l e)).pow p).mul_left_cancel hx
end GlobalTheory.BKGal.JumpDR.Horiz
