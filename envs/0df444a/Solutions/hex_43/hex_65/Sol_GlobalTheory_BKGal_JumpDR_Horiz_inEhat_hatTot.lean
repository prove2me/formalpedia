-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpDR.Horiz.inEhat_hatTot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:20:28.379702+00:00
-- url     : https://prove2.me/submissions/a7ad8976-2dfa-4b3e-9ca7-770b903dcc5a

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_99.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinXiExtMemRigidTensorIff
import Definitions.hex_1b.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinSectionTrivialisesInvertPrimeTensor
import Definitions.hex_37.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EzpowMulEzpowNeg
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_83.hex_60.Thm_GlobalTheory_BK_A_le_R
import Theorems.hex_1c.hex_0a.Thm_GlobalTheory_BK_Ezpow_add
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_e9.hex_28.Thm_GlobalTheory_BK_hat_E_pow_mul
import Theorems.hex_e3.hex_34.Thm_GlobalTheory_BK_hat_coe_Rpi
import Theorems.hex_c3.hex_0b.Thm_GlobalTheory_BK_invL_le
import Theorems.hex_94.hex_60.Thm_GlobalTheory_BK_mem_away
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
import Theorems.hex_e9.hex_91.Thm_GlobalTheory_BK_mem_vecs
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.BKGal.JumpDR.Horiz
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem Rpi_le_RpiE : Rpi O K l e ≤ RpiE O K l e := by
  unfold RpiE
  exact le_away _ _
end GlobalTheory.BKGal.JumpDR.Horiz
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
private theorem invL_A_le_Rpi' : invL l (A O K) ≤ Rpi O K l e := by
  have he : (0 : ℝ) < 1 / (e : ℝ) :=
    one_div_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne e))
  unfold Rpi
  exact invL_le l (A_le_R l he)
end GlobalTheory.BKGal.JumpDR.Horiz
namespace GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end GlobalTheory.BKGal.JumpDR.Horiz
end
end

set_option autoImplicit false
noncomputable section
open PowerSeries Matrix GlobalTheory.BK GlobalTheory.BKGal.JumpDR
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpDR GlobalTheory.BKGal.JumpDR.Horiz
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.BKGal.JumpDR.Horiz
theorem _root_.solution (P : PhiMod O K l e a ι) {i : ℤ} {y : Vec K a ι}
    (hy : Ezpow K l e (-i) • y ∈ P.Mext (invL l (A O K))) : InEhat O K l e i (P.hatTot y) := by
  have hz : ∀ τ j, Ezpow K l e (-i) * y τ j ∈ Rpi O K l e :=
    fun τ j => invL_A_le_Rpi' (mem_vecs.1 (mem_tot.1 hy τ) j)
  have hN : 0 ≤ i + ((-i).toNat : ℤ) := by
    have := Int.self_le_toNat (-i)
    omega
  refine ⟨(-i).toNat, hN, fun τ j => ?_⟩
  have hm : (((i + ((-i).toNat : ℤ)).toNat : ℕ) : ℤ) = i + ((-i).toNat : ℤ) := Int.toNat_of_nonneg hN
  have key : E K l e ^ (i + ((-i).toNat : ℤ)).toNat * (Ezpow K l e (-i) * y τ j) =
      E K l e ^ (-i).toNat * y τ j := by
    rw [← mul_assoc, ← Ezpow_natCast (K := K) l e, ← Ezpow_add (K := K) l e,
      ← Ezpow_natCast (K := K) l e (-i).toNat]
    congr 2
    omega
  have hyE : y τ j ∈ RpiE O K l e := by
    unfold RpiE
    refine mem_away.2 ⟨(-i).toNat, ?_⟩
    rw [coe_EIn, ← key]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (E_mem l e _) _) (hz τ j)
  refine ⟨toHat O K l e ⟨_, hz τ j⟩, ?_⟩
  have e1 : algebraMap (Ahat O K l e) (AhatE O K l e) (toHat O K l e ⟨_, hz τ j⟩) =
      hat O l e (Ezpow K l e (-i) * y τ j) := (hat_coe_Rpi (l := l) (e := e) ⟨_, hz τ j⟩).symm
  have e2 := hat_E_pow_mul (O := O) l e (i + ((-i).toNat : ℤ)).toNat (Rpi_le_RpiE (hz τ j))
  have e3 := hat_E_pow_mul (O := O) l e (-i).toNat hyE
  rw [map_mul, e1, ← e2, key, e3]
  rfl
end GlobalTheory.BKGal.JumpDR.Horiz
