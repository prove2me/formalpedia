-- Prove2me | solution 1 for GlobalTheory.BK.PhiMod.exists_phi_eq_X_pow_smul_of_mem_uPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:06:23.317135+00:00
-- url     : https://prove2.me/submissions/88163ac0-edf0-4b44-ba05-fdc99a4b3737

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
import Theorems.hex_07.hex_ba.Thm_GlobalTheory_BK_exists_frob_eq_X_pow_mul
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_0b.hex_d7.Thm_GlobalTheory_BK_PhiMod_bas_mem_M
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_BK_PhiMod_eq_sum_phi_bas
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_99.hex_7a.Thm_GlobalTheory_BK_PhiMod_phi_smul_tot
import Theorems.hex_cf.hex_99.Thm_GlobalTheory_BK_PhiMod_smul_tot_mem_ext
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_a5.hex_98.Thm_GlobalTheory_BK_dvd_mulVec
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_74.hex_90.Thm_GlobalTheory_BK_mem_tot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K]
open GlobalTheory.BK.PhiMod
variable (P : PhiMod O K l e a ι)
variable [NeZero e]
namespace GlobalTheory.BK.PhiMod
theorem _root_.solution {η : ℕ}
    (hη : ∀ v ∈ P.MM, (l : K) ^ η • P.phi v ∈ P.MM) {s : ℕ} (hs : s ≤ e) {w : Vec K a ι}
    (hw : w ∈ P.MM) (hws : w ∈ uPow K a ι s) :
    ∃ x, (l : K) ^ η • x ∈ P.MM ∧ P.phi w = (X : K⟦X⟧) ^ (s * l) • x := by
  have hF : ∀ i τ, (P.mxInv τ *ᵥ w τ) i ∈ S O K e := fun i τ => P.mem_extc_iff.1 (mem_tot.1 hw τ) i
  have hd : ∀ i τ, (X : K⟦X⟧) ^ s ∣ (P.mxInv τ *ᵥ w τ) i := fun i τ => dvd_mulVec _ (hws τ) i
  choose G hG hGe using fun i τ => exists_frob_eq_X_pow_mul (l := l) (hF i τ) hs (hd i τ)
  refine ⟨∑ i, (fun τ => G i (τ - 1)) • P.phi (P.phi (bas i)), ?_, ?_⟩
  · rw [Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_comm]
    exact P.smul_tot_mem_ext (fun τ => hG i _)
      (hη _ (P.ext_mono (A_le_S l e) (P.phi_mem_L (P.bas_mem_M i))))
  · conv_lhs => rw [P.eq_sum_phi_bas w]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [phi_smul_tot]
    ext τ j
    simp only [Pi.smul_apply', Pi.smul_apply, frobTot_apply, hGe, smul_eq_mul, mul_assoc]
end GlobalTheory.BK.PhiMod
