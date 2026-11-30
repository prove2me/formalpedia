-- Prove2me | solution 1 for GlobalTheory.BK.l_pow_smul_zeta_phi_mem_MM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:16:23.427307+00:00
-- url     : https://prove2.me/submissions/3ca8d0ef-d9f2-47b7-b329-553472d4d0c4

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
import Theorems.hex_bd.hex_f5.Thm_GlobalTheory_BK_Descent_exists_mem_uPow_of_inertia
import Theorems.hex_64.hex_ed.Thm_GlobalTheory_BK_mul_le_pow_of_two_le_base
import Theorems.hex_0f.hex_5f.Thm_GlobalTheory_BK_C_smul_vec
import Theorems.hex_a3.hex_01.Thm_GlobalTheory_BK_PhiMod_mem_MM_of_l_approx
import Theorems.hex_7c.hex_de.Thm_GlobalTheory_BK_PhiMod_lphi_pow_eq_smul_phi_pow
import Theorems.hex_c6.hex_01.Thm_GlobalTheory_BK_PhiMod_phi_pow_X_pow_smul_eq
import Theorems.hex_a0.hex_61.Thm_GlobalTheory_BK_PhiMod_l_pow_smul_phi_pow_mem_MM
import Theorems.hex_1c.hex_27.Thm_GlobalTheory_BK_PhiMod_exists_phi_eq_X_pow_smul_of_mem_uPow
import Theorems.hex_62.hex_87.Thm_GlobalTheory_BK_A_le_S
import Theorems.hex_fc.hex_aa.Thm_GlobalTheory_BK_BKDat_conn_mem_MM
import Theorems.hex_0e.hex_39.Thm_GlobalTheory_BK_Descent_act_conn
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_36.hex_e9.Thm_GlobalTheory_BK_PhiMod_conn_mem_uPow
import Theorems.hex_06.hex_d3.Thm_GlobalTheory_BK_PhiMod_ext_mono
import Theorems.hex_2c.hex_05.Thm_GlobalTheory_BK_PhiMod_l_pow_smul_mem_MM
import Theorems.hex_b7.hex_95.Thm_GlobalTheory_BK_PhiMod_phi_mem_L
import Theorems.hex_29.hex_fc.Thm_GlobalTheory_BK_PhiMod_pow_smul_phi_mem_MM
import Theorems.hex_0b.hex_ea.Thm_GlobalTheory_BK_PhiMod_smul_mem_MM
import Theorems.hex_29.hex_b5.Thm_GlobalTheory_BK_PhiMod_zeta_add_sum_mem
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_f4.hex_21.Thm_GlobalTheory_BK_norm_factorial_le
import Theorems.hex_5f.hex_2c.Thm_GlobalTheory_BK_uPow_anti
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
namespace GlobalTheory.BK
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
    [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a] (η H : ℕ)
    (D : BKDat O K l e a ι η H), ∀ r : ℕ, 1 ≤ r → (∀ τ, ∀ c ∈ D.desc.chars τ, frobPeriod l c ≤ r) →
    (r + 2) * η < l + 1 → l ≠ 2 → ∀ m ∈ D.Minv, (l : K) ^ (η * (r + 1)) • D.zeta (D.phi m) ∈ D.MM := by
  intro O K _ _ _ _ _ _ l e a ι _ _ _ _ _ _ _ η H D r hr1 hr hηl _ m hm
  have hl := (Fact.out : l.Prime).two_le
  have hηle : η ≤ l := by nlinarith
  have hη : ∀ v ∈ D.MM, (l : K) ^ η • D.phi v ∈ D.MM :=
    PhiMod.pow_smul_phi_mem_MM O K l e a ι D.toPhiMod η D.upper
  set w := D.conn (D.phi m) with hwdef
  have hwMM : w ∈ D.MM := D.conn_mem_MM (D.ext_mono (A_le_S l e) (D.phi_mem_L hm.1))
  have hw1 : w ∈ uPow K a ι 1 := D.conn_mem_uPow _
  have hinv : ∀ ζ, D.desc.act (TameGal.inertia ζ) w = w := fun ζ => by
    rw [hwdef, Descent.act_conn, Descent.act_phi, hm.2]
  obtain ⟨s, hse, hes, hws⟩ := D.desc.exists_mem_uPow_of_inertia r hr hw1 hinv
  obtain ⟨x, hx, hφw⟩ := D.exists_phi_eq_X_pow_smul_of_mem_uPow hη hse hwMM hws
  have hterm : ∀ n, (D.lphi ^ (n + 1)) w =
      (l : K) ^ (n + 1) • (X : K⟦X⟧) ^ (s * l ^ (n + 1)) • (D.phi ^ n) x := by
    intro n
    rw [PhiMod.lphi_pow_eq_smul_phi_pow, pow_succ D.phi n, Module.End.mul_apply, hφw,
      PhiMod.phi_pow_X_pow_smul_eq]
    congr 3
    ring
  have hy : ∀ n, (l : K) ^ ((n + 1) * η) • (D.phi ^ n) x ∈ D.MM := fun n => by
    have := D.l_pow_smul_phi_pow_mem_MM hη n hx
    rw [map_smul, smul_smul, ← pow_add] at this
    rwa [show (n + 1) * η = n * η + η by ring]
  have hcancel : ∀ (T z : Vec K a ι) (A B t : ℕ), z ∈ D.MM → B + t ≤ A →
      (l : K) ^ B • T = (l : K) ^ A • z → ∃ g ∈ D.MM, T = (l : K) ^ t • g := by
    intro T z A B t hz hBA h
    refine ⟨(l : K) ^ (A - B - t) • z, D.l_pow_smul_mem_MM _ hz, ?_⟩
    apply smul_right_injective _ (pow_ne_zero B (l_ne_zero (K := K) l))
    simp only
    rw [h, smul_smul, smul_smul, ← pow_add, ← pow_add]
    congr 2
    omega
  have hT : ∀ n, ∃ g ∈ D.MM, (l : K) ^ (η * (r + 1)) • (D.lphi ^ (n + 1)) w = (l : K) ^ (n - r) • g := by
    intro n
    rw [hterm]
    by_cases hn : n ≤ r
    · refine hcancel _ ((X : K⟦X⟧) ^ (s * l ^ (n + 1)) • ((l : K) ^ ((n + 1) * η) • (D.phi ^ n) x))
        (η * (r + 1) + (n + 1)) ((n + 1) * η) (n - r) (D.smul_mem_MM (pow_mem HasU.X_mem _) (hy n)) ?_ ?_
      · have : n - r = 0 := by omega
        rw [this]
        nlinarith
      · rw [smul_comm ((X : K⟦X⟧) ^ _) ((l : K) ^ _), smul_smul, smul_smul, smul_smul, ← pow_add,
          ← pow_add, ← pow_add]
        congr 2
        ring
    · push_neg at hn
      obtain ⟨t, rfl⟩ : ∃ t, n = r + t := ⟨n - r, by omega⟩
      have hle : e * l ^ (t + 1) ≤ s * l ^ (r + t + 1) :=
        calc e * l ^ (t + 1) ≤ s * l ^ r * l ^ (t + 1) := Nat.mul_le_mul_right _ hes
          _ = s * l ^ (r + t + 1) := by ring
      have hl0 : (l : K) ≠ 0 := l_ne_zero l
      have hμ : monomial (e * l ^ (t + 1)) (((l : K) ^ (l ^ t))⁻¹) ∈ S O K e := by
        refine monomial_mem_S ?_
        rw [wS, Nat.mul_div_cancel_left _ (NeZero.pos e), norm_inv, norm_pow,
          inv_mul_le_one₀ (pow_pos (norm_pos_iff.2 hl0) _)]
        refine (norm_factorial_le l _).trans ?_
        rw [show l ^ (t + 1) / l = l ^ t by rw [pow_succ, Nat.mul_div_cancel _ (by omega)]]
      have hX : (X : K⟦X⟧) ^ (s * l ^ (r + t + 1)) = C ((l : K) ^ (l ^ t)) *
          (X ^ (s * l ^ (r + t + 1) - e * l ^ (t + 1)) * monomial (e * l ^ (t + 1)) ((l : K) ^ (l ^ t))⁻¹) := by
        have hc : C ((l : K) ^ (l ^ t)) * C (((l : K) ^ (l ^ t))⁻¹) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hl0), map_one]
        rw [monomial_eq_C_mul_X_pow]
        calc (X : K⟦X⟧) ^ (s * l ^ (r + t + 1)) =
            X ^ (s * l ^ (r + t + 1) - e * l ^ (t + 1)) * X ^ (e * l ^ (t + 1)) := by
              rw [← pow_add, Nat.sub_add_cancel hle]
          _ = _ := by linear_combination (X ^ (s * l ^ (r + t + 1) - e * l ^ (t + 1)) * (X : K⟦X⟧) ^ (e * l ^ (t + 1))) * hc.symm
      refine hcancel _ ((X ^ (s * l ^ (r + t + 1) - e * l ^ (t + 1)) *
          monomial (e * l ^ (t + 1)) ((l : K) ^ (l ^ t))⁻¹) • ((l : K) ^ ((r + t + 1) * η) • (D.phi ^ (r + t)) x))
        (η * (r + 1) + (r + t + 1) + l ^ t) ((r + t + 1) * η) (r + t - r)
        (D.smul_mem_MM (mul_mem (pow_mem HasU.X_mem _) hμ) (hy _)) ?_ ?_
      · have h1 := mul_le_pow_of_two_le_base hl t
        have h2 : t * η ≤ t * l := Nat.mul_le_mul_left t hηle
        rw [Nat.add_sub_cancel_left]
        nlinarith
      · rw [show r + t + 1 = r + t + 1 from rfl, hX, mul_smul, C_smul_vec,
          smul_comm (_ : K⟦X⟧) ((l : K) ^ ((r + t + 1) * η))]
        simp only [smul_smul, ← pow_add]
        congr 2
        ring
  choose g hg hgeq using hT
  apply D.mem_MM_of_l_approx
  intro k
  refine ⟨-∑ n ∈ Finset.range (k + r), (l : K) ^ (n - r) • g n,
    neg_mem (Submodule.sum_mem _ fun n _ => D.l_pow_smul_mem_MM _ (hg n)), fun mm => ?_⟩
  refine ⟨-∑ n ∈ Finset.Ico (k + r) (k + r + mm), (l : K) ^ (n - r - k) • g n,
    neg_mem (Submodule.sum_mem _ fun n _ => D.l_pow_smul_mem_MM _ (hg n)), ?_⟩
  have hsplit : (l : K) ^ k • (-∑ n ∈ Finset.Ico (k + r) (k + r + mm), (l : K) ^ (n - r - k) • g n) =
      -∑ n ∈ Finset.Ico (k + r) (k + r + mm), (l : K) ^ (n - r) • g n := by
    rw [smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [smul_smul, ← pow_add]
    have := (Finset.mem_Ico.1 hn).1
    congr 2
    omega
  rw [hsplit, ← neg_add, Finset.sum_range_add_sum_Ico _ (by omega : k + r ≤ k + r + mm), sub_neg_eq_add]
  have hsum : ∑ n ∈ Finset.range (k + r + mm), (l : K) ^ (n - r) • g n =
      (l : K) ^ (η * (r + 1)) • ∑ n ∈ Finset.range (k + r + mm), (D.lphi ^ (n + 1)) w := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun n _ => (hgeq n).symm
  rw [hsum, ← smul_add]
  have h := (uPow K a ι _).smul_mem (C ((l : K) ^ (η * (r + 1)))) (D.zeta_add_sum_mem (D.phi m) (k + r + mm))
  rw [C_smul_vec] at h
  exact uPow_anti (by omega) h
end GlobalTheory.BK
