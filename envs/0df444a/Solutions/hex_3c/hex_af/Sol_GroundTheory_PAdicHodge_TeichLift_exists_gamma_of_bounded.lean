-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_gamma_of_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:24:01.052111+00:00
-- url     : https://prove2.me/submissions/5f7fac5d-9c38-4c63-a6b5-682d996ad462

import Mathlib
import Definitions.hex_ee.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaUnion
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Theorems.hex_f8.hex_0d.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sub_of_coeff_close
import Theorems.hex_0d.hex_99.Thm_GroundTheory_PAdicHodge_TeichLift_exists_gamma_approx
import Theorems.hex_fa.hex_19.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_zcoeff_le_of_weight
import Theorems.hex_8c.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_convergesAt_of_weight_le
import Theorems.hex_c0.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_approx_bound
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_88.hex_ef.Thm_GroundTheory_PAdicHodge_TeichLift_coe_incl
import Theorems.hex_d1.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_pos_le_one
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_20.hex_18.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_res
import Theorems.hex_b0.hex_ba.Thm_GroundTheory_PAdicHodge_TeichLift_inv_pow_pos_le_one
import Theorems.hex_f3.hex_2d.Thm_GroundTheory_PAdicHodge_TeichLift_mem_Econ
import Theorems.hex_ae.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_norm_coeff_add_sub_le
import Theorems.hex_58.hex_01.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sub
import Theorems.hex_c6.hex_4b.Thm_GroundTheory_PAdicHodge_TeichLift_res_coe
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ1 : Set.Ioo (0 : ℝ) 1}
variable [CompleteSpace L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {z : T.RobbaExt ρ1} {C : ℝ} (hC : 0 ≤ C)
    (hz : ∀ ρ, T.extNorm ρ1 ρ z ≤ C) :
    ∃ (X : Γ) (hX : algebraMap Γ T.B X ∈ T.Econ (halfRad ρ1)),
      T.res (halfRad_le ρ1) z = ((⟨_, hX⟩ : T.Econ (halfRad ρ1)) : T.RobbaExt _) := by
  have hC' : 0 < C + 1 := by linarith
  have hρ1 : 0 < (ρ1 : ℝ) := ρ1.2.1
  let σ : ℕ → Set.Ioc (0 : ℝ) ρ1 := fun j => ⟨(ρ1 : ℝ) / ((j : ℝ) + 2), by positivity,
    div_le_self hρ1.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])⟩
  have hε : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 2) := fun j => by positivity
  have hε1 : ∀ j : ℕ, 1 / ((j : ℝ) + 2) ≤ 1 := fun j => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have happ := fun j => T.exists_gamma_approx hC hz (σ j) (hε j) (hε1 j)
  choose X hX hXw hXa using happ
  set e : ℕ → ℝ → ℝ := fun j ρ =>
    max (1 / ((j : ℝ) + 2)) ((C + 1) * (((ρ1 : ℝ) / ((j : ℝ) + 2)) / ρ)) with hedef
  have he_tend : ∀ {ρ : ℝ}, 0 < ρ → Tendsto (fun j => e j ρ) atTop (𝓝 0) :=
    fun hρ => tendsto_approx_bound (ρ1 := ρ1) (C + 1) hρ
  have he_anti : ∀ {ρ : ℝ}, 0 < ρ → ∀ {j k : ℕ}, j ≤ k → e k ρ ≤ e j ρ := by
    intro ρ hρ j k hjk
    have hjk' : (j : ℝ) + 2 ≤ (k : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hjk 2
    refine max_le_max (one_div_le_one_div_of_le (by positivity) hjk') ?_
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hρ.le) hC'.le
    exact div_le_div_of_nonneg_left hρ1.le (by positivity) hjk'
  have hXconv : ∀ j, ConvergesAt (T.zcoeff (X j)) ρ1 := fun j => by
    have := hX j; rwa [mem_Econ, coeffB_algebraMap] at this
  have hXc : ∀ j (m : ℕ), ‖T.coeff (X j) m‖ ≤ (C + 1) / (ρ1 : ℝ) ^ (m : ℤ) := fun j m => by
    rw [le_div_iff₀ (zpow_pos hρ1 _)]; exact hXw j m
  have hXg : ∀ j, gaussNorm (T.zcoeff (X j)) ρ1 ≤ C + 1 :=
    fun j => T.gaussNorm_zcoeff_le_of_weight hρ1 hC'.le (hXw j)

  have hdconv : ∀ j k, ConvergesAt (T.zcoeff (X k - X j)) ρ1 := fun j k => by
    rw [sub_eq_add_neg]
    exact T.convergesAt_zcoeff_add hρ1 ρ1.2.2 (hXconv k) (T.convergesAt_zcoeff_neg hρ1 ρ1.2.2 (hXconv j))
  have hdC : ∀ j k, gaussNorm (T.zcoeff (X k - X j)) ρ1 ≤ C + 1 := fun j k => by
    rw [sub_eq_add_neg]
    refine (T.gaussNorm_zcoeff_add_le hρ1 ρ1.2.2.le (hXconv k)
      (T.convergesAt_zcoeff_neg hρ1 ρ1.2.2 (hXconv j))).trans (max_le (hXg k) ?_)
    rw [T.gaussNorm_zcoeff_neg hρ1 ρ1.2.2 (hXconv j)]; exact hXg j
  have hdist : ∀ j k, gaussNorm (T.zcoeff (X k - X j)) ρ1 ≤ max (e j ρ1) (e k ρ1) := by
    intro j k
    have h1 := hXa j (topRad ρ1) (σ j).2.2
    have h2 := hXa k (topRad ρ1) (σ k).2.2
    have h3 := T.extNorm_add_le (topRad ρ1)
      (z - ((⟨_, hX j⟩ : T.Econ ρ1) : T.RobbaExt ρ1))
      (-(z - ((⟨_, hX k⟩ : T.Econ ρ1) : T.RobbaExt ρ1)))
    rw [T.extNorm_neg,
      show z - ((⟨_, hX j⟩ : T.Econ ρ1) : T.RobbaExt ρ1) + -(z - ((⟨_, hX k⟩ : T.Econ ρ1) :
        T.RobbaExt ρ1)) = (((⟨_, hX k⟩ : T.Econ ρ1) - ⟨_, hX j⟩ : T.Econ ρ1) : T.RobbaExt ρ1) by
        rw [Completion.coe_sub]; ring, extNorm_coe] at h3
    have e1 : T.coeffB (((⟨_, hX k⟩ : T.Econ ρ1) - ⟨_, hX j⟩ : T.Econ ρ1) : T.B) =
        T.zcoeff (X k - X j) := by
      rw [show (((⟨_, hX k⟩ : T.Econ ρ1) - ⟨_, hX j⟩ : T.Econ ρ1) : T.B) =
        algebraMap Γ T.B (X k - X j) by simp [map_sub], coeffB_algebraMap]
    rw [e1] at h3
    exact h3.trans (max_le_max h1 h2)

  have hcauchy : ∀ m : ℕ, CauchySeq (fun j => T.coeff (X j) m) := by
    intro m
    obtain ⟨ht0, ht1⟩ := coeffHolderExp_pos_le_one (p := p) m
    set t := coeffHolderExp p m
    set B := (C + 1) / (ρ1 : ℝ) ^ (m : ℤ) with hBdef
    have hB : 0 < B := by positivity
    refine cauchySeq_of_le_tendsto_0
      (fun N => B ^ (1 - t) * (min (e N ρ1) (C + 1) / (ρ1 : ℝ) ^ (m : ℤ)) ^ t)
      (fun n k N hn hk => ?_) ?_
    · have hdnk : gaussNorm (T.zcoeff (X k - X n)) ρ1 ≤ min (e N ρ1) (C + 1) :=
        le_min ((hdist n k).trans (max_le (he_anti hρ1 hn) (he_anti hρ1 hk))) (hdC n k)
      have hδ0 : 0 ≤ min (e N ρ1) (C + 1) / (ρ1 : ℝ) ^ (m : ℤ) :=
        div_nonneg ((gaussNorm_nonneg hρ1).trans hdnk) (zpow_pos hρ1 _).le
      have hδB : min (e N ρ1) (C + 1) / (ρ1 : ℝ) ^ (m : ℤ) ≤ B :=
        div_le_div_of_nonneg_right (min_le_right _ _) (zpow_pos hρ1 _).le
      have hx : T.PrefixLe (X n) m B := fun i hi =>
        norm_le_div_of_weight hρ1 ρ1.2.2.le (by exact_mod_cast hi) (hXw n i)
      have hy : T.PrefixLe (X k - X n) m (min (e N ρ1) (C + 1) / (ρ1 : ℝ) ^ (m : ℤ)) :=
        fun i hi => norm_le_div_of_weight hρ1 ρ1.2.2.le (by exact_mod_cast hi)
          ((T.weight_natCast_le (hdconv n k) i).trans hdnk)
      have := T.norm_coeff_add_sub_le m hδ0 hδB hx hy m le_rfl
      rw [add_sub_cancel] at this
      rw [dist_comm, dist_eq_norm]
      exact this
    · have h1 : Tendsto (fun N => min (e N ρ1) (C + 1) / (ρ1 : ℝ) ^ (m : ℤ)) atTop (𝓝 0) := by
        have := ((he_tend hρ1).min (tendsto_const_nhds (x := C + 1))).div_const ((ρ1 : ℝ) ^ (m : ℤ))
        rwa [min_eq_left hC'.le, zero_div] at this
      have h2 := ((Real.continuousAt_rpow_const 0 t (Or.inr ht0.le)).tendsto.comp h1).const_mul
        (B ^ (1 - t))
      rwa [Real.zero_rpow ht0.ne', mul_zero] at h2
  set a : ℕ → L := fun m => limUnder atTop (fun j => T.coeff (X j) m) with hadef
  have hlim : ∀ m, Tendsto (fun j => T.coeff (X j) m) atTop (𝓝 (a m)) :=
    fun m => (hcauchy m).tendsto_limUnder
  have ha : ∀ m : ℕ, ‖a m‖ ≤ (C + 1) / (ρ1 : ℝ) ^ (m : ℤ) := fun m =>
    le_of_tendsto ((continuous_norm.tendsto _).comp (hlim m)) (Eventually.of_forall fun j => hXc j m)
  set Xl := T.ofCoeff a with hXldef
  have hXlc : ∀ m, T.coeff Xl m = a m := fun m => by rw [hXldef, coeff_ofCoeff]
  have hXlw : ∀ m : ℕ, ‖T.coeff Xl m‖ * (ρ1 : ℝ) ^ (m : ℤ) ≤ C + 1 := fun m => by
    rw [hXlc, ← le_div_iff₀ (zpow_pos hρ1 _)]; exact ha m
  have hXlh : algebraMap Γ T.B Xl ∈ T.Econ (halfRad ρ1) := by
    rw [mem_Econ, coeffB_algebraMap]
    exact T.convergesAt_of_weight_le (halfRad ρ1).2.1
      (show (ρ1 : ℝ) / 2 < ρ1 by linarith) hXlw
  refine ⟨Xl, hXlh, ?_⟩
  rw [← sub_eq_zero]
  refine T.eq_zero_of_forall_extNorm_eq_zero fun ρ => le_antisymm ?_ (T.extNorm_nonneg _ _)
  have hρ0 : 0 < (ρ : ℝ) := ρ.2.1
  have hρle : (ρ : ℝ) ≤ ρ1 := ρ.2.2.trans (halfRad_le ρ1)
  have hρhalf : (ρ : ℝ) / ρ1 ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ1]; have := ρ.2.2; change (ρ : ℝ) ≤ (ρ1 : ℝ) / 2 at this; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]

  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)

  obtain ⟨ht0, ht1⟩ := inv_pow_pos_le_one (p := p) N0
  set t := ((p ^ N0 : ℕ) : ℝ)⁻¹
  set B := (C + 1) / (ρ1 : ℝ) ^ (N0 : ℤ) with hBdef
  have hB : 0 < B := by positivity
  set η : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (N0 + 1), ‖T.coeff (X j) i - a i‖ with hηdef
  have hη : Tendsto η atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.range (N0 + 1)) fun i _ =>
      ((continuous_norm.tendsto _).comp ((hlim i).sub_const (a i)))
    simpa [hηdef] using this
  have hlow : Tendsto (fun j => B ^ (1 - t) * (min (η j) B) ^ t) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => min (η j) B) atTop (𝓝 0) := by
      have := hη.min (tendsto_const_nhds (x := B)); rwa [min_eq_left hB.le] at this
    have h2 := ((Real.continuousAt_rpow_const 0 t (Or.inr ht0.le)).tendsto.comp h1).const_mul
      (B ^ (1 - t))
    rwa [Real.zero_rpow ht0.ne', mul_zero] at h2
  have hev : ∀ᶠ j in atTop, e j ρ ≤ ε ∧ (σ j : ℝ) ≤ ρ ∧ B ^ (1 - t) * (min (η j) B) ^ t ≤ ε := by
    refine ((he_tend hρ0).eventually (ge_mem_nhds hε)).and
      (Eventually.and ?_ (hlow.eventually (ge_mem_nhds hε)))
    obtain ⟨J, hJ⟩ := exists_nat_gt ((ρ1 : ℝ) / ρ)
    refine eventually_atTop.2 ⟨J, fun j hj => ?_⟩
    show (ρ1 : ℝ) / ((j : ℝ) + 2) ≤ ρ
    rw [div_le_iff₀ (by positivity)]
    have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj
    rw [div_lt_iff₀ hρ0] at hJ
    nlinarith
  obtain ⟨j, hje, hjσ, hjlow⟩ := hev.exists
  set ρ' : Set.Ioc (0 : ℝ) ρ1 := ⟨ρ, hρ0, hρle⟩

  have hA : T.extNorm (halfRad ρ1) ρ (T.res (halfRad_le ρ1) z -
      T.res (halfRad_le ρ1) ((⟨_, hX j⟩ : T.Econ ρ1) : T.RobbaExt ρ1)) ≤ ε := by
    rw [← map_sub, T.extNorm_res]
    exact (hXa j ρ' hjσ).trans hje

  have hBd : T.extNorm (halfRad ρ1) ρ (T.res (halfRad_le ρ1) ((⟨_, hX j⟩ : T.Econ ρ1) :
      T.RobbaExt ρ1) - ((⟨_, hXlh⟩ : T.Econ (halfRad ρ1)) : T.RobbaExt _)) ≤ ε := by
    rw [res_coe, ← Completion.coe_sub, extNorm_coe]
    have e1 : ((T.incl (halfRad_le ρ1) ⟨_, hX j⟩ - ⟨_, hXlh⟩ : T.Econ (halfRad ρ1)) : T.B) =
        algebraMap Γ T.B (X j - Xl) := by
      change ((T.incl (halfRad_le ρ1) ⟨_, hX j⟩ : T.Econ (halfRad ρ1)) : T.B) - algebraMap Γ T.B Xl = _
      rw [coe_incl, map_sub]
    rw [e1, coeffB_algebraMap]
    refine gaussNorm_le fun n => ?_
    rcases lt_or_ge n 0 with hn | hn
    · rw [T.zcoeff_of_neg _ hn, norm_zero, zero_mul]; exact hε.le
    lift n to ℕ using hn
    rw [zcoeff_natCast]
    rcases le_or_gt N0 n with hn0 | hn0
    ·
      have hp1 : T.PrefixLe (X j) n ((C + 1) / (ρ1 : ℝ) ^ (n : ℤ)) := fun i hi =>
        norm_le_div_of_weight hρ1 ρ1.2.2.le (by exact_mod_cast hi) (hXw j i)
      have hp2 : T.PrefixLe Xl n ((C + 1) / (ρ1 : ℝ) ^ (n : ℤ)) := fun i hi =>
        norm_le_div_of_weight hρ1 ρ1.2.2.le (by exact_mod_cast hi) (hXlw i)
      have h3 := T.prefixLe_sub hp1 hp2 n le_rfl
      calc ‖T.coeff (X j - Xl) n‖ * (ρ : ℝ) ^ (n : ℤ)
          ≤ (C + 1) / (ρ1 : ℝ) ^ (n : ℤ) * (ρ : ℝ) ^ (n : ℤ) :=
            mul_le_mul_of_nonneg_right h3 (zpow_pos hρ0 _).le
        _ = (C + 1) * ((ρ : ℝ) / ρ1) ^ n := by
            rw [zpow_natCast, zpow_natCast, div_pow]; ring
        _ ≤ (C + 1) * (1 / 2) ^ N0 := by
            refine mul_le_mul_of_nonneg_left ?_ hC'.le
            exact (pow_le_pow_left₀ (by positivity) hρhalf n).trans
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn0)
        _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hN0.le hC'.le
        _ = ε := by field_simp
    ·
      have hηB : min (η j) B ≤ B := min_le_right _ _
      have hη0 : 0 ≤ min (η j) B := le_min (Finset.sum_nonneg fun _ _ => norm_nonneg _) hB.le
      have hu : ∀ i ≤ N0, ‖T.coeff (X j) i‖ ≤ B := fun i hi =>
        norm_le_div_of_weight hρ1 ρ1.2.2.le (by exact_mod_cast hi) (hXw j i)
      have hv : ∀ i ≤ N0, ‖T.coeff Xl i‖ ≤ B := fun i hi =>
        norm_le_div_of_weight hρ1 ρ1.2.2.le (by exact_mod_cast hi) (hXlw i)
      have huv : ∀ i ≤ N0, ‖T.coeff (X j) i - T.coeff Xl i‖ ≤ min (η j) B := by
        intro i hi
        refine le_min ?_ ?_
        · rw [hXlc]
          exact Finset.single_le_sum (f := fun i => ‖T.coeff (X j) i - a i‖)
            (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
        · calc ‖T.coeff (X j) i - T.coeff Xl i‖ = ‖T.coeff (X j) i + -T.coeff Xl i‖ := by
                rw [sub_eq_add_neg]
            _ ≤ max ‖T.coeff (X j) i‖ ‖-T.coeff Xl i‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ B := by rw [norm_neg]; exact max_le (hu i hi) (hv i hi)
      have h3 := T.prefixLe_sub_of_coeff_close hη0 hηB hu hv huv n hn0.le
      calc ‖T.coeff (X j - Xl) n‖ * (ρ : ℝ) ^ (n : ℤ)
          ≤ B ^ (1 - ((p ^ N0 : ℕ) : ℝ)⁻¹) * (min (η j) B) ^ ((p ^ N0 : ℕ) : ℝ)⁻¹ * 1 := by
            refine mul_le_mul h3 ?_ (zpow_pos hρ0 _).le
              (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hη0 _))
            rw [zpow_natCast]
            exact pow_le_one₀ hρ0.le (hρle.trans ρ1.2.2.le)
        _ ≤ ε := by rw [mul_one]; exact hjlow
  have hsum := T.extNorm_add_le ρ (T.res (halfRad_le ρ1) z -
    T.res (halfRad_le ρ1) ((⟨_, hX j⟩ : T.Econ ρ1) : T.RobbaExt ρ1))
    (T.res (halfRad_le ρ1) ((⟨_, hX j⟩ : T.Econ ρ1) : T.RobbaExt ρ1) -
      ((⟨_, hXlh⟩ : T.Econ (halfRad ρ1)) : T.RobbaExt _))
  rw [sub_add_sub_cancel] at hsum
  exact hsum.trans (max_le hA hBd)
end GroundTheory.PAdicHodge.TeichLift
