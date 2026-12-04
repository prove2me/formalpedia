-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.exists_extFrob_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:43:54.154024+00:00
-- url     : https://prove2.me/submissions/6abbcee6-6ba8-4918-8a9d-b2987cbaebb3

import Mathlib
import Definitions.hex_3b.hex_e0.Def_GroundTheory_PAdicHodge_ExtRobbaDMApprox
import Definitions.hex_b2.hex_c9.Def_GroundTheory_PAdicHodge_ExtRobbaUnits
import Definitions.hex_ec.hex_c7.Def_GroundTheory_PAdicHodge_ExtRobbaNewton
import Definitions.hex_01.hex_df.Def_GroundTheory_PAdicHodge_ExistsWeightLeOfConvergesAt
import Theorems.hex_a9.hex_8a.Thm_GroundTheory_PAdicHodge_TeichLift_convAll_zero
import Theorems.hex_b1.hex_e5.Thm_GroundTheory_PAdicHodge_TeichLift_convAll_sum
import Theorems.hex_c3.hex_7f.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_add
import Theorems.hex_40.hex_d7.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_sub
import Theorems.hex_7e.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_congr
import Theorems.hex_61.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ofAll
import Theorems.hex_b5.hex_2f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_tendsto_of_gaussNorm
import Theorems.hex_a3.hex_d1.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_step
import Theorems.hex_b8.hex_15.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_extFrob
import Theorems.hex_11.hex_d0.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_halvedRad_anti
import Theorems.hex_4d.hex_9d.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_exists_halvedRad_le
import Theorems.hex_6b.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_sum_range_sub_le
import Theorems.hex_4e.hex_c7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_extFrob_sub_ofAll
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_fd.hex_2b.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_sub
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_c7.hex_fc.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_gaussNorm_coeffB_toB
import Theorems.hex_81.hex_46.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_two_le_q
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_41.hex_e7.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_res
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_69.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_gaussNorm___pow_96a9e57559ee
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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution [IsAlgClosed L] (ha : 0 < F.a) (c : ℕ) (ρ0 : Set.Ioo (0 : ℝ) 1)
    (y : T.RobbaExt (F.powRadius ρ0)) :
    ∃ x : T.RobbaExt ρ0, F.extFrob ρ0 x -
      T.πExt (F.powRadius ρ0) ^ c * T.res (F.powRadius_le_self ρ0) x = y := by
  have hq := F.two_le_q ha
  have hε : ∀ N : ℕ, (0 : ℝ) < (1 / 2) ^ N := fun N => by positivity
  choose t d R ht hR hd heq hnear hbd using
    fun (z : T.RobbaExt (F.powRadius ρ0)) (N : ℕ) =>
      F.exists_step ha c z (halvedRad (F.powRadius ρ0) N) (hε N)
  obtain ⟨zs, hz0, hzs⟩ : ∃ zs : ℕ → T.RobbaExt (F.powRadius ρ0), zs 0 = y ∧ ∀ N, zs (N + 1) =
      zs N - T.ofAll (d (zs N) N - R (zs N) N) ((hd _ N).sub (hR _ N)) (F.powRadius ρ0) :=
    ⟨fun N => Nat.rec y (fun N zN =>
      zN - T.ofAll (d zN N - R zN N) ((hd zN N).sub (hR zN N)) (F.powRadius ρ0)) N,
      rfl, fun N => rfl⟩

  have hA : ∀ (N : ℕ) (ρ : Set.Ioc (0 : ℝ) (F.powRadius ρ0)),
      ((halvedRad (F.powRadius ρ0) N : Set.Ioc (0 : ℝ) _) : ℝ) ≤ ρ →
      T.extNorm _ ρ (zs (N + 1)) ≤ (1 / 2) ^ N := by
    intro N ρ hρ
    have e : zs (N + 1) = (zs N - T.ofAll (d (zs N) N) (hd _ N) (F.powRadius ρ0)) +
        T.ofAll (R (zs N) N) (hR _ N) (F.powRadius ρ0) := by
      rw [hzs N, ofAll_sub (hd _ N) (hR _ N)]; ring
    rw [e]
    refine (T.extNorm_add_le ρ _ _).trans (max_le (hnear _ N ρ hρ).1 ?_)
    rw [extNorm_ofAll]; exact (hnear _ N ρ hρ).2
  have hB : ∀ (N : ℕ) (ρ : Set.Ioc (0 : ℝ) (F.powRadius ρ0)),
      ((halvedRad (F.powRadius ρ0) N : Set.Ioc (0 : ℝ) _) : ℝ) ≤ ρ →
      gaussNorm (T.coeffB (d (zs (N + 1)) (N + 1))) ρ ≤ (1 / 2) ^ N ∧
        gaussNorm (T.coeffB (R (zs (N + 1)) (N + 1))) ρ ≤ (1 / 2) ^ N := by
    intro N ρ hρ
    have hρ' : ((halvedRad (F.powRadius ρ0) (N + 1) : Set.Ioc (0 : ℝ) _) : ℝ) ≤ ρ :=
      (halvedRad_anti _ (Nat.le_succ N)).trans hρ
    have hhalf : ((1 : ℝ) / 2) ^ (N + 1) ≤ (1 / 2) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
    refine ⟨?_, (hnear _ (N + 1) ρ hρ').2.trans hhalf⟩
    rw [← extNorm_ofAll (hd _ (N + 1))]
    have e : T.ofAll (d (zs (N + 1)) (N + 1)) (hd _ (N + 1)) (F.powRadius ρ0) =
        zs (N + 1) + -(zs (N + 1) - T.ofAll (d (zs (N + 1)) (N + 1)) (hd _ (N + 1))
          (F.powRadius ρ0)) := by ring
    rw [e]
    refine (T.extNorm_add_le ρ _ _).trans (max_le (hA N ρ hρ) ?_)
    rw [extNorm_neg]
    exact (hnear _ (N + 1) ρ hρ').1.trans hhalf

  have hE : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ0 → ∀ δ > 0, ∃ N0 : ℕ, ∀ n, N0 ≤ n →
      gaussNorm (T.coeffB (t (zs n) n)) ρ ≤ δ := by
    intro ρ hρ0 hρρ0 δ hδ
    have hρ1 : ρ < 1 := lt_of_le_of_lt hρρ0 ρ0.2.2
    set σ' := ρ ^ p ^ F.a
    have hσ'0 : 0 < σ' := pow_pos hρ0 _
    have hσ'1 : σ' < 1 := pow_lt_one₀ hρ0.le hρ1 F.q_pos.ne'
    have hσ'τ : σ' ≤ (F.powRadius ρ0 : ℝ) := pow_le_pow_left₀ hρ0.le hρρ0 _
    let σr : Set.Ioc (0 : ℝ) (F.powRadius ρ0) := ⟨σ', hσ'0, hσ'τ⟩
    set A := max (max 2 (fwdConst (p ^ F.a) c σ' * σ' ^ (-(c : ℤ)))) 1
    have hA1 : 1 ≤ A := le_max_right _ _
    obtain ⟨N1, hN1⟩ := exists_halvedRad_le (F.powRadius ρ0) hσ'0
    obtain ⟨N2, hN2⟩ : ∃ N2 : ℕ, A * (1 / 2 : ℝ) ^ N2 ≤ δ ^ p ^ F.a := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul A
      rw [mul_zero] at this
      exact (this.eventually (ge_mem_nhds (pow_pos hδ _))).exists
    refine ⟨max N1 N2 + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm1 : ((halvedRad (F.powRadius ρ0) m : Set.Ioc (0 : ℝ) _) : ℝ) ≤ σ' :=
      (halvedRad_anti _ (show N1 ≤ m by omega)).trans hN1
    obtain ⟨hdm, hRm⟩ := hB m σr hm1
    have hhalf : ((1 : ℝ) / 2) ^ m ≤ (1 / 2) ^ N2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (show N2 ≤ m by omega)
    set tn := t (zs (m + 1)) (m + 1)
    set dn := d (zs (m + 1)) (m + 1)
    set Rn := R (zs (m + 1)) (m + 1)
    have htn : gaussNorm (T.coeffB tn) σ' ≤ A * (1 / 2) ^ m :=
      (hbd _ (m + 1) σ' hσ'0 hσ'1).trans (mul_le_mul (le_max_left _ _) hdm
        (gaussNorm_nonneg hσ'0) (zero_le_one.trans hA1))
    have hkey : F.toB tn = algebraMap Γ T.B T.π ^ c * tn + (dn - Rn) := by
      rw [← heq]; ring
    have htc := ht (zs (m + 1)) (m + 1) σ' hσ'0 hσ'1
    obtain ⟨hp1, hp2⟩ := gaussNorm_π_pow (T := T) c hσ'0
    obtain ⟨hm1c, hm1n⟩ := T.convergesAt_coeffB_mul hσ'0 hσ'1 hp1 htc
    have hdc := hd (zs (m + 1)) (m + 1) σ' hσ'0 hσ'1
    have hRc := hR (zs (m + 1)) (m + 1) σ' hσ'0 hσ'1
    obtain ⟨hsc, hsn⟩ := T.convergesAt_coeffB_add hσ'0 hσ'1 hdc
      (T.convergesAt_coeffB_neg hσ'0 hσ'1 hRc).1
    rw [(T.convergesAt_coeffB_neg hσ'0 hσ'1 hRc).2, ← sub_eq_add_neg] at hsn
    rw [← sub_eq_add_neg] at hsc
    have hphi : gaussNorm (T.coeffB (F.toB tn)) σ' ≤ A * (1 / 2) ^ m := by
      rw [hkey]
      refine (T.convergesAt_coeffB_add hσ'0 hσ'1 hm1c hsc).2.trans (max_le ?_ ?_)
      · rw [hm1n, hp2]
        exact (mul_le_of_le_one_left (gaussNorm_nonneg hσ'0)
          (pow_le_one₀ hσ'0.le hσ'1.le)).trans htn
      · exact hsn.trans (max_le (hdm.trans (le_mul_of_one_le_left (by positivity) hA1))
          (hRm.trans (le_mul_of_one_le_left (by positivity) hA1)))
    rw [F.gaussNorm_coeffB_toB hρ0 hρ1 (ht _ (m + 1) ρ hρ0 hρ1)] at hphi
    have := hphi.trans ((mul_le_mul_of_nonneg_left hhalf (zero_le_one.trans hA1)).trans hN2)
    exact (pow_le_pow_iff_left₀ (gaussNorm_nonneg hρ0) hδ.le F.q_pos.ne').1 this

  have hxs : ∀ N, T.ConvAll (∑ n ∈ Finset.range N, t (zs n) n) := fun N =>
    convAll_sum _ _ fun n _ => ht (zs n) n
  obtain ⟨x, hx⟩ := exists_tendsto_of_gaussNorm (T := T) (σ := ρ0)
    (fun N => ⟨∑ n ∈ Finset.range N, t (zs n) n, hxs N ρ0 ρ0.2.1 ρ0.2.2⟩) fun ρ ε hε => by
      obtain ⟨N0, hN0⟩ := hE ρ ρ.2.1 ρ.2.2 (ε / 2) (half_pos hε)
      refine ⟨N0, fun m hm n hn => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
      exact gaussNorm_sum_range_sub_le (fun k => t (zs k) k) ρ.2.1 (rad_lt_one ρ0 ρ)
        (fun k => ht (zs k) k ρ ρ.2.1 (rad_lt_one ρ0 ρ)) (half_pos hε).le hN0 m n hm hn
  refine ⟨x, ?_⟩

  have hH : ∀ N, F.extFrob ρ0 (T.ofAll _ (hxs N) ρ0) - T.πExt (F.powRadius ρ0) ^ c *
      T.res (F.powRadius_le_self ρ0) (T.ofAll _ (hxs N) ρ0) = y - zs N := by
    intro N
    induction N with
    | zero =>
      rw [hz0, sub_self, ofAll_congr (hxs 0) convAll_zero (by simp)]
      rw [F.extFrob_sub_ofAll, ofAll_congr _ convAll_zero (by simp)]
      simp only [ofAll]
      exact Completion.coe_zero
    | succ N ih =>
      rw [ofAll_congr (hxs (N + 1)) ((hxs N).add (ht (zs N) N)) (Finset.sum_range_succ _ _),
        ofAll_add (hxs N) (ht (zs N) N), map_add, map_add, mul_add, add_sub_add_comm, ih,
        F.extFrob_sub_ofAll,
        ofAll_congr _ ((hd _ N).sub (hR _ N)) (heq _ N), hzs N]
      ring

  set E : T.RobbaExt ρ0 → T.RobbaExt (F.powRadius ρ0) := fun w =>
    F.extFrob ρ0 w - T.πExt (F.powRadius ρ0) ^ c * T.res (F.powRadius_le_self ρ0) w
  have hEc : Continuous E :=
    (F.continuous_extFrob ρ0).sub (continuous_const.mul (T.continuous_res _))
  have hlim : Tendsto (fun N => E (T.ofAll _ (hxs N) ρ0)) atTop (𝓝 (E x)) :=
    (hEc.tendsto x).comp hx
  have hzero : ∀ ρ : Set.Ioc (0 : ℝ) (F.powRadius ρ0), T.extNorm _ ρ (E x - y) = 0 := by
    intro ρ
    have h1 : Tendsto (fun N => T.extNorm _ ρ (E (T.ofAll _ (hxs N) ρ0) - y)) atTop
        (𝓝 (T.extNorm _ ρ (E x - y))) :=
      ((T.continuous_extNorm ρ).tendsto _).comp (hlim.sub_const y)
    have h2 : Tendsto (fun N => T.extNorm _ ρ (E (T.ofAll _ (hxs N) ρ0) - y)) atTop (𝓝 0) := by
      obtain ⟨N1, hN1⟩ := exists_halvedRad_le (F.powRadius ρ0) ρ.2.1
      have hle : ∀ N, N1 ≤ N → T.extNorm _ ρ (E (T.ofAll _ (hxs (N + 1)) ρ0) - y) ≤
          (1 / 2) ^ N := fun N hN => by
        change T.extNorm _ ρ ((F.extFrob ρ0 (T.ofAll _ (hxs (N + 1)) ρ0) -
          T.πExt (F.powRadius ρ0) ^ c * T.res (F.powRadius_le_self ρ0)
            (T.ofAll _ (hxs (N + 1)) ρ0)) - y) ≤ _
        rw [hH, sub_sub_cancel_left, extNorm_neg]
        exact hA N ρ ((halvedRad_anti _ hN).trans hN1)
      rw [← tendsto_add_atTop_iff_nat 1]
      refine squeeze_zero' (Eventually.of_forall fun N => T.extNorm_nonneg ρ _)
        (eventually_atTop.2 ⟨N1, hle⟩) ?_
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact tendsto_nhds_unique h1 h2
  exact sub_eq_zero.1 (T.eq_zero_of_forall_extNorm_eq_zero hzero)
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
