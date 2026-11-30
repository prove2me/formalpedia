-- Prove2me | solution 1 for ChenWhitt93.JumpDiffusion.downScaled_at_nonjump
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:58:13.210838+00:00
-- url     : https://prove2.me/submissions/4ab10d05-47bb-4ddd-af78-dad644c18c76

import Mathlib
import Definitions.hex_b1.hex_5a.Def_ChenWhitt93_JumpDiffusion_HeavyTraffic

open Filter Topology MeasureTheory

namespace ChenWhitt93.JumpDiffusion

private theorem cycleStart_succ_eq {J : ℕ} (I : Interruptions J) (j : Fin J) (k : ℕ) :
    I.cycleStart j (k + 1) = I.cycleStart j k + (I.up j k + I.down j k) := by
  exact Finset.sum_range_succ _ _

private theorem cycleStart_mono {J : ℕ} (I : Interruptions J) (j : Fin J)
    (h : I.IsValid) : Monotone (I.cycleStart j) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [cycleStart_succ_eq]
  have := h.1 j k
  linarith

private theorem downTime_eq_sum_of_cut {J : ℕ} (I : Interruptions J) (j : Fin J)
    (h : I.IsValid) (t : ℝ) (m : ℕ)
    (hend : I.cycleStart j m ≤ t)
    (hstart : t < I.cycleStart j m + I.up j m) :
    I.downTime j t = ∑ k ∈ Finset.range m, I.down j k := by
  let piece (k : ℕ) := Set.Ico (I.cycleStart j k + I.up j k) (I.cycleStart j (k + 1))
  have hmono := cycleStart_mono I j h
  have hnneg (k : ℕ) : 0 ≤ I.cycleStart j k := by
    simpa [Interruptions.cycleStart] using hmono (Nat.zero_le k)
  have heq : Set.Icc 0 t ∩ {s | I.IsDown j s} = ⋃ k ∈ Finset.range m, piece k := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_range, Interruptions.IsDown]
    constructor
    · rintro ⟨⟨_, hst⟩, k, hlo, hhi⟩
      refine ⟨k, ?_, hlo, hhi⟩
      by_contra! hmk
      rcases eq_or_lt_of_le hmk with rfl | hlt
      · exact (not_le_of_gt hstart) (hlo.trans hst)
      · have hnext := hmono (Nat.succ_le_of_lt hlt)
        have hdown := (h.1 j m).2
        rw [cycleStart_succ_eq] at hnext
        have hup := (h.1 j k).1
        linarith
    · rintro ⟨k, hk, hlo, hhi⟩
      have hlow : 0 ≤ s := by
        have hk0 := hnneg k
        have hkUp := (h.1 j k).1
        change I.cycleStart j k + I.up j k ≤ s at hlo
        linarith
      exact ⟨⟨hlow, (hhi.trans_le ((hmono (Nat.succ_le_of_lt hk)).trans hend)).le⟩, k, hlo, hhi⟩
  have hpair : (↑(Finset.range m) : Set ℕ).PairwiseDisjoint piece := by
    have hdisj (i k : ℕ) (hik : i < k) : Disjoint (piece i) (piece k) := by
      apply Set.disjoint_left.2
      intro s hsi hsk
      have hc := hmono (Nat.succ_le_of_lt hik)
      have hk := (h.1 j k).1
      exact (not_lt_of_ge (show I.cycleStart j (i+1) ≤ s by
        have hlow := hsk.1
        change I.cycleStart j k + I.up j k ≤ s at hlow
        linarith)) hsi.2
    intro i _ k _ hik
    rcases lt_or_gt_of_ne hik with hlt | hlt
    · exact hdisj i k hlt
    · exact (hdisj k i hlt).symm
  unfold Interruptions.downTime
  have hfin : ∀ k ∈ Finset.range m, volume (piece k) ≠ ⊤ := by
    intro k _
    simp [piece, Real.volume_Ico]
  rw [heq, measureReal_biUnion_finset hpair (fun k _ => measurableSet_Ico) hfin]
  apply Finset.sum_congr rfl
  intro k _
  have hd := (h.1 j k).2
  unfold piece
  rw [Real.volume_real_Ico, cycleStart_succ_eq]
  rw [max_eq_left (by linarith : 0 ≤ I.cycleStart j k + (I.up j k + I.down j k) -
    (I.cycleStart j k + I.up j k))]
  ring

private theorem limitTerms_nonneg {J : ℕ} (I : ℕ → Interruptions J)
    (u d : Fin J → ℕ → ℝ) (hI : ∀ n, (I n).IsValid)
    (hconv : ∀ j k, Tendsto (fun n => (I n).up j k / (n : ℝ)) atTop (𝓝 (u j k)) ∧
      Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k))) (j : Fin J) :
    ∀ k, 0 ≤ u j k ∧ 0 ≤ d j k := by
  intro k
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (hconv j k).1
      (fun n => div_nonneg ((hI n).1 j k).1 (Nat.cast_nonneg n)),
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hconv j k).2
      (fun n => div_nonneg ((hI n).1 j k).2 (Real.sqrt_nonneg _))⟩

private theorem limitDown_div_index {J : ℕ} (I : ℕ → Interruptions J)
    (d : Fin J → ℕ → ℝ) (j : Fin J) (k : ℕ)
    (h : Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k))) :
    Tendsto (fun n => (I n).down j k / (n : ℝ)) atTop (𝓝 0) := by
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hinv := tendsto_inv_atTop_zero.comp hsqrt
  have hprod : Tendsto (fun n => ((I n).down j k / Real.sqrt n) * (Real.sqrt n)⁻¹)
      atTop (𝓝 (d j k * 0)) := h.mul hinv
  rw [mul_zero] at hprod
  apply hprod.congr'
  refine Eventually.of_forall fun n => ?_
  change (I n).down j k / Real.sqrt n * (Real.sqrt n)⁻¹ = (I n).down j k / (n : ℝ)
  rw [div_eq_mul_inv, mul_assoc, div_eq_mul_inv]
  congr 1
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- Away from limiting outage epochs, the scaled cumulative down time converges by matching
exactly the finitely many completed outages. -/
theorem downScaled_at_nonjump {J : ℕ} (I : ℕ → Interruptions J)
    (u d : Fin J → ℕ → ℝ) (hI : ∀ n, (I n).IsValid)
    (hconv : ∀ j k, Tendsto (fun n => (I n).up j k / (n : ℝ)) atTop (𝓝 (u j k)) ∧
      Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k)))
    (j : Fin J) (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop)
    (t : ℝ) (ht : 0 < t) (hcut : ∀ m, t ≠ ∑ k ∈ Finset.range (m + 1), u j k) :
    Tendsto (fun n => downScaled (I n) n t j) atTop (𝓝 (downHat u d t j)) := by
  let S (m : ℕ) := ∑ k ∈ Finset.range m, u j k
  have hmon : Monotone S := by
    apply monotone_nat_of_le_succ
    intro k
    change S k ≤ ∑ l ∈ Finset.range (k + 1), u j l
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right ((limitTerms_nonneg I u d hI hconv j k).1)
  obtain ⟨k, hk⟩ := (hsum.eventually_gt_atTop t).exists
  change t < S k at hk
  have hex : ∃ k, t < S k := ⟨k, hk⟩
  let l := Nat.find hex
  have hl : t < S l := Nat.find_spec hex
  have hl0 : l ≠ 0 := by
    intro h
    subst l
    change t < S (Nat.find hex) at hl
    have hzero : Nat.find hex = 0 := h
    rw [hzero] at hl
    simp [S] at hl
    linarith
  let m := l - 1
  have hm1 : m + 1 = l := by dsimp [m]; omega
  have hmt : S m < t := by
    have hle : S m ≤ t := le_of_not_gt (Nat.find_min hex (by omega : m < l))
    rcases m with _ | m
    · simpa [S] using ht
    · exact lt_of_le_of_ne hle (Ne.symm (hcut m))
  have hnext : t < S (m + 1) := by simpa only [hm1] using hl
  have hmSup : countHat u j t = m := by
    have hu : ∀ x : ℕ, S x ≤ t → x ≤ m := by
      intro x hx
      by_contra! hxm
      exact (not_le_of_gt (hnext.trans_le (hmon (by omega : m + 1 ≤ x)))) hx
    unfold countHat
    apply le_antisymm
    · exact csSup_le ⟨m, hmt.le⟩ hu
    · exact le_csSup ⟨m, hu⟩ hmt.le
  have hcycle (i : ℕ) :
      Tendsto (fun n => (I n).cycleStart j i / (n : ℝ)) atTop (𝓝 (S i)) := by
    simp only [Interruptions.cycleStart, Finset.sum_div, add_div, S]
    refine tendsto_finsetSum _ (fun k _ => ?_)
    simpa only [add_zero] using (hconv j k).1.add
      (limitDown_div_index I d j k (hconv j k).2)
  have hbefore := (hcycle m).eventually_lt_const hmt
  have hafter : ∀ᶠ n in atTop, t < (I n).cycleStart j m / (n : ℝ) + (I n).up j m / (n : ℝ) := by
    have hlim : Tendsto (fun n => (I n).cycleStart j m / (n : ℝ) + (I n).up j m / (n : ℝ))
        atTop (𝓝 (S (m + 1))) := by
      simpa only [S, Finset.sum_range_succ] using (hcycle m).add (hconv j m).1
    exact hlim.eventually_const_lt hnext
  rw [downHat, hmSup]
  have hsumconv : Tendsto (fun n => ∑ k ∈ Finset.range m, (I n).down j k / Real.sqrt n)
      atTop (𝓝 (∑ k ∈ Finset.range m, d j k)) :=
    tendsto_finsetSum _ (fun k _ => (hconv j k).2)
  apply hsumconv.congr'
  filter_upwards [hbefore, hafter, eventually_gt_atTop (0 : ℕ)] with n h₁ h₂ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [downScaled, downTime_eq_sum_of_cut (I n) j (hI n) _ m, Finset.sum_div]
  · exact ((div_lt_iff₀ hn').mp h₁).le.trans_eq (mul_comm _ _)
  · rw [← add_div] at h₂
    exact (mul_comm _ _).symm.trans_lt ((lt_div_iff₀ hn').mp h₂)

end ChenWhitt93.JumpDiffusion

theorem solution {J : ℕ} (I : ℕ → ChenWhitt93.JumpDiffusion.Interruptions J)
    (u d : Fin J → ℕ → ℝ) (hI : ∀ n, (I n).IsValid)
    (hconv : ∀ j k, Tendsto (fun n => (I n).up j k / (n : ℝ)) atTop (𝓝 (u j k)) ∧
      Tendsto (fun n => (I n).down j k / Real.sqrt n) atTop (𝓝 (d j k)))
    (j : Fin J) (hsum : Tendsto (fun m => ∑ k ∈ Finset.range m, u j k) atTop atTop)
    (t : ℝ) (ht : 0 < t) (hcut : ∀ m, t ≠ ∑ k ∈ Finset.range (m + 1), u j k) :
    Tendsto (fun n => ChenWhitt93.JumpDiffusion.downScaled (I n) n t j) atTop
      (𝓝 (ChenWhitt93.JumpDiffusion.downHat u d t j)) :=
  ChenWhitt93.JumpDiffusion.downScaled_at_nonjump I u d hI hconv j hsum t ht hcut
