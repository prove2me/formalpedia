-- Prove2me | solution 1 for MinimaxAltRegret.Main.disk_epoch_expected_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:32:19.098802+00:00
-- url     : https://prove2.me/submissions/2bae8731-7678-4312-ac0c-b9fcc7cc7874

import Mathlib
import Definitions.hex_56.hex_3d.Def_MinimaxAltRegret_Main_DiskConstruction
import Theorems.hex_08.hex_85.Thm_MinimaxAltRegret_Main_disk_epoch_structure

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main.CostG

open MinimaxAltRegret.Main

/-- Expectation of a product functional under a product Bernoulli weight. -/
lemma prod_expect {T : ℕ} (π : Fin T → ℝ) (f : Fin T → Bool → ℝ) :
    ∑ b : Fin T → Bool, (∏ t, (if b t then π t else 1 - π t)) * ∏ t, f t (b t) =
      ∏ t, (π t * f t true + (1 - π t) * f t false) := by
  have : ∀ t, π t * f t true + (1 - π t) * f t false =
      ∑ β : Bool, (if β then π t else 1 - π t) * f t β := by
    intro t; simp
  simp_rw [this, Fintype.prod_sum, ← Finset.prod_mul_distrib]

lemma inner_dir (φ ψ : ℝ) : inner ℝ (diskDir φ) (diskDir ψ) = Real.cos (ψ - φ) := by
  simp [diskDir, PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]

def ind (β : Bool) : ℝ := if β then 1 else 0

end MinimaxAltRegret.Main.CostG

open MinimaxAltRegret.Main MinimaxAltRegret.Main.CostG in
theorem solution (T J : ℕ) (hJ : diskStart J ≤ T) (k : ℕ) (hk : k < J) :
    ∑ b : Fin T → Bool, diskWeight J T b *
        diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) (k+1))) =
      (diskLen k : ℝ) * diskDelta k * ((1 - diskProb k) - (1 - diskProb k) ^ (diskLen k)) := by
  obtain ⟨hS1, hS2, hS3⟩ := disk_epoch_structure
  set s := diskStart k with hs
  set n := diskLen k with hn
  set p := diskProb k with hp
  set δ := diskDelta k with hδ
  have hδpos : 0 < δ := by rw [hδ]; unfold diskDelta diskScale; positivity
  have hδle : δ ≤ 1/8 := by
    rw [hδ]; unfold diskDelta diskScale
    have : ((1:ℝ)/4096)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  -- epoch k fits in the horizon
  have hmono : diskStart (k+1) ≤ diskStart J := by
    unfold diskStart
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  have hfit : s + n + 1 ≤ T := by rw [hs, hn, ← hS1]; omega
  -- losses of epoch k
  have hloss : ∀ (β : ℕ → Bool) (i : ℕ), i < n → diskLoss J β (s + i) =
      if β (s + i) then diskH2 (diskPhase β k) δ else diskH1 (diskPhase β k) := by
    intro β i hi
    have he : diskEpochOf (s + i) = k := hS2 k i hi.le
    unfold diskLoss
    rw [he, if_pos ⟨hk, by omega⟩]
  have hcosα : Real.cos (diskAngle k) = 1 - δ := by
    unfold diskAngle; rw [Real.cos_arccos (by linarith) (by linarith)]
  -- the window S of epoch k inside Fin T
  let S : Finset (Fin T) := Finset.univ.filter (fun t => s ≤ t.val ∧ t.val < s + n)
  have hSmap : S.map Fin.valEmbedding = Finset.Ico s (s + n) := by
    ext m; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico, S]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  have hreidx : ∀ F : ℕ → ℝ, ∑ i ∈ Finset.range n, F (s + i) = ∑ t ∈ S, F t.val := by
    intro F
    have : ∑ t ∈ S, F t.val = ∑ m ∈ S.map Fin.valEmbedding, F m := by
      rw [Finset.sum_map]; rfl
    rw [this, hSmap, Finset.sum_Ico_eq_sum_range]; simp
  have hcard : S.card = n := by
    have := congrArg Finset.card hSmap
    rw [Finset.card_map, Nat.card_Ico] at this; omega
  have hbits : ∀ (b : Fin T → Bool) (t : Fin T), diskBits T b t.val = b t := by
    intro b t; simp [diskBits, t.isLt]
  have hprobS : ∀ t ∈ S, diskBitProb J t.val = p := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at ht
    obtain ⟨i, hi⟩ : ∃ i, t.val = s + i := ⟨t.val - s, by omega⟩
    have he : diskEpochOf (s + i) = k := hS2 k i (by omega)
    unfold diskBitProb; rw [hi, he, if_pos ⟨hk, by omega⟩]
  -- pathwise cost
  have hpath : ∀ b : Fin T → Bool,
      diskEpochCost J (diskBits T b) k (diskDir (diskPhase (diskBits T b) (k+1))) =
        δ * ((n:ℝ) - ∑ t ∈ S, ind (b t) - (n:ℝ) * ∏ t ∈ S, (1 - ind (b t))) := by
    intro b
    set β := diskBits T b with hβ
    have hph : diskPhase β (k+1) = diskPhase β k + (if diskHit β k then diskAngle k else 0) := by
      unfold diskPhase; rw [Finset.sum_range_succ]
    have hsumS : ∑ t ∈ S, (1:ℝ) = n := by rw [Finset.sum_const, hcard]; simp
    show 2 * ∑ i ∈ Finset.range n, diskLoss J β (s + i) (diskDir (diskPhase β (k+1))) = _
    rw [Finset.sum_congr rfl (fun i hi => by rw [hloss β i (Finset.mem_range.mp hi)]), hph]
    by_cases hhit : diskHit β k
    · rw [if_pos hhit]
      obtain ⟨i0, hi0, hb0⟩ := hhit
      have hprod0 : ∏ t ∈ S, (1 - ind (b t)) = 0 := by
        apply Finset.prod_eq_zero (i := ⟨s + i0, by have := Finset.mem_range.mp hi0; omega⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
          have := Finset.mem_range.mp hi0; omega
        · have hlt : s + i0 < T := by have := Finset.mem_range.mp hi0; omega
          have : b ⟨s + i0, hlt⟩ = true := by
            rw [← hbits b ⟨s + i0, hlt⟩]; exact hb0
          simp [ind, this]
      have hterm : ∀ m : ℕ, (if β m then diskH2 (diskPhase β k) δ
            else diskH1 (diskPhase β k)) (diskDir (diskPhase β k + diskAngle k)) =
          δ / 2 * (1 - ind (β m)) := by
        intro m
        cases hm : β m
        · simp only [Bool.false_eq_true, if_false, ind]
          unfold diskH1; rw [inner_dir, add_sub_cancel_left, hcosα]; ring
        · simp only [if_true, ind]
          unfold diskH2; rw [inner_dir, add_sub_cancel_left, hcosα]
          have : 1 - (1 - (1 - δ)) / δ = 0 := by field_simp; ring
          rw [this]; simp
      simp_rw [hterm]
      rw [hreidx (fun m => δ / 2 * (1 - ind (β m)))]
      simp only [hβ, hbits, hprod0]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsumS]; ring
    · rw [if_neg hhit, add_zero]
      have hfalse : ∀ t ∈ S, b t = false := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at ht
        by_contra hc
        apply hhit
        refine ⟨t.val - s, Finset.mem_range.mpr (by omega), ?_⟩
        have : s + (t.val - s) = t.val := by omega
        rw [this, hβ, hbits]; simpa using hc
      have hterm : ∀ i ∈ Finset.range n, (if β (s + i) then diskH2 (diskPhase β k) δ
            else diskH1 (diskPhase β k)) (diskDir (diskPhase β k)) = 0 := by
        intro i hi
        have hbi : β (s + i) = false := by
          have := hfalse ⟨s + i, by have := Finset.mem_range.mp hi; omega⟩
            (by simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
                have := Finset.mem_range.mp hi; omega)
          rw [hβ, ← this]; exact hbits b ⟨s + i, _⟩
        simp only [hbi, Bool.false_eq_true, if_false]
        unfold diskH1; rw [inner_dir, sub_self, Real.cos_zero]; ring
      rw [Finset.sum_congr rfl hterm]
      have h1 : ∑ t ∈ S, ind (b t) = 0 := Finset.sum_eq_zero (fun t ht => by simp [ind, hfalse t ht])
      have h2 : ∏ t ∈ S, (1 - ind (b t)) = 1 :=
        Finset.prod_eq_one (fun t ht => by simp [ind, hfalse t ht])
      rw [h1, h2]; simp
  -- expectations
  let π : Fin T → ℝ := fun t => diskBitProb J t.val
  have hw : ∀ b, diskWeight J T b = ∏ t, (if b t then π t else 1 - π t) := fun b => rfl
  have hE1 : ∑ b : Fin T → Bool, diskWeight J T b = 1 := by
    have := prod_expect π (fun _ _ => 1)
    simp only [Finset.prod_const_one, mul_one] at this
    rw [Finset.sum_congr rfl (fun b _ => hw b), this]
    exact Finset.prod_eq_one (fun t _ => by ring)
  have hEind : ∀ t0 ∈ S, ∑ b : Fin T → Bool, diskWeight J T b * ind (b t0) = p := by
    intro t0 ht0
    have := prod_expect π (fun t β => if t = t0 then ind β else 1)
    have hl : ∀ b : Fin T → Bool, ∏ t, (if t = t0 then ind (b t) else 1) = ind (b t0) := by
      intro b; rw [Finset.prod_ite_eq']; simp
    simp only [hl] at this
    rw [Finset.sum_congr rfl (fun b _ => by rw [hw b]), this]
    rw [Finset.prod_eq_single t0]
    · simp [ind, π, hprobS t0 ht0]
    · intro t _ ht; simp [ht]
    · simp
  have hEprod : ∑ b : Fin T → Bool, diskWeight J T b * ∏ t ∈ S, (1 - ind (b t)) = (1 - p) ^ n := by
    have := prod_expect π (fun t β => if t ∈ S then 1 - ind β else 1)
    have hl : ∀ b : Fin T → Bool, ∏ t, (if t ∈ S then 1 - ind (b t) else 1) =
        ∏ t ∈ S, (1 - ind (b t)) := by
      intro b; rw [Finset.prod_ite_mem]; simp
    simp only [hl] at this
    rw [Finset.sum_congr rfl (fun b _ => by rw [hw b]), this]
    have : ∀ t, (π t * (if t ∈ S then 1 - ind true else 1) +
        (1 - π t) * (if t ∈ S then 1 - ind false else 1)) = if t ∈ S then 1 - p else 1 := by
      intro t
      by_cases ht : t ∈ S
      · simp [ht, ind, π, hprobS t ht]
      · simp [ht]
    simp_rw [this]
    rw [Finset.prod_ite_mem]; simp [hcard]
  -- combine
  simp_rw [hpath]
  have : ∀ b : Fin T → Bool, diskWeight J T b *
      (δ * ((n:ℝ) - ∑ t ∈ S, ind (b t) - (n:ℝ) * ∏ t ∈ S, (1 - ind (b t)))) =
      δ * ((n:ℝ) * diskWeight J T b - ∑ t ∈ S, diskWeight J T b * ind (b t)
        - (n:ℝ) * (diskWeight J T b * ∏ t ∈ S, (1 - ind (b t)))) := by
    intro b; rw [← Finset.mul_sum]; ring
  simp_rw [this]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hE1,
    Finset.sum_comm, Finset.sum_congr rfl hEind, ← Finset.mul_sum, hEprod]
  rw [Finset.sum_const, hcard]; simp; ring
