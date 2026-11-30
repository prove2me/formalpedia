-- Prove2me | solution 1 for MinSumFPT.lemma_24
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:08:51.611934+00:00
-- url     : https://prove2.me/submissions/d2905b91-8456-4890-94b4-4687bf050c4b

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost
import Definitions.hex_54.hex_2b.Def_MinSumFPT_Hyp1
import Definitions.hex_ae.hex_f3.Def_MinSumFPT_conflictGraph
import Definitions.hex_0a.hex_03.Def_MinSumFPT_Delta


namespace MinSumFPT.IsoAux
open Finset

/-- dual lower bound: for a potential `v` with `v j - v i ≤ d i j`, every flow representing `z`
costs at least `⟨v, z⟩`. -/
lemma transNorm_ge_dot {n : ℕ} (d : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i j, v j - v i ≤ d i j) (z : Fin n → ℝ)
    (hne : ∃ F : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ F i j) ∧
      z = ∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    ∑ x, v x * z x ≤ PerturbedWF.transNorm d z := by
  unfold PerturbedWF.transNorm
  apply le_csInf
  · obtain ⟨F, hF0, hz⟩ := hne
    exact ⟨_, F, hF0, hz, rfl⟩
  · rintro c ⟨F, hF0, rfl, rfl⟩
    have key : ∑ x, v x * ((∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) :
          Fin n → ℝ) x)
        = ∑ i, ∑ j, F i j * (v j - v i) := by
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [key]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm (d i j)]
    exact mul_le_mul_of_nonneg_left (hv i j) (hF0 i j)

lemma transNorm_le_flow {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    (z : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (hF0 : ∀ i j, 0 ≤ F i j)
    (hz : z = ∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    PerturbedWF.transNorm d z ≤ ∑ i, ∑ j, d i j * F i j := by
  unfold PerturbedWF.transNorm
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨G, hG0, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hd0 i j) (hG0 i j)
  · exact ⟨F, hF0, hz, rfl⟩

/-- the star flow `y ↦ x` with masses `π y`. -/
lemma star_repr {n : ℕ} (x : Fin n) (π : Fin n → ℝ) (hπ1 : ∑ y, π y = 1) :
    unitVec x - π = ∑ i, ∑ j, (if j = x then π i else 0) •
      (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, unitVec]
  have : ∀ i, ∑ j, (if j = x then π i else 0) *
      ((Pi.single j (1:ℝ) : Fin n → ℝ) t - (Pi.single i (1:ℝ) : Fin n → ℝ) t)
      = π i * ((Pi.single x (1:ℝ) : Fin n → ℝ) t - (Pi.single i (1:ℝ) : Fin n → ℝ) t) := by
    intro i
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
  congr 1
  simp [Pi.single_apply]

theorem transNorm_star {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (x : Fin n) (π : Fin n → ℝ) (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    PerturbedWF.transNorm d (unitVec x - π) = ∑ y, π y * d x y := by
  obtain ⟨hdd, hd0, hds, hdt⟩ := hd
  have hrep := star_repr x π hπ1
  apply le_antisymm
  · refine (transNorm_le_flow d hd0 _ _ (fun i j => ?_) hrep).trans (le_of_eq ?_)
    · split_ifs <;> simp [hπ0]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [hds i x, mul_comm]
      · intro b _ hb; simp [hb]
      · simp
  · have h := transNorm_ge_dot d (fun t => - d x t) (fun i j => ?_) (unitVec x - π)
      ⟨_, fun i j => ?_, hrep⟩
    · refine le_of_eq_of_le ?_ h
      simp only [Pi.sub_apply, unitVec, mul_sub, Finset.sum_sub_distrib]
      have : ∑ t, -d x t * (Pi.single x (1:ℝ) : Fin n → ℝ) t = 0 := by
        rw [Finset.sum_eq_single x] <;> simp_all
      rw [this]
      simp [mul_comm]
    · have := hdt x i j
      have := hdt x j i
      linarith [hds i j]
    · split_ifs <;> simp [hπ0]

theorem transNorm_pair {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (x y : Fin n) : PerturbedWF.transNorm d (unitVec x - unitVec y) = d x y := by
  have h := transNorm_star d hd x (unitVec y) (fun t => by
    simp only [unitVec, Pi.single_apply]; split_ifs <;> norm_num) (by simp [unitVec])
  rw [h, Finset.sum_eq_single y]
  · simp [unitVec, hd.2.2.1 x y]
  · intro b _ hb; simp [unitVec, hb]
  · simp

lemma centroid_nonneg {n : ℕ} (C : Finset (Fin n)) (y : Fin n) : 0 ≤ centroid C y := by
  unfold centroid; split_ifs <;> positivity

lemma centroid_sum {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) : ∑ y, centroid C y = 1 := by
  unfold centroid
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  field_simp

theorem transNorm_centroid {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (C : Finset (Fin n)) (hC : C.Nonempty) (x : Fin n) :
    PerturbedWF.transNorm d (unitVec x - centroid C) = (1 / (C.card : ℝ)) * ∑ y ∈ C, d x y := by
  rw [transNorm_star d hd x _ (centroid_nonneg C) (centroid_sum C hC), Finset.mul_sum]
  unfold centroid
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

end MinSumFPT.IsoAux



open scoped Classical

namespace MinSumFPT.L2324
open MinSumFPT

variable {n k : ℕ} (d : Fin n → Fin n → ℝ)

lemma cost_nonneg (hd : MinSumClust.IsPseudometric d) (S : Finset (Fin n)) :
    0 ≤ MinSumClust.cost d S :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hd.2.1 x y

lemma labCost_nonneg (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k) :
    0 ≤ labCost d σ :=
  Finset.sum_nonneg fun i _ => cost_nonneg d hd _

lemma optCost_nonneg (hd : MinSumClust.IsPseudometric d) [Nonempty (Fin k)] :
    0 ≤ optCost d k :=
  le_ciInf fun σ => labCost_nonneg d hd σ

lemma cost_le_labCost (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k) (i : Fin k) :
    MinSumClust.cost d (clusterOf σ i) ≤ labCost d σ :=
  Finset.single_le_sum (f := fun j => MinSumClust.cost d (clusterOf σ j))
    (fun j _ => cost_nonneg d hd _) (Finset.mem_univ i)

lemma cost_add_le_labCost (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k) (i j : Fin k)
    (hij : i ≠ j) :
    MinSumClust.cost d (clusterOf σ i) + MinSumClust.cost d (clusterOf σ j) ≤ labCost d σ := by
  unfold labCost
  have : ∑ l ∈ ({i, j} : Finset (Fin k)), MinSumClust.cost d (clusterOf σ l) ≤
      ∑ l, MinSumClust.cost d (clusterOf σ l) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun l _ _ => cost_nonneg d hd _)
  rwa [Finset.sum_pair hij] at this

lemma card_pos_of_surj {σ : Fin n → Fin k} (hσ : Function.Surjective σ) (i : Fin k) :
    0 < (clusterOf σ i).card := by
  obtain ⟨x, hx⟩ := hσ i
  exact Finset.card_pos.mpr ⟨x, by simp [clusterOf, hx]⟩

lemma Delta_mul_sq (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) (hC : C.Nonempty) :
    Delta d C * (C.card : ℝ) ^ 2 = MinSumClust.cost d C := by
  have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  unfold Delta
  simp only [MinSumFPT.IsoAux.transNorm_centroid d hd C hC, ← Finset.mul_sum]
  unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
  field_simp

/-- `Δ̂ ⋅ |C|² ≤ (1+γ)(cost(C) + γ ⋅ OPT/k)`. -/
lemma deltaHat_mul_sq (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) (hC : C.Nonempty)
    (γ opt Δh : ℝ) (hγ : 0 ≤ γ) (hopt : 0 ≤ opt) (hk : 0 < k)
    (h : ApproxDelta γ k opt (C.card : ℝ) Δh (Delta d C)) :
    0 ≤ Δh ∧ Δh * (C.card : ℝ) ^ 2 ≤ (1 + γ) * (MinSumClust.cost d C + γ * opt / k) := by
  have hc : (0:ℝ) < (C.card : ℝ) ^ 2 := by have := hC.card_pos; positivity
  have hD := Delta_mul_sq d hd C hC
  have hcost := cost_nonneg d hd C
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hDn : 0 ≤ Delta d C := by
    by_contra hneg; push Not at hneg; nlinarith
  have hgo : 0 ≤ γ * opt / k := by positivity
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨hDn.trans h1, ?_⟩
    calc Δh * (C.card:ℝ)^2 ≤ (1 + γ) * Delta d C * (C.card:ℝ)^2 :=
          mul_le_mul_of_nonneg_right h2 hc.le
      _ = (1 + γ) * MinSumClust.cost d C := by rw [mul_assoc, hD]
      _ ≤ _ := by nlinarith
  · have hq : γ * (opt / (k * (C.card:ℝ) ^ 2)) * (C.card:ℝ)^2 = γ * opt / k := by
      field_simp
    refine ⟨le_trans (by positivity) h2, ?_⟩
    calc Δh * (C.card:ℝ)^2 ≤ (1 + γ) * γ * (opt / (k * (C.card:ℝ) ^ 2)) * (C.card:ℝ)^2 :=
          mul_le_mul_of_nonneg_right h3 hc.le
      _ = (1 + γ) * (γ * opt / k) := by rw [mul_assoc (1+γ), mul_assoc (1+γ), hq]
      _ ≤ _ := by nlinarith

/-- bound on `Δ̂̂_i` in terms of `|C_i|`. -/
lemma dblHat_mul_card_sq (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k)
    (hσ : Function.Surjective σ) (ε γ : ℝ) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (E : Estimates n k)
    (hH : Hyp1 d σ ε 5 γ E) (i : Fin k) :
    dblHat ε γ E i * ((clusterOf σ i).card : ℝ) ^ 2 ≤
      ε * (1 + γ) ^ 3 / 20 * (optCost d k / k) +
        5 * ((1 + γ) * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k)) := by
  have : Nonempty (Fin k) := ⟨i⟩
  have hk : 0 < k := Fin.pos i
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨hHi, hopt1, hopt2⟩ := And.intro (hH.1 i) hH.2
  obtain ⟨-, ⟨hc1, hc2⟩, hΔ⟩ := hHi
  have hopt := optCost_nonneg d hd (k := k)
  have hCne : (clusterOf σ i).Nonempty := Finset.card_pos.mp (card_pos_of_surj hσ i)
  set c : ℝ := ((clusterOf σ i).card : ℝ)
  have hcpos : 0 < c := by simp only [c]; exact_mod_cast hCne.card_pos
  have hch : 0 < E.chat i := lt_of_lt_of_le hcpos hc1
  obtain ⟨-, hΔ2⟩ := deltaHat_mul_sq d hd _ hCne γ (optCost d k) (E.deltaHat i) hγ hopt hk hΔ
  unfold dblHat farThreshold
  have hratio : E.optHat / (k * E.chat i ^ 2) * c ^ 2 ≤ (1 + γ) * (optCost d k / k) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : c ^ 2 ≤ E.chat i ^ 2 := pow_le_pow_left₀ hcpos.le hc1 2
    have hoh : 0 ≤ E.optHat := hopt.trans hopt1
    have : E.optHat * c ^ 2 ≤ (1 + γ) * optCost d k * E.chat i ^ 2 := by
      calc E.optHat * c^2 ≤ (1 + γ) * optCost d k * c ^ 2 :=
            mul_le_mul_of_nonneg_right hopt2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc E.optHat * c ^ 2 ≤ (1 + γ) * optCost d k * E.chat i ^ 2 := this
      _ = (1 + γ) * (optCost d k / k) * (k * E.chat i ^ 2) := by field_simp
  have e1 : ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat i ^ 2)) * c ^ 2
      ≤ ε * (1 + γ) ^ 2 / 20 * ((1 + γ) * (optCost d k / k)) := by
    rw [mul_assoc]; norm_num
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  calc (ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat i ^ 2)) + 5 * E.deltaHat i) * c ^ 2
      = ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat i ^ 2)) * c ^ 2
          + 5 * (E.deltaHat i * c ^ 2) := by ring
    _ ≤ ε * (1 + γ) ^ 2 / 20 * ((1 + γ) * (optCost d k / k)) +
          5 * ((1 + γ) * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k)) := by
        gcongr
    _ = _ := by ring

/-- bound on `Δ̂̂_i` in terms of `|Ĉ_i|`. -/
lemma dblHat_mul_chat_sq (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k)
    (hσ : Function.Surjective σ) (ε γ : ℝ) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (E : Estimates n k)
    (hH : Hyp1 d σ ε 5 γ E) (i : Fin k) :
    dblHat ε γ E i * (E.chat i) ^ 2 ≤
      ε * (1 + γ) ^ 2 / 20 * (E.optHat / k) +
        5 * ((1 + γ) ^ 3 * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k)) := by
  have : Nonempty (Fin k) := ⟨i⟩
  have hk : 0 < k := Fin.pos i
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, ⟨hc1, hc2⟩, hΔ⟩ := hH.1 i
  have hopt := optCost_nonneg d hd (k := k)
  have hCne : (clusterOf σ i).Nonempty := Finset.card_pos.mp (card_pos_of_surj hσ i)
  set c : ℝ := ((clusterOf σ i).card : ℝ)
  have hcpos : 0 < c := by simp only [c]; exact_mod_cast hCne.card_pos
  have hch : 0 < E.chat i := lt_of_lt_of_le hcpos hc1
  obtain ⟨hΔ0, hΔ2⟩ := deltaHat_mul_sq d hd _ hCne γ (optCost d k) (E.deltaHat i) hγ hopt hk hΔ
  have hsq : E.chat i ^ 2 ≤ (1 + γ) ^ 2 * c ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hch.le hc2 2
  have hD2 : E.deltaHat i * E.chat i ^ 2 ≤
      (1 + γ) ^ 3 * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k) := by
    calc E.deltaHat i * E.chat i ^ 2 ≤ E.deltaHat i * ((1 + γ) ^ 2 * c ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hΔ0
      _ = (1 + γ) ^ 2 * (E.deltaHat i * c ^ 2) := by ring
      _ ≤ (1 + γ) ^ 2 * ((1 + γ) * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k)) :=
          mul_le_mul_of_nonneg_left hΔ2 (by positivity)
      _ = _ := by ring
  unfold dblHat farThreshold
  have e1 : E.optHat / (k * E.chat i ^ 2) * E.chat i ^ 2 = E.optHat / k := by field_simp
  calc (ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat i ^ 2)) + 5 * E.deltaHat i)
        * E.chat i ^ 2
      = ε * (1 + γ) ^ 2 / 20 * (E.optHat / (k * E.chat i ^ 2) * E.chat i ^ 2)
          + 5 * (E.deltaHat i * E.chat i ^ 2) := by ring
    _ ≤ _ := by rw [e1]; gcongr

end MinSumFPT.L2324



open scoped Classical

namespace MinSumFPT.L2324
open MinSumFPT

/-- rank of a cluster: number of clusters with strictly larger size estimate. -/
noncomputable def rnk {n k : ℕ} (E : Estimates n k) (j : Fin k) : ℕ :=
  (Finset.univ.filter (fun i' => E.chat j < E.chat i')).card

lemma rnk_lt {n k : ℕ} (E : Estimates n k) (β : ℝ) (hβ1 : β ≤ 1) (hc : ∀ i, 0 ≤ E.chat i)
    (j i' : Fin k) (h : E.chat j < β * E.chat i') : rnk E i' < rnk E j := by
  have hji : E.chat j < E.chat i' := lt_of_lt_of_le h (by nlinarith [hc i'])
  unfold rnk
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i', by simp [hji], by simp⟩
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; linarith

lemma rnk_le {n k : ℕ} (E : Estimates n k) (j : Fin k) : rnk E j ≤ k - 1 := by
  unfold rnk
  have : Finset.univ.filter (fun i' => E.chat j < E.chat i') ⊆ Finset.univ.erase j := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
    rintro rfl; exact lt_irrefl _ hx.2
  have := Finset.card_le_card this
  simpa [Finset.card_erase_of_mem] using this

lemma rev_stab {n k : ℕ} (d : Fin n → Fin n → ℝ) (ε γ β : ℝ) (E : Estimates n k)
    (hβ1 : β ≤ 1) (hc : ∀ i, 0 ≤ E.chat i) :
    ∀ t j, rnk E j ≤ t → revSetAux d ε γ β E t j = revSetAux d ε γ β E (t + 1) j := by
  intro t
  induction t with
  | zero =>
    intro j hj
    have hempty : Finset.univ.filter (fun i => E.chat j < β * E.chat i) = ∅ := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h
      have := rnk_lt E β hβ1 hc j i' h
      omega
    show closeSet d ε γ E j = closeSet d ε γ E j \
      (Finset.univ.filter (fun i => E.chat j < β * E.chat i)).biUnion (revSetAux d ε γ β E 0)
    rw [hempty]; simp
  | succ t ih =>
    intro j hj
    show closeSet d ε γ E j \
        (Finset.univ.filter (fun i => E.chat j < β * E.chat i)).biUnion (revSetAux d ε γ β E t) =
      closeSet d ε γ E j \
        (Finset.univ.filter (fun i => E.chat j < β * E.chat i)).biUnion (revSetAux d ε γ β E (t+1))
    congr 1
    apply Finset.biUnion_congr rfl
    intro i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    have := rnk_lt E β hβ1 hc j i' hi'
    exact ih i' (by omega)

lemma revSetAux_sub {n k : ℕ} (d : Fin n → Fin n → ℝ) (ε γ β : ℝ) (E : Estimates n k) :
    ∀ t j, revSetAux d ε γ β E t j ⊆ closeSet d ε γ E j := by
  intro t j
  cases t with
  | zero => exact le_refl _
  | succ t => exact Finset.sdiff_subset

lemma revSet_disj {n k : ℕ} (d : Fin n → Fin n → ℝ) (ε γ β : ℝ) (E : Estimates n k)
    (hβ1 : β ≤ 1) (hc : ∀ i, 0 ≤ E.chat i) (i j : Fin k) (h : E.chat j < β * E.chat i) :
    ¬ (revSet d ε γ β E i ∩ revSet d ε γ β E j).Nonempty := by
  have hk : 0 < k := Fin.pos i
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rintro ⟨x, hx⟩
  rw [Finset.mem_inter] at hx
  obtain ⟨hxi, hxj⟩ := hx
  unfold revSet at hxi hxj
  have hst := rev_stab d ε γ β E hβ1 hc m i (by have := rnk_le E i; omega)
  rw [← hst] at hxi
  change x ∈ closeSet d ε γ E j \
    (Finset.univ.filter (fun i => E.chat j < β * E.chat i)).biUnion (revSetAux d ε γ β E m) at hxj
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hxj
  exact hxj.2 ⟨i, by simp [h], hxi⟩

/-- adjacency in the conflict graph: comparable sizes and a common close point. -/
lemma adj_props {n k : ℕ} (d : Fin n → Fin n → ℝ) (ε γ β : ℝ) (E : Estimates n k)
    (hβ1 : β ≤ 1) (hc : ∀ i, 0 ≤ E.chat i) (i j : Fin k)
    (h : (conflictGraph d ε γ β E).Adj i j) :
    i ≠ j ∧ β * E.chat i ≤ E.chat j ∧ β * E.chat j ≤ E.chat i ∧
      ∃ p, p ∈ closeSet d ε γ E i ∧ p ∈ closeSet d ε γ E j := by
  unfold conflictGraph at h
  rw [SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, hor⟩ := h
  have hij : (revSet d ε γ β E i ∩ revSet d ε γ β E j).Nonempty := by
    rcases hor with h | h
    · exact h
    · rwa [Finset.inter_comm] at h
  refine ⟨hne, ?_, ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    exact revSet_disj d ε γ β E hβ1 hc i j hlt hij
  · by_contra hlt; push Not at hlt
    rw [Finset.inter_comm] at hij
    exact revSet_disj d ε γ β E hβ1 hc j i hlt hij
  · obtain ⟨p, hp⟩ := hij
    rw [Finset.mem_inter] at hp
    exact ⟨p, revSetAux_sub d ε γ β E k i hp.1, revSetAux_sub d ε γ β E k j hp.2⟩

/-! Generic walk lemmas. -/

lemma walk_ratio {k : ℕ} (G : SimpleGraph (Fin k)) (f : Fin k → ℝ) (β : ℝ) (hβ0 : 0 ≤ β)
    (hf : ∀ u v, G.Adj u v → β * f u ≤ f v) :
    ∀ {u v : Fin k} (w : G.Walk u v), β ^ w.length * f u ≤ f v := by
  intro u v w
  induction w with
  | nil => simp
  | cons h w' ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (hf _ _ h) (pow_nonneg hβ0 _)) ih

lemma walk_dist {k : ℕ} (G : SimpleGraph (Fin k)) (f : Fin k → ℝ) (D : Fin k → Fin k → ℝ)
    (hD0 : ∀ u, D u u = 0) (htri : ∀ u x v, D u v ≤ D u x + D x v) (m M : ℝ)
    (hedge : ∀ u v, G.Adj u v → m ≤ f u → m ≤ f v → D u v ≤ M) :
    ∀ {u v : Fin k} (w : G.Walk u v), (∀ x ∈ w.support, m ≤ f x) → D u v ≤ w.length * M := by
  intro u v w
  induction w with
  | nil => intro _; simp [hD0]
  | cons h w' ih =>
    intro hs
    rename_i a b c
    have hsa : m ≤ f a := hs a (by simp)
    have hsb : m ≤ f b := hs b (by simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support])
    have h2 := ih (fun x hx => hs x (by simp [hx]))
    have h1 := hedge a b h hsa hsb
    rw [SimpleGraph.Walk.length_cons]; push_cast
    linarith [htri a b c]

end MinSumFPT.L2324



namespace MinSumFPT.L2324

lemma arith_edge (k ε γ Xu Xv O Oh : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 ≤ γ)
    (hγ : γ ≤ 1 / 1000) (hXu : 0 ≤ Xu) (hXv : 0 ≤ Xv) (hX : Xu + Xv ≤ (1 + ε / (2 * k)) * O)
    (hO : 0 ≤ O) (hOh : O ≤ Oh) :
    ε * (1 + γ) ^ 2 / 20 * (Oh / k) + 5 * ((1 + γ) ^ 3 * (Xu + γ * O / k)) +
      (ε * (1 + γ) ^ 2 / 20 * (Oh / k) + 5 * ((1 + γ) ^ 3 * (Xv + γ * O / k))) ≤ 6.4 * Oh := by
  have hk0 : 0 < k := by linarith
  have hOh0 : 0 ≤ Oh := hO.trans hOh
  have h1 : ε / k ≤ 1 / 2 := by rw [div_le_iff₀ hk0]; linarith
  have hgk : γ / k ≤ 1 / 2000 := by
    rw [div_le_iff₀ hk0]; nlinarith
  have hek : ε / (2 * k) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hA : ε * (1 + γ) ^ 2 / 20 * (Oh / k) = (1 + γ) ^ 2 / 20 * ((ε / k) * Oh) := by
    field_simp
  have hB : Xu + γ * O / k + (Xv + γ * O / k) ≤ (1 + 1/4 + 2 * (1/2000)) * Oh := by
    have : γ * O / k = (γ / k) * O := by ring
    rw [this]
    have e1 : (1 + ε / (2 * k)) * O ≤ (1 + 1/4) * O := by gcongr
    have e2 : (γ / k) * O ≤ (1/2000) * O := by gcongr
    nlinarith
  have hu2 : (1 + γ) ^ 2 ≤ (1 + 1/1000) ^ 2 := by gcongr
  have hu3 : (1 + γ) ^ 3 ≤ (1 + 1/1000) ^ 3 := by gcongr
  have hC : 2 * ((1 + γ) ^ 2 / 20 * ((ε / k) * Oh)) ≤ 2 * ((1 + 1/1000) ^ 2 / 20 * ((1/2) * Oh)) := by
    gcongr
  have hD : 5 * ((1 + γ) ^ 3 * (Xu + γ * O / k + (Xv + γ * O / k))) ≤
      5 * ((1 + 1/1000) ^ 3 * ((1 + 1/4 + 2 * (1/2000)) * Oh)) := by
    have hpos : 0 ≤ Xu + γ * O / k + (Xv + γ * O / k) := by positivity
    gcongr
  have : ε * (1 + γ) ^ 2 / 20 * (Oh / k) + 5 * ((1 + γ) ^ 3 * (Xu + γ * O / k)) +
      (ε * (1 + γ) ^ 2 / 20 * (Oh / k) + 5 * ((1 + γ) ^ 3 * (Xv + γ * O / k))) =
      2 * ((1 + γ) ^ 2 / 20 * ((ε / k) * Oh)) +
        5 * ((1 + γ) ^ 3 * (Xu + γ * O / k + (Xv + γ * O / k))) := by rw [hA]; ring
  rw [this]
  nlinarith

/-- final exponent comparison: `6.4 L b^{2L} ≤ 7 b^{4k-6}`. -/
lemma arith_pow (L k : ℕ) (b : ℝ) (hL : 1 ≤ L) (hLk : L + 1 ≤ k) (hb : 100 * (k:ℝ) ^ 3 ≤ b) :
    6.4 * L * b ^ (2 * L) ≤ 7 * b ^ (4 * k - 6) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hb1 : 1 ≤ b := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hk1 3]
  have hb0 : 0 < b := by linarith
  obtain ⟨e, he⟩ : ∃ e, 4 * k - 6 = 2 * L + e := ⟨4 * k - 6 - 2 * L, by omega⟩
  rw [he, pow_add]
  have hpow : 0 < b ^ (2 * L) := pow_pos hb0 _
  rw [show 6.4 * (L:ℝ) * b ^ (2 * L) = (6.4 * L) * b ^ (2 * L) by ring,
    show 7 * (b ^ (2 * L) * b ^ e) = (7 * b ^ e) * b ^ (2 * L) by ring]
  apply mul_le_mul_of_nonneg_right _ hpow.le
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    have : L = 1 := by omega
    subst this; norm_num
  · have hbe : b ≤ b ^ e := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ e := pow_le_pow_right₀ hb1 hpos
    have hLk' : (L:ℝ) ≤ k := by exact_mod_cast (show L ≤ k by omega)
    have hk3 : (k:ℝ) ≤ k ^ 3 := by
      calc (k:ℝ) = k ^ 1 := (pow_one _).symm
        _ ≤ k ^ 3 := pow_le_pow_right₀ hk1 (by norm_num)
    nlinarith

end MinSumFPT.L2324



open scoped Classical

namespace MinSumFPT.L2324
open MinSumFPT

theorem lemma24_core {n k : ℕ} (d : Fin n → Fin n → ℝ) (σ : Fin n → Fin k) (ε γ β : ℝ)
    (E : Estimates n k)
    (hd : MinSumClust.IsPseudometric d) (hσ : Function.Surjective σ)
    (hcostσ : labCost d σ ≤ (1 + ε / (2 * k)) * optCost d k)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ ≤ ε / (1000 * k))
    (hβdef : β = ε * γ / (100 * (k : ℝ) ^ 3)) (hH : Hyp1 d σ ε 5 γ E)
    (i j : Fin k) (hr : (conflictGraph d ε γ β E).Reachable i j) :
    E.chat i ≤ β⁻¹ ^ (k - 1) * E.chat j ∧
      d (E.muHat i) (E.muHat j) ≤
        7 * γ⁻¹ * β ^ (-4 * (k : ℤ) + 6) * (E.optHat / (max (E.chat i) (E.chat j)) ^ 2) := by
  have : Nonempty (Fin k) := ⟨i⟩
  have hk : 0 < k := Fin.pos i
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hopt := optCost_nonneg d hd (k := k)
  have hoh1 := hH.2.1
  have hOh0 : 0 ≤ E.optHat := hopt.trans hoh1
  have hchat : ∀ u, 0 < E.chat u := fun u =>
    lt_of_lt_of_le (by exact_mod_cast card_pos_of_surj hσ u) (hH.1 u).2.1.1
  have hc0 : ∀ u, 0 ≤ E.chat u := fun u => (hchat u).le
  have hγs : γ ≤ 1 / 1000 := by
    calc γ ≤ ε / (1000 * k) := hγ
      _ ≤ ε / 1000 := by apply div_le_div_of_nonneg_left hε0.le (by norm_num); nlinarith
      _ ≤ 1 / 1000 := by linarith
  have hk3 : (1:ℝ) ≤ (k:ℝ) ^ 3 := one_le_pow₀ hk1
  have hβ0 : 0 < β := by rw [hβdef]; positivity
  have hβ1 : β ≤ 1 := by
    rw [hβdef, div_le_one (by positivity)]; nlinarith
  have hb : 100 * (k:ℝ) ^ 3 ≤ β⁻¹ := by
    rw [hβdef, inv_div, le_div_iff₀ (by positivity)]
    have : ε * γ ≤ 1 := by nlinarith
    nlinarith
  have hbinv1 : 1 ≤ β⁻¹ := by nlinarith
  set G := conflictGraph d ε γ β E with hG
  have hf : ∀ u v, G.Adj u v → β * E.chat u ≤ E.chat v := fun u v h =>
    (adj_props d ε γ β E hβ1 hc0 u v h).2.1
  obtain ⟨w⟩ := hr
  set p := w.bypass with hpdef
  have hp : p.IsPath := w.bypass_isPath
  set L := p.length with hLdef
  have hLk : L < k := by have := hp.length_lt; simpa using this
  have r1 : β ^ L * E.chat i ≤ E.chat j := walk_ratio G _ β hβ0.le hf p
  -- claim 1
  have claim1 : E.chat i ≤ β⁻¹ ^ (k - 1) * E.chat j := by
    have e1 : E.chat i = β⁻¹ ^ L * (β ^ L * E.chat i) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hβ0.ne', one_pow, one_mul]
    rw [e1]
    calc β⁻¹ ^ L * (β ^ L * E.chat i) ≤ β⁻¹ ^ L * E.chat j :=
          mul_le_mul_of_nonneg_left r1 (by positivity)
      _ ≤ β⁻¹ ^ (k - 1) * E.chat j :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbinv1 (by omega)) (hc0 j)
  refine ⟨claim1, ?_⟩
  -- vertex lower bound
  set Mx := max (E.chat i) (E.chat j) with hMx
  have hMx0 : 0 < Mx := lt_of_lt_of_le (hchat i) (le_max_left _ _)
  set m := β ^ L * Mx with hmdef
  have hm0 : 0 < m := by positivity
  have hvert : ∀ x ∈ p.support, m ≤ E.chat x := by
    intro x hx
    have ha := walk_ratio G _ β hβ0.le hf (p.takeUntil x hx)
    have hb' := walk_ratio G _ β hβ0.le hf (p.dropUntil x hx).reverse
    rw [SimpleGraph.Walk.length_reverse] at hb'
    have la := p.length_takeUntil_le_length hx
    have lb := p.length_dropUntil_le_length hx
    have pa : β ^ L ≤ β ^ (p.takeUntil x hx).length := pow_le_pow_of_le_one hβ0.le hβ1 la
    have pb : β ^ L ≤ β ^ (p.dropUntil x hx).length := pow_le_pow_of_le_one hβ0.le hβ1 lb
    rw [hmdef, hMx, mul_max_of_nonneg _ _ (by positivity)]
    apply max_le
    · exact le_trans (mul_le_mul_of_nonneg_right pa (hc0 i)) ha
    · exact le_trans (mul_le_mul_of_nonneg_right pb (hc0 j)) hb'
  -- edge bound
  set M := γ⁻¹ * (6.4 * E.optHat) / m ^ 2 with hMdef
  have hedge : ∀ u v, G.Adj u v → m ≤ E.chat u → m ≤ E.chat v →
      d (E.muHat u) (E.muHat v) ≤ M := by
    intro u v huv hmu hmv
    obtain ⟨hne, -, -, p0, hp0u, hp0v⟩ := adj_props d ε γ β E hβ1 hc0 u v huv
    have hk2 : (2:ℝ) ≤ k := by
      have : 2 ≤ k := by
        by_contra hlt; push Not at hlt
        apply hne; ext; omega
      exact_mod_cast this
    have hdu : d p0 (E.muHat u) < γ⁻¹ * dblHat ε γ E u := by simpa [closeSet] using hp0u
    have hdv : d p0 (E.muHat v) < γ⁻¹ * dblHat ε γ E v := by simpa [closeSet] using hp0v
    have htri := hd.2.2.2 (E.muHat u) p0 (E.muHat v)
    have hsym := hd.2.2.1 (E.muHat u) p0
    have hdist : d (E.muHat u) (E.muHat v) ≤ γ⁻¹ * (dblHat ε γ E u + dblHat ε γ E v) := by
      rw [mul_add]; linarith
    have hdbl0 : ∀ u, 0 ≤ dblHat ε γ E u := by
      intro u
      have hCne : (clusterOf σ u).Nonempty := Finset.card_pos.mp (card_pos_of_surj hσ u)
      have hΔ0 := (deltaHat_mul_sq d hd _ hCne γ (optCost d k) (E.deltaHat u) hγ0.le hopt hk
        (hH.1 u).2.2).1
      unfold dblHat farThreshold
      exact add_nonneg (mul_nonneg (by positivity) (div_nonneg hOh0 (by positivity)))
        (mul_nonneg (by norm_num) hΔ0)
    have hbu := dblHat_mul_chat_sq d hd σ hσ ε γ hε0.le hγ0.le E hH u
    have hbv := dblHat_mul_chat_sq d hd σ hσ ε γ hε0.le hγ0.le E hH v
    have hXuv := cost_add_le_labCost d hd σ u v hne
    have har := arith_edge (k:ℝ) ε γ (MinSumClust.cost d (clusterOf σ u))
      (MinSumClust.cost d (clusterOf σ v)) (optCost d k) E.optHat hk2 hε0 hε1 hγ0.le hγs
      (cost_nonneg d hd _) (cost_nonneg d hd _) (hXuv.trans hcostσ) hopt hoh1
    have hmu2 : m ^ 2 ≤ E.chat u ^ 2 := pow_le_pow_left₀ hm0.le hmu 2
    have hmv2 : m ^ 2 ≤ E.chat v ^ 2 := pow_le_pow_left₀ hm0.le hmv 2
    have hsum : (dblHat ε γ E u + dblHat ε γ E v) * m ^ 2 ≤ 6.4 * E.optHat := by
      have a1 := mul_le_mul_of_nonneg_left hmu2 (hdbl0 u)
      have a2 := mul_le_mul_of_nonneg_left hmv2 (hdbl0 v)
      nlinarith
    have hsum' : dblHat ε γ E u + dblHat ε γ E v ≤ 6.4 * E.optHat / m ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hsum
    calc d (E.muHat u) (E.muHat v) ≤ γ⁻¹ * (dblHat ε γ E u + dblHat ε γ E v) := hdist
      _ ≤ γ⁻¹ * (6.4 * E.optHat / m ^ 2) := mul_le_mul_of_nonneg_left hsum' (by positivity)
      _ = M := by rw [hMdef]; ring
  have hD := walk_dist G E.chat (fun u v => d (E.muHat u) (E.muHat v))
    (fun u => hd.1 _) (fun u x v => hd.2.2.2 _ _ _) m M hedge p hvert
  -- final arithmetic
  have hRHS0 : 0 ≤ 7 * γ⁻¹ * β ^ (-4 * (k : ℤ) + 6) * (E.optHat / Mx ^ 2) := by
    have : 0 < β ^ (-4 * (k : ℤ) + 6) := zpow_pos hβ0 _
    positivity
  rcases Nat.eq_zero_or_pos L with hL0 | hL1
  · have hD' : d (E.muHat i) (E.muHat j) ≤ (L:ℝ) * M := hD
    rw [hL0] at hD'; simp at hD'; linarith
  · have hk2n : 2 ≤ k := by omega
    have hz : β ^ (-4 * (k : ℤ) + 6) = β⁻¹ ^ (4 * k - 6) := by
      have : (-4 * (k : ℤ) + 6) = -(((4 * k - 6 : ℕ)) : ℤ) := by push_cast [show 6 ≤ 4 * k by omega]; ring
      rw [this, zpow_neg, zpow_natCast, inv_pow]
    have hpow := arith_pow L k β⁻¹ hL1 (by omega) hb
    have eqL : (L:ℝ) * M = γ⁻¹ * E.optHat / Mx ^ 2 * (6.4 * L * β⁻¹ ^ (2 * L)) := by
      rw [hMdef, hmdef, inv_pow, pow_mul]
      field_simp
      ring
    have eqR : 7 * γ⁻¹ * β ^ (-4 * (k : ℤ) + 6) * (E.optHat / Mx ^ 2) =
        γ⁻¹ * E.optHat / Mx ^ 2 * (7 * β⁻¹ ^ (4 * k - 6)) := by
      rw [hz]; ring
    rw [eqR]
    calc d (E.muHat i) (E.muHat j) ≤ L * M := hD
      _ = _ := eqL
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end MinSumFPT.L2324


open MinSumFPT in
theorem solution :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 1 ≤ c₁ ∧
      ∀ (n k : ℕ) (d : Fin n → Fin n → ℝ) (σ : Fin n → Fin k) (ε γ β : ℝ)
        (E : Estimates n k),
        MinSumClust.IsPseudometric d → Function.Surjective σ →
        labCost d σ ≤ (1 + ε / (2 * k)) * optCost d k →
        0 < ε → ε < 1 → 0 < γ → γ ≤ c₀ * (ε / k) ^ c₁ → β = ε * γ / (100 * (k : ℝ) ^ 3) →
        Hyp1 d σ ε 5 γ E →
        ∀ i j : Fin k, (conflictGraph d ε γ β E).Reachable i j →
          E.chat i ≤ β⁻¹ ^ (k - 1) * E.chat j ∧
            d (E.muHat i) (E.muHat j) ≤
              7 * γ⁻¹ * β ^ (-4 * (k : ℤ) + 6) * (E.optHat / (max (E.chat i) (E.chat j)) ^ 2) := by
  refine ⟨1 / 1000, 1, by norm_num, by norm_num, le_refl _, ?_⟩
  intro n k d σ ε γ β E hd hσ hcost hε0 hε1 hγ0 hγ hβ hH i j hr
  have hconv : (1 / 1000 : ℝ) * (ε / k) ^ (1:ℝ) = ε / (1000 * k) := by
    rw [Real.rpow_one]; ring
  rw [hconv] at hγ
  exact MinSumFPT.L2324.lemma24_core d σ ε γ β E hd hσ hcost hε0 hε1 hγ0 hγ hβ hH i j hr

