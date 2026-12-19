-- Prove2me | solution 1 for AutobidInapprox.rational_approx_equilibrium_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:42:35.892279+00:00
-- url     : https://prove2.me/submissions/00d81dd7-8f02-4591-957d-ca44995ceb63

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Theorems.hex_20.hex_9e.Thm_AutobidInapprox_proposition_2_4_existence

noncomputable section
open Classical
open AutobidInapprox

namespace RAE

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)

theorem ho_nonneg (m : N → ℝ) (i : N) (j : S) : 0 ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem bid_le_ho (m : N → ℝ) {i i' : N} (h : i' ≠ i) (j : S) :
    I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

theorem ho_le {m : N → ℝ} {i : N} {j : S} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) : I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem ho_mono (hv : ∀ i j, 0 ≤ I.val i j) {m m' : N → ℝ} (h : ∀ i, m i ≤ m' i) (i : N)
    (j : S) : I.highestOther m i j ≤ I.highestOther m' i j :=
  ho_le I (ho_nonneg I m' i j) fun i' hi' =>
    le_trans (mul_le_mul_of_nonneg_right (h i') (hv i' j)) (bid_le_ho I m' hi' j)

theorem ho_scale (hv : ∀ i j, 0 ≤ I.val i j) {m m' : N → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, m' i ≤ c * m i) (i : N) (j : S) :
    I.highestOther m' i j ≤ c * I.highestOther m i j :=
  ho_le I (mul_nonneg hc (ho_nonneg I m i j)) fun i' hi' => by
    calc I.bid m' i' j = m' i' * I.val i' j := rfl
      _ ≤ (c * m i') * I.val i' j := mul_le_mul_of_nonneg_right (h i') (hv i' j)
      _ = c * I.bid m i' j := by unfold Instance.bid; ring
      _ ≤ c * I.highestOther m i j := mul_le_mul_of_nonneg_left (bid_le_ho I m hi' j) hc

/-- Total value. -/
def Vs : ℝ := ∑ i, ∑ j, I.val i j

theorem val_le_Vs (hv : ∀ i j, 0 ≤ I.val i j) (i : N) (j : S) : I.val i j ≤ Vs I := by
  unfold Vs
  calc I.val i j ≤ ∑ j', I.val i j' :=
        Finset.single_le_sum (fun j' _ => hv i j') (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', I.val i' j' :=
        Finset.single_le_sum (f := fun i' => ∑ j', I.val i' j')
          (fun i' _ => Finset.sum_nonneg fun j' _ => hv i' j') (Finset.mem_univ i)

theorem ho_le_bound (hv : ∀ i j, 0 ≤ I.val i j) {m : N → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i, 0 ≤ m i ∧ m i ≤ B) (i : N) (j : S) : I.highestOther m i j ≤ B * Vs I := by
  have hVs : 0 ≤ Vs I := le_trans (hv i j) (val_le_Vs I hv i j)
  exact ho_le I (mul_nonneg hB hVs) fun i' _ => by
    unfold Instance.bid
    calc m i' * I.val i' j ≤ B * I.val i' j := mul_le_mul_of_nonneg_right (hm i').2 (hv i' j)
      _ ≤ B * Vs I := mul_le_mul_of_nonneg_left (val_le_Vs I hv i' j) hB

theorem ho_zero {m : N → ℝ} {i : N} {j : S} (h : ∀ i', I.val i' j = 0) :
    I.highestOther m i j = 0 :=
  le_antisymm (ho_le I le_rfl fun i' _ => by unfold Instance.bid; rw [h i', mul_zero])
    (ho_nonneg I m i j)

theorem exists_q (Mq : ℚ) (hMq : I.M = Mq) (m : N → ℝ) (hm : ∀ i, 1 ≤ m i ∧ m i ≤ I.M)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ q : N → ℚ, ∀ i, m i ≤ q i ∧ (q i : ℝ) ≤ (1 + γ) * m i ∧ (q i : ℝ) ≤ I.M ∧
      ((q i : ℝ) = I.M → m i = I.M) := by
  have : ∀ i, ∃ r : ℚ, m i ≤ r ∧ (r : ℝ) ≤ (1 + γ) * m i ∧ (r : ℝ) ≤ I.M ∧
      ((r : ℝ) = I.M → m i = I.M) := by
    intro i
    obtain ⟨h1, h2⟩ := hm i
    by_cases he : m i = I.M
    · refine ⟨Mq, ?_, ?_, ?_, fun _ => he⟩
      · rw [← hMq]; exact h2
      · rw [← hMq, ← he]; nlinarith
      · rw [hMq]
    · have hlt : m i < I.M := lt_of_le_of_ne h2 he
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hlt (by nlinarith : m i < (1 + γ) * m i))
      refine ⟨r, hr1.le, le_trans hr2.le (min_le_right _ _), le_trans hr2.le (min_le_left _ _),
        fun h => absurd h (ne_of_lt (lt_of_lt_of_le hr2 (min_le_left _ _)))⟩
  choose q hq using this
  exact ⟨q, hq⟩

theorem exists_xq [Nonempty N] (x : N → S → ℝ) (h0 : ∀ i j, 0 ≤ x i j)
    (h1 : ∀ j, ∑ i, x i j = 1) (θ : ℝ) (hθ : 0 < θ) :
    ∃ y : N → S → ℚ, (∀ i j, 0 ≤ (y i j : ℝ)) ∧ (∀ j, ∑ i, (y i j : ℝ) = 1) ∧
      (∀ i j, 0 < (y i j : ℝ) → 0 < x i j) ∧ (∀ i j, |(y i j : ℝ) - x i j| ≤ θ) := by
  set n : ℝ := (Fintype.card N : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  have hθn : 0 < θ / n := by positivity
  have hr : ∀ i j, ∃ r : ℚ, 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ x i j ∧ x i j - θ / n ≤ r ∧
      (0 < (r : ℝ) → 0 < x i j) := by
    intro i j
    rcases (h0 i j).lt_or_eq with hpos | hz
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt hpos (by linarith : x i j - θ / n < x i j))
      exact ⟨r, le_trans (le_max_left _ _) hr1.le, hr2.le, le_trans (le_max_right _ _) hr1.le,
        fun _ => hpos⟩
    · refine ⟨0, by simp, by rw [← hz]; simp, by rw [← hz]; simp; positivity, fun h => by simp at h⟩
  choose r hr0 hrx hrl hrp using hr
  have ha : ∀ j : S, ∃ a ∈ (Finset.univ : Finset N), ∀ i ∈ (Finset.univ : Finset N),
      x i j ≤ x a j := fun j =>
    Finset.exists_max_image Finset.univ (fun i => x i j) Finset.univ_nonempty
  choose a _ hamax using ha
  have hapos : ∀ j, 0 < x (a j) j := by
    intro j
    by_contra hc; push_neg at hc
    have : ∑ i, x i j ≤ ∑ _i : N, (0 : ℝ) :=
      Finset.sum_le_sum fun i _ => le_trans (hamax j i (Finset.mem_univ _)) hc
    rw [h1 j] at this; simp at this; linarith
  let y : N → S → ℚ := fun i j =>
    if i = a j then 1 - ∑ i' ∈ Finset.univ.erase (a j), r i' j else r i j
  have hya : ∀ j, (y (a j) j : ℝ) = x (a j) j + ∑ i' ∈ Finset.univ.erase (a j), (x i' j - r i' j) := by
    intro j
    simp only [y, if_pos rfl]
    push_cast
    rw [Finset.sum_sub_distrib]
    have := Finset.add_sum_erase Finset.univ (fun i => x i j) (Finset.mem_univ (a j))
    rw [h1 j] at this
    linarith
  have hyo : ∀ i j, i ≠ a j → (y i j : ℝ) = r i j := by
    intro i j h; simp only [y, if_neg h]
  have hdiff : ∀ j, 0 ≤ ∑ i' ∈ Finset.univ.erase (a j), (x i' j - r i' j) ∧
      ∑ i' ∈ Finset.univ.erase (a j), (x i' j - r i' j) ≤ θ := by
    intro j
    constructor
    · exact Finset.sum_nonneg fun i' _ => by linarith [hrx i' j]
    · calc ∑ i' ∈ Finset.univ.erase (a j), (x i' j - r i' j)
          ≤ ∑ _i' ∈ Finset.univ.erase (a j), θ / n :=
            Finset.sum_le_sum fun i' _ => by linarith [hrl i' j]
        _ = ((Fintype.card N - 1 : ℕ) : ℝ) * (θ / n) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, nsmul_eq_mul]
        _ ≤ n * (θ / n) := by
            apply mul_le_mul_of_nonneg_right _ hθn.le
            rw [hn]; exact_mod_cast Nat.sub_le _ _
        _ = θ := by field_simp
  refine ⟨y, fun i j => ?_, fun j => ?_, fun i j hy => ?_, fun i j => ?_⟩
  · by_cases h : i = a j
    · subst h; rw [hya]; linarith [hdiff j, h0 (a j) j]
    · rw [hyo i j h]; exact hr0 i j
  · rw [← Finset.add_sum_erase Finset.univ (fun i => (y i j : ℝ)) (Finset.mem_univ (a j)), hya]
    rw [Finset.sum_congr rfl fun i hi => hyo i j (Finset.ne_of_mem_erase hi)]
    have := Finset.add_sum_erase Finset.univ (fun i => x i j) (Finset.mem_univ (a j))
    rw [h1 j] at this
    rw [Finset.sum_sub_distrib]; linarith
  · by_cases h : i = a j
    · subst h; exact hapos j
    · rw [hyo i j h] at hy; exact hrp i j hy
  · by_cases h : i = a j
    · subst h; rw [hya, abs_le]; constructor <;> linarith [hdiff j]
    · have hθle : θ / n ≤ θ := div_le_self hθ.le hn1
      rw [hyo i j h, abs_le]; constructor <;> linarith [hrx i j, hrl i j, hθn]

theorem sum_perturb (x y a : S → ℝ) (θ C : ℝ) (hxy : ∀ j, |y j - x j| ≤ θ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ C) :
    |∑ j, y j * a j - ∑ j, x j * a j| ≤ Fintype.card S * θ * C := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ j, (y j * a j - x j * a j)| ≤ ∑ j, |y j * a j - x j * a j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : S, θ * C := Finset.sum_le_sum fun j _ => by
        rw [← sub_mul, abs_mul, abs_of_nonneg (ha j).1]
        exact mul_le_mul (hxy j) (ha j).2 (ha j).1 (le_trans (abs_nonneg _) (hxy j))
    _ = Fintype.card S * θ * C := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem alg_ros (β P V E Pp Xv : ℝ) (hβ : 0 < β) (hβ1 : β < 1) (hPV : P ≤ V) (hP0 : 0 ≤ P)
    (hPp : Pp ≤ (1 + β / 2) * P + E) (hXv : V - E ≤ Xv) (hE : 8 * E ≤ β * V) (hE0 : 0 ≤ E) :
    (1 - β) * Pp ≤ Xv := by
  have h1 : (1 - β) * Pp ≤ (1 - β) * ((1 + β / 2) * P + E) :=
    mul_le_mul_of_nonneg_left hPp (by linarith)
  have h2 : (1 - β) * ((1 + β / 2) * P + E) = P - β / 2 * P - β ^ 2 / 2 * P + (1 - β) * E := by
    ring
  have h3 : 0 ≤ β ^ 2 / 2 * P := by positivity
  have h4 : (1 - β) * E ≤ E := by nlinarith
  have h5 : (1 - β / 2) * P ≤ (1 - β / 2) * V := mul_le_mul_of_nonneg_left hPV (by linarith)
  linarith

theorem alg_pace (β P E Xv Xp : ℝ) (hβ : 0 < β) (hXv : Xv ≤ P + E) (hXp : P - E ≤ Xp)
    (hE : 8 * E ≤ min 1 β * P) (hE0 : 0 ≤ E) (hP : 0 ≤ P) : Xv ≤ (1 + β) * Xp := by
  have hkey : E * (2 + β) ≤ β * P := by
    rcases le_or_gt β 1 with hb | hb
    · rw [min_eq_right hb] at hE
      nlinarith
    · rw [min_eq_left hb.le] at hE
      nlinarith
  have : (1 + β) * (P - E) ≤ (1 + β) * Xp := mul_le_mul_of_nonneg_left hXp (by linarith)
  nlinarith

theorem price_eq (hNR : I.NoReserve) (m : N → ℝ) (i : N) (j : S) :
    I.price m i j = I.highestOther m i j := by
  unfold Instance.price Instance.effReserve
  rw [hNR.1 j, hNR.2 i j, max_self]
  exact max_eq_right (ho_nonneg I m i j)

end RAE

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (Mq : ℚ) (hMq : I.M = Mq)
    (β : ℝ) (hβ : 0 < β) :
    ∃ (m : N → ℚ) (x : N → S → ℚ),
      I.IsApproxEquilibrium β (fun i => (m i : ℝ)) (fun i j => (x i j : ℝ)) := by
  obtain ⟨hv0, hM, hr0, hs0⟩ := hV
  obtain ⟨m, x, hm, hx01, htop, hcol, hros, hpace⟩ :=
    proposition_2_4_existence I ⟨hv0, hM, hr0, hs0⟩ hNR
  have hpe := RAE.price_eq I hNR
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j, max_self]
  have hcol1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hcol j).1.lt_or_eq with h | h
    · exfalso
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hcol j).2 h i (fun i' => hi i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl 0 this
    · exact h
  obtain ⟨q, hq⟩ := RAE.exists_q I Mq hMq m hm (β / 2) (by positivity)
  set mq : N → ℝ := fun i => (q i : ℝ) with hmq
  have hp_le : ∀ i j, I.highestOther m i j ≤ I.highestOther mq i j :=
    RAE.ho_mono I hv0 (fun i => (hq i).1)
  have hp_ge : ∀ i j, I.highestOther mq i j ≤ (1 + β / 2) * I.highestOther m i j :=
    RAE.ho_scale I hv0 (by positivity) (fun i => (hq i).2.1)
  have hVs : 0 ≤ RAE.Vs I := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hv0 i j
  set C : ℝ := I.M * RAE.Vs I + RAE.Vs I + 1 with hC
  have hM0 : (0 : ℝ) ≤ I.M := by linarith
  have hC0 : 0 ≤ C := by positivity
  have hvC : ∀ i j, 0 ≤ I.val i j ∧ I.val i j ≤ C := fun i j =>
    ⟨hv0 i j, by have := RAE.val_le_Vs I hv0 i j; have := mul_nonneg hM0 hVs; linarith⟩
  have hpC : ∀ i j, 0 ≤ I.highestOther m i j ∧ I.highestOther m i j ≤ C := fun i j =>
    ⟨RAE.ho_nonneg I m i j, by
      have := RAE.ho_le_bound I hv0 hM0 (fun i => ⟨by linarith [(hm i).1], (hm i).2⟩) i j
      linarith⟩
  have hqC : ∀ i j, 0 ≤ I.highestOther mq i j ∧ I.highestOther mq i j ≤ C := fun i j =>
    ⟨RAE.ho_nonneg I mq i j, by
      have := RAE.ho_le_bound I hv0 hM0
        (fun i => ⟨by linarith [(hm i).1, (hq i).1], (hq i).2.2.1⟩) i j
      linarith⟩
  set V : N → ℝ := fun i => ∑ j, x i j * I.val i j with hVdef
  set P : N → ℝ := fun i => ∑ j, x i j * I.highestOther m i j with hPdef
  have hPV : ∀ i, P i ≤ V i := fun i => by
    have := hros i; simp only [hpe] at this; exact this
  have hP0 : ∀ i, 0 ≤ P i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hx01 i j).1 (RAE.ho_nonneg I m i j)
  have hVP : ∀ i, m i ≠ I.M → V i = P i := fun i h => by
    have := hpace i h; simp only [hpe] at this; exact this
  -- lower bound on positive values
  set τ : N → ℝ := fun i => if 0 < P i then P i else 1 with hτ
  set ν : N → ℝ := fun i => if 0 < V i then V i else 1 with hν
  set δ0 := min (Finset.univ.inf' Finset.univ_nonempty τ) (Finset.univ.inf' Finset.univ_nonempty ν)
    with hδ0def
  have hδ0 : 0 < δ0 := by
    apply lt_min
    · rw [Finset.lt_inf'_iff]; intro i _; simp only [hτ]; split_ifs with h <;> linarith
    · rw [Finset.lt_inf'_iff]; intro i _; simp only [hν]; split_ifs with h <;> linarith
  have hδP : ∀ i, 0 < P i → δ0 ≤ P i := fun i h => by
    have := Finset.inf'_le τ (Finset.mem_univ i)
    simp only [hτ, if_pos h] at this
    exact le_trans (min_le_left _ _) this
  have hδV : ∀ i, 0 < V i → δ0 ≤ V i := fun i h => by
    have := Finset.inf'_le ν (Finset.mem_univ i)
    simp only [hν, if_pos h] at this
    exact le_trans (min_le_right _ _) this
  set k : ℝ := (Fintype.card S : ℝ) with hk
  have hk0 : 0 ≤ k := by positivity
  set θ := min 1 β * δ0 / (8 * (k + 1) * (C + 1)) with hθ
  have hmin : 0 < min 1 β := lt_min one_pos hβ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨y, hy0, hy1, hysupp, hyerr⟩ :=
    RAE.exists_xq x (fun i j => (hx01 i j).1) hcol1 θ hθ0
  set E := k * θ * C with hE
  have hE0 : 0 ≤ E := by positivity
  have hE8 : 8 * E ≤ min 1 β * δ0 := by
    have hkc : k * C ≤ (k + 1) * (C + 1) := by nlinarith
    have : 8 * E = min 1 β * δ0 * (k * C / ((k + 1) * (C + 1))) := by
      rw [hE, hθ]; field_simp
    rw [this]
    have : k * C / ((k + 1) * (C + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hkc
    have := mul_pos hmin hδ0
    nlinarith
  -- perturbation estimates
  have hXv : ∀ i, |∑ j, (y i j : ℝ) * I.val i j - V i| ≤ E := fun i =>
    RAE.sum_perturb (fun j => x i j) (fun j => (y i j : ℝ)) (fun j => I.val i j) θ C
      (fun j => hyerr i j) (hvC i)
  have hXp : ∀ i, |∑ j, (y i j : ℝ) * I.highestOther m i j - P i| ≤ E := fun i =>
    RAE.sum_perturb (fun j => x i j) (fun j => (y i j : ℝ)) (fun j => I.highestOther m i j) θ C
      (fun j => hyerr i j) (hpC i)
  have hXq : ∀ i, |∑ j, (y i j : ℝ) * I.highestOther mq i j -
      ∑ j, x i j * I.highestOther mq i j| ≤ E := fun i =>
    RAE.sum_perturb (fun j => x i j) (fun j => (y i j : ℝ)) (fun j => I.highestOther mq i j) θ C
      (fun j => hyerr i j) (hqC i)
  have hxq : ∀ i, ∑ j, x i j * I.highestOther mq i j ≤ (1 + β / 2) * P i := fun i => by
    simp only [hPdef]; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => by
      calc x i j * I.highestOther mq i j ≤ x i j * ((1 + β / 2) * I.highestOther m i j) :=
            mul_le_mul_of_nonneg_left (hp_ge i j) (hx01 i j).1
        _ = (1 + β / 2) * (x i j * I.highestOther m i j) := by ring
  have hyq : ∀ i, ∑ j, (y i j : ℝ) * I.highestOther m i j ≤
      ∑ j, (y i j : ℝ) * I.highestOther mq i j := fun i =>
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hp_le i j) (hy0 i j)
  -- the zero case
  have hzero : ∀ i, V i = 0 → ∑ j, (y i j : ℝ) * I.highestOther mq i j = 0 ∧
      ∑ j, (y i j : ℝ) * I.val i j = 0 := by
    intro i hV0
    have hterm : ∀ j, x i j * I.val i j = 0 :=
      fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hx01 i j).1 (hv0 i j)).1 hV0 j (Finset.mem_univ j)
    have hcol0 : ∀ j, 0 < (y i j : ℝ) → ∀ i', I.val i' j = 0 := by
      intro j hy i'
      have hxp := hysupp i j hy
      have hvi : I.val i j = 0 := by
        rcases mul_eq_zero.1 (hterm j) with h | h
        · linarith
        · exact h
      have ht := (htop i j hxp).1 i'
      unfold Instance.bid at ht
      rw [hvi, mul_zero] at ht
      have := (hm i').1
      have := hv0 i' j
      nlinarith
    constructor
    · apply Finset.sum_eq_zero; intro j _
      rcases (hy0 i j).lt_or_eq with h | h
      · rw [RAE.ho_zero I (hcol0 j h), mul_zero]
      · rw [← h, zero_mul]
    · apply Finset.sum_eq_zero; intro j _
      rcases (hy0 i j).lt_or_eq with h | h
      · rw [hcol0 j h i, mul_zero]
      · rw [← h, zero_mul]
  have hyv0 : ∀ i, 0 ≤ ∑ j, (y i j : ℝ) * I.val i j := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hy0 i j) (hv0 i j)
  have hyq0 : ∀ i, 0 ≤ ∑ j, (y i j : ℝ) * I.highestOther mq i j := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hy0 i j) (RAE.ho_nonneg I mq i j)
  refine ⟨q, y, fun i => ⟨le_trans (hm i).1 (hq i).1, (hq i).2.2.1⟩,
    fun i j => ⟨hy0 i j, ?_⟩, fun i j hpos i' => ?_, hy1, fun i => ?_, fun i hi => ?_⟩
  · rw [← hy1 j]
    exact Finset.single_le_sum (f := fun i => (y i j : ℝ)) (fun i _ => hy0 i j) (Finset.mem_univ i)
  · -- approximate top bid
    have ht := (htop i j (hysupp i j hpos)).1 i'
    unfold Instance.bid at ht ⊢
    have h1 : mq i' * I.val i' j ≤ (1 + β / 2) * (m i' * I.val i' j) := by
      have := mul_le_mul_of_nonneg_right (hq i').2.1 (hv0 i' j); simp only [hmq]; linarith
    have h2 : m i * I.val i j ≤ mq i * I.val i j :=
      mul_le_mul_of_nonneg_right (hq i).1 (hv0 i j)
    have h3 : 0 ≤ m i' * I.val i' j := mul_nonneg (by linarith [(hm i').1]) (hv0 i' j)
    have h4 : 0 ≤ mq i' * I.val i' j :=
      mul_nonneg (by simp only [hmq]; linarith [(hm i').1, (hq i').1]) (hv0 i' j)
    rcases le_or_gt 1 β with hb | hb
    · have : (1 - β) * (mq i' * I.val i' j) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) h4
      have : 0 ≤ mq i * I.val i j := le_trans (mul_nonneg (by linarith [(hm i).1]) (hv0 i j)) h2
      linarith
    · have h5 : (1 - β) * (mq i' * I.val i' j) ≤ (1 - β) * ((1 + β / 2) * (m i' * I.val i' j)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h6 : (1 - β) * ((1 + β / 2) * (m i' * I.val i' j)) ≤ m i' * I.val i' j := by
        have : (1 - β) * (1 + β / 2) ≤ 1 := by nlinarith
        nlinarith
      linarith
  · -- approximate RoS
    rcases le_or_gt 1 β with hb | hb
    · have : (1 - β) * ∑ j, (y i j : ℝ) * I.highestOther mq i j ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (hyq0 i)
      linarith [hyv0 i]
    · rcases (le_trans (hP0 i) (hPV i)).lt_or_eq with hVp | hV0
      · have h1 := (abs_le.1 (hXq i)).2
        have h2 := (abs_le.1 (hXv i)).1
        have hE8' : 8 * E ≤ β * V i := by
          have := hδV i hVp
          have : min 1 β * δ0 ≤ β * V i :=
            mul_le_mul (min_le_right _ _) this hδ0.le hβ.le
          linarith
        exact RAE.alg_ros β (P i) (V i) E _ _ hβ hb (hPV i) (hP0 i)
          (by linarith [hxq i]) (by linarith) hE8' hE0
      · rw [(hzero i hV0.symm).1, mul_zero]; exact hyv0 i
  · -- approximate maximal pacing
    have hmi : m i ≠ I.M := by
      intro h; apply hi; simp only [hmq]
      exact le_antisymm (hq i).2.2.1 (by rw [← h]; exact (hq i).1)
    have hVPi := hVP i hmi
    rcases (hP0 i).lt_or_eq with hPp | hP0'
    · have h1 := (abs_le.1 (hXv i)).2
      have h2 := (abs_le.1 (hXp i)).1
      have hE8' : 8 * E ≤ min 1 β * P i := by
        have := mul_le_mul_of_nonneg_left (hδP i hPp) hmin.le
        linarith
      exact RAE.alg_pace β (P i) E _ _ hβ (by linarith) (by linarith [hyq i]) hE8' hE0 (hP0 i)
    · have hV0 : V i = 0 := by rw [hVPi, ← hP0']
      rw [(hzero i hV0).2]
      exact mul_nonneg (by linarith) (hyq0 i)
