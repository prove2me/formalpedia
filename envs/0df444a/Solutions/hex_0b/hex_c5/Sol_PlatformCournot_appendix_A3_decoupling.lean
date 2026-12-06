-- Prove2me | solution 1 for PlatformCournot.appendix_A3_decoupling
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T18:56:52.695682+00:00
-- url     : https://prove2.me/submissions/8a9d8f68-2347-4839-bc23-b0653b364af2

import Mathlib
import Definitions.hex_95.hex_ac.Def_PlatformCournot_IsNash
import Definitions.hex_e9.hex_a9.Def_PlatformCournot_socialWelfare
import Definitions.hex_e7.hex_d0.Def_PlatformCournot_linearCost

namespace PlatformCournot.A3Decoupling

open PlatformCournot

lemma sum_update_aux {m : ℕ} (G : Fin m → ℝ → ℝ) (v : Fin m → ℝ) (j : Fin m) (y : ℝ) :
    ∑ k, G k (Function.update v j y k) = ∑ k, G k (v k) + (G j y - G j (v j)) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have : ∑ k ∈ Finset.univ.erase j, G k (Function.update v j y k) =
      ∑ k ∈ Finset.univ.erase j, G k (v k) :=
    Finset.sum_congr rfl (fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  rw [this]; simp; ring

lemma demand_update {n m : ℕ} (q : Fin n → Fin m → ℝ) (i : Fin n) (x : Fin m → ℝ) (k : Fin m) :
    demand (Function.update q i x) k = demand q k - q i k + x k := by
  unfold demand
  have : ∀ l, Function.update q i x l k = q l k + if l = i then x k - q i k else 0 := by
    intro l; by_cases h : l = i
    · subst h; simp
    · simp [h]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- Best-response characterization of the market-`j` column of a Nash equilibrium. -/
lemma column_formula {n m : ℕ} (D : AffineDemand m) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (E : Set (Fin n × Fin m)) (q : Fin n → Fin m → ℝ)
    (hq : IsNash D (fun i => linearCost (c i)) E q) (j : Fin m) (hE : ∀ i, (i, j) ∈ E)
    (i : Fin n) : D.β j * q i j = max (D.α j - D.β j * demand q j - c i) 0 := by
  obtain ⟨hfeas, hdev⟩ := hq
  have hnn : ∀ k, 0 ≤ q i k := fun k => (hfeas i k).1
  have hβ := D.β_pos j
  set t := q i j with ht
  set d := demand q j with hd
  set e := D.α j - D.β j * d - c i with he
  -- the one-market deviation inequality
  have key : ∀ y, 0 ≤ y →
      y * (D.α j - D.β j * (d - t + y)) - c i * y ≤ t * (D.α j - D.β j * d) - c i * t := by
    intro y hy
    have hx : Function.update (q i) j y ∈ feasibleSupply E i := by
      intro k
      by_cases hk : k = j
      · subst hk; simp [hy, hE i]
      · simp only [Function.update_of_ne hk]; exact hfeas i k
    have h := hdev i _ hx
    simp only [payoff, Function.update_self, supply, demand_update, AffineDemand.price] at h
    set G : Fin m → ℝ → ℝ := fun k s => s * (D.α k - D.β k * (demand q k - q i k + s)) with hG
    have h1 := sum_update_aux G (q i) j y
    have h2 := sum_update_aux (fun _ s => s) (q i) j y
    have hS : 0 ≤ ∑ k, q i k := Finset.sum_nonneg (fun k _ => hnn k)
    have hS' : 0 ≤ ∑ k, q i k + (y - q i j) := by
      have := Finset.sum_nonneg (fun k (_ : k ∈ Finset.univ) =>
        (show 0 ≤ Function.update (q i) j y k by
          by_cases hk : k = j
          · subst hk; simp [hy]
          · simp [Function.update_of_ne hk, hnn k]))
      simpa [h2] using this
    simp only [hG] at h1
    unfold linearCost at h
    rw [h1, h2, max_eq_left (mul_nonneg (hc i) hS'), max_eq_left (mul_nonneg (hc i) hS)] at h
    have hsum : ∑ x, q i x * (D.α x - D.β x * (demand q x - q i x + q i x)) =
        ∑ x, q i x * (D.α x - D.β x * demand q x) := by
      congr 1; ext k; ring
    rw [hsum] at h
    rw [hd, ht]; linear_combination h
  have ht0 : 0 ≤ t := hnn j
  by_cases hpos : 0 ≤ D.β j * t + e
  · have hy0 : 0 ≤ (t + e / D.β j) / 2 := by
      have : 0 ≤ t + e / D.β j := by
        have : t + e / D.β j = (D.β j * t + e) / D.β j := by field_simp
        rw [this]; exact div_nonneg hpos hβ.le
      linarith
    have h := key _ hy0
    have hy : D.β j * ((t + e / D.β j) / 2) = (D.β j * t + e) / 2 := by field_simp
    have hsq : (D.β j * t - e) ^ 2 ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left (sub_nonpos.mpr h) hβ.le
      nlinarith [hmul, hy]
    have heq : D.β j * t = e := by nlinarith [sq_nonneg (D.β j * t - e)]
    rw [← heq, max_eq_left (mul_nonneg hβ.le ht0)]
  · replace hpos := not_le.mp hpos
    have hbt : 0 ≤ D.β j * t := mul_nonneg hβ.le ht0
    have h := key (t / 2) (by linarith)
    have ht' : t = 0 := by
      by_contra hne
      have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hne)
      nlinarith [mul_pos htp hβ]
    rw [ht', mul_zero, max_eq_right (by linarith)]

lemma column_unique {n : ℕ} (α β : ℝ) (hβ : 0 < β) (c : Fin n → ℝ) (x x' : Fin n → ℝ)
    (hx : ∀ i, β * x i = max (α - β * ∑ l, x l - c i) 0)
    (hx' : ∀ i, β * x' i = max (α - β * ∑ l, x' l - c i) 0) : x = x' := by
  have mono : ∀ y y' : Fin n → ℝ,
      (∀ i, β * y i = max (α - β * ∑ l, y l - c i) 0) →
      (∀ i, β * y' i = max (α - β * ∑ l, y' l - c i) 0) →
      ∑ l, y l ≤ ∑ l, y' l → ∑ l, y' l ≤ ∑ l, y l := by
    intro y y' hy hy' hle
    apply Finset.sum_le_sum
    intro i _
    have : β * y' i ≤ β * y i := by
      rw [hy i, hy' i]
      exact max_le_max (by nlinarith) le_rfl
    exact le_of_mul_le_mul_left this hβ
  have hD : ∑ l, x l = ∑ l, x' l := by
    rcases le_total (∑ l, x l) (∑ l, x' l) with h | h
    · exact le_antisymm h (mono x x' hx hx' h)
    · exact le_antisymm (mono x' x hx' hx h) h
  funext i
  have := hx i
  rw [hD, ← hx' i] at this
  exact mul_left_cancel₀ hβ.ne' this

lemma sw_eq {n m : ℕ} (D : AffineDemand m) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (q : Fin n → Fin m → ℝ) (hq : ∀ i k, 0 ≤ q i k) :
    socialWelfare D (fun i => linearCost (c i)) q =
      ∑ k, ((∫ z in (0 : ℝ)..(∑ i, q i k), D.price k z) - ∑ i, c i * q i k) := by
  unfold socialWelfare linearCost supply demand
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  beta_reduce
  rw [max_eq_left (mul_nonneg (hc i) (Finset.sum_nonneg (fun k _ => hq i k))), Finset.mul_sum]

end PlatformCournot.A3Decoupling

open PlatformCournot PlatformCournot.A3Decoupling in
theorem solution {n m : ℕ} (D : PlatformCournot.AffineDemand m) (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (q : Fin n → Fin m → ℝ)
    (hq : PlatformCournot.IsNash D (fun i => PlatformCournot.linearCost (c i)) Set.univ q)
    (qj : Fin m → Fin n → Fin m → ℝ)
    (hqj : ∀ j, PlatformCournot.IsNash D (fun i => PlatformCournot.linearCost (c i))
      (Set.univ ×ˢ {j}) (qj j)) :
    PlatformCournot.socialWelfare D (fun i => PlatformCournot.linearCost (c i)) q =
      ∑ j, PlatformCournot.socialWelfare D (fun i => PlatformCournot.linearCost (c i)) (qj j) := by
  have hqn : ∀ i k, 0 ≤ q i k := fun i k => (hq.1 i k).1
  have hqjn : ∀ j i k, 0 ≤ qj j i k := fun j i k => ((hqj j).1 i k).1
  have hzero : ∀ j i k, k ≠ j → qj j i k = 0 := by
    intro j i k hk
    exact ((hqj j).1 i k).2 (by simp [hk])
  have hcol : ∀ j i, q i j = qj j i j := by
    intro j i
    have h1 := column_formula D c hc _ q hq j (fun _ => Set.mem_univ _)
    have h2 := column_formula D c hc _ (qj j) (hqj j) j (fun _ => by simp)
    have := column_unique (D.α j) (D.β j) (D.β_pos j) c (fun i => q i j) (fun i => qj j i j)
      (fun i => h1 i) (fun i => h2 i)
    exact congrFun this i
  rw [sw_eq D c hc q hqn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sw_eq D c hc (qj j) (hqjn j), Finset.sum_eq_single j]
  · simp only [hcol]
  · intro k _ hk
    simp [hzero j _ k hk]
  · simp
