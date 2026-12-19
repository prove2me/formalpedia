-- Prove2me | solution 1 for MixedPB.bos_not_alpha_efficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:05:32.470212+00:00
-- url     : https://prove2.me/submissions/31743774-35e1-4cf5-9e8b-787f67bff6f0

import Theorems.hex_c8.hex_c5.Thm_MixedPB_exists_bos_outcome
import Definitions.hex_70.hex_76.Def_MixedPB_Efficiency
set_option autoImplicit false
open MixedPB

namespace BOSIneffAux

/-- `s` group voters approve the five shared projects `g₀,…,g₄` (cost `s` each); the `m`
remaining voters each approve one private project `r_j` (cost `1`). Budget `s + m`. -/
def appr (s m : ℕ) (i : Fin (s + m)) : Finset (Fin (5 + m)) :=
  if h : i.val < s then Finset.univ.filter (fun p => p.val < 5)
  else {⟨5 + (i.val - s), by have := i.isLt; omega⟩}

lemma mem_appr' (s m : ℕ) (i : Fin (s + m)) (p : Fin (5 + m)) :
    p ∈ appr s m i ↔ (i.val < s ∧ p.val < 5) ∨ (s ≤ i.val ∧ p.val = 5 + (i.val - s)) := by
  unfold appr
  split_ifs with h
  · simp [h]
  · simp only [Finset.mem_singleton, Fin.ext_iff]; omega

noncomputable def inst (s m : ℕ) (hs : 2 ≤ s) : Instance (s + m) (Fin (5 + m)) where
  budget := (s : ℝ) + m
  approvals := appr s m
  cost := fun p => if p.val < 5 then (s : ℝ) else 1
  n_pos := by omega
  budget_pos := by have : (2 : ℝ) ≤ s := by exact_mod_cast hs
                   positivity
  cost_pos := fun p => by
    split_ifs
    · have : (2 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    · norm_num
  support_nonempty := fun p => by
    by_cases hp : p.val < 5
    · refine ⟨⟨0, by omega⟩, ?_⟩
      rw [Finset.mem_filter, mem_appr']
      exact ⟨Finset.mem_univ _, Or.inl ⟨by simp; omega, hp⟩⟩
    · refine ⟨⟨s + (p.val - 5), by have := p.isLt; omega⟩, ?_⟩
      rw [Finset.mem_filter, mem_appr']
      exact ⟨Finset.mem_univ _, Or.inr ⟨by simp, by simp; omega⟩⟩

variable {s m : ℕ} {hs : 2 ≤ s}

lemma mem_appr (i : Fin (s + m)) (p : Fin (5 + m)) :
    p ∈ (inst s m hs).approvals i ↔
      (i.val < s ∧ p.val < 5) ∨ (s ≤ i.val ∧ p.val = 5 + (i.val - s)) := by
  exact mem_appr' s m i p

lemma cost_g (p : Fin (5 + m)) (hp : p.val < 5) : (inst s m hs).cost p = s := by
  show (if p.val < 5 then (s : ℝ) else 1) = s; rw [if_pos hp]
lemma cost_r (p : Fin (5 + m)) (hp : ¬ p.val < 5) : (inst s m hs).cost p = 1 := by
  show (if p.val < 5 then (s : ℝ) else 1) = 1; rw [if_neg hp]

lemma supp_g (p : Fin (5 + m)) (hp : p.val < 5) :
    supporters (inst s m hs) p = Finset.univ.filter fun i : Fin (s + m) => i.val < s := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, mem_appr]; omega

lemma supp_r (p : Fin (5 + m)) (hp : ¬ p.val < 5) :
    supporters (inst s m hs) p = {⟨s + (p.val - 5), by have := p.isLt; omega⟩} := by
  ext i; simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and, mem_appr,
    Finset.mem_singleton, Fin.ext_iff]; omega

lemma card_group : (Finset.univ.filter fun i : Fin (s + m) => i.val < s).card = s := by
  have : (Finset.univ.filter fun i : Fin (s + m) => i.val < s) =
      Finset.univ.map (Fin.castAddEmb m) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castAddEmb_apply]
    constructor
    · intro h; exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Once the group budgets are zero, no shared project is ever bought again. -/
lemma no_more_g (B : ℝ) (b bf : Fin (s + m) → ℝ) (S T : Finset (Fin (5 + m)))
    (h : BOSRun (inst s m hs) B b S bf T) :
    (∀ i : Fin (s + m), i.val < s → b i = 0) → ∀ q ∈ T, q.val < 5 → q ∈ S := by
  induction h with
  | stop b S _ => intro _ q hq _; exact hq
  | step b S bf T p α ρ haff hbos hmin hrest ih =>
    intro hb q hqT hq5
    have hp : ¬ p.val < 5 := by
      intro hp
      obtain ⟨hα0, _, hρ, heq⟩ := hbos
      rw [supp_g p hp, cost_g p hp] at heq
      have : ∑ i ∈ Finset.univ.filter (fun i : Fin (s + m) => i.val < s), min (b i) (α * ρ * s) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        rw [hb i (Finset.mem_filter.mp hi).2]
        exact min_eq_left (by have : (0 : ℝ) ≤ s := Nat.cast_nonneg _; positivity)
      rw [this] at heq
      have : (0 : ℝ) < s := by have : (2 : ℝ) ≤ s := by exact_mod_cast hs
                               linarith
      nlinarith
    have hb' : ∀ i : Fin (s + m), i.val < s → bosUpdate (inst s m hs) b p ρ i = 0 := by
      intro i hi
      unfold bosUpdate
      rw [if_neg]
      · exact hb i hi
      · rw [supp_r p hp, Finset.mem_singleton, Fin.ext_iff]; simp; omega
    have := ih hb' q hqT hq5
    rw [Finset.mem_insert] at this
    rcases this with rfl | h
    · exact absurd hq5 hp
    · exact h

/-- Every BOS run from equal budgets `1` buys exactly one shared project. -/
lemma one_g (bf : Fin (s + m) → ℝ) (T : Finset (Fin (5 + m)))
    (h : BOSRun (inst s m hs) (inst s m hs).budget (fun _ => 1) ∅ bf T) :
    ∃ g : Fin (5 + m), ∀ q ∈ T, q.val < 5 → q = g := by
  have hs0 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have g0 : Fin (5 + m) := ⟨0, by omega⟩
  have aff0 : AffordableAt (inst s m hs) (inst s m hs).budget ∅ ⟨0, by omega⟩ := by
    refine ⟨by simp, ?_⟩
    simp only [costSet, Finset.sum_empty, zero_add]
    rw [cost_g _ (by simp)]
    show (s : ℝ) ≤ s + m
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have bos0 : BOSAffordable (inst s m hs) (fun _ => 1) ⟨0, by omega⟩ 1 (1 / s) := by
    refine ⟨by norm_num, le_rfl, by positivity, ?_⟩
    rw [supp_g _ (by simp), cost_g _ (by simp)]
    have e : (1 : ℝ) * (1 / s) * s = 1 := by field_simp
    rw [e]
    simp only [min_self, Finset.sum_const, card_group, nsmul_eq_mul, mul_one, one_mul]
  cases h with
  | stop _ _ hstop =>
    exfalso
    rcases hstop with hex | hnone
    · have := hex ⟨0, by omega⟩ (by simp)
      linarith [aff0.2]
    · have := hnone _ aff0 ⟨0, by omega⟩ (by rw [supp_g _ (by simp)]; simp; omega)
      norm_num at this
  | step _ _ _ _ p α ρ haff hbos hmin hrest =>
    have hr := hmin _ 1 (1 / s) aff0 bos0
    have hp : p.val < 5 := by
      by_contra hp
      obtain ⟨hα0, hα1, hρ, heq⟩ := hbos
      rw [supp_r p hp, cost_r p hp, Finset.sum_singleton] at heq
      simp only [mul_one] at heq
      have hge : 1 ≤ ρ / α := by
        rcases le_total 1 (α * ρ) with h1 | h1
        · rw [min_eq_left h1] at heq
          have hα : α = 1 := heq
          subst hα
          simpa using h1
        · rw [min_eq_right h1] at heq
          have hρ1 : ρ = 1 := by
            have : α * (ρ - 1) = 0 := by linarith
            rcases mul_eq_zero.mp this with h | h
            · linarith
            · linarith
          rw [hρ1, le_div_iff₀ hα0]; linarith
      have : (1 : ℝ) / s < 1 := by rw [div_lt_one (by linarith)]; linarith
      rw [div_one] at hr
      linarith
    refine ⟨p, fun q hqT hq5 => ?_⟩
    have hzero : ∀ i : Fin (s + m), i.val < s → bosUpdate (inst s m hs) (fun _ => 1) p ρ i = 0 := by
      intro i hi
      unfold bosUpdate
      rw [if_pos (by rw [supp_g p hp]; simp; exact hi)]
      obtain ⟨hα0, hα1, hρ, heq⟩ := hbos
      rw [supp_g p hp, cost_g p hp] at heq
      simp only [Finset.sum_const, card_group, nsmul_eq_mul] at heq
      rw [cost_g p hp]
      have hρs : 1 ≤ ρ * s := by
        rcases le_total 1 (α * ρ * s) with h1 | h1
        · rw [min_eq_left h1] at heq
          have : α = 1 := by
            have : α * s = s * 1 := heq
            have hsne : (s : ℝ) ≠ 0 := by linarith
            field_simp at this; linarith
          subst this; linarith
        · rw [min_eq_right h1] at heq
          have : α * s * (1 - ρ * s) = 0 := by nlinarith
          rcases mul_eq_zero.mp this with h | h
          · nlinarith
          · linarith
      exact max_eq_left (by linarith)
    have := no_more_g _ _ _ _ _ hrest hzero q hqT hq5
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · exact h
    · exact absurd h (Finset.notMem_empty _)

/-- Per-voter bound: a set with at most two shared projects gives a group voter at most `2s`
and a private voter at most `1`. -/
lemma sat_le (T : Finset (Fin (5 + m))) (g g' : Fin (5 + m))
    (hT : ∀ q ∈ T, q.val < 5 → q = g ∨ q = g') (i : Fin (s + m)) :
    costSatisfaction (inst s m hs) i T ≤ if i.val < s then 2 * (s : ℝ) else 1 := by
  have hs0 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  unfold costSatisfaction costSet
  split_ifs with hi
  · have hsub : T ∩ (inst s m hs).approvals i ⊆ {g, g'} := by
      intro q hq
      rw [Finset.mem_inter, mem_appr] at hq
      have hq5 : q.val < 5 := by rcases hq.2 with h | h <;> omega
      rcases hT q hq.1 hq5 with rfl | rfl <;> simp
    have hgs : ∀ q ∈ T ∩ (inst s m hs).approvals i, (inst s m hs).cost q = s := by
      intro q hq
      rw [Finset.mem_inter, mem_appr] at hq
      exact cost_g q (by rcases hq.2 with h | h <;> omega)
    rw [Finset.sum_congr rfl hgs, Finset.sum_const, nsmul_eq_mul]
    have hc : (T ∩ (inst s m hs).approvals i).card ≤ 2 :=
      le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
    have : ((T ∩ (inst s m hs).approvals i).card : ℝ) ≤ 2 := by exact_mod_cast hc
    nlinarith
  · have hsub : T ∩ (inst s m hs).approvals i ⊆ {⟨5 + (i.val - s), by have := i.isLt; omega⟩} := by
      intro q hq
      rw [Finset.mem_inter, mem_appr] at hq
      rw [Finset.mem_singleton, Fin.ext_iff]
      rcases hq.2 with h | h
      · omega
      · exact h.2
    calc ∑ q ∈ T ∩ (inst s m hs).approvals i, (inst s m hs).cost q
        ≤ ∑ q ∈ ({⟨5 + (i.val - s), by have := i.isLt; omega⟩} : Finset (Fin (5 + m))), (inst s m hs).cost q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ((inst s m hs).cost_pos q).le
      _ = 1 := by rw [Finset.sum_singleton, cost_r _ (by simp)]

lemma sum_split (f : Fin (s + m) → ℝ) (a c : ℝ) (hf : ∀ i, f i = if i.val < s then a else c) :
    ∑ i, f i = s * a + m * c := by
  rw [Fin.sum_univ_add]
  have h1 : ∀ i : Fin s, f (Fin.castAdd m i) = a := fun i => by rw [hf]; simp
  have h2 : ∀ i : Fin m, f (Fin.natAdd s i) = c := fun i => by rw [hf]; simp
  simp only [h1, h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma welfare_le (T : Finset (Fin (5 + m))) (g g' : Fin (5 + m))
    (hT : ∀ q ∈ T, q.val < 5 → q = g ∨ q = g') :
    welfare (inst s m hs) T ≤ s * (2 * s) + m := by
  unfold welfare
  calc ∑ i, costSatisfaction (inst s m hs) i T
      ≤ ∑ i : Fin (s + m), (if i.val < s then 2 * (s : ℝ) else 1) :=
        Finset.sum_le_sum fun i _ => sat_le T g g' hT i
    _ = s * (2 * s) + m * 1 := sum_split _ _ _ fun _ => rfl
    _ = s * (2 * s) + m := by ring

/-- The five shared projects. -/
def G5 : Finset (Fin (5 + m)) := Finset.univ.filter fun p => p.val < 5

lemma G5_card : (G5 (m := m)).card = 5 := by
  have : (G5 (m := m)) = Finset.univ.map (Fin.castAddEmb m) := by
    ext p; simp only [G5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castAddEmb_apply]
    constructor
    · intro h; exact ⟨⟨p.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; simp
  rw [this, Finset.card_map, Finset.card_univ, Fintype.card_fin]

lemma G5_cost : costSet (inst s m hs) G5 = 5 * s := by
  unfold costSet
  have : ∀ q ∈ (G5 (m := m)), (inst s m hs).cost q = s := fun q hq =>
    cost_g (hs := hs) q (by simpa [G5] using hq)
  rw [Finset.sum_congr rfl this, Finset.sum_const, G5_card, nsmul_eq_mul]; norm_num

lemma G5_welfare : (s : ℝ) * (5 * s) ≤ welfare (inst s m hs) G5 := by
  unfold welfare
  have hge : ∀ i : Fin (s + m), (if i.val < s then 5 * (s : ℝ) else 0) ≤ costSatisfaction (inst s m hs) i G5 := by
    intro i
    split_ifs with hi
    · unfold costSatisfaction
      have : G5 ∩ (inst s m hs).approvals i = G5 := by
        ext q; simp only [Finset.mem_inter, mem_appr, G5, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · exact fun h => h.1
        · intro h; exact ⟨h, Or.inl ⟨hi, h⟩⟩
      rw [this, G5_cost]
    · unfold costSatisfaction costSet
      exact Finset.sum_nonneg fun q _ => ((inst s m hs).cost_pos q).le
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hge i
  rw [sum_split _ (5 * (s : ℝ)) 0 fun _ => rfl] at this
  linarith

end BOSIneffAux

open BOSIneffAux in
theorem solution (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q →
        ¬ EfficientUpToOne I (α * I.budget) Q := by
  obtain ⟨s, hs5, hs2⟩ : ∃ s : ℕ, 5 / α ≤ s ∧ 2 ≤ s := by
    obtain ⟨k, hk⟩ := exists_nat_ge (5 / α)
    exact ⟨k + 2, by push_cast; linarith, by omega⟩
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hαs : 5 ≤ α * s := by rw [div_le_iff₀ hα0] at hs5; linarith
  set m := s * s with hm
  have hb : ∀ i : Fin (s + m), (inst s m hs2).budget / ((s + m : ℕ) : ℝ) = 1 := by
    intro i; show ((s : ℝ) + m) / ((s + m : ℕ) : ℝ) = 1
    push_cast; exact div_self (by positivity)
  have hbf : (fun _ : Fin (s + m) => (inst s m hs2).budget / ((s + m : ℕ) : ℝ)) = fun _ => 1 := by
    funext i; exact hb i
  refine ⟨s + m, 5 + m, inst s m hs2, ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := exists_bos_outcome (inst s m hs2) (inst s m hs2).budget
      (fun _ => (inst s m hs2).budget / ((s + m : ℕ) : ℝ)) (fun i => by rw [hb i]; norm_num) ∅
    exact ⟨Q, hQ⟩
  · rintro Q ⟨bf, hQ⟩ heff
    rw [hbf] at hQ
    obtain ⟨g, hg⟩ := one_g bf Q hQ
    have hmR : ((m : ℕ) : ℝ) = (s : ℝ) * s := by rw [hm]; push_cast; ring
    have hfeas : FeasibleAt (inst s m hs2) (α * (inst s m hs2).budget) G5 := by
      unfold FeasibleAt; rw [G5_cost]
      show 5 * (s : ℝ) ≤ α * ((s : ℝ) + m)
      rw [hmR]; nlinarith
    have hopt := G5_welfare (hs := hs2) (m := m)
    rcases heff with hall | ⟨p, _, hp⟩
    · have h1 := hall G5 hfeas
      have h2 := welfare_le (hs := hs2) Q g g fun q hq h5 => Or.inl (hg q hq h5)
      rw [hmR] at h2; nlinarith
    · have h1 := hp G5 hfeas
      have h2 := welfare_le (hs := hs2) (insert p Q) g p (by
        intro q hq h5
        rw [Finset.mem_insert] at hq
        rcases hq with rfl | hq
        · exact Or.inr rfl
        · exact Or.inl (hg q hq h5))
      rw [hmR] at h2; nlinarith

