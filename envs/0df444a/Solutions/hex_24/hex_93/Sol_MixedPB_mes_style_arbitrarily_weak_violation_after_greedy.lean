-- Prove2me | solution 1 for MixedPB.mes_style_arbitrarily_weak_violation_after_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:20:11.282044+00:00
-- url     : https://prove2.me/submissions/51a2f866-b0be-4773-9b8d-4208d5c4a5d8

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_a0.hex_8e.Def_MixedPB_NullMESStyle

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace P7W

/-! Parametric MES-Style family.  Voters `Fin (4s+2)`: commons `[0,s)`, victims `[s,3s+1)`
(victim `s+j` owns project `g_j`), and voters `[3s+1,4s+2)` approving nothing.  Projects
`Fin (2s+1+2k)`: `g_j` (`j < 2s+1`, cost `1`, approved by the commons and victim `s+j`) and
`2k` tiny projects (cost `1/k`) approved by the victims `[2s+1,3s+1)` (the group `N*`). -/

variable (s k : ℕ)

def appr (i : Fin (4 * s + 2)) : Finset (Fin (2 * s + 1 + 2 * k)) :=
  Finset.univ.filter fun j =>
    (i.val < s ∧ j.val < 2 * s + 1) ∨ (i.val = s + j.val ∧ j.val < 2 * s + 1) ∨
      (2 * s + 1 ≤ i.val ∧ i.val < 3 * s + 1 ∧ 2 * s + 1 ≤ j.val)

def cst (j : Fin (2 * s + 1 + 2 * k)) : ℝ := if j.val < 2 * s + 1 then 1 else 1 / (k : ℝ)

variable {s k}

def I (hs : 0 < s) (hk : 0 < k) : Instance (4 * s + 2) (Fin (2 * s + 1 + 2 * k)) where
  budget := 4 * s + 2
  approvals := appr s k
  cost := cst s k
  n_pos := by omega
  budget_pos := by positivity
  cost_pos := fun j => by
    unfold cst; split_ifs
    · norm_num
    · have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
  support_nonempty := fun j => by
    by_cases h : j.val < 2 * s + 1
    · exact ⟨⟨s + j.val, by omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨2 * s + 1, by omega⟩, by simp [appr]; omega⟩

variable (hs : 0 < s) (hk : 0 < k)

theorem mem_appr (i : Fin (4 * s + 2)) (j : Fin (2 * s + 1 + 2 * k)) :
    j ∈ (I hs hk).approvals i ↔
      ((i.val < s ∧ j.val < 2 * s + 1) ∨ (i.val = s + j.val ∧ j.val < 2 * s + 1) ∨
        (2 * s + 1 ≤ i.val ∧ i.val < 3 * s + 1 ∧ 2 * s + 1 ≤ j.val)) := by
  simp [I, appr]

theorem cost_eq (j : Fin (2 * s + 1 + 2 * k)) :
    (I hs hk).cost j = if j.val < 2 * s + 1 then 1 else 1 / (k : ℝ) := rfl

theorem budget_eq : (I hs hk).budget = 4 * s + 2 := by simp [I]

theorem mem_supp (j : Fin (2 * s + 1 + 2 * k)) (i : Fin (4 * s + 2)) :
    i ∈ supporters (I hs hk) j ↔
      ((i.val < s ∧ j.val < 2 * s + 1) ∨ (i.val = s + j.val ∧ j.val < 2 * s + 1) ∨
        (2 * s + 1 ≤ i.val ∧ i.val < 3 * s + 1 ∧ 2 * s + 1 ≤ j.val)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr hs hk i j

theorem card_filter_lt (N a : ℕ) (h : a ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.val < a)).card = a := by
  have : (Finset.univ.filter (fun j : Fin N => j.val < a)).map Fin.valEmbedding =
      Finset.range a := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨b, h1, rfl⟩; exact h1
    · intro h1; exact ⟨⟨x, by omega⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]

theorem card_filter_Ico (N a b : ℕ) (h : b ≤ N) :
    (Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b)).card = b - a := by
  have : (Finset.univ.filter (fun j : Fin N => a ≤ j.val ∧ j.val < b)).map Fin.valEmbedding =
      Finset.Ico a b := by
    ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨c, h1, rfl⟩; exact h1
    · intro h1; exact ⟨⟨x, by omega⟩, h1, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]

/-! ### The MES-Style run in the order `g_0, g_1, …` -/

/-- Remaining budget after processing `g_0, …, g_{j-1}`. -/
def rem (j : ℕ) (i : Fin (4 * s + 2)) : ℝ :=
  if i.val < s then (if j ≤ s + 1 then 1 - (j : ℝ) / (s + 1) else 0)
  else if i.val < 3 * s + 1 then
    (if i.val - s < j then (if i.val - s ≤ s then 1 - 1 / ((s : ℝ) + 1) else 0) else 1)
  else 1

def st (j : ℕ) : MESStyleState (4 * s + 2) (Fin (2 * s + 1 + 2 * k)) :=
  ⟨Finset.univ.filter (fun p => p.val < j), rem (s := s) j, fun i => 1 - rem (s := s) j i⟩

theorem st_zero : st (k := k) 0 = mesStyleStart (n := 4 * s + 2) (4 * s + 2) := by
  have hn : ((4 * s + 2 : ℕ) : ℝ) = 4 * s + 2 := by push_cast; ring
  simp only [st, mesStyleStart, MESStyleState.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · ext p; simp
  · funext i; unfold rem
    rw [hn, div_self (by positivity)]
    split_ifs <;> first | omega | simp
  · funext i; unfold rem
    split_ifs <;> first | omega | simp

theorem rem_nonneg (j : ℕ) (i : Fin (4 * s + 2)) : 0 ≤ rem (s := s) j i := by
  unfold rem
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  split_ifs with h1 h2 h3 h4 h5
  · rw [sub_nonneg, div_le_one hs1]; exact_mod_cast h2
  · exact le_rfl
  · rw [sub_nonneg, div_le_one hs1]; linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

theorem rem_le_one (j : ℕ) (i : Fin (4 * s + 2)) : rem (s := s) j i ≤ 1 := by
  unfold rem
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  split_ifs <;> first | (simp only [sub_le_self_iff]; positivity) | norm_num

theorem rem_common (j : ℕ) (i : Fin (4 * s + 2)) (hi : i.val < s) :
    rem (s := s) j i = if j ≤ s + 1 then 1 - (j : ℝ) / (s + 1) else 0 := by
  unfold rem; rw [if_pos hi]

theorem rem_done (j : ℕ) (i : Fin (4 * s + 2)) (h1 : s ≤ i.val) (h2 : i.val < 3 * s + 1)
    (h3 : i.val - s < j) :
    rem (s := s) j i = if i.val - s ≤ s then 1 - 1 / ((s : ℝ) + 1) else 0 := by
  unfold rem; rw [if_neg (show ¬ i.val < s by omega), if_pos h2, if_pos h3]

theorem rem_todo (j : ℕ) (i : Fin (4 * s + 2)) (h1 : s ≤ i.val) (h3 : j ≤ i.val - s) :
    rem (s := s) j i = 1 := by
  unfold rem; rw [if_neg (show ¬ i.val < s by omega)]
  split_ifs <;> first | omega | rfl

/-- The rate of the `j`-th step: `1/(s+1)` while the commons can pay, `1` afterwards. -/
def ρ (j : ℕ) : ℝ := if j ≤ s then 1 / ((s : ℝ) + 1) else 1

theorem step_rem (j : ℕ) (hj : j < 2 * s + 1) (i : Fin (4 * s + 2)) :
    rem (s := s) (j + 1) i =
      if i ∈ supporters (I hs hk) (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k)) then
        rem (s := s) j i - min (rem (s := s) j i) (ρ (s := s) j * (I hs hk).cost ⟨j, by omega⟩)
      else rem (s := s) j i := by
  have hc : (I hs hk).cost ⟨j, by omega⟩ = 1 := by
    rw [cost_eq, if_pos (show (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k)).val < 2 * s + 1 from hj)]
  rw [hc, mul_one]
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  by_cases hsupp : i ∈ supporters (I hs hk) (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k))
  · rw [if_pos hsupp]
    rw [mem_supp] at hsupp
    simp only at hsupp
    rcases hsupp with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨-, -, h⟩
    · -- a common voter
      rw [rem_common j i hi, rem_common (j + 1) i hi]
      unfold ρ
      by_cases hjs : j ≤ s
      · rw [if_pos (show j + 1 ≤ s + 1 by omega), if_pos (show j ≤ s + 1 by omega), if_pos hjs]
        have hle : 1 / ((s : ℝ) + 1) ≤ 1 - (j : ℝ) / (s + 1) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one hs1]
          have : (j : ℝ) ≤ s := by exact_mod_cast hjs
          linarith
        rw [min_eq_right hle]; push_cast; field_simp; ring
      · rw [if_neg (show ¬ j + 1 ≤ s + 1 by omega), if_neg hjs]
        by_cases hjs1 : j ≤ s + 1
        · rw [if_pos hjs1]
          have : (j : ℝ) = s + 1 := by exact_mod_cast (show j = s + 1 by omega)
          rw [this, div_self hs1.ne']; simp
        · rw [if_neg hjs1]; simp
    · -- the owner of `g_j`
      rw [rem_todo j i (by omega) (by omega), rem_done (j + 1) i (by omega) (by omega) (by omega)]
      unfold ρ
      by_cases hjs : j ≤ s
      · rw [if_pos (show i.val - s ≤ s by omega), if_pos hjs,
          min_eq_right (by rw [div_le_one hs1]; linarith)]
      · rw [if_neg (show ¬ i.val - s ≤ s by omega), if_neg hjs]; simp
    · omega
  · rw [if_neg hsupp]
    rw [mem_supp] at hsupp
    simp only at hsupp
    push_neg at hsupp
    obtain ⟨h1, h2, -⟩ := hsupp
    have hi : ¬ i.val < s := fun h => absurd (h1 h) (by omega)
    have hne : i.val ≠ s + j := fun h => absurd (h2 h) (by omega)
    unfold rem
    rw [if_neg hi, if_neg hi]
    by_cases hi3 : i.val < 3 * s + 1
    · rw [if_pos hi3, if_pos hi3]
      by_cases hlt : i.val - s < j
      · rw [if_pos hlt, if_pos (show i.val - s < j + 1 by omega)]
      · rw [if_neg hlt, if_neg (show ¬ i.val - s < j + 1 by omega)]
    · rw [if_neg hi3, if_neg hi3]

theorem supp_g (j : ℕ) (hj : j < 2 * s + 1) :
    supporters (I hs hk) (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k)) =
      Finset.univ.filter (fun i : Fin (4 * s + 2) => i.val < s) ∪ {⟨s + j, by omega⟩} := by
  ext i
  rw [mem_supp]
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Fin.ext_iff]
  omega

theorem sum_g (j : ℕ) (hj : j < 2 * s + 1) (f : Fin (4 * s + 2) → ℝ) :
    ∑ i ∈ supporters (I hs hk) (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k)), f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (4 * s + 2) => i.val < s), f i +
        f ⟨s + j, by omega⟩ := by
  rw [supp_g hs hk j hj, Finset.sum_union, Finset.sum_singleton]
  rw [Finset.disjoint_singleton_right]
  simp

theorem step (j : ℕ) (hj : j < 2 * s + 1) :
    MESStyleStep (I hs hk) (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k)) (st (k := k) j)
      (st (k := k) (j + 1)) := by
  have hc : (I hs hk).cost ⟨j, by omega⟩ = 1 := by
    rw [cost_eq, if_pos (show (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k)).val < 2 * s + 1 from hj)]
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  have hcomm : ∀ i : Fin (4 * s + 2), i.val < s →
      min (rem (s := s) j i) (ρ (s := s) j * 1) = if j ≤ s then 1 / ((s : ℝ) + 1) else 0 := by
    intro i hi
    rw [rem_common j i hi, mul_one]
    unfold ρ
    by_cases hjs : j ≤ s
    · rw [if_pos (show j ≤ s + 1 by omega), if_pos hjs, if_pos hjs]
      apply min_eq_right
      rw [le_sub_iff_add_le, ← add_div, div_le_one hs1]
      have : (j : ℝ) ≤ s := by exact_mod_cast hjs
      linarith
    · rw [if_neg hjs, if_neg hjs]
      by_cases hjs1 : j ≤ s + 1
      · rw [if_pos hjs1]
        have : (j : ℝ) = s + 1 := by exact_mod_cast (show j = s + 1 by omega)
        rw [this, div_self hs1.ne']; simp
      · rw [if_neg hjs1]; simp
  have hown : rem (s := s) j (⟨s + j, by omega⟩ : Fin (4 * s + 2)) = 1 :=
    rem_todo j _ (by simp) (by simp)
  have hcard : (Finset.univ.filter (fun i : Fin (4 * s + 2) => i.val < s)).card = s :=
    card_filter_lt _ _ (by omega)
  refine ⟨by simp [st], by ext p; simp [st, Fin.ext_iff]; omega, Or.inl ⟨?_, ρ (s := s) j, ⟨?_, ?_⟩, ?_, ?_⟩⟩
  · -- the supporters can fund `g_j`
    rw [hc, sum_g hs hk j hj]
    show (1 : ℝ) ≤ ∑ i ∈ _, rem (s := s) j i + rem (s := s) j _
    rw [hown]
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ.filter
      (fun i : Fin (4 * s + 2) => i.val < s)) => rem_nonneg (s := s) j i)
    linarith
  · unfold ρ; split_ifs <;> positivity
  · show ∑ i ∈ supporters (I hs hk) _, min (rem (s := s) j i) (ρ (s := s) j * (I hs hk).cost _) =
      (I hs hk).cost _
    rw [hc, sum_g hs hk j hj,
      Finset.sum_congr rfl (fun i hi => hcomm i (by simpa using hi)), Finset.sum_const, hcard,
      hown, nsmul_eq_mul]
    unfold ρ
    by_cases hjs : j ≤ s
    · rw [if_pos hjs, if_pos hjs, mul_one, min_eq_right (by rw [div_le_one hs1]; linarith)]
      field_simp
    · rw [if_neg hjs, if_neg hjs]; simp
  · funext i
    exact step_rem hs hk j hj i
  · funext i
    simp only [st]
    rw [step_rem hs hk j hj i]
    split_ifs <;> ring

theorem run_from (d : ℕ) : ∀ j, j + d = 2 * s + 1 →
    MESStyleRun (I hs hk) (st (k := k) j) (st (k := k) (2 * s + 1)) := by
  induction d with
  | zero =>
    intro j hj
    have : j = 2 * s + 1 := by omega
    subst this
    exact MESStyleRun.refl _
  | succ d ih =>
    intro j hj
    exact MESStyleRun.step _ _ _ _ (step hs hk j (by omega)) (ih (j + 1) (by omega))

/-- The pre-selected set: all projects `g_j`. -/
def P0 : Finset (Fin (2 * s + 1 + 2 * k)) := Finset.univ.filter (fun p => p.val < 2 * s + 1)

def πF (i : Fin (4 * s + 2)) : ℝ := 1 - rem (s := s) (2 * s + 1) i

def bF (i : Fin (4 * s + 2)) : ℝ := rem (s := s) (2 * s + 1) i

theorem mesStyle : IsMESStylePayment (I hs hk) (I hs hk).budget (P0 (k := k)) (πF (s := s)) := by
  refine ⟨st (k := k) (2 * s + 1), ?_, rfl, rfl⟩
  rw [budget_eq, ← st_zero]
  exact run_from hs hk (2 * s + 1) 0 (by omega)

/-! ### Costs and sums -/

theorem cost_g (p : Fin (2 * s + 1 + 2 * k)) (hp : p.val < 2 * s + 1) : (I hs hk).cost p = 1 := by
  rw [cost_eq, if_pos hp]

theorem cost_t (p : Fin (2 * s + 1 + 2 * k)) (hp : 2 * s + 1 ≤ p.val) :
    (I hs hk).cost p = 1 / (k : ℝ) := by
  rw [cost_eq, if_neg (show ¬ p.val < 2 * s + 1 by omega)]

theorem costSet_lt (j : ℕ) (hj : j ≤ 2 * s + 1) :
    costSet (I hs hk) (Finset.univ.filter (fun p : Fin (2 * s + 1 + 2 * k) => p.val < j)) = j := by
  unfold costSet
  rw [Finset.sum_congr rfl (fun p hp => cost_g hs hk p (by simp at hp; omega)), Finset.sum_const,
    card_filter_lt _ _ (by omega), nsmul_eq_mul, mul_one]

theorem costSet_P0 : costSet (I hs hk) (P0 (k := k)) = 2 * s + 1 := by
  unfold P0; rw [costSet_lt hs hk _ le_rfl]; push_cast; ring

theorem sum_rem_final : ∑ i, rem (s := s) (2 * s + 1) i = 2 * s + 1 := by
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  have key : ∀ i : Fin (4 * s + 2), rem (s := s) (2 * s + 1) i =
      (if s ≤ i.val ∧ i.val < 2 * s + 1 then (s : ℝ) / (s + 1) else 0) +
        (if 3 * s + 1 ≤ i.val then 1 else 0) := by
    intro i; unfold rem
    split_ifs <;> first | omega | (field_simp; ring) | simp
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib, Finset.sum_ite,
    Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const_zero, add_zero, add_zero,
    Finset.sum_const, Finset.sum_const, card_filter_Ico _ _ _ (by omega)]
  have hc2 : (Finset.univ.filter (fun i : Fin (4 * s + 2) => 3 * s + 1 ≤ i.val)).card = s + 1 := by
    have hT : (Finset.univ.filter (fun i : Fin (4 * s + 2) => 3 * s + 1 ≤ i.val)) =
        Finset.univ.filter (fun i : Fin (4 * s + 2) => 3 * s + 1 ≤ i.val ∧ i.val < 4 * s + 2) := by
      ext i; simp
    rw [hT, card_filter_Ico _ _ _ le_rfl]; omega
  rw [hc2, nsmul_eq_mul, nsmul_eq_mul, show 2 * s + 1 - s = s + 1 by omega]
  push_cast
  field_simp
  ring

/-! ### Greedy -/

theorem supp_card (p : Fin (2 * s + 1 + 2 * k)) :
    (supporters (I hs hk) p).card = if p.val < 2 * s + 1 then s + 1 else s := by
  split_ifs with hp
  · rw [supp_g hs hk p.val hp, Finset.card_union_of_disjoint (by simp), card_filter_lt _ _ (by omega),
      Finset.card_singleton]
  · have : supporters (I hs hk) p =
        Finset.univ.filter (fun i : Fin (4 * s + 2) => 2 * s + 1 ≤ i.val ∧ i.val < 3 * s + 1) := by
      ext i; rw [mem_supp]; simp; omega
    rw [this, card_filter_Ico _ _ _ (by omega)]; omega

theorem greedy_from (d : ℕ) : ∀ j, j + d = 2 * s + 1 →
    LargeTieGreedyRun (I hs hk) (2 * s + 1)
      (Finset.univ.filter (fun p : Fin (2 * s + 1 + 2 * k) => p.val < j)) (P0 (k := k)) := by
  have hk1 : (1 : ℝ) / k ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hk)]; exact_mod_cast hk
  induction d with
  | zero =>
    intro j hj
    have : j = 2 * s + 1 := by omega
    subst this
    apply LargeTieGreedyRun.stop
    intro p _
    rw [show (Finset.univ.filter (fun p : Fin (2 * s + 1 + 2 * k) => p.val < 2 * s + 1)) =
      P0 (k := k) by rfl, costSet_P0]
    have := (I hs hk).cost_pos p
    push_cast; linarith
  | succ d ih =>
    intro j hj
    have hins : insert (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k))
        (Finset.univ.filter (fun p : Fin (2 * s + 1 + 2 * k) => p.val < j)) =
        Finset.univ.filter (fun p : Fin (2 * s + 1 + 2 * k) => p.val < j + 1) := by
      ext p; simp [Fin.ext_iff]; omega
    have hS := costSet_lt hs hk j (by omega)
    refine LargeTieGreedyRun.step _ _ ⟨j, by omega⟩ ⟨⟨⟨by simp, ?_⟩, fun q _ => ?_⟩, fun q _ => ?_⟩
      (by rw [hins]; exact ih (j + 1) (by omega))
    · rw [hS, cost_g hs hk _ (by simp; omega)]
      have : (j : ℝ) + 1 ≤ 2 * s + 1 := by exact_mod_cast (show j + 1 ≤ 2 * s + 1 by omega)
      push_cast; linarith
    · have h1 := supp_card hs hk q
      have h2 := supp_card hs hk (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k))
      have hj' : j < 2 * s + 1 := by omega
      simp only [Fin.val_mk, if_pos hj'] at h2
      rw [h1, h2]; split_ifs <;> omega
    · rw [cost_g hs hk (⟨j, by omega⟩ : Fin (2 * s + 1 + 2 * k)) (by simp; omega), cost_eq]
      split_ifs
      · exact le_rfl
      · exact hk1

theorem greedy : IsLargeTieGreedyOutcome (I hs hk) (2 * s + 1) ∅ (P0 (k := k)) := by
  have := greedy_from hs hk (2 * s + 1) 0 (by omega)
  have h0 : (Finset.univ.filter (fun p : Fin (2 * s + 1 + 2 * k) => p.val < 0)) = ∅ := by
    ext p; simp
  rw [h0] at this
  exact this

/-! ### Profile, MES outcome, and the violation -/

theorem rebalanced_of_const (α L : ℝ) (π b : Fin (4 * s + 2) → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hsum : ∑ i, b i = α * (I hs hk).budget) (hL : ∀ i, π i + b i = L) :
    IsRebalanced (I hs hk) α π b := by
  refine ⟨⟨hb, hsum⟩, L, ⟨fun i => (hL i).ge, ⟨⟨0, by omega⟩, hL _⟩⟩, ?_⟩
  intro b' L' hb' hL'
  have hn : (0 : ℝ) < ((4 * s + 2 : ℕ) : ℝ) := by positivity
  have h1 : ∑ _i : Fin (4 * s + 2), L' ≤ ∑ i : Fin (4 * s + 2), (π i + b' i) :=
    Finset.sum_le_sum fun i _ => hL'.1 i
  have h2 : ∑ i : Fin (4 * s + 2), (π i + b' i) = ∑ i : Fin (4 * s + 2), (π i + b i) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hb'.2, hsum]
  rw [h2, Finset.sum_congr rfl (fun i _ => hL i)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  exact le_of_mul_le_mul_left h1 hn

theorem profile : IsPreallocationProfile (I hs hk) (P0 (k := k)) (1 / 2) (πF (s := s)) (bF (s := s)) := by
  have hsumb : ∑ i, bF (s := s) i = 2 * s + 1 := sum_rem_final
  refine ⟨by norm_num, ⟨fun i => by unfold πF; linarith [rem_le_one (s := s) (2 * s + 1) i], ?_⟩, ?_⟩
  · unfold πF
    rw [Finset.sum_sub_distrib, sum_rem_final, costSet_P0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; linarith
  · apply rebalanced_of_const hs hk (1 / 2) 1
    · intro i; exact rem_nonneg _ i
    · rw [hsumb, budget_eq]; ring
    · intro i; unfold πF bF; ring

theorem rem_final_Nstar (i : Fin (4 * s + 2)) (h1 : 2 * s + 1 ≤ i.val) (h2 : i.val < 3 * s + 1) :
    rem (s := s) (2 * s + 1) i = 0 := by
  rw [rem_done _ i (by omega) h2 (by omega), if_neg (show ¬ i.val - s ≤ s by omega)]

theorem mes : IsCostMESOutcome (I hs hk) (P0 (k := k)) (bF (s := s)) (P0 (k := k)) := by
  refine ⟨⟨P0, bF (s := s)⟩, MESRun.refl _, ?_, rfl⟩
  intro p hp
  have hp' : 2 * s + 1 ≤ p.val := by simp [P0] at hp; omega
  have hzero : SupporterFunds (I hs hk) ⟨P0 (k := k), bF (s := s)⟩ p = 0 := by
    unfold SupporterFunds
    apply Finset.sum_eq_zero
    intro i hi
    rw [mem_supp] at hi
    show rem (s := s) (2 * s + 1) i = 0
    rcases hi with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h1, h2, -⟩
    · omega
    · omega
    · exact rem_final_Nstar i h1 h2
  rw [hzero]; exact (I hs hk).cost_pos p

/-- The cohesive group `N*` and the tiny projects `T`. -/
def Nstar : Finset (Fin (4 * s + 2)) :=
  Finset.univ.filter (fun i => 2 * s + 1 ≤ i.val ∧ i.val < 3 * s + 1)

def Tset : Finset (Fin (2 * s + 1 + 2 * k)) := Finset.univ.filter (fun p => 2 * s + 1 ≤ p.val)

theorem costSet_sub_T (Q : Finset (Fin (2 * s + 1 + 2 * k))) (hQ : Q ⊆ Tset (k := k)) :
    costSet (I hs hk) Q = Q.card * (1 / k) := by
  unfold costSet
  rw [Finset.sum_congr rfl (fun p hp => cost_t hs hk p (by have := hQ hp; simp [Tset] at this; exact this)),
    Finset.sum_const, nsmul_eq_mul]

theorem card_T : (Tset (s := s) (k := k)).card = 2 * k := by
  have hT : Tset (s := s) (k := k) = Finset.univ.filter
      (fun p : Fin (2 * s + 1 + 2 * k) => 2 * s + 1 ≤ p.val ∧ p.val < 2 * s + 1 + 2 * k) := by
    ext p; simp [Tset]
  rw [hT, card_filter_Ico _ _ _ le_rfl]; omega

theorem costSet_T : costSet (I hs hk) (Tset (k := k)) = 2 := by
  rw [costSet_sub_T hs hk _ subset_rfl, card_T]
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  push_cast; field_simp

theorem sat_Nstar (i : Fin (4 * s + 2)) (hi : i ∈ Nstar (s := s)) :
    costSatisfaction (I hs hk) i (P0 (k := k)) = 1 := by
  simp only [Nstar, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  have : P0 (k := k) ∩ (I hs hk).approvals i = {⟨i.val - s, by omega⟩} := by
    ext p
    simp only [P0, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, mem_appr,
      Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [costSatisfaction, this, costSet, Finset.sum_singleton, cost_g hs hk _ (by simp; omega)]

theorem not_ejrk (l : ℕ) (hl : 0 < l) (hsl : s = 4 * l) :
    ¬ EJRk (I hs hk) ((1 / 2 : ℝ) / l) k (P0 (k := k)) := by
  intro h
  have hNne : (Nstar (s := s)).Nonempty := ⟨⟨2 * s + 1, by omega⟩, by simp [Nstar]; omega⟩
  have hcardN : (Nstar (s := s)).card = s := by
    unfold Nstar; rw [card_filter_Ico _ _ _ (by omega)]; omega
  have hcoh : IsCohesive (I hs hk) ((1 / 2 : ℝ) / l) (Nstar (s := s)) (Tset (k := k)) := by
    refine ⟨hNne, fun p hp => ?_, ?_⟩
    · simp only [commonApproved, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      simp only [Nstar, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [mem_appr]; omega
    · rw [costSet_T, hcardN, budget_eq, hsl]
      have hl' : (0 : ℝ) < l := by exact_mod_cast hl
      push_cast
      field_simp
      ring_nf
      exact le_rfl
  rcases h _ _ hcoh with hc | ⟨i, hi, Q, hQ, hQk, hlt⟩
  · have : Tset (s := s) (k := k) ∩ P0 (s := s) (k := k) = ∅ := by
      ext p; simp [Tset, P0]
    rw [this, card_T] at hc
    simp at hc
    omega
  · rw [sat_Nstar hs hk i hi, costSet_T] at hlt
    have hQT : Q ⊆ Tset (k := k) := by
      intro p hp
      have := hQ hp
      rw [Finset.mem_sdiff, mem_appr] at this
      simp only [Tset, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hcon
      apply this.2
      simp [P0]; omega
    rw [costSet_sub_T hs hk Q hQT] at hlt
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have : (Q.card : ℝ) * (1 / k) ≤ 1 := by
      rw [mul_one_div, div_le_one hk']; exact_mod_cast hQk
    linarith

end P7W

end MixedPB

open MixedPB in
theorem solution (l k : ℕ) (hl : 0 < l) (hk : 0 < k) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G : ℝ) (P₀ Pstar : Finset (Fin m))
      (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ I.budget ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      I.budget = costSet I P₀ + 1 / 2 * I.budget ∧
      IsMESStylePayment I I.budget P₀ π ∧
      IsPreallocationProfile I P₀ (1 / 2) π b ∧
      IsCostMESOutcome I P₀ b Pstar ∧ ¬ EJRk I ((1 / 2 : ℝ) / l) k Pstar := by
  have hs : 0 < 4 * l := by omega
  refine ⟨_, _, P7W.I hs hk, 2 * (4 * l : ℕ) + 1, P7W.P0, P7W.P0, P7W.πF, P7W.bF, by positivity,
    ?_, P7W.greedy hs hk, ?_, P7W.mesStyle hs hk, P7W.profile hs hk, P7W.mes hs hk,
    P7W.not_ejrk hs hk l hl rfl⟩
  · rw [P7W.budget_eq]; push_cast; linarith
  · rw [P7W.costSet_P0, P7W.budget_eq]; ring
