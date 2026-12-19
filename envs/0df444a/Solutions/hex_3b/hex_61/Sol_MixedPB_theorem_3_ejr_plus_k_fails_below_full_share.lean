-- Prove2me | solution 1 for MixedPB.theorem_3_ejr_plus_k_fails_below_full_share
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:02:35.519621+00:00
-- url     : https://prove2.me/submissions/19948b23-b4b6-4995-baed-c22c1e96bca4

import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_56.hex_cb.Def_MixedPB_EJRPlusK
import Theorems.hex_21.hex_84.Thm_MixedPB_rebalancing_water_filling_is_optimal

set_option autoImplicit false

noncomputable section

namespace MixedPB

namespace T3KS

/-! Parametric family (`k ≥ 1`).  Voters `Fin (2k+3)`: `0 = j`, members `[1, k+2)`,
outsiders `[k+2, 2k+3)`.  Projects `Fin (k+3)`: `0 = F` (cost `(k+2)k²`, approved by `j` and
the outsiders), `1 = q` (cost `k`, approved by `j`), `2 = E` (cost `k(k+1)²`, approved by the
members), and `p_t` (`3 ≤ t`, cost `k+1`, approved by `j` and the members). -/

variable (k : ℕ)

def appr (i : Fin (2 * k + 3)) : Finset (Fin (k + 3)) :=
  Finset.univ.filter fun p =>
    (i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < k + 2 ∧ 2 ≤ p.val) ∨
      (k + 2 ≤ i.val ∧ i.val < 2 * k + 3 ∧ p.val = 0)

def cst (p : Fin (k + 3)) : ℝ :=
  if p.val = 0 then ((k : ℝ) + 2) * (2 * (k : ℝ) + 1) * k else if p.val = 1 then 2 * (k : ℝ) + 1
  else if p.val = 2 then ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) else 2 * (k : ℝ) + 2

def bud : ℝ := (2 * (k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((k : ℝ) + 2)

variable {k}

def I (hk : 0 < k) : Instance (2 * k + 3) (Fin (k + 3)) where
  budget := bud k
  approvals := appr k
  cost := cst k
  n_pos := by omega
  budget_pos := by
    unfold bud; have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  cost_pos := fun p => by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    unfold cst; split_ifs <;> positivity
  support_nonempty := fun p => by
    by_cases h : p.val = 2
    · exact ⟨⟨1, by omega⟩, by simp [appr]; omega⟩
    · exact ⟨⟨0, by omega⟩, by simp [appr]; omega⟩

/-! ### Voter and project sets. -/

variable (k) in
def Jset : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun i => i.val < 1
variable (k) in
def Mset : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun i => 1 ≤ i.val ∧ i.val < k + 2
variable (k) in
def Oset : Finset (Fin (2 * k + 3)) :=
  Finset.univ.filter fun i => k + 2 ≤ i.val ∧ i.val < 2 * k + 3
variable (k) in
def Gset : Finset (Fin (2 * k + 3)) := Finset.univ.filter fun i => i.val < k + 2

variable (k) in
def j0 : Fin (2 * k + 3) := ⟨0, by omega⟩
variable (k) in
def pF : Fin (k + 3) := ⟨0, by omega⟩
variable (k) in
def pq : Fin (k + 3) := ⟨1, by omega⟩
variable (k) in
def pE : Fin (k + 3) := ⟨2, by omega⟩

variable (k) in
def pre : Finset (Fin (k + 3)) := Finset.univ.filter fun p => p.val < 2
variable (k) in
def fin3 : Finset (Fin (k + 3)) := Finset.univ.filter fun p => p.val < 3
variable (k) in
def Qset : Finset (Fin (k + 3)) := Finset.univ.filter fun p => 3 ≤ p.val ∧ p.val < k + 3

variable (k) in
def BG : ℝ := ((k : ℝ) + 2) * (2 * (k : ℝ) + 1) * k + (2 * (k : ℝ) + 1)

variable (hk : 0 < k)

theorem mem_appr (i : Fin (2 * k + 3)) (p : Fin (k + 3)) :
    p ∈ (I hk).approvals i ↔
      ((i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < k + 2 ∧ 2 ≤ p.val) ∨
        (k + 2 ≤ i.val ∧ i.val < 2 * k + 3 ∧ p.val = 0)) := by
  simp [I, appr]

theorem mem_supp (p : Fin (k + 3)) (i : Fin (2 * k + 3)) :
    i ∈ supporters (I hk) p ↔
      ((i.val < 1 ∧ p.val ≠ 2) ∨ (1 ≤ i.val ∧ i.val < k + 2 ∧ 2 ≤ p.val) ∨
        (k + 2 ≤ i.val ∧ i.val < 2 * k + 3 ∧ p.val = 0)) := by
  simp only [supporters, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_appr hk i p

theorem cost_eq (p : Fin (k + 3)) : (I hk).cost p = cst k p := rfl

theorem budget_eq : (I hk).budget = bud k := rfl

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

theorem card_J : (Jset k).card = 1 := card_filter_lt _ _ (by omega)
theorem card_M : (Mset k).card = k + 1 := by
  rw [Mset, card_filter_Ico _ _ _ (by omega)]; omega
theorem card_O : (Oset k).card = k + 1 := by
  rw [Oset, card_filter_Ico _ _ _ le_rfl]; omega
theorem card_G : (Gset k).card = k + 2 := card_filter_lt _ _ (by omega)
theorem card_Q : (Qset k).card = k := by
  rw [Qset, card_filter_Ico _ _ _ le_rfl]; omega

theorem supp_F : supporters (I hk) (pF k) = Jset k ∪ Oset k := by
  ext i; rw [mem_supp]; simp only [Jset, Oset, pF, Fin.val_mk, and_true, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_q : supporters (I hk) (pq k) = Jset k := by
  ext i; rw [mem_supp]; simp only [Jset, pq, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_E : supporters (I hk) (pE k) = Mset k := by
  ext i; rw [mem_supp]; simp only [Mset, pE, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem supp_p (p : Fin (k + 3)) (hp : 3 ≤ p.val) : supporters (I hk) p = Gset k := by
  ext i; rw [mem_supp]; simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
theorem G_eq : Gset k = insert (j0 k) (Mset k) := by
  ext i; simp only [Gset, Mset, j0, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
theorem j0_notin : j0 k ∉ Mset k := by simp only [Mset, j0, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem card_F : (supporters (I hk) (pF k)).card = k + 2 := by
  rw [supp_F, Finset.card_union_of_disjoint, card_J, card_O]
  · omega
  · rw [Finset.disjoint_left]; intro i h1 h2; simp only [Jset, Oset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

theorem supp_card_le (p : Fin (k + 3)) : (supporters (I hk) p).card ≤ k + 2 := by
  by_cases h0 : p.val = 0
  · have : p = pF k := Fin.ext h0
    rw [this, card_F]
  by_cases h1 : p.val = 1
  · have : p = pq k := Fin.ext h1
    rw [this, supp_q, card_J]; omega
  by_cases h2 : p.val = 2
  · have : p = pE k := Fin.ext h2
    rw [this, supp_E, card_M]; omega
  rw [supp_p hk p (by omega), card_G]

theorem cF : (I hk).cost (pF k) = ((k : ℝ) + 2) * (2 * (k : ℝ) + 1) * k := by
  simp [cost_eq, cst, pF]
theorem cq : (I hk).cost (pq k) = 2 * (k : ℝ) + 1 := by simp [cost_eq, cst, pq]
theorem cE : (I hk).cost (pE k) = ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) := by
  simp [cost_eq, cst, pE]
theorem cP (p : Fin (k + 3)) (hp : 3 ≤ p.val) : (I hk).cost p = 2 * (k : ℝ) + 2 := by
  simp only [cost_eq, cst]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem pre_eq : pre k = {pF k, pq k} := by
  ext p; simp only [pre, pF, pq, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
theorem pF_ne_pq : pF k ≠ pq k := by simp [pF, pq, Fin.ext_iff]

theorem costSet_pre : costSet (I hk) (pre k) = ((k : ℝ) + 2) * (2 * (k : ℝ) + 1) * k + (2 * (k : ℝ) + 1) := by
  rw [pre_eq, costSet, Finset.sum_pair pF_ne_pq, cF, cq]

/-! ### Greedy (standard): `F` (tied with the `p_t` at support `k+2`), then `q`. -/

theorem greedy : IsGreedyOutcome (I hk) .standard (BG k) ∅ (pre k) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine GreedyRun.step_standard _ _ (pF k) rfl
    ⟨⟨Finset.notMem_empty _, by simp [costSet, cF, BG]; positivity⟩,
      fun q _ => by rw [card_F]; exact supp_card_le hk q⟩ ?_
  have h1 : insert (pq k) (insert (pF k) (∅ : Finset (Fin (k + 3)))) = pre k := by
    rw [pre_eq]; ext p; simp; tauto
  refine GreedyRun.step_standard _ _ (pq k) rfl
    ⟨⟨by simp [pF_ne_pq.symm], by simp [costSet, cF, cq, BG]⟩, fun q hq => ?_⟩ ?_
  · have hq1 := hq.1
    have hq2 := hq.2
    simp only [insert_empty_eq, costSet, Finset.sum_singleton, cF, BG] at hq2
    have hc : (I hk).cost q ≤ 2 * (k : ℝ) + 1 := by linarith
    have hqv : q.val = 1 := by
      by_contra hne
      have hq0 : q.val ≠ 0 := fun h => hq1 (by simp [pF, Fin.ext_iff, h])
      by_cases h2 : q.val = 2
      · have : q = pE k := Fin.ext h2
        rw [this, cE] at hc
        nlinarith
      · rw [cP hk q (by omega)] at hc
        linarith
    have : q = pq k := Fin.ext hqv
    rw [this]
  · rw [h1]
    apply GreedyRun.stop
    intro p _
    rw [costSet_pre]
    have := (I hk).cost_pos p
    simp only [BG]; linarith


/-! ### Three-piece sums over `Fin N`. -/

theorem sum_three (N a : ℕ) (h1 : 1 ≤ a) (h2 : a ≤ N) (x y z : ℝ) :
    ∑ i : Fin N, (if i.val < 1 then x else if i.val < a then y else z) =
      x + ((a : ℝ) - 1) * y + ((N : ℝ) - a) * z := by
  have hf := Fin.sum_univ_eq_sum_range (fun m => if m < 1 then x else if m < a then y else z) N
  rw [hf, Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 1 by omega)
    (show 1 ≤ N by omega), ← Finset.sum_Ico_consecutive _ h1 h2]
  have e1 : ∑ m ∈ Finset.Ico 0 1, (if m < 1 then x else if m < a then y else z) = x := by simp
  have e2 : ∑ m ∈ Finset.Ico 1 a, (if m < 1 then x else if m < a then y else z) =
      ((a : ℝ) - 1) * y := by
    rw [Finset.sum_congr rfl (g := fun _ => y) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_pos hm.2])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h1]; simp
  have e3 : ∑ m ∈ Finset.Ico a N, (if m < 1 then x else if m < a then y else z) =
      ((N : ℝ) - a) * z := by
    rw [Finset.sum_congr rfl (g := fun _ => z) (fun m hm => by
      rw [Finset.mem_Ico] at hm; rw [if_neg (by omega), if_neg (by omega)])]
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h2]
  rw [e1, e2, e3]; ring

/-! ### Equal-Split payments: `π_j = k² + k`, members `0`, outsiders `k²`. -/

variable (k) in
def πv (i : Fin (2 * k + 3)) : ℝ :=
  if i.val < 1 then ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) else if i.val < k + 2 then 0
  else (k : ℝ) * (2 * (k : ℝ) + 1)

theorem es_val : equalSplitPayment (I hk) (pre k) = πv k := by
  funext i
  unfold equalSplitPayment πv
  by_cases h1 : i.val < 1
  · have : pre k ∩ (I hk).approvals i = pre k := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_appr]; omega
    rw [this, if_pos h1, pre_eq, Finset.sum_pair pF_ne_pq, card_F, supp_q, card_J, cF, cq]
    push_cast; field_simp
    try ring
  by_cases h2 : i.val < k + 2
  · have : pre k ∩ (I hk).approvals i = ∅ := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_pos h2, Finset.sum_empty]
  · have : pre k ∩ (I hk).approvals i = {pF k} := by
      ext p; simp only [Finset.mem_inter, pre, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, pF, Fin.ext_iff, Fin.val_mk]
      rw [mem_appr]; omega
    rw [this, if_neg h1, if_neg h2, Finset.sum_singleton, card_F, cF]
    push_cast; field_simp

/-! ### Rebalancing: water level `L = k(k+1)`. -/

variable (k) in
def bv (i : Fin (2 * k + 3)) : ℝ :=
  if i.val < 1 then 0 else if i.val < k + 2 then ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)
  else 2 * (k : ℝ) + 1

variable (k) in
def αA : ℝ := ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((k : ℝ) + 2) / bud k

variable (k) in
def αE : ℝ := ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 * k + 3 : ℕ) : ℝ) / bud k

theorem bud_pos {m : ℕ} (hm : 0 < m) : 0 < bud m := (I hm).budget_pos

theorem sum_bv : ∑ i, bv k i = ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((k : ℝ) + 2) := by
  unfold bv
  rw [sum_three (2 * k + 3) (k + 2) (by omega) (by omega)]
  push_cast; ring

theorem sum_πv : ∑ i, πv k i = ((k : ℝ) + 2) * (2 * (k : ℝ) + 1) * k + (2 * (k : ℝ) + 1) := by
  unfold πv
  rw [sum_three (2 * k + 3) (k + 2) (by omega) (by omega)]
  push_cast; ring

theorem water : IsRebalanced (I hk) (αA k) (equalSplitPayment (I hk) (pre k)) (bv k) ∧
    IsMinimumEndowment (equalSplitPayment (I hk) (pre k)) (bv k) (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  apply rebalancing_water_filling_is_optimal
  · intro i
    rw [es_val]
    unfold bv πv
    split_ifs
    · rw [max_eq_left (by nlinarith)]
    · rw [max_eq_right (by nlinarith)]; try ring
    · rw [max_eq_right (by nlinarith)]; try ring
  · rw [sum_bv, αA, budget_eq, div_mul_cancel₀ _ (bud_pos hk).ne']
  · exact ⟨j0 k, by rw [es_val]; simp [πv, j0] <;> nlinarith⟩

theorem profile : IsPreallocationProfile (I hk) (pre k) (αA k)
    (equalSplitPayment (I hk) (pre k)) (bv k) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨by unfold αA; have := bud_pos hk; positivity, ⟨fun i => ?_, ?_⟩, (water hk).1⟩
  · rw [es_val]; unfold πv; split_ifs <;> positivity
  · rw [es_val, sum_πv, costSet_pre]

theorem minshare : IsMinimumVoterBudgetShare (I hk) (equalSplitPayment (I hk) (pre k)) (bv k)
    (αE k) := ⟨_, (water hk).2, rfl⟩

/-! ### MES: buys `E` at rate `1/(k+1)` (tied with the `p_t`), exhausting the members. -/

theorem bv_M (i : Fin (2 * k + 3)) (hi : i ∈ Mset k) :
    bv k i = ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold bv; rw [if_neg (by omega), if_pos hi.2]

theorem bv_j0 : bv k (j0 k) = 0 := by simp [bv, j0]

variable (k) in
def s0 : MESState (2 * k + 3) (Fin (k + 3)) := ⟨pre k, bv k⟩

variable (k) in
def r1 (i : Fin (2 * k + 3)) : ℝ :=
  if i.val < 1 then 0 else if i.val < k + 2 then 0 else 2 * (k : ℝ) + 1

variable (k) in
def s1 : MESState (2 * k + 3) (Fin (k + 3)) := ⟨fin3 k, r1 k⟩

theorem sum_M_const (c : ℝ) : ∑ _i ∈ Mset k, c = ((k : ℝ) + 1) * c := by
  rw [Finset.sum_const, card_M, nsmul_eq_mul]; push_cast; ring

theorem rho_cE : 1 / ((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1)) =
    ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
  field_simp

theorem rate_E : MESRate (I hk) (I hk).cost (s0 k) (pE k) (1 / ((k : ℝ) + 1)) := by
  refine ⟨by positivity, ?_⟩
  rw [supp_E]
  simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) (fun i hi => by
    rw [bv_M i hi, cE, rho_cE, min_self]), sum_M_const, cE]
  ring

theorem rate_E_ge (σ : ℝ) (h : MESRate (I hk) (I hk).cost (s0 k) (pE k) σ) :
    1 / ((k : ℝ) + 1) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_E] at hsum
  have hle : ∑ i ∈ Mset k, min ((s0 k).remaining i) (σ * (I hk).cost (pE k)) ≤
      ∑ _i ∈ Mset k, σ * (I hk).cost (pE k) := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [hsum, sum_M_const] at hle
  have hc := (I hk).cost_pos (pE k)
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_iff₀ hk1]
  nlinarith

theorem rate_p_ge (p : Fin (k + 3)) (hp : 3 ≤ p.val) (σ : ℝ)
    (h : MESRate (I hk) (I hk).cost (s0 k) p σ) : 1 / ((k : ℝ) + 1) ≤ σ := by
  obtain ⟨hσ, hsum⟩ := h
  rw [supp_p hk p hp, G_eq, Finset.sum_insert j0_notin, cP hk p hp] at hsum
  have h0 : min ((s0 k).remaining (j0 k)) (σ * (2 * (k : ℝ) + 2)) ≤ 0 := by
    simp only [s0]; rw [bv_j0]; exact min_le_left _ _
  have hle : ∑ i ∈ Mset k, min ((s0 k).remaining i) (σ * (2 * (k : ℝ) + 2)) ≤
      ∑ _i ∈ Mset k, σ * (2 * (k : ℝ) + 2) := Finset.sum_le_sum fun i _ => min_le_right _ _
  rw [sum_M_const] at hle
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_iff₀ hk1]
  nlinarith

theorem funds_E : SupporterFunds (I hk) (s0 k) (pE k) = ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) := by
  unfold SupporterFunds; rw [supp_E]; simp only [s0]
  rw [Finset.sum_congr rfl (g := fun _ => ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) (fun i hi => bv_M i hi),
    sum_M_const]
  ring

theorem select1 : MESSelects (I hk) (I hk).cost (s0 k) (pE k) (1 / ((k : ℝ) + 1)) := by
  refine ⟨⟨by simp [s0, pre, pE], by rw [funds_E, cE]⟩, ⟨rate_E hk, fun σ h => rate_E_ge hk σ h⟩,
    fun q σ hq hσ => ?_⟩
  have hq1 := hq.1
  simp only [s0, pre, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hq1
  by_cases h2 : q.val = 2
  · have : q = pE k := Fin.ext h2
    subst this
    exact rate_E_ge hk σ hσ.1
  · exact rate_p_ge hk q (by omega) σ hσ.1

theorem next1 : s1 k = mesNext (I hk) (I hk).cost (s0 k) (pE k) (1 / ((k : ℝ) + 1)) := by
  simp only [s1, mesNext, s0, MESState.mk.injEq]
  refine ⟨?_, ?_⟩
  · ext p
    simp only [fin3, pre, pE, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.ext_iff, Fin.val_mk]
    omega
  · funext i
    rw [supp_E]
    by_cases hi : i ∈ Mset k
    · rw [if_pos hi, bv_M i hi, cE, rho_cE, min_self, sub_self]
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1; rw [if_neg (by omega), if_pos hi.2]
    · rw [if_neg hi]
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      unfold r1 bv
      split_ifs <;> first | rfl | omega

theorem terminal : MESTerminal (I hk) (s1 k) := by
  intro p hp
  simp only [s1, fin3, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hp
  unfold SupporterFunds
  rw [supp_p hk p (by omega), cP hk p (by omega)]
  simp only [s1]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold r1; split_ifs <;> first | rfl | omega)]
  positivity

theorem mes : IsCostMESOutcome (I hk) (pre k) (bv k) (fin3 k) :=
  ⟨s1 k, MESRun.step (s0 k) (s1 k) (s1 k) (pE k) _ (select1 hk) (next1 hk) (MESRun.refl _),
    terminal hk, rfl⟩

/-! ### The violation: group `N' = {j} ∪ members`, `Q = {p_t}`. -/

theorem costQ : costSet (I hk) (Qset k) = (k : ℝ) * (2 * (k : ℝ) + 2) := by
  unfold costSet
  rw [Finset.sum_congr rfl (g := fun _ => 2 * (k : ℝ) + 2) (fun p hp => by
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact cP hk p hp.1), Finset.sum_const, card_Q, nsmul_eq_mul]

theorem hQ : Qset k ⊆ commonApproved (I hk) (Gset k) \ fin3 k := by
  intro p hp
  simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rw [Finset.mem_sdiff, commonApproved, Finset.mem_filter]
  refine ⟨⟨Finset.mem_univ _, fun i hi => ?_⟩, ?_⟩
  · simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [mem_appr]; omega
  · simp only [fin3, Finset.mem_filter, Finset.mem_univ, true_and]; omega

theorem violation (θ : ℝ) (hθ : 1 - 1 / (((k : ℝ) + 2) * (2 * (k : ℝ) + 1)) ≤ θ)
    (i : Fin (2 * k + 3)) (hi : i ∈ Gset k) :
    ¬ (θ * αE k * ((Gset k).card : ℝ) * (I hk).budget / ((2 * k + 3 : ℕ) : ℝ) <
      costSatisfaction (I hk) i (fin3 k) + costSet (I hk) (Qset k)) := by
  have hthr : θ * αE k * ((Gset k).card : ℝ) * (I hk).budget / ((2 * k + 3 : ℕ) : ℝ) =
      θ * (((k : ℝ) + 2) * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by
    rw [card_G, budget_eq, αE]
    have := bud_pos hk
    push_cast
    field_simp
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hbound : ((k : ℝ) + 2) * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) - ((k : ℝ) + 1) ≤
      θ * (((k : ℝ) + 2) * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by
    have hpos : (0 : ℝ) < ((k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by positivity
    have h1 : ((k : ℝ) + 2) * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1)) - ((k : ℝ) + 1) =
        (1 - 1 / (((k : ℝ) + 2) * (2 * (k : ℝ) + 1))) *
          (((k : ℝ) + 2) * (((k : ℝ) + 1) * (2 * (k : ℝ) + 1))) := by
      field_simp
      try ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right hθ (by positivity)
  rw [hthr, costQ, not_lt]
  refine le_trans (le_of_eq ?_) hbound
  simp only [Gset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  unfold costSatisfaction
  by_cases h1 : i.val < 1
  · have : fin3 k ∩ (I hk).approvals i = pre k := by
      ext p; simp only [Finset.mem_inter, pre, fin3, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_appr]; omega
    rw [this, costSet_pre]; ring
  · have : fin3 k ∩ (I hk).approvals i = {pE k} := by
      ext p; simp only [Finset.mem_inter, fin3, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, pE, Fin.ext_iff, Fin.val_mk]
      rw [mem_appr]; omega
    rw [this, costSet, Finset.sum_singleton, cE]; ring

end T3KS

end MixedPB

open MixedPB in
theorem solution (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : 1 - 1 / (((k : ℝ) + 2) * (2 * (k : ℝ) + 1)) ≤ θ) :
    ¬ (∀ {n : ℕ} {P : Type} [Fintype P] [DecidableEq P]
      (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
      (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
      (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
      (hequal : IsEqualSplitPayment I pre π)
      (hprofile : IsPreallocationProfile I pre α π b)
      (hmin : IsMinimumVoterBudgetShare I π b αE)
      (hmes : IsCostMESOutcome I pre b Pstar),
      EJRPlusK I (θ * αE) k Pstar) := by
  intro h
  have hBG : (0 : ℝ) ≤ T3KS.BG k := by unfold T3KS.BG; positivity
  have hE := h (T3KS.I hk) .standard (T3KS.BG k) hBG (T3KS.pre k) (T3KS.fin3 k) (T3KS.αA k)
    (T3KS.αE k) (equalSplitPayment (T3KS.I hk) (T3KS.pre k)) (T3KS.bv k) (T3KS.greedy hk) rfl
    (T3KS.profile hk) (T3KS.minshare hk) (T3KS.mes hk)
  obtain ⟨i, hi, hlt⟩ := hE (T3KS.Gset k) ⟨T3KS.j0 k, by simp [T3KS.Gset, T3KS.j0]⟩
    (T3KS.Qset k) (T3KS.hQ hk) T3KS.card_Q
  exact T3KS.violation hk θ hθ i hi hlt
