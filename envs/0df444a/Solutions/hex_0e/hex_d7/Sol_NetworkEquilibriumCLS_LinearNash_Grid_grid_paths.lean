-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Grid.grid_paths
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T00:12:25.944195+00:00
-- url     : https://prove2.me/submissions/4a332980-4798-4837-aabf-0c0aa86d1dea

import Mathlib
import Definitions.hex_7d.hex_68.Def_NetworkEquilibriumCLS_LinearNash_GridNet
import Theorems.hex_c8.hex_07.Thm_NetworkEquilibriumCLS_LinearNash_Grid_canon_isPath


open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.Grid.G2

theorem node_inj {N ρ j k ρ' j' k' : ℕ} (hj : j < L N) (hj' : j' < L N) (hk : k < 2) (hk' : k' < 2)
    (h : node N ρ j k = node N ρ' j' k') : ρ = ρ' ∧ j = j' ∧ k = k' := by
  unfold node at h
  have hkk : k = k' := by omega
  have h2 : ρ * L N + j = ρ' * L N + j' := by omega
  have hL : 0 < L N := by omega
  have e1 : (ρ * L N + j) % L N = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have e2 : (ρ' * L N + j') % L N = j' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  have hjj : j = j' := by rw [← e1, ← e2, h2]
  subst hjj
  refine ⟨?_, rfl, hkk⟩
  have : ρ * L N = ρ' * L N := by omega
  exact Nat.eq_of_mul_eq_mul_right hL this

theorem node_div {N ρ j k : ℕ} (hj : j < L N) (hk : k < 2) :
    node N ρ j k / 2 / L N = ρ ∧ node N ρ j k / 2 % L N = j := by
  unfold node
  have h1 : (2 * (ρ * L N + j) + k) / 2 = ρ * L N + j := by omega
  rw [h1]
  have hL : 0 < L N := by omega
  constructor
  · rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hL,
      Nat.div_eq_of_lt hj]; simp
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem slot_decomp {N e : ℕ} (he : e < nE N) :
    e = slot N (kindOf N e) (rowOf N e) (colOf N e) ∧ kindOf N e < 5 ∧
      rowOf N e < L N ∧ colOf N e < L N := by
  have hL := L_pos_of N e he
  refine ⟨?_, ?_, rowOf_lt N e hL, colOf_lt N e hL⟩
  · unfold slot kindOf rowOf colOf
    have h1 := Nat.div_add_mod e (L N * L N)
    have h2 := Nat.div_add_mod (e % (L N * L N)) (L N)
    have h3 : e % (L N * L N) % L N = e % L N := Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl)
    rw [h3] at h2
    nlinarith [h1, h2]
  · unfold kindOf; unfold nE at he
    exact Nat.div_lt_of_lt_mul (by linarith)

theorem slot_parts {N k ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) :
    kindOf N (slot N k ρ j) = k ∧ rowOf N (slot N k ρ j) = ρ ∧ colOf N (slot N k ρ j) = j := by
  have hL : 0 < L N := by omega
  have hin : ρ * L N + j < L N * L N := by nlinarith
  unfold kindOf rowOf colOf slot
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt hin]; simp
  · rw [Nat.add_assoc, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hin]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hj]; simp
  · have : k * (L N * L N) + ρ * L N + j = j + (k * L N + ρ) * L N := by ring
    rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem slot_inj {N k ρ j k' ρ' j' : ℕ} (hρ : ρ < L N) (hj : j < L N) (hρ' : ρ' < L N)
    (hj' : j' < L N) (h : slot N k ρ j = slot N k' ρ' j') : k = k' ∧ ρ = ρ' ∧ j = j' := by
  have a := slot_parts (k := k) hρ hj
  have b := slot_parts (k := k') hρ' hj'
  rw [h] at a
  exact ⟨a.1.symm.trans b.1, a.2.1.symm.trans b.2.1, a.2.2.symm.trans b.2.2⟩

theorem tailN_slot {N k ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) :
    tailN N (slot N k ρ j) =
      if slotValid N (slot N k ρ j) then
        (if k = 0 then node N ρ j 0 else if k = 1 then hOut N ρ j else if k = 2 then vOut N ρ j
         else if k = 3 then vOut N ρ j else sV N (ρ / 2))
      else dummy N (slot N k ρ j) 0 := by
  obtain ⟨h1, h2, h3⟩ := slot_parts (k := k) hρ hj
  unfold tailN; simp only [h1, h2, h3]

theorem headN_slot {N k ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) :
    headN N (slot N k ρ j) =
      if slotValid N (slot N k ρ j) then
        (if k = 0 then node N ρ j 1 else if k = 1 then hIn N ρ (j + 1) else if k = 2 then vIn N (ρ + 1) j
         else if k = 3 then tV N (j / 2) else hIn N ρ 0)
      else dummy N (slot N k ρ j) 1 := by
  obtain ⟨h1, h2, h3⟩ := slot_parts (k := k) hρ hj
  unfold headN; simp only [h1, h2, h3]

theorem slotValid_slot {N k ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) :
    slotValid N (slot N k ρ j) ↔
      (k = 0 ∧ isShared N ρ j) ∨ (k = 1 ∧ j + 1 ≤ ρ) ∨ (k = 2 ∧ j ≤ ρ ∧ ρ + 1 < L N) ∨
      (k = 3 ∧ ρ + 1 = L N) ∨ (k = 4 ∧ j = 0) := by
  obtain ⟨h1, h2, h3⟩ := slot_parts (k := k) hρ hj
  unfold slotValid; simp only [h1, h2, h3]

theorem baseCost_slot {N : ℕ} (G : Coordination N) {k ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) :
    baseCost G (slot N k ρ j) =
      if slotValid N (slot N k ρ j) then
        (if k = 1 then (hRow N ρ : ℚ) else if k = 3 then (dstCost N j : ℚ)
         else if k = 4 then (srcBase N ρ : ℚ) + L N - Wr G ρ else 0)
      else 0 := by
  obtain ⟨h1, h2, h3⟩ := slot_parts (k := k) hρ hj
  unfold baseCost; simp only [h1, h2, h3]

end NetworkEquilibriumCLS.LinearNash.Grid.G2


open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.Grid.G2


abbrev Dq (N : ℕ) : ℚ := (Dc N : ℚ)
abbrev Tq (N : ℕ) : ℚ := (Tc N : ℚ)
abbrev Lq (N : ℕ) : ℚ := (L N : ℚ)

def srcQ (N c : ℕ) : ℚ := if c % 2 = 0 then (c : ℚ) * Dq N else 0

theorem srcBase_cast (N c : ℕ) : (srcBase N c : ℚ) = srcQ N c := by
  unfold srcBase srcQ; split_ifs <;> push_cast <;> ring

theorem hRow_cast (N ρ : ℕ) : (hRow N ρ : ℚ) = Dq N * (ρ + 1) := by
  unfold hRow; push_cast; ring

theorem dst_cast (N c : ℕ) (hc : c < L N) :
    (dstCost N c : ℚ) = Tq N - srcQ N c - c * (Dq N * (c + 1)) := by
  unfold dstCost
  have h1 : srcBase N c ≤ c * Dc N := by unfold srcBase; split_ifs <;> simp
  have h2 : srcBase N c + c * hRow N c ≤ Tc N := by
    unfold Tc hRow
    have : c * Dc N + c * (Dc N * (c + 1)) ≤ (L N * (L N + 1) + L N) * Dc N := by
      have : c * (c + 2) ≤ L N * (L N + 2) := Nat.mul_le_mul (by omega) (by omega)
      nlinarith [Nat.zero_le (Dc N)]
    omega
  rw [Nat.sub_sub, Nat.cast_sub h2]
  push_cast [srcBase_cast, hRow_cast]
  ring

theorem Dq_nonneg (N : ℕ) : 0 ≤ Dq N := by positivity

theorem srcQ_nonneg (N c : ℕ) : 0 ≤ srcQ N c := by
  unfold srcQ; split_ifs <;> positivity

theorem dst_le (N c : ℕ) (hc : c < L N) : (dstCost N c : ℚ) ≤ Tq N := by
  rw [dst_cast N c hc]
  have := srcQ_nonneg N c; have := Dq_nonneg N
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg c : (0:ℚ) ≤ c) this)
    (by positivity : (0:ℚ) ≤ (c:ℚ) + 1)]


def term (N c ρ j : ℕ) : ℚ := ((c : ℚ) - j) * (Dq N * (ρ + 1)) + (dstCost N c : ℚ)

def Mq (N : ℕ) : ℚ := Tq N + Dq N + Lq N * Lq N * Dq N

def gpos (N i ρ j : ℕ) : ℚ :=
  if j ≤ 2 * i then min (term N (2 * i) ρ j) (term N (2 * i + 1) ρ j)
  else if j = 2 * i + 1 then term N (2 * i + 1) ρ j else Mq N

def gv (N i v : ℕ) : ℚ :=
  if v < 2 * (L N * L N) then gpos N i (v / 2 / L N) (v / 2 % L N)
  else if v = tV N i then 0 else Mq N

theorem gv_node {N i ρ j k : ℕ} (hρ : ρ < L N) (hj : j < L N) (hk : k < 2) :
    gv N i (node N ρ j k) = gpos N i ρ j := by
  unfold gv
  rw [if_pos (node_lt N ρ j k hρ hj hk)]
  obtain ⟨h1, h2⟩ := node_div (N := N) (ρ := ρ) hj hk
  rw [h1, h2]

theorem gv_tV {N i i' : ℕ} : gv N i (tV N i') = if i' = i then 0 else Mq N := by
  unfold gv tV
  rw [if_neg (by omega)]
  by_cases h : i' = i
  · subst h; simp
  · rw [if_neg (by omega), if_neg h]

theorem gv_dummy {N i e k : ℕ} (hi : i < N) : gv N i (dummy N e k) = Mq N := by
  unfold gv dummy tV
  rw [if_neg (by omega), if_neg (by omega)]

theorem gv_hOut {N i ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) : gv N i (hOut N ρ j) = gpos N i ρ j := by
  unfold hOut; split_ifs <;> exact gv_node hρ hj (by norm_num)
theorem gv_vOut {N i ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) : gv N i (vOut N ρ j) = gpos N i ρ j := by
  unfold vOut; split_ifs <;> exact gv_node hρ hj (by norm_num)
theorem gv_hIn {N i ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) : gv N i (hIn N ρ j) = gpos N i ρ j := by
  unfold hIn; exact gv_node hρ hj (by norm_num)
theorem gv_vIn {N i ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) : gv N i (vIn N ρ j) = gpos N i ρ j := by
  unfold vIn; split_ifs <;> exact gv_node hρ hj (by norm_num)

theorem term_le_M {N i c ρ j : ℕ} (hi : i < N) (hc : c ≤ 2 * i + 1) (hjc : j ≤ c) (hρ : ρ < L N) :
    term N c ρ j ≤ Mq N := by
  unfold term Mq
  have hcL : c < L N := by unfold L; omega
  have h1 := dst_le N c hcL
  have hD := Dq_nonneg N
  have e1 : ((c : ℚ) - j) ≤ Lq N := by
    have : (c : ℚ) < L N := by exact_mod_cast hcL
    have : (0 : ℚ) ≤ j := by positivity
    unfold Lq; linarith
  have e0 : (0 : ℚ) ≤ (c : ℚ) - j := by
    have : (j : ℚ) ≤ c := by exact_mod_cast hjc
    linarith
  have e2 : (ρ : ℚ) + 1 ≤ Lq N := by
    unfold Lq; have : ρ + 1 ≤ L N := hρ; exact_mod_cast this
  have : ((c : ℚ) - j) * (Dq N * (ρ + 1)) ≤ Lq N * Lq N * Dq N := by
    have h3 : Dq N * (ρ + 1) ≤ Dq N * Lq N := mul_le_mul_of_nonneg_left e2 hD
    calc ((c : ℚ) - j) * (Dq N * (ρ + 1)) ≤ ((c : ℚ) - j) * (Dq N * Lq N) :=
          mul_le_mul_of_nonneg_left h3 e0
      _ ≤ Lq N * (Dq N * Lq N) := mul_le_mul_of_nonneg_right e1 (by unfold Lq; positivity)
      _ = Lq N * Lq N * Dq N := by ring
  linarith

theorem gpos_le_M {N i ρ j : ℕ} (hi : i < N) (hρ : ρ < L N) : gpos N i ρ j ≤ Mq N := by
  unfold gpos
  split_ifs with h1 h2
  · exact (min_le_left _ _).trans (term_le_M hi (by omega) h1 hρ)
  · exact term_le_M hi le_rfl (by omega) hρ
  · exact le_rfl

theorem M_nonneg (N : ℕ) : 0 ≤ Mq N := by unfold Mq Lq; positivity

theorem gpos_horiz {N i ρ j : ℕ} (hi : i < N) (hρ : ρ < L N) :
    gpos N i ρ j ≤ Dq N * (ρ + 1) + gpos N i ρ (j + 1) := by
  have hD := Dq_nonneg N
  have hstep : ∀ c, term N c ρ j = Dq N * (ρ + 1) + term N c ρ (j + 1) := by
    intro c; unfold term; push_cast; ring
  unfold gpos
  by_cases h1 : j + 1 ≤ 2 * i
  · rw [if_pos (by omega), if_pos h1, hstep, hstep (2 * i + 1), min_add_add_left]
  · by_cases h2 : j = 2 * i
    · subst h2
      rw [if_pos le_rfl, if_neg (by omega), if_pos rfl]
      exact (min_le_right _ _).trans (le_of_eq (hstep _))
    · by_cases h3 : j = 2 * i + 1
      · subst h3
        rw [if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega)]
        have : term N (2 * i + 1) ρ (2 * i + 1) ≤ Mq N := term_le_M hi le_rfl le_rfl hρ
        have : 0 ≤ Dq N * (ρ + 1) := by positivity
        linarith
      · rw [if_neg (by omega), if_neg h3, if_neg (by omega), if_neg (by omega)]
        have : 0 ≤ Dq N * (ρ + 1) := by positivity
        linarith

theorem gpos_vert {N i ρ j : ℕ} : gpos N i ρ j ≤ gpos N i (ρ + 1) j := by
  have hD := Dq_nonneg N
  have hmono : ∀ c, j ≤ c → term N c ρ j ≤ term N c (ρ + 1) j := by
    intro c hc; unfold term
    have : (0 : ℚ) ≤ (c : ℚ) - j := by
      have : (j : ℚ) ≤ c := by exact_mod_cast hc
      linarith
    push_cast
    nlinarith [mul_nonneg this hD]
  unfold gpos
  split_ifs with h1 h2
  · exact min_le_min (hmono _ h1) (hmono _ (by omega))
  · exact hmono _ (by omega)
  · exact le_rfl

theorem gpos_dest {N i ρ j : ℕ} (hi : i < N) (hρ : ρ < L N) (hj : j < L N) :
    gpos N i ρ j ≤ (dstCost N j : ℚ) + gv N i (tV N (j / 2)) := by
  rw [gv_tV]
  have h0 : (0 : ℚ) ≤ dstCost N j := by positivity
  by_cases hji : j / 2 = i
  · rw [if_pos hji]
    unfold gpos
    have hj' : j = 2 * i ∨ j = 2 * i + 1 := by omega
    rcases hj' with h | h
    · subst h; rw [if_pos le_rfl]
      refine (min_le_left _ _).trans (le_of_eq ?_)
      unfold term; simp
    · subst h; rw [if_neg (by omega), if_pos rfl]
      unfold term; simp
  · rw [if_neg hji]
    have := gpos_le_M (j := j) hi hρ
    linarith

end NetworkEquilibriumCLS.LinearNash.Grid.G2


open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.Grid.G2

theorem node_lt2 {N ρ j k : ℕ} (hρ : ρ < L N) (hj : j < L N) (hk : k < 2) :
    node N ρ j k < 2 * (L N * L N) := node_lt N ρ j k hρ hj hk

theorem edge_ineq {N : ℕ} (G : Coordination N) {i e : ℕ} (hi : i < N) (he : e < nE N)
    (hne : ∀ i' < N, tailN N e ≠ sV N i') :
    gv N i (tailN N e) ≤ baseCost G e + gv N i (headN N e) := by
  obtain ⟨hd, hk, hρ, hj⟩ := slot_decomp he
  generalize kindOf N e = k at hd hk
  generalize rowOf N e = ρ at hd hρ
  generalize colOf N e = j at hd hj
  subst hd
  rw [tailN_slot hρ hj] at hne ⊢
  rw [headN_slot hρ hj, baseCost_slot G hρ hj]
  by_cases hv : slotValid N (slot N k ρ j)
  · simp only [if_pos hv] at hne ⊢
    rw [slotValid_slot hρ hj] at hv
    interval_cases k
    · simp only [if_true, show (0:ℕ) ≠ 1 by norm_num, show (0:ℕ) ≠ 3 by norm_num,
        show (0:ℕ) ≠ 4 by norm_num, if_false, zero_add]
      rw [gv_node hρ hj (by norm_num), gv_node hρ hj (by norm_num)]
    · simp only [show (1:ℕ) ≠ 0 by norm_num, if_true, if_false]
      have hj1 : j + 1 < L N := by omega
      rw [gv_hOut hρ hj, gv_hIn hρ hj1, hRow_cast]
      exact gpos_horiz hi hρ
    · simp only [show (2:ℕ) ≠ 0 by norm_num, show (2:ℕ) ≠ 1 by norm_num,
        show (2:ℕ) ≠ 3 by norm_num, show (2:ℕ) ≠ 4 by norm_num, if_true, if_false, zero_add]
      have hρ1 : ρ + 1 < L N := by omega
      rw [gv_vOut hρ hj, gv_vIn hρ1 hj]
      exact gpos_vert
    · simp only [show (3:ℕ) ≠ 0 by norm_num, show (3:ℕ) ≠ 1 by norm_num,
        show (3:ℕ) ≠ 2 by norm_num, if_true, if_false]
      rw [gv_vOut hρ hj]
      exact gpos_dest hi hρ hj
    · simp only [show (4:ℕ) ≠ 0 by norm_num, show (4:ℕ) ≠ 1 by norm_num,
        show (4:ℕ) ≠ 2 by norm_num, show (4:ℕ) ≠ 3 by norm_num, if_false] at hne
      exact absurd rfl (hne (ρ / 2) (by unfold L at hρ; omega))
  · simp only [if_neg hv]
    rw [gv_dummy hi, gv_dummy hi]; simp

theorem head_ne_sV {N e i' : ℕ} (he : e < nE N) (hi' : i' < N) : headN N e ≠ sV N i' := by
  obtain ⟨hd, hk, hρ, hj⟩ := slot_decomp he
  generalize kindOf N e = k at hd hk
  generalize rowOf N e = ρ at hd hρ
  generalize colOf N e = j at hd hj
  subst hd
  rw [headN_slot hρ hj]
  have hs : 2 * (L N * L N) ≤ sV N i' := by unfold sV; omega
  have nd : ∀ ρ' j' k', ρ' < L N → j' < L N → k' < 2 → node N ρ' j' k' ≠ sV N i' := by
    intro ρ' j' k' a b c h; have := node_lt N ρ' j' k' a b c; omega
  split_ifs with hv h0 h1 h2 h3
  · exact nd _ _ _ hρ hj (by norm_num)
  · rw [slotValid_slot hρ hj] at hv
    unfold hIn; exact nd _ _ _ hρ (by omega) (by norm_num)
  · rw [slotValid_slot hρ hj] at hv
    unfold vIn; split_ifs
    · exact nd _ _ _ (by omega) hj (by norm_num)
    · exact nd _ _ _ (by omega) hj (by norm_num)
  · unfold tV sV; omega
  · unfold hIn; exact nd _ _ _ hρ (by unfold L at hρ ⊢; omega) (by norm_num)
  · unfold dummy sV; omega

theorem mem_aux {p : Prop} [Decidable p] {a x : ℕ} :
    (x ∈ if p then [a] else []) ↔ (p ∧ x = a) := by
  split_ifs with h <;> simp [h]

theorem canonSlots_mem {N r x : ℕ} :
    x ∈ canonSlots N r ↔ x = slot N 4 r 0 ∨
      (∃ j < r, (isShared N r j ∧ x = slot N 0 r j) ∨ x = slot N 1 r j) ∨
      (∃ t < L N - r, (isShared N (r + t) r ∧ x = slot N 0 (r + t) r) ∨
        x = (if r + t + 1 < L N then slot N 2 (r + t) r else slot N 3 (r + t) r)) := by
  unfold canonSlots
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range, mem_aux]
  rw [or_assoc]

end NetworkEquilibriumCLS.LinearNash.Grid.G2


open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.Grid.G2

variable {N : ℕ}

def Sq (G : Coordination N) (r : ℕ) : ℚ := srcQ N r + Lq N - Wr G r
def Psi (G : Coordination N) (r : ℕ) : ℚ := Tq N + Lq N - Wr G r

def phiv (G : Coordination N) (r v : ℕ) : ℚ :=
  if v < 2 * (L N * L N) then Sq G r + ((v / 2 % L N : ℕ) : ℚ) * (Dq N * (r + 1))
  else if v = tV N (r / 2) then Psi G r else 0

theorem phi_node (G : Coordination N) {r ρ j k : ℕ} (hρ : ρ < L N) (hj : j < L N) (hk : k < 2) :
    phiv G r (node N ρ j k) = Sq G r + (j : ℚ) * (Dq N * (r + 1)) := by
  unfold phiv
  rw [if_pos (node_lt N ρ j k hρ hj hk)]
  obtain ⟨_, h2⟩ := node_div (N := N) (ρ := ρ) hj hk
  rw [h2]

theorem phi_tV (G : Coordination N) (r : ℕ) : phiv G r (tV N (r / 2)) = Psi G r := by
  unfold phiv tV; rw [if_neg (by omega), if_pos rfl]

theorem phi_hOut (G : Coordination N) {r ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) :
    phiv G r (hOut N ρ j) = Sq G r + (j : ℚ) * (Dq N * (r + 1)) := by
  unfold hOut; split_ifs <;> exact phi_node G hρ hj (by norm_num)
theorem phi_vOut (G : Coordination N) {r ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) :
    phiv G r (vOut N ρ j) = Sq G r + (j : ℚ) * (Dq N * (r + 1)) := by
  unfold vOut; split_ifs <;> exact phi_node G hρ hj (by norm_num)
theorem phi_vIn (G : Coordination N) {r ρ j : ℕ} (hρ : ρ < L N) (hj : j < L N) :
    phiv G r (vIn N ρ j) = Sq G r + (j : ℚ) * (Dq N * (r + 1)) := by
  unfold vIn; split_ifs <;> exact phi_node G hρ hj (by norm_num)

def TrackV (N r v : ℕ) : Prop :=
  (∃ j ≤ r, v = node N r j 0) ∨ (∃ j < r, isShared N r j ∧ v = node N r j 1) ∨
  (∃ ρ, r < ρ ∧ ρ < L N ∧ isShared N ρ r ∧ v = node N ρ r 0) ∨
  (∃ ρ, r < ρ ∧ ρ < L N ∧ v = node N ρ r 1) ∨ v = tV N (r / 2)

theorem source_cost (G : Coordination N) {r : ℕ} (hr : r < L N) :
    baseCost G (slot N 4 r 0) = Sq G r := by
  have h0 : 0 < L N := by omega
  rw [baseCost_slot G hr h0]
  have hv : slotValid N (slot N 4 r 0) := (slotValid_slot hr h0).2 (by simp)
  rw [if_pos hv]; simp [Sq, srcBase_cast]

theorem source_head {r : ℕ} (hr : r < L N) : headN N (slot N 4 r 0) = node N r 0 0 := by
  have h0 : 0 < L N := by omega
  rw [headN_slot hr h0]
  have hv : slotValid N (slot N 4 r 0) := (slotValid_slot hr h0).2 (by simp)
  rw [if_pos hv]; simp [hIn]

theorem source_tail {r : ℕ} (hr : r < L N) : tailN N (slot N 4 r 0) = sV N (r / 2) := by
  have h0 : 0 < L N := by omega
  rw [tailN_slot hr h0]
  have hv : slotValid N (slot N 4 r 0) := (slotValid_slot hr h0).2 (by simp)
  rw [if_pos hv]; simp

theorem canon_step (G : Coordination N) {r x : ℕ} (hr : r < L N) (hx : x ∈ canonSlots N r)
    (hx4 : x ≠ slot N 4 r 0) :
    TrackV N r (headN N x) ∧ phiv G r (headN N x) = phiv G r (tailN N x) + baseCost G x := by
  have hD := Dq_nonneg N
  rcases canonSlots_mem.1 hx with h | ⟨j, hj, (⟨hs, h⟩ | h)⟩ | ⟨t, ht, (⟨hs, h⟩ | h)⟩
  · exact absurd h hx4
  · subst h
    have hjL : j < L N := by omega
    have hv : slotValid N (slot N 0 r j) := (slotValid_slot hr hjL).2 (Or.inl ⟨rfl, hs⟩)
    rw [headN_slot hr hjL, tailN_slot hr hjL, baseCost_slot G hr hjL, if_pos hv, if_pos hv, if_pos hv]
    simp only [if_true, show (0:ℕ) ≠ 1 by norm_num, show (0:ℕ) ≠ 3 by norm_num,
      show (0:ℕ) ≠ 4 by norm_num, if_false, add_zero]
    refine ⟨Or.inr (Or.inl ⟨j, hj, hs, rfl⟩), ?_⟩
    rw [phi_node G hr hjL (by norm_num), phi_node G hr hjL (by norm_num)]
  · subst h
    have hjL : j < L N := by omega
    have hv : slotValid N (slot N 1 r j) := (slotValid_slot hr hjL).2 (Or.inr (Or.inl ⟨rfl, hj⟩))
    rw [headN_slot hr hjL, tailN_slot hr hjL, baseCost_slot G hr hjL, if_pos hv, if_pos hv, if_pos hv]
    simp only [show (1:ℕ) ≠ 0 by norm_num, if_true, if_false]
    refine ⟨Or.inl ⟨j + 1, hj, rfl⟩, ?_⟩
    rw [phi_hOut G hr hjL, show hIn N r (j + 1) = node N r (j + 1) 0 from rfl,
      phi_node G hr (by omega) (by norm_num), hRow_cast]
    push_cast; ring
  · subst h
    have hρ : r + t < L N := by omega
    have hrL : r < L N := hr
    have hv : slotValid N (slot N 0 (r + t) r) := (slotValid_slot hρ hrL).2 (Or.inl ⟨rfl, hs⟩)
    rw [headN_slot hρ hrL, tailN_slot hρ hrL, baseCost_slot G hρ hrL, if_pos hv, if_pos hv, if_pos hv]
    simp only [if_true, show (0:ℕ) ≠ 1 by norm_num, show (0:ℕ) ≠ 3 by norm_num,
      show (0:ℕ) ≠ 4 by norm_num, if_false, add_zero]
    have hlt : r < r + t := by unfold isShared at hs; omega
    refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨r + t, hlt, hρ, rfl⟩))), ?_⟩
    rw [phi_node G hρ hrL (by norm_num), phi_node G hρ hrL (by norm_num)]
  · have hρ : r + t < L N := by omega
    have hrL : r < L N := hr
    by_cases hl : r + t + 1 < L N
    · rw [if_pos hl] at h; subst h
      have hv : slotValid N (slot N 2 (r + t) r) :=
        (slotValid_slot hρ hrL).2 (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, hl⟩)))
      rw [headN_slot hρ hrL, tailN_slot hρ hrL, baseCost_slot G hρ hrL, if_pos hv, if_pos hv,
        if_pos hv]
      simp only [show (2:ℕ) ≠ 0 by norm_num, show (2:ℕ) ≠ 1 by norm_num,
        show (2:ℕ) ≠ 3 by norm_num, show (2:ℕ) ≠ 4 by norm_num, if_true, if_false, add_zero]
      refine ⟨?_, ?_⟩
      · unfold vIn
        split_ifs with hb
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r + t + 1, by omega, hl, rfl⟩)))
        · refine Or.inr (Or.inr (Or.inl ⟨r + t + 1, by omega, hl, ?_, rfl⟩))
          unfold isBridge at hb; unfold isShared; omega
      · rw [phi_vIn G hl hrL, phi_vOut G hρ hrL]
    · rw [if_neg hl] at h; subst h
      have hv : slotValid N (slot N 3 (r + t) r) :=
        (slotValid_slot hρ hrL).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))
      rw [headN_slot hρ hrL, tailN_slot hρ hrL, baseCost_slot G hρ hrL, if_pos hv, if_pos hv,
        if_pos hv]
      simp only [show (3:ℕ) ≠ 0 by norm_num, show (3:ℕ) ≠ 1 by norm_num,
        show (3:ℕ) ≠ 2 by norm_num, if_true, if_false]
      refine ⟨Or.inr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
      rw [phi_tV, phi_vOut G hρ hrL, dst_cast N r hrL]
      unfold Psi Sq; ring

end NetworkEquilibriumCLS.LinearNash.Grid.G2


open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.Grid.G2

variable {N : ℕ}

theorem srcQ_even (N i : ℕ) : srcQ N (2 * i) = (2 * i : ℕ) * Dq N := by
  unfold srcQ; rw [if_pos (by omega)]
theorem srcQ_odd (N i : ℕ) : srcQ N (2 * i + 1) = 0 := by
  unfold srcQ; rw [if_neg (by omega)]

theorem devA {i r j : ℕ} (hi : i < N) (hr : r = 2 * i ∨ r = 2 * i + 1) (hj : j < 2 * i)
    (hr1 : r + 1 < L N) :
    Tq N - srcQ N r + Dq N - (j : ℚ) * (Dq N * (r + 1)) ≤ gpos N i (r + 1) j := by
  have hD := Dq_nonneg N
  have hL1 : 2 * i < L N := by unfold L; omega
  have hL2 : 2 * i + 1 < L N := by unfold L; omega
  unfold gpos
  rw [if_pos (by omega)]
  have hk : (0 : ℚ) ≤ (2 * i : ℚ) - j - 1 := by
    have : (j : ℚ) + 1 ≤ 2 * i := by exact_mod_cast hj
    linarith
  apply le_min <;> unfold term
  · rw [dst_cast N _ hL1, srcQ_even]
    rcases hr with h | h <;> subst h
    · rw [srcQ_even]; push_cast; nlinarith [mul_nonneg hD hk]
    · rw [srcQ_odd]; push_cast; nlinarith [mul_nonneg hD hk]
  · rw [dst_cast N _ hL2, srcQ_odd]
    rcases hr with h | h <;> subst h
    · rw [srcQ_even]; push_cast; nlinarith [mul_nonneg hD hk]
    · rw [srcQ_odd]; push_cast; nlinarith [mul_nonneg hD hk]

theorem devB {i ρ : ℕ} (hi : i < N) (hρ : 2 * i + 2 ≤ ρ) :
    Tq N - srcQ N (2 * i) + Dq N - ((2 * i : ℕ) : ℚ) * (Dq N * ((2 * i : ℕ) + 1)) ≤
      Dq N * (ρ + 1) + gpos N i ρ (2 * i + 1) := by
  have hD := Dq_nonneg N
  have hL2 : 2 * i + 1 < L N := by unfold L; omega
  unfold gpos
  rw [if_neg (by omega), if_pos rfl]
  unfold term
  rw [dst_cast N _ hL2, srcQ_odd, srcQ_even]
  have hk : (0 : ℚ) ≤ (ρ : ℚ) - 2 * i - 2 := by
    have : (2 * i : ℚ) + 2 ≤ ρ := by exact_mod_cast hρ
    linarith
  push_cast; nlinarith [mul_nonneg hD hk]

theorem devM {r : ℕ} {X c : ℚ} (hX : 0 ≤ X) (hc : 0 ≤ c) :
    Tq N - srcQ N r + Dq N - X ≤ c + Mq N := by
  have := srcQ_nonneg N r
  have : 0 ≤ Lq N * Lq N * Dq N := by unfold Lq; positivity
  unfold Mq; linarith

theorem dev (G : Coordination N) {r x v : ℕ} (hr : r < L N) (hx : x < nE N) (htr : TrackV N r v)
    (hvt : v ≠ tV N (r / 2)) (htail : tailN N x = v) (hnc : x ∉ canonSlots N r) :
    Psi G r + Dq N ≤ phiv G r v + baseCost G x + gv N (r / 2) (headN N x) := by
  have hD := Dq_nonneg N
  have hi : r / 2 < N := by unfold L at hr; omega
  have hpar : r = 2 * (r / 2) ∨ r = 2 * (r / 2) + 1 := by omega
  obtain ⟨hd, hk, hρ, hj⟩ := slot_decomp hx
  generalize kindOf N x = k at hd hk
  generalize rowOf N x = ρ at hd hρ
  generalize colOf N x = j at hd hj
  subst hd
  rw [tailN_slot hρ hj] at htail
  rw [headN_slot hρ hj, baseCost_slot G hρ hj]
  have hvn : ∃ ρ' j' k', ρ' < L N ∧ j' < L N ∧ k' < 2 ∧ v = node N ρ' j' k' ∧
      ((ρ' = r ∧ j' ≤ r ∧ k' = 0) ∨ (ρ' = r ∧ j' < r ∧ isShared N r j' ∧ k' = 1) ∨
       (r < ρ' ∧ j' = r ∧ isShared N ρ' r ∧ k' = 0) ∨ (r < ρ' ∧ j' = r ∧ k' = 1)) := by
    rcases htr with ⟨j', hj', h⟩ | ⟨j', hj', hs, h⟩ | ⟨ρ', h1, h2, hs, h⟩ | ⟨ρ', h1, h2, h⟩ | h
    · exact ⟨r, j', 0, hr, by omega, by norm_num, h, Or.inl ⟨rfl, hj', rfl⟩⟩
    · exact ⟨r, j', 1, hr, by omega, by norm_num, h, Or.inr (Or.inl ⟨rfl, hj', hs, rfl⟩)⟩
    · exact ⟨ρ', r, 0, h2, hr, by norm_num, h, Or.inr (Or.inr (Or.inl ⟨h1, rfl, hs, rfl⟩))⟩
    · exact ⟨ρ', r, 1, h2, hr, by norm_num, h, Or.inr (Or.inr (Or.inr ⟨h1, rfl, rfl⟩))⟩
    · exact absurd h hvt
  obtain ⟨ρ', j', k', hρ', hj', hk', rfl, hcase⟩ := hvn
  rw [phi_node G hρ' hj' hk']
  have hnL : node N ρ' j' k' < 2 * (L N * L N) := node_lt N ρ' j' k' hρ' hj' hk'
  by_cases hv : slotValid N (slot N k ρ j)
  swap
  · rw [if_neg hv] at htail; unfold dummy at htail; omega
  simp only [if_pos hv] at htail ⊢
  rw [slotValid_slot hρ hj] at hv
  have ncan : ∀ P : Prop, (slot N k ρ j ∈ canonSlots N r) → P := fun P h => absurd h hnc
  unfold Psi Sq
  interval_cases k
  · -- shared edge
    simp only [if_true] at htail
    obtain ⟨e1, e2, e3⟩ := node_inj hj hj' (by norm_num) hk' htail
    subst e1 e2
    have hs0 : isShared N ρ j := by
      rcases hv with ⟨_, hs⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact hs | omega
    rcases hcase with ⟨h1, h2, _⟩ | ⟨_, _, _, h4⟩ | ⟨h1, h2, _, _⟩ | ⟨_, _, h4⟩
    · subst h1; apply ncan; rw [canonSlots_mem]
      exact Or.inr (Or.inl ⟨j, (by unfold isShared at hs0; omega), Or.inl ⟨hs0, rfl⟩⟩)
    · omega
    · subst h2; apply ncan; rw [canonSlots_mem]
      refine Or.inr (Or.inr ⟨ρ - j, by omega, Or.inl ⟨?_, ?_⟩⟩)
      · rw [show j + (ρ - j) = ρ by omega]; exact hs0
      · rw [show j + (ρ - j) = ρ by omega]
    · omega
  · -- horizontal edge
    simp only [show (1:ℕ) ≠ 0 by norm_num, if_true, if_false] at htail ⊢
    have hj1 : j + 1 ≤ ρ := by omega
    unfold hOut at htail
    split_ifs at htail with hb
    · obtain ⟨e1, e2, e3⟩ := node_inj hj hj' (by norm_num) hk' htail
      subst e1 e2
      rcases hcase with ⟨h1, h2, _⟩ | ⟨_, _, _, h4⟩ | ⟨h1, h2, hs, _⟩ | ⟨_, _, h4⟩
      · apply ncan; rw [canonSlots_mem]; subst h1
        exact Or.inr (Or.inl ⟨j, by omega, Or.inr rfl⟩)
      · omega
      · unfold isShared at hs; unfold isBridge at hb; omega
      · omega
    · obtain ⟨e1, e2, e3⟩ := node_inj hj hj' (by norm_num) hk' htail
      subst e1 e2
      rcases hcase with ⟨_, _, h3⟩ | ⟨h1, h2, _, _⟩ | ⟨_, _, _, h3⟩ | ⟨h1, h2, _⟩
      · omega
      · apply ncan; rw [canonSlots_mem]; subst h1
        exact Or.inr (Or.inl ⟨j, h2, Or.inr rfl⟩)
      · omega
      · -- deviation (b)
        subst h2
        have hj1L : j + 1 < L N := by omega
        rw [gv_hIn hρ hj1L, hRow_cast]
        rcases hpar with hp | hp
        · have hb2 : 2 * (j / 2) + 2 ≤ ρ := by unfold isBridge at hb; omega
          have := devB (N := N) hi hb2
          rw [← hp] at this
          linarith
        · have hM : gpos N (j / 2) ρ (j + 1) = Mq N := by
            unfold gpos; rw [if_neg (by omega), if_neg (by omega)]
          rw [hM]
          have := devM (N := N) (r := j) (X := (j : ℚ) * (Dq N * (j + 1)))
            (c := Dq N * (ρ + 1)) (by positivity) (by positivity)
          linarith
  · -- vertical edge
    simp only [show (2:ℕ) ≠ 0 by norm_num, show (2:ℕ) ≠ 1 by norm_num,
      show (2:ℕ) ≠ 3 by norm_num, show (2:ℕ) ≠ 4 by norm_num, if_true, if_false] at htail ⊢
    have hρ1 : ρ + 1 < L N := by omega
    unfold vOut at htail
    split_ifs at htail with hdg
    · obtain ⟨e1, e2, e3⟩ := node_inj hj hj' (by norm_num) hk' htail
      subst e1 e2
      rcases hcase with ⟨h1, h2, _⟩ | ⟨_, _, _, h4⟩ | ⟨h1, h2, _, _⟩ | ⟨_, _, h4⟩
      · apply ncan; rw [canonSlots_mem]; subst h1
        refine Or.inr (Or.inr ⟨0, by omega, Or.inr ?_⟩)
        rw [if_pos (by omega)]; simp [hdg]
      · omega
      · omega
      · omega
    · obtain ⟨e1, e2, e3⟩ := node_inj hj hj' (by norm_num) hk' htail
      subst e1 e2
      rcases hcase with ⟨_, _, h3⟩ | ⟨h1, h2, hs, _⟩ | ⟨_, _, _, h3⟩ | ⟨h1, h2, _⟩
      · omega
      · -- deviation (a)
        subst h1
        rw [gv_vIn hρ1 hj, add_zero]
        have hj2 : j < 2 * (ρ / 2) := by unfold isShared at hs; omega
        have := devA (N := N) hi hpar hj2 hρ1
        linarith
      · omega
      · apply ncan; rw [canonSlots_mem]; subst h2
        refine Or.inr (Or.inr ⟨ρ - j, by omega, Or.inr ?_⟩)
        rw [if_pos (by omega), show j + (ρ - j) = ρ by omega]
  · -- destination edge
    simp only [show (3:ℕ) ≠ 0 by norm_num, show (3:ℕ) ≠ 1 by norm_num,
      show (3:ℕ) ≠ 2 by norm_num, if_true, if_false] at htail ⊢
    have hρL : ρ + 1 = L N := by omega
    unfold vOut at htail
    split_ifs at htail with hdg
    · obtain ⟨e1, e2, e3⟩ := node_inj hj hj' (by norm_num) hk' htail
      subst e1 e2
      rcases hcase with ⟨h1, h2, _⟩ | ⟨_, _, _, h4⟩ | ⟨h1, h2, _, _⟩ | ⟨_, _, h4⟩
      · apply ncan; rw [canonSlots_mem]; subst h1
        refine Or.inr (Or.inr ⟨0, by omega, Or.inr ?_⟩)
        rw [if_neg (by omega)]; simp [hdg]
      · omega
      · omega
      · omega
    · obtain ⟨e1, e2, e3⟩ := node_inj hj hj' (by norm_num) hk' htail
      subst e1 e2
      rcases hcase with ⟨_, _, h3⟩ | ⟨h1, h2, hs, _⟩ | ⟨_, _, _, h3⟩ | ⟨h1, h2, _⟩
      · omega
      · subst h1
        have hne : j / 2 ≠ ρ / 2 := by unfold isShared at hs; omega
        rw [gv_tV, if_neg hne]
        have := devM (N := N) (r := ρ) (X := (j : ℚ) * (Dq N * (ρ + 1)))
          (c := (dstCost N j : ℚ)) (by positivity) (by positivity)
        linarith
      · omega
      · apply ncan; rw [canonSlots_mem]; subst h2
        refine Or.inr (Or.inr ⟨ρ - j, by omega, Or.inr ?_⟩)
        rw [if_neg (by omega), show j + (ρ - j) = ρ by omega]
  · -- source edge: tail is sV, not a node
    simp only [show (4:ℕ) ≠ 0 by norm_num, show (4:ℕ) ≠ 1 by norm_num,
      show (4:ℕ) ≠ 2 by norm_num, show (4:ℕ) ≠ 3 by norm_num, if_false] at htail
    unfold sV at htail; omega

end NetworkEquilibriumCLS.LinearNash.Grid.G2


open NetworkEquilibriumCLS.LinearNash

namespace NetworkEquilibriumCLS.LinearNash.Grid.G2

theorem path_eq_of_subset {Gn : Network} {p : Fin Gn.players} {P Q : List (Fin Gn.edges)}
    (hP : IsPath Gn p P) (hQ : IsPath Gn p Q) (hsub : ∀ e ∈ Q, e ∈ P) : Q = P := by
  obtain ⟨vp, ndp, lenp, hdp, lsp, stp⟩ := hP
  obtain ⟨vq, ndq, lenq, hdq, lsq, stq⟩ := hQ
  have key : ∀ k, k ≤ Q.length → k ≤ P.length ∧ vq[k]? = vp[k]? ∧ ∀ m < k, Q[m]? = P[m]? := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [List.head?_eq_getElem?] at hdp hdq
      exact ⟨Nat.zero_le _, by rw [hdp, hdq], fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨hkP, hv, hpre⟩ := ih (by omega)
      have hkQ : k < Q.length := by omega
      obtain ⟨h1, h2⟩ := stq ⟨k, hkQ⟩
      have hmem := hsub Q[k] (List.getElem_mem hkQ)
      obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hmem
      obtain ⟨g1, g2⟩ := stp ⟨m, hm⟩
      simp only at h1 h2 g1 g2
      have hvv : vp[m]? = vp[k]? := by rw [g1, ← hv, h1, hmeq]
      have hmk : m = k := by
        have hmv : m < vp.length := by omega
        have hkv : k < vp.length := by omega
        rw [List.getElem?_eq_getElem hmv, List.getElem?_eq_getElem hkv] at hvv
        exact (ndp.getElem_inj_iff).1 (Option.some.inj hvv)
      subst hmk
      refine ⟨hm, by rw [h2, g2, hmeq], fun m' hm' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm' with h | h
      · exact hpre m' h
      · subst h
        rw [List.getElem?_eq_getElem hkQ, List.getElem?_eq_getElem hm, hmeq]
  obtain ⟨hle, hvl, hpre⟩ := key Q.length le_rfl
  have hlen : Q.length = P.length := by
    rw [List.getLast?_eq_getElem?] at lsp lsq
    rw [lenq, show Q.length + 1 - 1 = Q.length by omega] at lsq
    rw [lenp, show P.length + 1 - 1 = P.length by omega] at lsp
    have h : vp[Q.length]? = vp[P.length]? := by rw [← hvl, lsq, lsp]
    have hq : Q.length < vp.length := by omega
    have hp : P.length < vp.length := by omega
    rw [List.getElem?_eq_getElem hq, List.getElem?_eq_getElem hp] at h
    exact (ndp.getElem_inj_iff).1 (Option.some.inj h)
  apply List.ext_getElem? 
  intro n
  by_cases hn : n < Q.length
  · exact hpre n hn
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem first_edge {N x i' : ℕ} (hx : x < nE N) (hi' : i' < N) (h : tailN N x = sV N i') :
    ∃ r < L N, r / 2 = i' ∧ x = slot N 4 r 0 := by
  obtain ⟨hd, hk, hρ, hj⟩ := slot_decomp hx
  generalize kindOf N x = k at hd hk
  generalize rowOf N x = ρ at hd hρ
  generalize colOf N x = j at hd hj
  subst hd
  rw [tailN_slot hρ hj] at h
  have hs : 2 * (L N * L N) ≤ sV N i' := by unfold sV; omega
  have nd : ∀ k', k' < 2 → node N ρ j k' ≠ sV N i' := by
    intro k' hk' e; have := node_lt N ρ j k' hρ hj hk'; omega
  by_cases hv : slotValid N (slot N k ρ j)
  · rw [if_pos hv] at h
    rw [slotValid_slot hρ hj] at hv
    interval_cases k
    · exact absurd h (nd 0 (by norm_num))
    · simp only [show (1:ℕ) ≠ 0 by norm_num, if_true, if_false] at h
      unfold hOut at h; split_ifs at h
      · exact absurd h (nd 0 (by norm_num))
      · exact absurd h (nd 1 (by norm_num))
    · simp only [show (2:ℕ) ≠ 0 by norm_num, show (2:ℕ) ≠ 1 by norm_num, if_true, if_false] at h
      unfold vOut at h; split_ifs at h
      · exact absurd h (nd 0 (by norm_num))
      · exact absurd h (nd 1 (by norm_num))
    · simp only [show (3:ℕ) ≠ 0 by norm_num, show (3:ℕ) ≠ 1 by norm_num,
        show (3:ℕ) ≠ 2 by norm_num, if_true, if_false] at h
      unfold vOut at h; split_ifs at h
      · exact absurd h (nd 0 (by norm_num))
      · exact absurd h (nd 1 (by norm_num))
    · simp only [show (4:ℕ) ≠ 0 by norm_num, show (4:ℕ) ≠ 1 by norm_num,
        show (4:ℕ) ≠ 2 by norm_num, show (4:ℕ) ≠ 3 by norm_num, if_false] at h
      unfold sV at h
      refine ⟨ρ, hρ, by omega, ?_⟩
      have : j = 0 := by omega
      rw [this]
  · rw [if_neg hv] at h; unfold dummy sV at h; omega

end NetworkEquilibriumCLS.LinearNash.Grid.G2


open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Grid
open NetworkEquilibriumCLS.LinearNash.Grid.G2

theorem solution :
    ∀ (N : ℕ), 0 < N → ∀ (G : Coordination N) (i : Fin N) (es : List (Fin (Grid.gridNet G).edges)),
      IsPath (Grid.gridNet G) (Grid.origPlayer G i) es →
      es.toFinset = Grid.canonSet G (2 * i.val) ∨ es.toFinset = Grid.canonSet G (2 * i.val + 1) ∨
      ∃ b : ℕ, b < 2 ∧
        (Grid.Tc N : ℚ) + Grid.L N - Grid.Wr G (2 * i.val + b) + Grid.Dc N ≤
          ∑ e ∈ es.toFinset, Grid.baseCost G e.val := by
  intro N hN G i es hpath
  have hpath' := hpath
  obtain ⟨vs, hnd, hlen, hhd, hlast, hst⟩ := hpath
  have hiN : i.val < N := i.isLt
  set n := es.length with hn_def
  let v : ℕ → ℕ := fun m => ((vs[m]?).map Fin.val).getD 0
  have hv_tail : ∀ m (h : m < n), v m = tailN N (es[m]).val := by
    intro m h; obtain ⟨h1, _⟩ := hst ⟨m, h⟩; simp only at h1; simp only [v, h1]; rfl
  have hv_head : ∀ m (h : m < n), v (m + 1) = headN N (es[m]).val := by
    intro m h; obtain ⟨_, h2⟩ := hst ⟨m, h⟩; simp only at h2; simp only [v, h2]; rfl
  have hv0 : v 0 = sV N i.val := by
    rw [List.head?_eq_getElem?] at hhd
    simp only [v, hhd]
    show srcN N i.val = sV N i.val
    unfold srcN; rw [if_pos hiN]
  have hvn : v n = tV N i.val := by
    rw [List.getLast?_eq_getElem?, hlen, show n + 1 - 1 = n by omega] at hlast
    simp only [v, hlast]
    show dstN N i.val = tV N i.val
    unfold dstN; rw [if_pos hiN]
  have hval : ∀ a (ha : a < vs.length), v a = (vs[a]).val := by
    intro a ha; simp only [v, List.getElem?_eq_getElem ha]; rfl
  have hinj : ∀ a b, a ≤ n → b ≤ n → v a = v b → a = b := by
    intro a b ha hb h
    rw [hval a (by omega), hval b (by omega)] at h
    exact (hnd.getElem_inj_iff).1 (Fin.ext h)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    have e := hv0; rw [← this, hvn] at e
    unfold sV tV at e; omega
  have hlt : ∀ m (h : m < n), (es[m]).val < nE N := fun m h => (es[m]).isLt
  obtain ⟨r, hrL, hri, hx0⟩ := first_edge (hlt 0 hn1) hiN (by rw [← hv_tail 0 hn1, hv0])
  let cst : ℕ → ℚ := fun m => if h : m < n then baseCost G (es[m]).val else 0
  have hcst : ∀ m (h : m < n), cst m = baseCost G (es[m]).val := by
    intro m h; simp only [cst, dif_pos h]
  have hnodup : es.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro a b h
    have h' := congrArg (fun e : Fin (gridNet G).edges => tailN N e.val) h
    simp only [List.get_eq_getElem] at h'
    rw [← hv_tail a a.isLt, ← hv_tail b b.isLt] at h'
    exact Fin.ext (hinj a b (by omega) (by omega) h')
  have hsum : ∑ e ∈ es.toFinset, baseCost G e.val = ∑ m ∈ Finset.range n, cst m := by
    rw [List.sum_toFinset _ hnodup, Finset.sum_range]
    have : es.map (fun e => baseCost G e.val) = List.ofFn (fun m : Fin n => cst m) := by
      apply List.ext_getElem (by simp [n])
      intro k h1 h2
      simp only [List.getElem_map, List.getElem_ofFn]
      rw [hcst k (by simpa using h1)]
    rw [this, List.sum_ofFn]
  rw [hsum]
  have hback : ∀ d m, m + d = n → 1 ≤ m → gv N i.val (v m) ≤ ∑ k ∈ Finset.Ico m n, cst k := by
    intro d
    induction d with
    | zero =>
      intro m hm _
      rw [show m = n by omega, hvn, gv_tV, if_pos rfl]; simp
    | succ d ih =>
      intro m hm h1
      have hmn : m < n := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot hmn, hcst m hmn, hv_tail m hmn]
      have hne : ∀ i' < N, tailN N (es[m]).val ≠ sV N i' := by
        intro i' hi' e
        rw [← hv_tail m hmn, show m = (m - 1) + 1 by omega, hv_head (m - 1) (by omega)] at e
        exact head_ne_sV (hlt _ _) hi' e
      have h1' := edge_ineq G hiN (hlt m hmn) hne
      rw [← hv_head m hmn] at h1'
      have h2 := ih (m + 1) (by omega) (by omega)
      linarith
  have hfwd : ∀ m, 1 ≤ m → m ≤ n → (∀ k (h : k < m) (h' : k < n), (es[k]).val ∈ canonSlots N r) →
      ∑ k ∈ Finset.range m, cst k = phiv G r (v m) ∧ TrackV N r (v m) := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro _ hmn hcan
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        rw [Finset.sum_range_one, hcst 0 hn1, hx0, source_cost G hrL, hv_head 0 hn1, hx0,
          source_head hrL, phi_node G hrL (by omega) (by norm_num)]
        exact ⟨by simp, Or.inl ⟨0, Nat.zero_le _, rfl⟩⟩
      · obtain ⟨ihs, _⟩ := ih hpos (by omega) (fun k hk hk' => hcan k (by omega) hk')
        have hmlt : m < n := by omega
        have hc := hcan m (by omega) hmlt
        have hx4 : (es[m]).val ≠ slot N 4 r 0 := by
          intro e
          have := hv_tail m hmlt
          rw [e, source_tail hrL, hri, ← hv0] at this
          have := hinj m 0 (by omega) (by omega) this
          omega
        obtain ⟨htr, hphi⟩ := canon_step G hrL hc hx4
        rw [Finset.sum_range_succ, ihs, hv_head m hmlt, hphi, ← hv_tail m hmlt, hcst m hmlt]
        exact ⟨rfl, htr⟩
  have hb2 : r = 2 * i.val ∨ r = 2 * i.val + 1 := by omega
  by_cases hall : ∀ k (h : k < n), (es[k]).val ∈ canonSlots N r
  · -- canonical path
    have hb : r - 2 * i.val < 2 := by omega
    have hcp := canon_isPath N hN G i (r - 2 * i.val) hb
    rw [show 2 * i.val + (r - 2 * i.val) = r by omega] at hcp
    have heq : es = canonPath G r := by
      apply path_eq_of_subset hcp hpath'
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      have := hall k hk
      unfold canonPath
      rw [List.mem_filterMap]
      exact ⟨_, this, by rw [dif_pos (hlt k hk)]⟩
    have hset : es.toFinset = canonSet G r := by rw [heq]; rfl
    rcases hb2 with h | h
    · exact Or.inl (h ▸ hset)
    · exact Or.inr (Or.inl (h ▸ hset))
  · push Not at hall
    have hex : ∃ k, ∃ h : k < n, (es[k]).val ∉ canonSlots N r := hall
    classical
    let m := Nat.find hex
    obtain ⟨hmn, hmc⟩ := Nat.find_spec hex
    have hmin : ∀ k < m, ∀ h : k < n, (es[k]).val ∈ canonSlots N r := by
      intro k hk h
      by_contra hc
      exact Nat.find_min hex hk ⟨h, hc⟩
    have hm1 : 1 ≤ m := by
      by_contra h0
      have : m = 0 := by omega
      apply hmc
      have e : (es[m]).val = slot N 4 r 0 := by simp only [this]; exact hx0
      rw [e, canonSlots_mem]; exact Or.inl rfl
    obtain ⟨hpre, htr⟩ := hfwd m hm1 hmn.le (fun k hk hk' => hmin k hk hk')
    have hvt : v m ≠ tV N (r / 2) := by
      intro e; rw [hri, ← hvn] at e
      have := hinj m n hmn.le le_rfl e; omega
    have hdev := dev G hrL (hlt m hmn) htr hvt (hv_tail m hmn).symm hmc
    rw [← hv_head m hmn, hri] at hdev
    have hbk := hback (n - (m + 1)) (m + 1) (by omega) (by omega)
    have htot : ∑ k ∈ Finset.range n, cst k =
        ∑ k ∈ Finset.range m, cst k + (cst m + ∑ k ∈ Finset.Ico (m + 1) n, cst k) := by
      rw [← Finset.sum_eq_sum_Ico_succ_bot hmn, Finset.sum_range_add_sum_Ico _ hmn.le]
    right; right
    refine ⟨r - 2 * i.val, by omega, ?_⟩
    rw [show 2 * i.val + (r - 2 * i.val) = r by omega, htot, hpre, hcst m hmn]
    unfold Psi Tq Lq Dq at hdev
    linarith
