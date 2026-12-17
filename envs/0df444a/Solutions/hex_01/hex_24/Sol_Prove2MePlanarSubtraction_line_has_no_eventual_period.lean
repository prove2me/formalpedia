-- Prove2me | solution 1 for Prove2MePlanarSubtraction.line_has_no_eventual_period
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:22:32.528504+00:00
-- url     : https://prove2.me/submissions/0abdfc84-0123-417e-be4c-2a571313c77d

import Definitions.hex_16.hex_bd.Def_Prove2MePlanarSubtraction

open Prove2MePlanarSubtraction

namespace CPS

def ML : List (ℕ × ℕ) := [(6,0),(7,0),(8,0),(12,0),(20,0),(28,0),(29,0),(33,0),(38,0),(41,0),
  (49,0),(57,0),(63,0),(33,1),(62,1)]

theorem move_iff (d : ℕ × ℕ) : Move d ↔ d ∈ ML := by
  rcases d with ⟨a, b⟩
  constructor
  · rintro (⟨h1, h2⟩ | h | h)
    · simp only at h1 h2; subst h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [ML]
    · rw [h]; simp [ML]
    · rw [h]; simp [ML]
  · intro h
    simp only [ML, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
      simp [Move]

theorem wins_eq (x y : ℕ) : Wins x y ↔ ∃ d : ℕ × ℕ, Move d ∧ ∃ hd : 0 < d.1 ∧ d.1 ≤ x,
    d.2 ≤ y ∧ ¬ Wins (x - d.1) (y - d.2) := by
  unfold Wins
  rw [Nat.strongRecOn_eq]

def cb (n k : ℕ) : Bool := n.choose k % 2 == 1
def uu (n y : ℕ) : Bool := if n = 0 then true else cb (n - 1) (y + 1)
def vv (n y : ℕ) : Bool := if n = 0 then true else cb (n - 1) y

def gr (r n y : ℕ) : Bool :=
  if r ∈ [0, 1, 2, 3, 4, 5, 18] then false
  else if r = 55 then cb n (y + 1)
  else if r = 19 then !(uu n y && vv n y)
  else if r = 27 then !(!(uu n y && vv n y) && uu n y)
  else if r = 48 then !(!(uu n y && vv n y) && vv n y)
  else true

theorem cb_zero (n : ℕ) : cb n 0 = true := by simp [cb]

theorem pascal (n y : ℕ) : cb n (y + 1) = (uu n y ^^ vv n y) := by
  rcases n with _ | n
  · simp [cb, uu, vv]
  · simp only [uu, vv, cb, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel, Nat.choose_succ_succ]
    rcases Nat.mod_two_eq_zero_or_one (n.choose y) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (n.choose (y + 1)) with h' | h' <;>
      simp [Nat.add_mod, h, h']

theorem child (d e y n r : ℕ) (hr : r < 69) (hd : d ≤ 69) :
    (d ≤ 69 * n + r ∧ e ≤ y ∧ gr ((69 * n + r - d) % 69) ((69 * n + r - d) / 69) (y - e) = false) ↔
    ((d ≤ r ∨ 1 ≤ n) ∧ e ≤ y ∧ gr ((r + 69 - d) % 69) (if d ≤ r then n else n - 1) (y - e) = false) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, h2, ?_⟩
    rw [show (r + 69 - d) % 69 = (69 * n + r - d) % 69 by omega,
      show (if d ≤ r then n else n - 1) = (69 * n + r - d) / 69 by split_ifs <;> omega]
    exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, h2, ?_⟩
    rw [show (r + 69 - d) % 69 = (69 * n + r - d) % 69 by omega,
      show (if d ≤ r then n else n - 1) = (69 * n + r - d) / 69 by split_ifs <;> omega] at h3
    exact h3

set_option maxHeartbeats 4000000 in
theorem main : ∀ x y, Wins x y ↔ gr (x % 69) (x / 69) y = true := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  intro y
  rw [wins_eq]
  have e1 : (∃ d : ℕ × ℕ, Move d ∧ ∃ hd : 0 < d.1 ∧ d.1 ≤ x, d.2 ≤ y ∧ ¬ Wins (x - d.1) (y - d.2)) ↔
      ∃ d ∈ ML, d.1 ≤ x ∧ d.2 ≤ y ∧ gr ((x - d.1) % 69) ((x - d.1) / 69) (y - d.2) = false := by
    constructor
    · rintro ⟨d, hm, ⟨hp, hx⟩, hy, hw⟩
      rw [ih _ (by omega)] at hw
      exact ⟨d, (move_iff d).1 hm, hx, hy, by simpa using hw⟩
    · rintro ⟨d, hm, hx, hy, hw⟩
      have hp : 0 < d.1 := by
        simp only [ML, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;>
          norm_num
      refine ⟨d, (move_iff d).2 hm, ⟨hp, hx⟩, hy, ?_⟩
      rw [ih _ (by omega)]; simp [hw]
  rw [e1]
  obtain ⟨n, r, hr, rfl⟩ : ∃ n r, r < 69 ∧ x = 69 * n + r := ⟨x / 69, x % 69, Nat.mod_lt _ (by norm_num), by omega⟩
  have hmod : (69 * n + r) % 69 = r := by omega
  have hdiv : (69 * n + r) / 69 = n := by omega
  rw [hmod, hdiv]
  simp only [ML, List.mem_cons, List.mem_nil_iff, or_false, exists_eq_or_imp, exists_eq_left]
  simp only [child _ _ y n r hr (by norm_num : (6:ℕ) ≤ 69), child _ _ y n r hr (by norm_num : (7:ℕ) ≤ 69),
    child _ _ y n r hr (by norm_num : (8:ℕ) ≤ 69), child _ _ y n r hr (by norm_num : (12:ℕ) ≤ 69),
    child _ _ y n r hr (by norm_num : (20:ℕ) ≤ 69), child _ _ y n r hr (by norm_num : (28:ℕ) ≤ 69),
    child _ _ y n r hr (by norm_num : (29:ℕ) ≤ 69), child _ _ y n r hr (by norm_num : (33:ℕ) ≤ 69),
    child _ _ y n r hr (by norm_num : (38:ℕ) ≤ 69), child _ _ y n r hr (by norm_num : (41:ℕ) ≤ 69),
    child _ _ y n r hr (by norm_num : (49:ℕ) ≤ 69), child _ _ y n r hr (by norm_num : (57:ℕ) ≤ 69),
    child _ _ y n r hr (by norm_num : (63:ℕ) ≤ 69), child _ _ y n r hr (by norm_num : (62:ℕ) ≤ 69)]
  clear e1 ih hmod hdiv
  interval_cases r <;> simp [gr]
  · rcases n with _ | n <;> rcases y with _ | y <;> simp [uu, vv, cb_zero]
  · rcases n with _ | n <;> rcases y with _ | y <;> simp [uu, vv, cb_zero]
  · rcases n with _ | n <;> rcases y with _ | y <;> simp [uu, vv, cb_zero]
  · rw [pascal]; cases uu n y <;> cases vv n y <;> simp

theorem odd_iff (y : ℕ) : (2 * y + 1).choose (y + 1) % 2 = 1 ↔ ∃ k : ℕ, y + 1 = 2 ^ k := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  have hl : (2 * y + 1).choose (y + 1) % 2 =
      ((2 * y + 1) % 2).choose ((y + 1) % 2) * ((2 * y + 1) / 2).choose ((y + 1) / 2) % 2 :=
    @Choose.choose_modEq_choose_mod_mul_choose_div_nat _ _ _ ⟨Nat.prime_two⟩
  rw [hl, show (2 * y + 1) % 2 = 1 by omega, show (2 * y + 1) / 2 = y by omega]
  rcases Nat.even_or_odd' y with ⟨z, rfl | rfl⟩
  · rw [show (2 * z + 1) % 2 = 1 by omega, show (2 * z + 1) / 2 = z by omega, Nat.choose_one_right,
      one_mul, ← Nat.centralBinom_eq_two_mul_choose]
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp; exact ⟨0, rfl⟩
    · have h2 := Nat.two_dvd_centralBinom_of_one_le hz
      constructor
      · intro h; omega
      · rintro ⟨k, hk⟩
        rcases k with _ | k
        · simp at hk; omega
        · rw [pow_succ] at hk; omega
  · rw [show (2 * z + 1 + 1) % 2 = 0 by omega, show (2 * z + 1 + 1) / 2 = z + 1 by omega,
      Nat.choose_zero_right, one_mul, ih z (by omega)]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨k + 1, by rw [pow_succ]; omega⟩
    · rintro ⟨k, hk⟩
      rcases k with _ | k
      · simp at hk
      · exact ⟨k, by rw [pow_succ] at hk; omega⟩

theorem line (y : ℕ) : Wins (138 * y + 124) y ↔ ∃ k : ℕ, y + 1 = 2 ^ k := by
  rw [main, show (138 * y + 124) % 69 = 55 by omega, show (138 * y + 124) / 69 = 2 * y + 1 by omega,
    ← odd_iff]
  simp [gr, cb]

def pt (y : ℕ) : ℕ × ℕ := (138 * y + 124, y)

theorem lin_closed (b : ℕ × ℕ) (g : List (ℕ × ℕ)) :
    ∃ M s, 0 < s ∧ ∀ y, LinearMember b g (pt y) → (y < M ∨ LinearMember b g (pt (y + s))) := by
  by_cases hb : ∃ M, ∀ y, LinearMember b g (pt y) → y < M
  · obtain ⟨M, hM⟩ := hb
    exact ⟨M, 1, one_pos, fun y hy => Or.inl (hM y hy)⟩
  · push Not at hb
    choose Y hY hYM using hb
    let seq : ℕ → ℕ := fun k => Nat.rec (Y 0) (fun _ prev => Y (prev + 1)) k
    have hseq : StrictMono seq := strictMono_nat_of_lt_succ (fun k => by
      show seq k < Y (seq k + 1)
      have := hYM (seq k + 1); omega)
    have hmem : ∀ k, LinearMember b g (pt (seq k)) := fun k => by cases k <;> exact hY _
    choose A hA using hmem
    obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (α := Fin g.length → ℕ) A
    have hlt := hseq hmn
    refine ⟨0, seq n - seq m, by omega, fun y hy => Or.inr ?_⟩
    obtain ⟨c, hc1, hc2⟩ := hy
    refine ⟨fun i => c i + (A n i - A m i), ?_, ?_⟩
    · have key : ∑ i, A n i * (g.get i).1 =
          ∑ i, A m i * (g.get i).1 + ∑ i, (A n i - A m i) * (g.get i).1 := by
        rw [← Finset.sum_add_distrib]; congr 1; funext i; rw [← add_mul, Nat.add_sub_cancel' (hle i)]
      have h1 := (hA n).1
      have h2 := (hA m).1
      simp only [add_mul, Finset.sum_add_distrib]
      simp only [pt] at h1 h2 hc1 ⊢
      omega
    · have key : ∑ i, A n i * (g.get i).2 =
          ∑ i, A m i * (g.get i).2 + ∑ i, (A n i - A m i) * (g.get i).2 := by
        rw [← Finset.sum_add_distrib]; congr 1; funext i; rw [← add_mul, Nat.add_sub_cancel' (hle i)]
      have h1 := (hA n).2
      have h2 := (hA m).2
      simp only [add_mul, Finset.sum_add_distrib]
      simp only [pt] at h1 h2 hc2 ⊢
      omega

theorem semi_closed (S : Set (ℕ × ℕ)) (hS : Semilinear S) :
    ∃ M P, 0 < P ∧ ∀ y, M ≤ y → pt y ∈ S → pt (y + P) ∈ S := by
  obtain ⟨k, b, g, rfl⟩ := hS
  choose Mf sf hs hcl using fun i => lin_closed (b i) (g i)
  refine ⟨∑ i, Mf i, ∏ i, sf i, Finset.prod_pos (fun i _ => hs i), ?_⟩
  rintro y hy ⟨i, hi⟩
  refine ⟨i, ?_⟩
  have hMi : Mf i ≤ y := le_trans (Finset.single_le_sum (fun j _ => Nat.zero_le _)
    (Finset.mem_univ i)) hy
  have iter : ∀ t, LinearMember (b i) (g i) (pt (y + t * sf i)) := by
    intro t
    induction t with
    | zero => simpa using hi
    | succ t ih =>
      rcases hcl i _ ih with h | h
      · omega
      · rw [show y + (t + 1) * sf i = y + t * sf i + sf i by ring]; exact h
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem sf (Finset.mem_univ i)
  rw [ht, mul_comm]
  exact iter t

theorem not_pow {t z : ℕ} (h1 : 2 ^ t < z) (h2 : z < 2 ^ (t + 1)) : ¬ ∃ j, z = 2 ^ j := by
  rintro ⟨j, rfl⟩
  rcases le_or_gt j t with h | h
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) h; omega
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h); omega

end CPS

theorem solA (y : ℕ) : Wins (138*y+124) y ↔ ∃ k : ℕ, y+1=2^k := CPS.line y

theorem solution (N s : ℕ) (_hs : 0 < s) :
    ∃ y : ℕ, N ≤ y ∧
      ((Wins (138*y+124) y ∧ ¬ Wins (138*(y+s)+124) (y+s)) ∨
       (¬ Wins (138*y+124) y ∧ Wins (138*(y+s)+124) (y+s))) := by
  have hk : N + s < 2 ^ (N + s) := Nat.lt_two_pow_self
  refine ⟨2 ^ (N + s) - 1, by omega, Or.inl ⟨(CPS.line _).2 ⟨N + s, by omega⟩, ?_⟩⟩
  rw [CPS.line]
  rintro ⟨j, hj⟩
  exact CPS.not_pow (t := N + s) (z := 2 ^ (N + s) + s) (by omega) (by rw [pow_succ]; omega) ⟨j, by omega⟩

theorem solC :
    ¬ Semilinear {p : ℕ×ℕ | Wins p.1 p.2} ∧
    ¬ Semilinear {p : ℕ×ℕ | ¬ Wins p.1 p.2} := by
  constructor
  · intro hS
    obtain ⟨M, P, hP, hcl⟩ := CPS.semi_closed _ hS
    have ht : M + P < 2 ^ (M + P) := Nat.lt_two_pow_self
    have h := hcl (2 ^ (M + P) - 1) (by omega) (by
      show Wins (138 * (2 ^ (M + P) - 1) + 124) (2 ^ (M + P) - 1)
      exact (CPS.line _).2 ⟨M + P, by omega⟩)
    change Wins (138 * (2 ^ (M + P) - 1 + P) + 124) (2 ^ (M + P) - 1 + P) at h
    rw [CPS.line] at h
    exact CPS.not_pow (t := M + P) (z := 2 ^ (M + P) + P) (by omega) (by rw [pow_succ]; omega)
      (by obtain ⟨j, hj⟩ := h; exact ⟨j, by omega⟩)
  · intro hS
    obtain ⟨M, P, hP, hcl⟩ := CPS.semi_closed _ hS
    have ht : M + P < 2 ^ (M + P) := Nat.lt_two_pow_self
    have h2 : 2 ^ (M + P + 1) = 2 * 2 ^ (M + P) := by rw [pow_succ]; ring
    have h := hcl (2 ^ (M + P + 1) - 1 - P) (by omega) (by
      show ¬ Wins (138 * (2 ^ (M + P + 1) - 1 - P) + 124) (2 ^ (M + P + 1) - 1 - P)
      rw [CPS.line]
      exact CPS.not_pow (t := M + P) (z := 2 ^ (M + P + 1) - P) (by omega) (by omega)
        |> fun hn ⟨j, hj⟩ => hn ⟨j, by omega⟩)
    change ¬ Wins (138 * (2 ^ (M + P + 1) - 1 - P + P) + 124) (2 ^ (M + P + 1) - 1 - P + P) at h
    rw [CPS.line] at h
    exact h ⟨M + P + 1, by omega⟩
