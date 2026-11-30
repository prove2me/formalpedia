-- Prove2me | Definitions.hex_53.hex_e3.Def_EvenCycleListing723_RAM_Q_Input
-- name    : EvenCycleListing723_RAM_Q_Input
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T08:05:22.707868+00:00
-- url     : https://prove2.me/theorems/53e3471b-7654-48ee-9b8b-45dddba6125e
-- title:
--   The input encoding
-- statement:
--   Facts about `graphInput`: $n$ in cell $0$, adjacency entries at $1+vn+w$, zeros beyond.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_72.hex_87.Def_EvenCycleListing723_RAM_Inv
import Definitions.hex_75.hex_4e.Def_EvenCycleListing723_Main_Execution

set_option autoImplicit false

namespace ECL
open Light EvenCycleListing723.Main

theorem graphInput_flat {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphInput G = (n : ℤ) :: List.ofFn (fun k : Fin (n * n) => by
      classical
      exact if G.Adj ⟨k / n, Nat.div_lt_of_lt_mul k.isLt⟩
        ⟨k % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at k; exact k.elim0))⟩
        then (1 : ℤ) else 0) := by
  classical
  unfold graphInput
  congr 1
  rw [List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  have h1 : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, zero_add]
  have h2 : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have key : ∀ (a b : Fin n), a = i → b = j →
      ((if G.Adj a b then (1:ℤ) else 0) = if G.Adj i j then 1 else 0) := by rintro _ _ rfl rfl; rfl
  exact (key _ _ (Fin.ext (by simp [h1])) (Fin.ext (by simp [h2]))).symm

theorem graphInput_len {n : ℕ} (G : SimpleGraph (Fin n)) : (graphInput G).length = 1 + n * n := by
  rw [graphInput_flat]; simp; ring

theorem graphInput_zero {n : ℕ} (G : SimpleGraph (Fin n)) : (graphInput G).getD 0 0 = n := by
  rw [graphInput_flat]; rfl

theorem graphInput_adj {n : ℕ} (G : SimpleGraph (Fin n)) (v w : Fin n) :
    (graphInput G).getD (1 + v.val * n + w.val) 0 = (by classical exact if G.Adj v w then 1 else 0) := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact v.elim0)
  have hk : v.val * n + w.val < n * n := by
    have := v.isLt; have := w.isLt; nlinarith
  rw [graphInput_flat, show 1 + v.val * n + w.val = (v.val * n + w.val) + 1 by ring]
  rw [List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn]
  have h1 : (v.val * n + w.val) / n = v.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt w.isLt, zero_add]
  have h2 : (v.val * n + w.val) % n = w.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w.isLt]
  have key : ∀ (a b : Fin n), a = v → b = w →
      ((if G.Adj a b then (1:ℤ) else 0) = if G.Adj v w then 1 else 0) := by rintro _ _ rfl rfl; rfl
  exact key _ _ (Fin.ext (by simp [h1])) (Fin.ext (by simp [h2]))

theorem graphInput_beyond {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) (ha : 1 + n * n ≤ a) :
    (graphInput G).getD a 0 = 0 := by
  rw [List.getD_eq_default _ _ (by rw [graphInput_len]; exact ha)]

theorem graphInput_bound {n : ℕ} (G : SimpleGraph (Fin n)) (a : ℕ) :
    0 ≤ (graphInput G).getD a 0 ∧ (graphInput G).getD a 0 ≤ n := by
  classical
  rw [graphInput_flat]
  rcases a with _ | a
  · simp
  · rw [List.getD_cons_succ]
    by_cases ha : a < n * n
    · have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp at ha
        · exact h
      rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_ofFn]
      split_ifs <;> constructor <;> push_cast <;> omega
    · rw [List.getD_eq_default _ _ (by simpa using ha)]; simp

end ECL


