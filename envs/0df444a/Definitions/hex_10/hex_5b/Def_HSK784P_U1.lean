-- Prove2me | Definitions.hex_10.hex_5b.Def_HSK784P_U1
-- name    : HSK784P_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T08:57:22.817722+00:00
-- url     : https://prove2.me/theorems/105b9eb8-c9a6-5c1e-9977-77c00feee87f
-- title:
--   d-Hitting Set element kernel: proof library unit U1
-- statement:
--   Library unit `HSK784P_U1` of the machine-checked proof of Theorem 1.1 of Sheng–Xiao, *A Near-Linear Element-Kernel for d-Hitting Set*: the pure kernelization function (core-rule kernel, greedy packing, two-level hashing, the CNF $\Phi_F$ and the variable-pair reduction), its correctness and size analysis (Lemmas 2.2, 2.4, 3.2, 4.2–4.5), its polynomial-time computability, and its implementation on the log-cost RAM with fair coins (structured-command compiler, bootstrap/preprocessing, multitape Turing machine simulator, output decoder). The unit consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   Sheng–Xiao, A Near-Linear Element-Kernel for d-Hitting Set (STOC 2027 #784, mission resources), Theorem 1.1 and Sections 2-4

import Definitions.hex_a7.hex_8b.Def_HSK784_U0
import Definitions.hex_0f.hex_b1.Def_HSK784P_U0

section
open Turing.MultiTapeTM
namespace HSK.RAM.Prep
theorem encIn_eq (cs : List Bool) (L : List ℕ) :
    encIn (cs, L) = frame cs ++ L.flatMap (fun v => frame (Nat.bits v)) := by
  simp [encIn]; rfl
theorem frame_getD (w : List Bool) (t : ℕ) :
    ((frame w).map Bool.toNat).getD t 0 =
      if t < 2 * w.length then (if t % 2 = 0 then 1 else (w.getD (t / 2) false).toNat) else 0 := by
  induction w generalizing t with
  | nil => cases t <;> simp
  | cons b w ih =>
    rcases t with _ | _ | t
    · simp
    · simp; intro h; omega
    · simp only [frame_cons, List.map_cons, List.getD_cons_succ, List.length_cons]
      rw [ih t]
      have e1 : (t + 1 + 1) / 2 = t / 2 + 1 := by omega
      rw [e1, List.getD_cons_succ]
      split_ifs <;> first | rfl | omega | (congr 1; omega) | (congr 2; omega) | simp_all
theorem bits_getD (v i : ℕ) : (Nat.bits v).getD i false = v.testBit i := by
  rw [Nat.testBit_eq_inth, List.getI_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
theorem bit_step (v i : ℕ) :
    (2 ^ i ≤ v % 2 ^ (i + 1) ↔ v.testBit i = true) ∧
      (2 ^ i ≤ v % 2 ^ (i + 1) → v % 2 ^ (i + 1) - 2 ^ i = v % 2 ^ i) ∧
      (¬ 2 ^ i ≤ v % 2 ^ (i + 1) → v % 2 ^ (i + 1) = v % 2 ^ i) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have h1 : v % 2 ^ i < 2 ^ i := Nat.mod_lt _ (by positivity)
  have h2 : v / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : v / 2 ^ i % 2 = 0 ∨ v / 2 ^ i % 2 = 1) with h | h
  · rw [h]; simp; omega
  · rw [h]; simp
def hC (τ : ℕ → Bool) (i t : ℕ) : ℕ :=
  if t < 2 * i then (if t % 2 = 1 then (τ (t / 2)).toNat else 1) else 0
theorem hC_zero (τ : ℕ → Bool) (t : ℕ) : hC τ 0 t = 0 := by simp [hC]
theorem hC_succ (τ : ℕ → Bool) (i t : ℕ) :
    hC τ (i + 1) t = if t = 2 * i then 1 else if t = 2 * i + 1 then (τ i).toNat else hC τ i t := by
  unfold hC
  split_ifs <;> first | rfl | omega | (congr 1; omega) | (congr 2; omega) | simp_all
theorem hC_full (τ : ℕ → Bool) (R t : ℕ) :
    hC τ R t = ((frame (coinsOf τ R)).map Bool.toNat).getD t 0 := by
  rw [frame_getD, hC]
  simp only [coinsOf, List.length_map, List.length_range]
  by_cases h : t < 2 * R
  · rw [if_pos h, if_pos h]
    by_cases h2 : t % 2 = 1
    · rw [if_pos h2, if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega)]
      rfl
    · rw [if_neg h2, if_pos (by omega)]
  · rw [if_neg h, if_neg h]
def hS (i t : ℕ) : ℕ := if t < 2 * i ∧ t % 2 = 1 then 2 ^ (t / 2) else 0
theorem hS_zero (t : ℕ) : hS 0 t = 0 := by simp [hS]
theorem hS_succ (i t : ℕ) : hS (i + 1) t = if t = 2 * i + 1 then 2 ^ i else hS i t := by
  unfold hS
  split_ifs <;> first | rfl | omega | (congr 1; omega) | (congr 2; omega) | simp_all
def hD (v s i t : ℕ) : ℕ :=
  if t < 2 * i then (if t % 2 = 1 then 2 ^ (t / 2) else 0)
  else if t < 2 * s then (if t % 2 = 1 then (v.testBit (t / 2)).toNat else 1) else 0
theorem hD_top (v s t : ℕ) : hD v s s t = hS s t := by
  unfold hD hS
  split_ifs <;> first | rfl | omega | (congr 1; omega) | (congr 2; omega) | simp_all
theorem hD_step (v s i t : ℕ) (hi : i < s) :
    hD v s i t = if t = 2 * i then 1 else if t = 2 * i + 1 then (v.testBit i).toNat
      else hD v s (i + 1) t := by
  unfold hD
  split_ifs <;> first | rfl | omega | (congr 1; omega) | (congr 2; omega) | simp_all
theorem hD_val (v s i : ℕ) (hi : i < s) : hD v s (i + 1) (2 * i + 1) = 2 ^ i := by
  unfold hD
  split_ifs <;> first | rfl | omega | (congr 1; omega) | (congr 2; omega) | simp_all
theorem hD_bot (v t : ℕ) : hD v v.size 0 t = ((frame (Nat.bits v)).map Bool.toNat).getD t 0 := by
  rw [frame_getD, hD, Nat.size_eq_bits_len]
  rw [if_neg (by omega)]
  by_cases h : t < 2 * v.size
  · rw [if_pos h, if_pos h]
    by_cases h2 : t % 2 = 1
    · rw [if_pos h2, if_neg (by omega), bits_getD]
    · rw [if_neg h2, if_pos (by omega)]
  · rw [if_neg h, if_neg h]
def regF (W : List ℕ) (h : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t < W.length then W.getD t 0 else h (t - W.length)
theorem regF_list (W f : List ℕ) (t : ℕ) :
    regF W (fun t => f.getD t 0) t = (W ++ f).getD t 0 := by
  unfold regF
  by_cases h : t < W.length
  · rw [if_pos h, List.getD_append _ _ _ _ h]
  · rw [if_neg h, List.getD_append_right _ _ _ _ (by omega)]
theorem getElem!_eq_getD' (u : List Bool) (j : ℕ) : u[j]! = u.getD j false := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]; rfl
theorem map_toNat_getD (u : List Bool) (j : ℕ) :
    (u.map Bool.toNat).getD j 0 = (u.getD j false).toNat := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases u[j]? <;> rfl
end HSK.RAM.Prep

end

section
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM Turing.MultiTapeTM
theorem regF_upd (W : List ℕ) (h h' : ℕ → ℕ) (t0 v : ℕ) (hh : ∀ t, h' t = if t = t0 then v else h t)
    (t : ℕ) : regF W h' t = if t = W.length + t0 then v else regF W h t := by
  unfold regF
  by_cases ht : t < W.length
  · rw [if_pos ht, if_neg (by omega), if_pos ht]
  · rw [if_neg ht, hh, if_neg ht]
    by_cases h2 : t - W.length = t0
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)]
theorem esz_loop (τ : ℕ → Bool) (J V IB v : ℕ) (W : List ℕ) (s : St) (hB : Bnd V s)
    (h1 : s.mem 1 = 1) (h27 : s.mem 27 = v + 1) (h28 : s.mem 28 = 1)
    (h29 : s.mem 29 = IB + W.length + 1) (hIB : 64 ≤ IB)
    (hreg : ∀ a, IB ≤ a → s.mem a = regF W (hS 0) (a - IB))
    (hV : IB + W.length + 2 * v + 64 ≤ V) :
    ∃ t k, Exec τ J (.loop 27 28 (blk sizeL)) s t k ∧ k ≤ (6 * v.size + 1) * uc V J ∧
      t.cur = s.cur ∧ Bnd V t ∧ t.mem 29 = IB + W.length + 2 * v.size + 1 ∧
      (∀ x, x < IB → x ≠ 28 → x ≠ 29 → t.mem x = s.mem x) ∧
      (∀ a, IB ≤ a → t.mem a = regF W (hS v.size) (a - IB)) := by
  have hsv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨t, k, e, ⟨tcur, bt, t28, t29, tf, treg⟩, hk⟩ :=
    loop_rule (τ := τ) (J := J) 27 28 (blk sizeL) v.size (4 * uc V J) (uc V J)
      (fun i t => t.cur = s.cur ∧ Bnd V t ∧ t.mem 28 = 2 ^ i ∧
        t.mem 29 = IB + W.length + 2 * i + 1 ∧
        (∀ x, x < IB → x ≠ 28 → x ≠ 29 → t.mem x = s.mem x) ∧
        (∀ a, IB ≤ a → t.mem a = regF W (hS i) (a - IB)))
    (fun i t hi ht => by
      obtain ⟨hc, hBt, hp, hq, hf, hr⟩ := ht
      have hpv : 2 ^ i ≤ v := Nat.lt_size.mp hi
      have t27 : t.mem 27 = v + 1 := (hf 27 (by omega) (by omega) (by omega)).trans h27
      have t1 : t.mem 1 = 1 := (hf 1 (by omega) (by omega) (by omega)).trans h1
      have hok : okL V τ t sizeL := by
        simp (disch := omega) only [sizeL, okL_cons, okL_nil, okI, e_add, e_store,
          Function.update_of_ne, upd_same', hp, hq, t1]
        and_intros <;> first | omega | trivial
      obtain ⟨e, bt'⟩ := exec_blk τ J V sizeL t hBt hok
      refine ⟨by rw [t27, hp]; omega, jc_le hBt (by omega) (by omega), _, _, e, by simp [sizeL],
        ⟨?_, bt', ?_, ?_, ?_, ?_⟩, jc0_le bt'⟩
      · simp [sizeL, hc]
      · simp (disch := omega) only [sizeL, runL_cons, runL_nil, e_add, e_store,
          Function.update_of_ne, upd_same', hp, hq, t1]
        (try rw [pow_succ]) <;> (try ring)
      · simp (disch := omega) only [sizeL, runL_cons, runL_nil, e_add, e_store,
          Function.update_of_ne, upd_same', hp, hq, t1]
        omega
      · intro x hx1 hx2 hx3
        simp (disch := omega) only [sizeL, runL_cons, runL_nil, e_add, e_store,
          Function.update_of_ne, upd_same', hp, hq, t1]
        exact hf x hx1 hx2 hx3
      · intro a ha
        rw [regF_upd W (hS i) (hS (i + 1)) (2 * i + 1) (2 ^ i) (fun t => hS_succ i t) (a - IB)]
        by_cases ha1 : a = IB + W.length + 2 * i + 1
        · subst ha1
          simp (disch := omega) only [sizeL, runL_cons, runL_nil, e_add, e_store,
            Function.update_of_ne, upd_same', hp, hq, t1]
          rw [if_pos (by omega)]
        · simp (disch := omega) only [sizeL, runL_cons, runL_nil, e_add, e_store,
            Function.update_of_ne, upd_same', hp, hq, t1]
          rw [if_neg (by omega)]
          exact hr a ha)
    (fun t ht => by
      obtain ⟨hc, hBt, hp, hq, hf, hr⟩ := ht
      have t27 : t.mem 27 = v + 1 := (hf 27 (by omega) (by omega) (by omega)).trans h27
      exact ⟨by rw [t27, hp]; exact Nat.lt_size_self v, jc_le hBt (by omega) (by omega)⟩) s
    ⟨rfl, hB, by rw [h28]; simp, by rw [h29]; try simp, fun x _ _ _ => rfl, hreg⟩
  exact ⟨t, k, e, by nlinarith, tcur, bt, t29, tf, treg⟩
theorem desc_step (τ : ℕ → Bool) (J V IB v n i : ℕ) (W : List ℕ) (s : St) (hB : Bnd V s)
    (hi : i < n) (h0 : s.mem 0 = 0) (h1 : s.mem 1 = 1) (h29 : s.mem 29 = IB + W.length + 2 * (i + 1) + 1)
    (h32 : s.mem 32 = v % 2 ^ (i + 1)) (hIB : 64 ≤ IB)
    (hreg : ∀ a, IB ≤ a → s.mem a = regF W (hD v n (i + 1)) (a - IB))
    (hV : IB + W.length + 2 * n + 64 ≤ V) :
    ∃ t k, Exec τ J descC s t k ∧ k ≤ 8 * uc V J ∧ t.cur = s.cur ∧ Bnd V t ∧
      t.mem 29 = IB + W.length + 2 * i + 1 ∧ t.mem 32 = v % 2 ^ i ∧
      (∀ x, x < IB → x ≠ 29 → x ≠ 32 → x ≠ 33 → x ≠ 34 → t.mem x = s.mem x) ∧
      (∀ a, IB ≤ a → t.mem a = regF W (hD v n i) (a - IB)) := by
  obtain ⟨e1, b1⟩ := exec_blk τ J V desc1L s hB (by
    simp (disch := omega) only [desc1L, okL_cons, okL_nil, okI, e_monus, e_load,
      Function.update_of_ne, upd_same']
    and_intros <;> first | omega | trivial)
  set s1 := runL τ s desc1L with hs1
  have s1f : ∀ x, x ≠ 29 → x ≠ 33 → s1.mem x = s.mem x := by
    intro x _ _
    simp (disch := omega) only [hs1, desc1L, runL_cons, runL_nil, e_monus, e_load,
      Function.update_of_ne]
  have s129 : s1.mem 29 = IB + W.length + 2 * i + 1 := by
    simp (disch := omega) only [hs1, desc1L, runL_cons, runL_nil, e_monus, e_load,
      Function.update_of_ne, upd_same', h29, h1]
    omega
  have s133 : s1.mem 33 = 2 ^ i := by
    simp (disch := omega) only [hs1, desc1L, runL_cons, runL_nil, e_monus, e_load,
      Function.update_of_ne, upd_same', h29, h1]
    rw [hreg _ (by omega), regF, if_neg (by omega)]
    rw [show IB + W.length + 2 * (i + 1) + 1 - 1 - 1 - IB - W.length = 2 * i + 1 by omega]
    exact hD_val v n i hi
  have s1cur : s1.cur = s.cur := by simp [hs1, desc1L]
  clear_value s1
  have hbs := bit_step v i
  have hite : ∃ s2 k2, Exec τ J (.ite 33 32 (blk [.monus 32 32 33, .store 29 1]) (blk [.store 29 0]))
      s1 s2 k2 ∧ k2 ≤ 3 * uc V J ∧ s2.cur = s.cur ∧ Bnd V s2 ∧ s2.mem 32 = v % 2 ^ i ∧
      (∀ x, x ≠ 32 → x ≠ IB + W.length + 2 * i + 1 → s2.mem x = s1.mem x) ∧
      s2.mem (IB + W.length + 2 * i + 1) = (v.testBit i).toNat := by
    have hj := jc_le (J := J) b1 (x := 33) (y := 32) (by omega) (by omega)
    have s132 : s1.mem 32 = v % 2 ^ (i + 1) := (s1f 32 (by omega) (by omega)).trans h32
    by_cases hc : 2 ^ i ≤ v % 2 ^ (i + 1)
    · obtain ⟨e, b⟩ := exec_blk τ J V [.monus 32 32 33, .store 29 1] s1 b1 (by
        simp only [okL_cons, okL_nil, okI]; and_intros <;> first | omega | trivial)
      refine ⟨_, _, ite_T (by rw [s133, s132]; exact hc) e,
        by simp only [List.length_cons, List.length_nil]; omega, by simp [s1cur], b,
        ?_, ?_, ?_⟩
      · simp (disch := omega) only [runL_cons, runL_nil, e_monus, e_store,
          Function.update_of_ne, upd_same', s129, s133, s132]
        exact hbs.2.1 hc
      · intro x hx1 hx2
        simp (disch := omega) only [runL_cons, runL_nil, e_monus, e_store,
          Function.update_of_ne, upd_same', s129]
      · simp (disch := omega) only [runL_cons, runL_nil, e_monus, e_store,
          Function.update_of_ne, upd_same', s129]
        rw [s1f 1 (by omega) (by omega), h1, hbs.1.mp hc]; rfl
    · obtain ⟨e, b⟩ := exec_blk τ J V [.store 29 0] s1 b1 (by
        simp only [okL_cons, okL_nil, okI]; and_intros <;> first | omega | trivial)
      have hj2 := jc0_le (J := J) b
      refine ⟨_, _, ite_F (by rw [s133, s132]; exact hc) e,
        by simp only [List.length_cons, List.length_nil]; omega, by simp [s1cur], b,
        ?_, ?_, ?_⟩
      · simp (disch := omega) only [runL_cons, runL_nil, e_store,
          Function.update_of_ne, upd_same', s129, s132]
        exact hbs.2.2 hc
      · intro x hx1 hx2
        simp (disch := omega) only [runL_cons, runL_nil, e_store,
          Function.update_of_ne, upd_same', s129]
      · simp (disch := omega) only [runL_cons, runL_nil, e_store,
          Function.update_of_ne, upd_same', s129]
        rw [s1f 0 (by omega) (by omega), h0]
        have : v.testBit i = false := by
          rcases hb : v.testBit i
          · rfl
          · exact absurd (hbs.1.mpr hb) hc
        rw [this]; rfl
  obtain ⟨s2, k2, e2, hk2, s2cur, b2, s232, s2f, s2bit⟩ := hite
  have s229 : s2.mem 29 = IB + W.length + 2 * i + 1 :=
    (s2f 29 (by omega) (by omega)).trans s129
  obtain ⟨e3, b3⟩ := exec_blk τ J V desc2L s2 b2 (by
    simp (disch := omega) only [desc2L, okL_cons, okL_nil, okI, e_monus, e_store,
      Function.update_of_ne, upd_same']
    and_intros <;> first | omega | trivial)
  have s21 : s2.mem 1 = 1 :=
    (s2f 1 (by omega) (by omega)).trans ((s1f 1 (by omega) (by omega)).trans h1)
  refine ⟨_, _, seqs_cons' e1 (seqs_cons' e2 (seqs_cons' e3 (seqs_nil' _))), ?_, ?_, b3, ?_, ?_,
    ?_, ?_⟩
  · simp only [desc1L, desc2L, List.length_cons, List.length_nil]; omega
  · simp [desc2L, s2cur]
  · simp (disch := omega) only [desc2L, runL_cons, runL_nil, e_monus, e_store,
      Function.update_of_ne, upd_same', s229, s21]
  · simp (disch := omega) only [desc2L, runL_cons, runL_nil, e_monus, e_store,
      Function.update_of_ne, upd_same', s229, s21, s232]
  · intro x hx1 hx2 hx3 hx4 hx5
    simp (disch := omega) only [desc2L, runL_cons, runL_nil, e_monus, e_store,
      Function.update_of_ne, upd_same', s229, s21]
    rw [s2f x hx3 (by omega)]
    exact s1f x hx2 hx4
  · intro a ha
    have hh1 : ∀ t, (fun t => if t = 2 * i + 1 then (v.testBit i).toNat else hD v n (i + 1) t) t =
        if t = 2 * i + 1 then (v.testBit i).toNat else hD v n (i + 1) t := fun _ => rfl
    have hh2 : ∀ t, hD v n i t = if t = 2 * i then 1 else
        (fun t => if t = 2 * i + 1 then (v.testBit i).toNat else hD v n (i + 1) t) t :=
      fun t => hD_step v n i t hi
    rw [regF_upd W _ _ (2 * i) 1 hh2, regF_upd W _ _ (2 * i + 1) _ hh1]
    by_cases ha1 : a = IB + W.length + 2 * i
    · subst ha1
      simp (disch := omega) only [desc2L, runL_cons, runL_nil, e_monus, e_store,
        Function.update_of_ne, upd_same', s229, s21]
      rw [if_pos (by omega)]
    · simp (disch := omega) only [desc2L, runL_cons, runL_nil, e_monus, e_store,
        Function.update_of_ne, upd_same', s229, s21]
      rw [if_neg (by omega)]
      by_cases ha2 : a = IB + W.length + 2 * i + 1
      · subst ha2; rw [if_pos (by omega), s2bit]
      · rw [if_neg (by omega), s2f a (by omega) ha2, s1f a (by omega) (by omega)]
        exact hreg a ha
theorem desc_loop (τ : ℕ → Bool) (J V IB v : ℕ) (W : List ℕ) (s : St) (hB : Bnd V s)
    (h0 : s.mem 0 = 0) (h1 : s.mem 1 = 1) (h29 : s.mem 29 = IB + W.length + 2 * v.size + 1)
    (h30 : s.mem 30 = IB + W.length + 1) (h32 : s.mem 32 = v) (hIB : 64 ≤ IB)
    (hreg : ∀ a, IB ≤ a → s.mem a = regF W (hS v.size) (a - IB))
    (hV : IB + W.length + 2 * v + 64 ≤ V) :
    ∃ t k, Exec τ J (.loop 29 30 descC) s t k ∧ k ≤ (10 * v.size + 1) * uc V J ∧
      t.cur = s.cur ∧ Bnd V t ∧
      (∀ x, x < IB → x ≠ 29 → x ≠ 32 → x ≠ 33 → x ≠ 34 → t.mem x = s.mem x) ∧
      (∀ a, IB ≤ a → t.mem a = regF W (hD v v.size 0) (a - IB)) := by
  have hsv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨t, k, e, ⟨tcur, bt, t29, t32, tf, treg⟩, hk⟩ :=
    loop_rule (τ := τ) (J := J) 29 30 descC v.size (8 * uc V J) (uc V J)
      (fun i t => t.cur = s.cur ∧ Bnd V t ∧ t.mem 29 = IB + W.length + 2 * (v.size - i) + 1 ∧
        t.mem 32 = v % 2 ^ (v.size - i) ∧
        (∀ x, x < IB → x ≠ 29 → x ≠ 32 → x ≠ 33 → x ≠ 34 → t.mem x = s.mem x) ∧
        (∀ a, IB ≤ a → t.mem a = regF W (hD v v.size (v.size - i)) (a - IB)))
    (fun i t hi ht => by
      obtain ⟨hc, hBt, hq, hr, hf, hreg'⟩ := ht
      have e1 : v.size - i = (v.size - i - 1) + 1 := by omega
      have t0 : t.mem 0 = 0 := (hf 0 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h0
      have t1 : t.mem 1 = 1 := (hf 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1
      have t30 : t.mem 30 = IB + W.length + 1 :=
        (hf 30 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h30
      rw [e1] at hq hr hreg'
      obtain ⟨t', k', e', hk', t'cur, bt', t'29, t'32, t'f, t'reg⟩ :=
        desc_step τ J V IB v v.size (v.size - i - 1) W t hBt (by omega) t0 t1 hq hr hIB hreg'
          (by omega)
      have e2 : v.size - (i + 1) = v.size - i - 1 := by omega
      refine ⟨by rw [hq, t30]; omega, jc_le hBt (by omega) (by omega), t', k', e', hk',
        ⟨by rw [t'cur, hc], bt', by rw [t'29, e2], by rw [t'32, e2], ?_, by rw [e2]; exact t'reg⟩,
        jc0_le bt'⟩
      intro x hx1 hx2 hx3 hx4 hx5
      rw [t'f x hx1 hx2 hx3 hx4 hx5]; exact hf x hx1 hx2 hx3 hx4 hx5)
    (fun t ht => by
      obtain ⟨hc, hBt, hq, hr, hf, hreg'⟩ := ht
      have t30 : t.mem 30 = IB + W.length + 1 :=
        (hf 30 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h30
      exact ⟨by rw [hq, t30]; omega, jc_le hBt (by omega) (by omega)⟩) s
    ⟨rfl, hB, by rw [h29]; try simp, by rw [h32, Nat.sub_zero, Nat.mod_eq_of_lt (Nat.lt_size_self v)],
      fun x _ _ _ _ _ => rfl,
      fun a ha => by rw [hreg a ha, Nat.sub_zero]; congr 1; funext t; exact (hD_top v _ t).symm⟩
  refine ⟨t, k, e, by nlinarith, tcur, bt, tf, fun a ha => by rw [treg a ha, Nat.sub_self]⟩
theorem regF_hS0 (W : List ℕ) (t : ℕ) : regF W (hS 0) t = W.getD t 0 := by
  unfold regF
  by_cases h : t < W.length
  · rw [if_pos h]
  · rw [if_neg h, hS_zero, List.getD_eq_default _ _ (by omega)]
theorem elem_cost (U n k2 k4 : ℕ) (h2 : k2 ≤ (6 * n + 1) * U) (h4 : k4 ≤ (10 * n + 1) * U) :
    5 * U + (k2 + (2 * U + (k4 + (3 * U + 0)))) ≤ (16 * n + 12) * U := by
  nlinarith
theorem elem_ok (τ : ℕ → Bool) (J V IB A v j : ℕ) (W : List ℕ) (s : St) (hB : Bnd V s)
    (h0 : s.mem 0 = 0) (h1 : s.mem 1 = 1) (h19 : s.mem 19 = IB + W.length) (h23 : s.mem 23 = j)
    (h25 : s.mem 25 = A) (hA : 40 ≤ A) (hAI : A < IB) (hIB : 64 ≤ IB) (hv : s.mem A = v)
    (hreg : ∀ a, IB ≤ a → s.mem a = W.getD (a - IB) 0) (hV : IB + W.length + 2 * v + 64 ≤ V)
    (hjV : j + 1 ≤ V) :
    ∃ t k, Exec τ J elemC s t k ∧ k ≤ (16 * v.size + 12) * uc V J ∧ t.cur = s.cur ∧ Bnd V t ∧
      t.mem 19 = IB + (W ++ (frame (Nat.bits v)).map Bool.toNat).length ∧ t.mem 23 = j + 1 ∧
      t.mem 25 = A + 1 ∧
      (∀ x, x < IB → ¬ (x = 19 ∨ x = 23 ∨ (25 ≤ x ∧ x ≤ 34)) → t.mem x = s.mem x) ∧
      (∀ a, IB ≤ a → t.mem a = (W ++ (frame (Nat.bits v)).map Bool.toNat).getD (a - IB) 0) := by
  have hsv : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  obtain ⟨e1, b1⟩ := exec_blk τ J V elem1L s hB (by
    simp (disch := omega) only [elem1L, okL_cons, okL_nil, okI, e_add, e_load, e_const,
      Function.update_of_ne, upd_same', h1, h19, h25, hv]
    and_intros <;> first | omega | trivial)
  set s1 := runL τ s elem1L with hs1
  have s1f : ∀ x, x ≠ 26 → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → s1.mem x = s.mem x := by
    intro x _ _ _ _ _
    simp (disch := omega) only [hs1, elem1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne]
  have s126 : s1.mem 26 = v := by
    simp (disch := omega) only [hs1, elem1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, upd_same', h25, hv]
  have s127 : s1.mem 27 = v + 1 := by
    simp (disch := omega) only [hs1, elem1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, upd_same', h25, hv, h1]
  have s128 : s1.mem 28 = 1 := by
    simp (disch := omega) only [hs1, elem1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, upd_same']
  have s129 : s1.mem 29 = IB + W.length + 1 := by
    simp (disch := omega) only [hs1, elem1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, upd_same', h19, h1]
  have s130 : s1.mem 30 = IB + W.length + 1 := by
    simp (disch := omega) only [hs1, elem1L, runL_cons, runL_nil, e_add, e_load, e_const,
      Function.update_of_ne, upd_same', h19, h1]
  have s1cur : s1.cur = s.cur := by simp [hs1, elem1L]
  clear_value s1
  have s11 : s1.mem 1 = 1 := (s1f 1 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h1
  have s10 : s1.mem 0 = 0 := (s1f 0 (by omega) (by omega) (by omega) (by omega) (by omega)).trans h0
  obtain ⟨s2, k2, e2, hk2, s2cur, b2, s229, s2f, s2reg⟩ := esz_loop τ J V IB v W s1 b1 s11 s127
    s128 s129 hIB (fun a ha => by
      rw [regF_hS0, s1f a (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hreg a ha)
    hV
  have s226 : s2.mem 26 = v := (s2f 26 (by omega) (by omega) (by omega)).trans s126
  have s20 : s2.mem 0 = 0 := (s2f 0 (by omega) (by omega) (by omega)).trans s10
  have s21 : s2.mem 1 = 1 := (s2f 1 (by omega) (by omega) (by omega)).trans s11
  obtain ⟨e3, b3⟩ := exec_blk τ J V elem2L s2 b2 (by
    simp (disch := omega) only [elem2L, okL_cons, okL_nil, okI, e_add,
      Function.update_of_ne, upd_same', s229, s20, s226]
    and_intros <;> first | omega | trivial)
  set s3 := runL τ s2 elem2L with hs3
  have s3f : ∀ x, x ≠ 31 → x ≠ 32 → s3.mem x = s2.mem x := by
    intro x _ _
    simp (disch := omega) only [hs3, elem2L, runL_cons, runL_nil, e_add, Function.update_of_ne]
  have s331 : s3.mem 31 = IB + W.length + 2 * v.size + 1 := by
    simp (disch := omega) only [hs3, elem2L, runL_cons, runL_nil, e_add,
      Function.update_of_ne, upd_same', s229, s20, Nat.add_zero]
  have s332 : s3.mem 32 = v := by
    simp (disch := omega) only [hs3, elem2L, runL_cons, runL_nil, e_add,
      Function.update_of_ne, upd_same', s226, s20, Nat.add_zero]
  have s3cur : s3.cur = s.cur := by rw [← s1cur, ← s2cur]; simp [hs3, elem2L]
  clear_value s3
  obtain ⟨s4, k4, e4, hk4, s4cur, b4, s4f, s4reg⟩ := desc_loop τ J V IB v W s3 b3
    ((s3f 0 (by omega) (by omega)).trans s20) ((s3f 1 (by omega) (by omega)).trans s21)
    ((s3f 29 (by omega) (by omega)).trans s229)
    ((s3f 30 (by omega) (by omega)).trans ((s2f 30 (by omega) (by omega) (by omega)).trans s130))
    s332 hIB (fun a ha => by rw [s3f a (by omega) (by omega)]; exact s2reg a ha) hV
  have s431 : s4.mem 31 = IB + W.length + 2 * v.size + 1 :=
    (s4f 31 (by omega) (by omega) (by omega) (by omega) (by omega)).trans s331
  have s4x : ∀ x, x < IB → ¬ (26 ≤ x ∧ x ≤ 34) → s4.mem x = s.mem x := by
    intro x hx1 hx2
    simp only [not_and_or, not_le] at hx2
    rw [s4f x hx1 (by omega) (by omega) (by omega) (by omega), s3f x (by omega) (by omega),
      s2f x hx1 (by omega) (by omega)]
    exact s1f x (by omega) (by omega) (by omega) (by omega) (by omega)
  have s40 : s4.mem 0 = 0 := (s4x 0 (by omega) (by omega)).trans h0
  have s41 : s4.mem 1 = 1 := (s4x 1 (by omega) (by omega)).trans h1
  have s423 : s4.mem 23 = j := (s4x 23 (by omega) (by omega)).trans h23
  have s425 : s4.mem 25 = A := (s4x 25 (by omega) (by omega)).trans h25
  obtain ⟨e5, b5⟩ := exec_blk τ J V elem3L s4 b4 (by
    simp (disch := omega) only [elem3L, okL_cons, okL_nil, okI, e_add,
      Function.update_of_ne, upd_same', s431, s40, s41, s423, s425]
    and_intros <;> first | omega | trivial)
  have hlen : (W ++ (frame (Nat.bits v)).map Bool.toNat).length = W.length + 2 * v.size + 1 := by
    simp [Nat.size_eq_bits_len]; ring
  refine ⟨_, _, Exec.mono (seqs_cons' e1 (seqs_cons' e2 (seqs_cons' e3 (seqs_cons' e4
    (seqs_cons' e5 (seqs_nil' _)))))) (elem_cost _ _ _ _ hk2 hk4), le_rfl, ?_, b5, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [← s3cur, ← s4cur]; simp [elem3L]
  · simp (disch := omega) only [elem3L, runL_cons, runL_nil, e_add,
      Function.update_of_ne, upd_same', s431, s40, s41, s423, s425]
    rw [hlen]; omega
  · simp (disch := omega) only [elem3L, runL_cons, runL_nil, e_add,
      Function.update_of_ne, upd_same', s431, s40, s41, s423, s425]
  · simp (disch := omega) only [elem3L, runL_cons, runL_nil, e_add,
      Function.update_of_ne, upd_same', s431, s40, s41, s423, s425]
  · intro x hx1 hx2
    have hx2' := hx2
    simp only [not_or, not_and_or, not_le] at hx2'
    simp (disch := omega) only [elem3L, runL_cons, runL_nil, e_add, Function.update_of_ne]
    exact s4x x hx1 (by omega)
  · intro a ha
    simp (disch := omega) only [elem3L, runL_cons, runL_nil, e_add, Function.update_of_ne]
    rw [s4reg a ha, ← regF_list]
    congr 1; funext t; exact hD_bot v t
end HSK.RAM.Prep

end

section
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM Turing.MultiTapeTM
def Wj (coins : List Bool) (L : List ℕ) (j : ℕ) : List ℕ :=
  (frame coins ++ (L.take j).flatMap (fun v => frame (Nat.bits v))).map Bool.toNat
theorem Wj_succ (coins : List Bool) (L : List ℕ) (j : ℕ) (hj : j < L.length) :
    Wj coins L (j + 1) = Wj coins L j ++ (frame (Nat.bits (L.getD j 0))).map Bool.toNat := by
  unfold Wj
  rw [List.take_succ, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj, Option.toList_some,
    List.flatMap_append, List.flatMap_singleton]
  simp only [List.map_append, List.append_assoc]
theorem Wj_len_le (coins : List Bool) (L : List ℕ) (j : ℕ) :
    (Wj coins L j).length ≤ (frame coins ++ L.flatMap (fun v => frame (Nat.bits v))).length := by
  unfold Wj
  have : L.flatMap (fun v => frame (Nat.bits v)) =
      (L.take j).flatMap (fun v => frame (Nat.bits v)) ++
        (L.drop j).flatMap (fun v => frame (Nat.bits v)) := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [this]
  simp only [List.length_map, List.length_append]
  omega
theorem Wj_full (coins : List Bool) (L : List ℕ) :
    Wj coins L L.length = (frame coins ++ L.flatMap (fun v => frame (Nat.bits v))).map Bool.toNat := by
  unfold Wj; rw [List.take_length]
theorem list_ok (τ : ℕ → Bool) (J V IB B0 b : ℕ) (coins : List Bool) (L : List ℕ) (s : St)
    (hB : Bnd V s) (h0 : s.mem 0 = 0) (h1 : s.mem 1 = 1) (h2 : s.mem 2 = B0)
    (h8 : s.mem 8 = L.length + 1) (h19 : s.mem 19 = IB + (frame coins).length) (h40 : 40 ≤ B0)
    (hLB : L.length + 1 ≤ B0) (hBI : 2 * B0 ≤ IB)
    (hL : ∀ j < L.length, s.mem (B0 + j) = L.getD j 0)
    (hreg : ∀ a, IB ≤ a → s.mem a = ((frame coins).map Bool.toNat).getD (a - IB) 0)
    (hLb : ∀ v ∈ L, v.size ≤ b) (hV0 : IB + 64 ≤ V)
    (hV : ∀ v ∈ L, IB + (frame coins ++ L.flatMap (fun v => frame (Nat.bits v))).length + 2 * v +
      64 ≤ V) :
    ∃ t k, Exec τ J listC s t k ∧ k ≤ (L.length * (16 * b + 14) + 4) * uc V J ∧
      t.cur = s.cur ∧ Bnd V t ∧
      t.mem 19 = IB + (frame coins ++ L.flatMap (fun v => frame (Nat.bits v))).length ∧
      (∀ x, x < IB → ¬ (x = 19 ∨ (23 ≤ x ∧ x ≤ 34)) → t.mem x = s.mem x) ∧
      (∀ a, IB ≤ a → t.mem a =
        ((frame coins ++ L.flatMap (fun v => frame (Nat.bits v))).map Bool.toNat).getD (a - IB) 0) := by
  obtain ⟨e1, b1⟩ := exec_blk τ J V list0L s hB (by
    simp (disch := omega) only [list0L, okL_cons, okL_nil, okI, e_add, e_monus, e_const,
      Function.update_of_ne, upd_same', h2, h0]
    and_intros <;> first | omega | trivial)
  set s1 := runL τ s list0L with hs1
  have s1f : ∀ x, x ≠ 23 → x ≠ 24 → x ≠ 25 → s1.mem x = s.mem x := by
    intro x _ _ _
    simp (disch := omega) only [hs1, list0L, runL_cons, runL_nil, e_add, e_monus, e_const,
      Function.update_of_ne]
  have s123 : s1.mem 23 = 0 := by
    simp (disch := omega) only [hs1, list0L, runL_cons, runL_nil, e_add, e_monus, e_const,
      Function.update_of_ne, upd_same']
  have s124 : s1.mem 24 = L.length := by
    simp (disch := omega) only [hs1, list0L, runL_cons, runL_nil, e_add, e_monus, e_const,
      Function.update_of_ne, upd_same', h8, h1]
    omega
  have s125 : s1.mem 25 = B0 := by
    simp (disch := omega) only [hs1, list0L, runL_cons, runL_nil, e_add, e_monus, e_const,
      Function.update_of_ne, upd_same', h2, h0, Nat.add_zero]
  have s1cur : s1.cur = s.cur := by simp [hs1, list0L]
  clear_value s1
  have hW0 : Wj coins L 0 = (frame coins).map Bool.toNat := by simp [Wj]
  obtain ⟨t, k, e2, ⟨tcur, bt, t23, t25, t19, tf, treg⟩, hk⟩ :=
    loop_rule (τ := τ) (J := J) 24 23 elemC L.length ((16 * b + 12) * uc V J) (uc V J)
      (fun j t => t.cur = s.cur ∧ Bnd V t ∧ t.mem 23 = j ∧ t.mem 25 = B0 + j ∧
        t.mem 19 = IB + (Wj coins L j).length ∧
        (∀ x, x < IB → ¬ (x = 19 ∨ x = 23 ∨ (25 ≤ x ∧ x ≤ 34)) → t.mem x = s1.mem x) ∧
        (∀ a, IB ≤ a → t.mem a = (Wj coins L j).getD (a - IB) 0))
    (fun j t hj ht => by
      obtain ⟨hc, hBt, h23, h25, h19', hf, hr⟩ := ht
      have t0 : t.mem 0 = 0 :=
        (hf 0 (by omega) (by omega)).trans ((s1f 0 (by omega) (by omega) (by omega)).trans h0)
      have t1 : t.mem 1 = 1 :=
        (hf 1 (by omega) (by omega)).trans ((s1f 1 (by omega) (by omega) (by omega)).trans h1)
      have t24 : t.mem 24 = L.length := (hf 24 (by omega) (by omega)).trans s124
      have tA : t.mem (B0 + j) = L.getD j 0 :=
        (hf (B0 + j) (by omega) (by omega)).trans
          ((s1f (B0 + j) (by omega) (by omega) (by omega)).trans (hL j hj))
      have hmem : L.getD j 0 ∈ L := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      obtain ⟨t', k', e', hk', t'cur, bt', t'19, t'23, t'25, t'f, t'reg⟩ :=
        elem_ok τ J V IB (B0 + j) (L.getD j 0) j (Wj coins L j) t hBt t0 t1 h19' h23 h25
          (by omega) (by omega) (by omega) tA hr
          (by have := hV _ hmem; have := Wj_len_le coins L j; omega) (by omega)
      rw [← Wj_succ coins L j hj] at t'19 t'reg
      have hsz := hLb _ hmem
      refine ⟨by rw [t24, h23]; omega, jc_le hBt (by omega) (by omega), t', k', e', ?_,
        ⟨by rw [t'cur, hc], bt', t'23, by rw [t'25]; omega, t'19, ?_, t'reg⟩, jc0_le bt'⟩
      · calc k' ≤ (16 * (L.getD j 0).size + 12) * uc V J := hk'
          _ ≤ (16 * b + 12) * uc V J := Nat.mul_le_mul_right _ (by omega)
      · intro x hx1 hx2
        rw [t'f x hx1 hx2]; exact hf x hx1 hx2)
    (fun t ht => by
      obtain ⟨hc, hBt, h23, h25, h19', hf, hr⟩ := ht
      have t24 : t.mem 24 = L.length := (hf 24 (by omega) (by omega)).trans s124
      exact ⟨by rw [t24, h23], jc_le hBt (by omega) (by omega)⟩) s1
    ⟨s1cur, b1, s123, by rw [s125]; simp,
      by rw [hW0, s1f 19 (by omega) (by omega) (by omega), h19, List.length_map],
      fun x _ _ => rfl,
      fun a ha => by rw [hW0, s1f a (by omega) (by omega) (by omega)]; exact hreg a ha⟩
  rw [Wj_full] at t19 treg
  refine ⟨t, _, Exec.seq e1 e2, ?_, tcur, bt, by rw [t19, List.length_map], ?_, treg⟩
  · simp only [list0L, List.length_cons, List.length_nil] at *
    nlinarith
  · intro x hx1 hx2
    simp only [not_or, not_and_or, not_le] at hx2
    rw [tf x hx1 (by omega)]
    exact s1f x (by omega) (by omega) (by omega)
end HSK.RAM.Prep

end

section
namespace HSK.RAM.Prep
open TimeSpaceMA HSK.RAM
theorem coin_ok (τ : ℕ → Bool) (J V Rtot IB R : ℕ) (s : St) (hB : Bnd V s) (hcur : s.cur = 0)
    (h0 : s.mem 0 = 0) (h1 : s.mem 1 = 1) (h18 : s.mem 18 = R) (hIB : 2 * s.mem 2 + Rtot = IB)
    (hIB' : 64 ≤ IB) (hz : ∀ a, IB ≤ a → s.mem a = 0) (hV : IB + 2 * R + 64 ≤ V) :
    ∃ t k, Exec τ J (coinC Rtot) s t k ∧ k ≤ (8 * R + 7) * uc V J ∧ t.cur = R ∧ Bnd V t ∧
      t.mem 19 = IB + 2 * R + 1 ∧ t.mem 21 = IB ∧
      (∀ x, x < IB → x ≠ 17 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → t.mem x = s.mem x) ∧
      (∀ a, IB ≤ a → t.mem a = hC τ R (a - IB)) := by
  obtain ⟨e1, b1⟩ := exec_blk τ J V (coin0L Rtot) s hB (by
    simp (disch := omega) only [coin0L, okL_cons, okL_nil, okI, e_add, e_const,
      Function.update_of_ne, upd_same', h0]
    and_intros <;> first | omega | trivial)
  set s1 := runL τ s (coin0L Rtot) with hs1
  have s1f : ∀ x, x ≠ 17 → x ≠ 19 → x ≠ 20 → x ≠ 21 → s1.mem x = s.mem x := by
    intro x _ _ _ _
    simp (disch := omega) only [hs1, coin0L, runL_cons, runL_nil, e_add, e_const,
      Function.update_of_ne]
  have s119 : s1.mem 19 = IB := by
    simp (disch := omega) only [hs1, coin0L, runL_cons, runL_nil, e_add, e_const,
      Function.update_of_ne, upd_same']
    omega
  have s121 : s1.mem 21 = IB := by
    simp (disch := omega) only [hs1, coin0L, runL_cons, runL_nil, e_add, e_const,
      Function.update_of_ne, upd_same', h0]
    omega
  have s117 : s1.mem 17 = 0 := by
    simp (disch := omega) only [hs1, coin0L, runL_cons, runL_nil, e_add, e_const,
      Function.update_of_ne, upd_same']
  have s1cur : s1.cur = 0 := by simp [hs1, coin0L, hcur]
  clear_value s1
  have hRV : R ≤ V := by omega
  obtain ⟨t, k, e2, ⟨tcur, bt, t17, t19, tf, treg⟩, hk⟩ :=
    loop_rule (τ := τ) (J := J) 18 17 (blk coinL) R (6 * uc V J) (uc V J)
      (fun i t => t.cur = i ∧ Bnd V t ∧ t.mem 17 = i ∧ t.mem 19 = IB + 2 * i ∧
        (∀ x, x < IB → x ≠ 17 → x ≠ 19 → x ≠ 22 → t.mem x = s1.mem x) ∧
        (∀ a, IB ≤ a → t.mem a = hC τ i (a - IB)))
    (fun i t hi ht => by
      obtain ⟨hc, hBt, h17, h19, hf, hr⟩ := ht
      have t1 : t.mem 1 = 1 :=
        (hf 1 (by omega) (by omega) (by omega) (by omega)).trans
          ((s1f 1 (by omega) (by omega) (by omega) (by omega)).trans h1)
      have t18 : t.mem 18 = R :=
        (hf 18 (by omega) (by omega) (by omega) (by omega)).trans
          ((s1f 18 (by omega) (by omega) (by omega) (by omega)).trans h18)
      have hok : okL V τ t coinL := by
        simp (disch := omega) only [coinL, okL_cons, okL_nil, okI, e_add, e_store, e_coin,
          Function.update_of_ne, upd_same', h17, h19, t1]
        and_intros <;> first | omega | trivial
      obtain ⟨e, bt'⟩ := exec_blk τ J V coinL t hBt hok
      refine ⟨by rw [t18, h17]; omega, jc_le hBt (by omega) (by omega), _, _, e, by simp [coinL],
        ⟨?_, bt', ?_, ?_, ?_, ?_⟩, jc0_le bt'⟩
      · simp [coinL, hc]
      · simp (disch := omega) only [coinL, runL_cons, runL_nil, e_add, e_store, e_coin,
          Function.update_of_ne, upd_same', h17, h19, t1]
      · simp (disch := omega) only [coinL, runL_cons, runL_nil, e_add, e_store, e_coin,
          Function.update_of_ne, upd_same', h17, h19, t1]
        omega
      · intro x hx1 hx2 hx3 hx4
        simp (disch := omega) only [coinL, runL_cons, runL_nil, e_add, e_store, e_coin,
          Function.update_of_ne, upd_same', h17, h19, t1]
        exact hf x hx1 hx2 hx3 hx4
      · intro a ha
        rw [hC_succ]
        by_cases ha1 : a = IB + 2 * i
        · subst ha1
          simp (disch := omega) only [coinL, runL_cons, runL_nil, e_add, e_store, e_coin,
            Function.update_of_ne, upd_same', h17, h19, t1]
          simp
        by_cases ha2 : a = IB + 2 * i + 1
        · subst ha2
          simp (disch := omega) only [coinL, runL_cons, runL_nil, e_add, e_store, e_coin,
            Function.update_of_ne, upd_same', h17, h19, t1, hc]
          rw [if_neg (by omega), if_pos (by omega)]
        · simp (disch := omega) only [coinL, runL_cons, runL_nil, e_add, e_store, e_coin,
            Function.update_of_ne, upd_same', h17, h19, t1]
          rw [if_neg (by omega), if_neg (by omega)]
          exact hr a ha)
    (fun t ht => by
      obtain ⟨hc, hBt, h17, h19, hf, hr⟩ := ht
      have t18 : t.mem 18 = R :=
        (hf 18 (by omega) (by omega) (by omega) (by omega)).trans
          ((s1f 18 (by omega) (by omega) (by omega) (by omega)).trans h18)
      exact ⟨by rw [t18, h17], jc_le hBt (by omega) (by omega)⟩) s1
    ⟨s1cur, b1, s117, by rw [s119]; simp, fun x _ _ _ _ => rfl,
      fun a ha => by rw [hC_zero, s1f a (by omega) (by omega) (by omega) (by omega)]; exact hz a ha⟩
  have t1 : t.mem 1 = 1 :=
    (tf 1 (by omega) (by omega) (by omega) (by omega)).trans
      ((s1f 1 (by omega) (by omega) (by omega) (by omega)).trans h1)
  obtain ⟨e3, b3⟩ := exec_blk τ J V [.add 19 19 1] t bt (by
    simp only [okL_cons, okL_nil, okI, t19, t1]
    and_intros <;> first | omega | trivial)
  refine ⟨_, _, seqs_cons' e1 (seqs_cons' e2 (seqs_cons' e3 (seqs_nil' _))), ?_, ?_, b3, ?_, ?_,
    ?_, ?_⟩
  · simp only [coin0L, List.length_cons, List.length_nil] at *
    nlinarith
  · simp [tcur]
  · simp (disch := omega) only [runL_cons, runL_nil, e_add, upd_same', t19, t1]
    try omega
  · simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne]
    rw [tf 21 (by omega) (by omega) (by omega) (by omega), s121]
  · intro x hx1 hx2 hx3 hx4 hx5 hx6
    simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne]
    rw [tf x hx1 hx2 hx3 hx6, s1f x hx2 hx3 hx4 hx5]
  · intro a ha
    simp (disch := omega) only [runL_cons, runL_nil, e_add, Function.update_of_ne]
    exact treg a ha
end HSK.RAM.Prep

end


