-- Prove2me | solution 1 for Miyadera2026.pair_correlation
-- status  : ACCEPTED   (prove)
-- author  : @frknbls
-- created : 2026-12-02T16:49:19.677589+00:00
-- url     : https://prove2.me/submissions/414ae0cb-6e9a-441c-b6f2-044606c3c839

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs

namespace Miyadera2026
open Finset Matrix

namespace PairAux

def stepM (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ := if b then matA else matB

def prodM (s : ℕ → Bool) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => stepM (s k) * prodM s k

def wt (s : ℕ → Bool) {n : ℕ} (ε : Fin (n + 1) → Bool) : ℤ :=
  ∏ j : Fin n, if s j.val then sgn (ε j.castSucc) * sgn (ε j.succ) else 1

def lastSt {n : ℕ} (ε : Fin (n + 1) → Bool) : Fin 2 :=
  if h : 0 < n then (if ε (Fin.last n) = ε ⟨n - 1, by omega⟩ then 1 else 0) else 0

def U (s : ℕ → Bool) {n : ℕ} (ε : Fin (n + 1) → Bool) (st : Fin 2) : ℤ :=
  if IsAdmissible ε ∧ lastSt ε = st then wt s ε else 0

def V (s : ℕ → Bool) (n : ℕ) : Fin 2 → ℤ := fun st => ∑ ε : Fin (n + 1) → Bool, U s ε st

lemma snocF {n : ℕ} (ε : Fin (n + 1) → Bool) (b : Bool) (k : ℕ) (hk : k < n + 2) :
    (Fin.snoc ε b : Fin (n + 2) → Bool) ⟨k, hk⟩ = if h : k < n + 1 then ε ⟨k, h⟩ else b := by
  simp only [Fin.snoc]
  split_ifs <;> rfl

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

lemma adm_snoc {n : ℕ} (ε : Fin (n + 1) → Bool) (b : Bool) :
    IsAdmissible (Fin.snoc ε b : Fin (n + 2) → Bool) ↔
      IsAdmissible ε ∧ ¬ (lastSt ε = 1 ∧ b = ε (Fin.last n)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      have := h ⟨j.val, by omega⟩ (by simp only [Fin.val_mk]; omega)
      simp only [snocF] at this
      rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)] at this
      simpa using this
    · rintro ⟨hl, hb⟩
      unfold lastSt at hl
      split_ifs at hl with h0 h1
      · have := h ⟨n - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
        simp only [snocF] at this
        rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by omega)] at this
        apply this
        have e : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
        rw [e]
        exact ⟨h1.symm, hb.symm⟩
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
  · rintro ⟨h1, h2⟩ ⟨j, hj0⟩ hj
    simp only [Fin.val_mk] at hj
    by_cases hlt : j + 2 < n + 1
    · have := h1 ⟨j, by omega⟩ hlt
      simp only [snocF]
      rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
      simpa using this
    · simp only [snocF]
      rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by omega)]
      rintro ⟨ha, hb⟩
      apply h2
      have hn : 0 < n := by omega
      have e1 : (⟨j + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp; omega
      have e2 : (⟨j, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by
        ext; simp; omega
      rw [e1] at ha hb
      rw [e2] at ha
      refine ⟨?_, hb.symm⟩
      unfold lastSt
      rw [dif_pos hn, if_pos ha.symm]

lemma lastSt_snoc {n : ℕ} (ε : Fin (n + 1) → Bool) (b : Bool) :
    lastSt (Fin.snoc ε b : Fin (n + 2) → Bool) = if b = ε (Fin.last n) then 1 else 0 := by
  unfold lastSt
  rw [dif_pos (by omega)]
  have : (Fin.last (n + 1)) = ⟨n + 1, by omega⟩ := rfl
  rw [this, snocF, snocF, dif_neg (by omega), dif_pos (by omega)]
  have e : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
  rw [e]

lemma wt_snoc (s : ℕ → Bool) {n : ℕ} (ε : Fin (n + 1) → Bool) (b : Bool) :
    wt s (Fin.snoc ε b : Fin (n + 2) → Bool) =
      wt s ε * (if s n then sgn (ε (Fin.last n)) * sgn b else 1) := by
  unfold wt
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have hj : j.castSucc.succ = j.succ.castSucc := by ext; simp
    simp only [Fin.val_castSucc, Fin.snoc_castSucc, hj]
  · simp

lemma step_one (s : ℕ → Bool) {n : ℕ} (ε : Fin (n + 1) → Bool) (st : Fin 2) :
    ∑ b : Bool, U s (Fin.snoc ε b : Fin (n + 2) → Bool) st =
      stepM (s n) st 0 * U s ε 0 + stepM (s n) st 1 * U s ε 1 := by
  simp only [U, adm_snoc, lastSt_snoc, wt_snoc, Fintype.sum_bool]
  by_cases ha : IsAdmissible ε
  · generalize lastSt ε = t
    generalize s n = c
    generalize ε (Fin.last n) = d
    generalize wt s ε = w
    fin_cases t <;> fin_cases st <;> cases c <;> cases d <;>
      simp [stepM, matA, matB, sgn, ha]
  · simp [ha]

lemma V_succ (s : ℕ → Bool) (n : ℕ) : V s (n + 1) = stepM (s n) *ᵥ V s n := by
  funext st
  have h1 : V s (n + 1) st =
      ∑ ε : Fin (n + 1) → Bool, ∑ b : Bool, U s (Fin.snoc ε b : Fin (n + 2) → Bool) st := by
    unfold V
    rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [h1]
  simp_rw [step_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [mulVec, dotProduct, Fin.sum_univ_two, V]

lemma V_zero (s : ℕ → Bool) : V s 0 = ![2, 0] := by
  funext st
  unfold V U
  have hA : ∀ ε : Fin 1 → Bool, IsAdmissible ε := by
    intro ε j hj
    omega
  have hL : ∀ ε : Fin 1 → Bool, lastSt ε = 0 := by
    intro ε
    simp [lastSt]
  have hW : ∀ ε : Fin 1 → Bool, wt s ε = 1 := by
    intro ε
    simp [wt]
  simp only [hA, hL, hW, true_and]
  fin_cases st <;> simp

lemma V_eq (s : ℕ → Bool) (n : ℕ) : V s n = prodM s n *ᵥ ![2, 0] := by
  induction n with
  | zero => simp [V_zero, prodM]
  | succ k ih => rw [V_succ, ih, prodM, mulVec_mulVec]

lemma prodM_eq (s : ℕ → Bool) (i p : ℕ) (hip : i ≤ p)
    (hs : ∀ j, s j = true ↔ (i ≤ j ∧ j < p)) (k : ℕ) :
    prodM s k = matB ^ (k - p) * matA ^ (min k p - i) * matB ^ (min k i) := by
  induction k with
  | zero => simp [prodM]
  | succ k ih =>
    rw [prodM, ih]
    by_cases h1 : k < i
    · have hf : s k = false := by
        rw [Bool.eq_false_iff]; intro h; have := (hs k).1 h; omega
      rw [hf, show k - p = 0 by omega, show min k p - i = 0 by omega, show min k i = k by omega,
        show k + 1 - p = 0 by omega, show min (k + 1) p - i = 0 by omega,
        show min (k + 1) i = k + 1 by omega]
      simp [stepM, pow_succ']
    · by_cases h2 : k < p
      · have ht : s k = true := (hs k).2 ⟨by omega, h2⟩
        rw [ht, show k - p = 0 by omega, show min k p - i = k - i by omega,
          show min k i = i by omega, show k + 1 - p = 0 by omega,
          show min (k + 1) p - i = k - i + 1 by omega, show min (k + 1) i = i by omega]
        simp [stepM, pow_succ', mul_assoc]
      · have hf : s k = false := by
          rw [Bool.eq_false_iff]; intro h; have := (hs k).1 h; omega
        rw [hf, show min k p - i = p - i by omega, show min k i = i by omega,
          show k + 1 - p = k - p + 1 by omega, show min (k + 1) p - i = p - i by omega,
          show min (k + 1) i = i by omega]
        simp [stepM, pow_succ', mul_assoc]

lemma tele {m : ℕ} (ε : Fin (m + 1) → Bool) (i p : Fin (m + 1)) (hip : i ≤ p) :
    wt (fun j => decide (i.val ≤ j ∧ j < p.val)) ε = sgn (ε i) * sgn (ε p) := by
  set e : ℕ → ℤ := fun k => if h : k < m + 1 then sgn (ε ⟨k, h⟩) else 1 with he
  have hsq : ∀ k, e k * e k = 1 := by
    intro k
    simp only [he]
    split_ifs
    · exact sgn_mul_self _
    · simp
  have h1 : wt (fun j => decide (i.val ≤ j ∧ j < p.val)) ε =
      ∏ j ∈ range m, (if (i.val ≤ j ∧ j < p.val) then e j * e (j + 1) else 1) := by
    unfold wt
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j _
    have a1 : j.val < m + 1 := by omega
    have a2 : j.val + 1 < m + 1 := by omega
    simp only [he, dif_pos a1, dif_pos a2, decide_eq_true_eq]
    rfl
  have h2 : ∏ j ∈ range m, (if (i.val ≤ j ∧ j < p.val) then e j * e (j + 1) else 1) =
      ∏ j ∈ Ico i.val p.val, e j * e (j + 1) := by
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    have := p.isLt
    omega
  have h3 : ∀ q, i.val ≤ q → ∏ j ∈ Ico i.val q, e j * e (j + 1) = e i.val * e q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp [hsq]
    | succ q hq ih =>
      rw [Finset.prod_Ico_succ_top hq, ih]
      calc e i.val * e q * (e q * e (q + 1)) = e i.val * (e q * e q) * e (q + 1) := by ring
        _ = e i.val * e (q + 1) := by rw [hsq]; ring
  rw [h1, h2, h3 p.val hip]
  have hp : (p : ℕ) < m + 1 := p.isLt
  have hi : (i : ℕ) < m + 1 := i.isLt
  simp only [he, dif_pos hp, dif_pos hi, Fin.eta]

end PairAux

open PairAux in
theorem pair_correlation (n : ℕ) (i p : Fin n) (hip : i ≤ p) :
    ∑ ε ∈ adm n, sgn (ε i) * sgn (ε p) =
      2 * (one2 ⬝ᵥ ((matB ^ (n - 1 - p.val) * matA ^ (p.val - i.val) * matB ^ i.val) *ᵥ e1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  set s : ℕ → Bool := fun j => decide (i.val ≤ j ∧ j < p.val) with hsdef
  have hip' : i.val ≤ p.val := hip
  have step1 : ∑ ε ∈ adm (m + 1), sgn (ε i) * sgn (ε p) = ∑ ε ∈ adm (m + 1), wt s ε := by
    apply Finset.sum_congr rfl
    intro ε _
    rw [tele ε i p hip]
  have step2 : ∑ ε ∈ adm (m + 1), wt s ε = V s m 0 + V s m 1 := by
    unfold adm V U
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ε _
    by_cases ha : IsAdmissible ε
    · generalize lastSt ε = t
      fin_cases t <;> simp [ha]
    · simp [ha]
  have hP : prodM s m = matB ^ (m - p.val) * matA ^ (p.val - i.val) * matB ^ i.val := by
    rw [prodM_eq s i.val p.val hip' (by intro j; simp [hsdef]) m]
    have := p.isLt
    rw [show min m p.val = p.val by omega, show min m i.val = i.val by omega]
  rw [step1, step2, V_eq, hP, show m + 1 - 1 - p.val = m - p.val by omega]
  generalize matB ^ (m - p.val) * matA ^ (p.val - i.val) * matB ^ i.val = P
  simp [one2, e1, dotProduct, mulVec, Fin.sum_univ_two]
  ring

end Miyadera2026


-- Platform entry point: restates the target verbatim.
namespace Miyadera2026
open Finset Matrix

theorem _root_.solution (n : ℕ) (i p : Fin n) (hip : i ≤ p) :
    ∑ ε ∈ adm n, sgn (ε i) * sgn (ε p) =
      2 * (one2 ⬝ᵥ ((matB ^ (n - 1 - p.val) * matA ^ (p.val - i.val) * matB ^ i.val) *ᵥ e1)) := by
  apply @Miyadera2026.pair_correlation <;> assumption

end Miyadera2026
