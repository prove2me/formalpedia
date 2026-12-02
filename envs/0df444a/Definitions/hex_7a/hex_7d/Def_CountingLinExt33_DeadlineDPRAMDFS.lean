-- Prove2me | Definitions.hex_7a.hex_7d.Def_CountingLinExt33_DeadlineDPRAMDFS
-- name    : CountingLinExt33_DeadlineDPRAMDFS
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T14:20:42.784546+00:00
-- url     : https://prove2.me/theorems/7a7d17bf-7384-53e8-8b69-2dc23bfca9aa
-- title:
--   Full weighted deadline DP RAM execution Hoare proof
-- statement:
--   Proves the end-to-end Hoare triple `hoare_dfsRun` establishing that `progDFSRun` computes $e(P)$ in polynomial bit-cost time per reachable state.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
import Definitions.hex_37.hex_31.Def_CountingLinExt33_DeadlineDPAlgo
import Definitions.hex_23.hex_0a.Def_CountingLinExt33_DeadlineDPRAM
import Definitions.hex_f5.hex_63.Def_CountingLinExt33_DeadlineDPRAMCore
import Definitions.hex_f1.hex_46.Def_CountingLinExt33_DeadlineDPRAMTrie
import Definitions.hex_08.hex_a2.Def_CountingLinExt33_DeadlineDPRAMAug
import Definitions.hex_f4.hex_5a.Def_CountingLinExt33_DeadlineDPRAMSteps
import Definitions.hex_01.hex_48.Def_CountingLinExt33_DeadlineDPRAMCoreSteps
import Definitions.hex_1f.hex_6b.Def_CountingLinExt33_DeadlineDPRAMRun

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Iterative DFS and Top-Level Deadline DP Hoare Proofs (`DeadlineDPRAMDFS`)

Proves:
1. Pure stack-invariant lemmas for the iterative DFS (`stackRemSum`, `stackRemIter`).
2. `hoare_buildActiveList` (builds `activeList R B` at `baseAct n`).
3. `hoare_backtrack` (for `stmtBacktrack`).
4. `hoare_dfsRun` (for `progDFSRun`, running in `O(n^5 * (1 + totalStates P B))` steps).
5. `hoare_setupDP` (for `progSetupDP`).
6. `hoare_deadlineDP` (top-level Hoare triple for `progDeadlineDP`).
-/

namespace DeadlineDPRAM

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP
open scoped Classical BigOperators

/-! ## Section 1: Pure Iterative DFS Stack Accounting -/

/-- Partial pattern constructed from `act[0..d-1]` and choices `ch[0..d-1]`. -/
def gPrefix {n : ℕ} (act : List (Fin n)) (ch : ℕ → ℕ) : ℕ → (Fin n → Option (Fin n))
  | 0 => fun _ => none
  | i + 1 =>
    if h : i < act.length then
      if hc : ch i < n then
        Function.update (gPrefix act ch i) act[i] (some ⟨ch i, hc⟩)
      else gPrefix act ch i
    else gPrefix act ch i

lemma gPrefix_zero {n : ℕ} (act : List (Fin n)) (ch : ℕ → ℕ) :
    gPrefix act ch 0 = fun _ => none := rfl

lemma gPrefix_succ {n : ℕ} (act : List (Fin n)) (ch : ℕ → ℕ) {i : ℕ}
    (hi : i < act.length) (hc : ch i < n) :
    gPrefix act ch (i + 1) = Function.update (gPrefix act ch i) act[i] (some ⟨ch i, hc⟩) := by
  simp [gPrefix, hi, hc]

lemma gPrefix_congr {n : ℕ} (act : List (Fin n)) {ch₁ ch₂ : ℕ → ℕ} {d : ℕ}
    (h : ∀ i < d, ch₁ i = ch₂ i) : gPrefix act ch₁ d = gPrefix act ch₂ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [gPrefix, ih (fun i hi => h i (by omega)), h d (by omega)]

lemma gPrefix_none_of_not_mem {n : ℕ} {act : List (Fin n)} (ch : ℕ → ℕ) :
    ∀ d (u : Fin n), (∀ (i : ℕ) (hi : i < min d act.length),
      act[i]'(lt_of_lt_of_le hi (Nat.min_le_right _ _)) ≠ u) → gPrefix act ch d u = none := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro u hu
    simp only [gPrefix]
    split_ifs with h1 h2
    · rw [Function.update_of_ne]
      · exact ih u (fun i hi => hu i (by omega))
      · exact (hu d (by omega)).symm
    · exact ih u (fun i hi => hu i (by omega))
    · exact ih u (fun i hi => hu i (by omega))

lemma gPrefix_undo {n : ℕ} {act : List (Fin n)} (hnd : act.Nodup) (ch : ℕ → ℕ)
    {d : ℕ} (hd : d < act.length) (hc : ch d < n) :
    Function.update (gPrefix act ch (d + 1)) act[d] none = gPrefix act ch d := by
  rw [gPrefix_succ act ch hd hc]
  funext u
  by_cases hu : u = act[d]
  · subst hu
    rw [Function.update_self]
    symm
    apply gPrefix_none_of_not_mem
    intro i hi heq
    have hlt : i < d := by omega
    have h1 : i < act.length := by omega
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  · rw [Function.update_of_ne hu, Function.update_of_ne hu]

/-- Remaining weighted sum in the subtree rooted at level `i`, starting from choice `start`. -/
def dfsRemFrom {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n))
    (g : Fin n → Option (Fin n)) (i start : ℕ) : ℕ :=
  match act.drop i with
  | [] => eval g
  | v :: vs =>
    ∑ y : Fin n,
      if start ≤ y.val ∧ y ∉ B ∧ R v y = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g v (some y))) x x = false)
      then dfsTreeSum R B eval vs (Function.update g v (some y))
      else 0

lemma dfsRemFrom_leaf {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n))
    (g : Fin n → Option (Fin n)) (start : ℕ) :
    dfsRemFrom R B eval act g act.length start = eval g := by
  simp [dfsRemFrom]

lemma dfsRemFrom_zero {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n))
    (g : Fin n → Option (Fin n)) (i : ℕ) :
    dfsRemFrom R B eval act g i 0 = dfsTreeSum R B eval (act.drop i) g := by
  unfold dfsRemFrom
  cases act.drop i with
  | nil => rfl
  | cons v vs =>
    simp [dfsTreeSum]

lemma dfsRemFrom_n {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n))
    (g : Fin n → Option (Fin n)) {i : ℕ} (hi : i < act.length) :
    dfsRemFrom R B eval act g i n = 0 := by
  unfold dfsRemFrom
  rw [List.drop_eq_getElem_cons hi]
  apply Finset.sum_eq_zero
  intro y _
  rw [if_neg (fun h => by have := y.isLt; omega)]

lemma dfsRemFrom_step {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n))
    (g : Fin n → Option (Fin n)) {i y : ℕ} (hi : i < act.length) (hy : y < n) :
    dfsRemFrom R B eval act g i y =
      (if (⟨y, hy⟩ : Fin n) ∉ B ∧ R act[i] ⟨y, hy⟩ = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some ⟨y, hy⟩))) x x = false)
       then dfsTreeSum R B eval (act.drop (i + 1)) (Function.update g act[i] (some ⟨y, hy⟩))
       else 0) +
      dfsRemFrom R B eval act g i (y + 1) := by
  unfold dfsRemFrom
  rw [List.drop_eq_getElem_cons hi]
  let yf : Fin n := ⟨y, hy⟩
  have hsplit : ∀ u : Fin n,
      (if y ≤ u.val ∧ u ∉ B ∧ R act[i] u = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)
       then dfsTreeSum R B eval (act.drop (i + 1)) (Function.update g act[i] (some u)) else 0) =
      (if u = yf ∧ u ∉ B ∧ R act[i] u = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)
       then dfsTreeSum R B eval (act.drop (i + 1)) (Function.update g act[i] (some u)) else 0) +
      (if y + 1 ≤ u.val ∧ u ∉ B ∧ R act[i] u = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)
       then dfsTreeSum R B eval (act.drop (i + 1)) (Function.update g act[i] (some u)) else 0) := by
    intro u
    by_cases huy : u = yf
    · subst huy; simp [yf]
    · have hne : u.val ≠ y := fun h => huy (Fin.ext h)
      have hiff : (y ≤ u.val ∧ u ∉ B ∧ R act[i] u = true ∧
            (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)) ↔
          (y + 1 ≤ u.val ∧ u ∉ B ∧ R act[i] u = true ∧
            (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      rw [if_congr hiff rfl rfl]; simp [huy]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single yf]
  · simp [yf]
  · intro u _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ yf) h

/-- Total remaining weighted sum across the DFS stack `(d, ch)`. -/
def stackRemSum {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n)) (d : ℕ) (ch : ℕ → ℕ) : ℕ :=
  dfsRemFrom R B eval act (gPrefix act ch d) d (ch d) +
  ∑ i ∈ Finset.range d, dfsRemFrom R B eval act (gPrefix act ch i) i (ch i + 1)

/-- Exact count of `whileNz` iterations in the subtree rooted at `(vs, g)`. -/
def dfsIterCount {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n)) :
    List (Fin n) → (Fin n → Option (Fin n)) → ℕ
  | [], _ => 1
  | v :: vs, g =>
    (n + 1) + ∑ y : Fin n,
      if y ∉ B ∧ R v y = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g v (some y))) x x = false)
      then dfsIterCount R B vs (Function.update g v (some y))
      else 0

lemma dfsIterCount_le {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n)) :
    ∀ vs g, dfsIterCount R B vs g ≤ (n + 1) * dfsTreeNodes R B vs g := by
  intro vs
  induction vs with
  | nil => intro g; simp [dfsIterCount, dfsTreeNodes]
  | cons v vs ih =>
    intro g
    simp only [dfsIterCount, dfsTreeNodes, Nat.mul_add, Nat.mul_one]
    have hsum : (∑ y : Fin n,
        if y ∉ B ∧ R v y = true ∧ (∀ x, boolClosure (augAdj R B (Function.update g v (some y))) x x = false)
        then dfsIterCount R B vs (Function.update g v (some y)) else 0) ≤
      (n + 1) * (∑ y : Fin n,
        if y ∉ B ∧ R v y = true ∧ (∀ x, boolClosure (augAdj R B (Function.update g v (some y))) x x = false)
        then dfsTreeNodes R B vs (Function.update g v (some y)) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      split_ifs
      · exact ih _
      · omega
    omega

/-- Remaining `whileNz` iterations in the subtree rooted at level `i`, starting from choice `start`. -/
def dfsIterRemFrom {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) (g : Fin n → Option (Fin n)) (i start : ℕ) : ℕ :=
  match act.drop i with
  | [] => 1
  | v :: vs =>
    (n + 1 - start) + ∑ y : Fin n,
      if start ≤ y.val ∧ y ∉ B ∧ R v y = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g v (some y))) x x = false)
      then dfsIterCount R B vs (Function.update g v (some y))
      else 0

/-- Total remaining `whileNz` iterations across the DFS stack `(d, ch)`. -/
def stackRemIter {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) (d : ℕ) (ch : ℕ → ℕ) : ℕ :=
  dfsIterRemFrom R B act (gPrefix act ch d) d (ch d) +
  ∑ i ∈ Finset.range d, dfsIterRemFrom R B act (gPrefix act ch i) i (ch i + 1)

lemma dfsIterRemFrom_leaf {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) (g : Fin n → Option (Fin n)) (start : ℕ) :
    dfsIterRemFrom R B act g act.length start = 1 := by
  simp [dfsIterRemFrom]

lemma dfsIterRemFrom_zero {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) (g : Fin n → Option (Fin n)) (i : ℕ) :
    dfsIterRemFrom R B act g i 0 = dfsIterCount R B (act.drop i) g := by
  unfold dfsIterRemFrom
  cases act.drop i with
  | nil => rfl
  | cons v vs => simp [dfsIterCount]

lemma dfsIterRemFrom_n {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) (g : Fin n → Option (Fin n)) {i : ℕ} (hi : i < act.length) :
    dfsIterRemFrom R B act g i n = 1 := by
  unfold dfsIterRemFrom
  rw [List.drop_eq_getElem_cons hi]
  have hsum : (∑ y : Fin n,
      if n ≤ y.val ∧ y ∉ B ∧ R act[i] y = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some y))) x x = false)
      then dfsIterCount R B (act.drop (i + 1)) (Function.update g act[i] (some y)) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro y _; rw [if_neg (fun h => by have := y.isLt; omega)]
  dsimp only; rw [hsum]; omega

lemma dfsIterRemFrom_step {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) (g : Fin n → Option (Fin n)) {i y : ℕ} (hi : i < act.length) (hy : y < n) :
    dfsIterRemFrom R B act g i y =
      1 +
      (if (⟨y, hy⟩ : Fin n) ∉ B ∧ R act[i] ⟨y, hy⟩ = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some ⟨y, hy⟩))) x x = false)
       then dfsIterCount R B (act.drop (i + 1)) (Function.update g act[i] (some ⟨y, hy⟩))
       else 0) +
      dfsIterRemFrom R B act g i (y + 1) := by
  unfold dfsIterRemFrom
  rw [List.drop_eq_getElem_cons hi]
  let yf : Fin n := ⟨y, hy⟩
  have hsplit : ∀ u : Fin n,
      (if y ≤ u.val ∧ u ∉ B ∧ R act[i] u = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)
       then dfsIterCount R B (act.drop (i + 1)) (Function.update g act[i] (some u)) else 0) =
      (if u = yf ∧ u ∉ B ∧ R act[i] u = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)
       then dfsIterCount R B (act.drop (i + 1)) (Function.update g act[i] (some u)) else 0) +
      (if y + 1 ≤ u.val ∧ u ∉ B ∧ R act[i] u = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)
       then dfsIterCount R B (act.drop (i + 1)) (Function.update g act[i] (some u)) else 0) := by
    intro u
    by_cases huy : u = yf
    · subst huy; simp [yf]
    · have hne : u.val ≠ y := fun h => huy (Fin.ext h)
      have hiff : (y ≤ u.val ∧ u ∉ B ∧ R act[i] u = true ∧
            (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)) ↔
          (y + 1 ≤ u.val ∧ u ∉ B ∧ R act[i] u = true ∧
            (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      rw [if_congr hiff rfl rfl]; simp [huy]
  dsimp only
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hsingle : (∑ u : Fin n,
      if u = yf ∧ u ∉ B ∧ R act[i] u = true ∧
          (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some u))) x x = false)
      then dfsIterCount R B (act.drop (i + 1)) (Function.update g act[i] (some u)) else 0) =
    if yf ∉ B ∧ R act[i] yf = true ∧
        (∀ x, boolClosure (augAdj R B (Function.update g act[i] (some yf))) x x = false)
    then dfsIterCount R B (act.drop (i + 1)) (Function.update g act[i] (some yf)) else 0 := by
    rw [Finset.sum_eq_single yf]
    · simp [yf]
    · intro u _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ yf) h
  dsimp only [yf] at hsingle
  rw [hsingle]
  have h1 : n + 1 - y = 1 + (n + 1 - (y + 1)) := by omega
  omega

/-! ## Section 2: `hoare_backtrack` and `hoare_setupDP` -/

private lemma stmtBacktrack_len : stmtBacktrack.len = 13 := by decide

/-- Hoare triple for `stmtBacktrack` when `rDfsDepth = 0`: sets `rDfsActive := 0`. -/
private lemma hoare_backtrack_zero {P_prog : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {m0 : ℕ → ℕ}
    (hbl : base + 20 ≤ valBound n) :
    Hoare P_prog base (valBound n) stmtBacktrack
      (fun m => StaticInv n R B m ∧ m rDfsDepth = 0 ∧ ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧ m rDfsActive = 0 ∧
        ∀ a, a ≠ rDfsActive → m a = m0 a)
      4 := by
  have hB1000 := valBound_ge_1000 n
  have hrZ : rZ = 1 := rfl; have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hr2N : r2N = 54 := rfl
  intro hc m ⟨hSt, hmD, hm0⟩
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.ifZero_then (by omega) (by omega)
  let m1 := Function.update m rDfsActive 0
  have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
  have hif := Exec.ifZero_true (B := valBound n) (m := m) hc (by omega)
    (by simp [stmtBacktrack, Stmt.seqs, Stmt.len, Stmt.dec, Stmt.inc, arrayLoad_len, arrayStore_len]; omega) hmD e1
  exact ⟨m1, 1 + 1, by omega, hif,
    staticInv_frame hSt hm1B (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
      (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _),
    by simp [m1], fun a ha => by dsimp only [m1]; rw [Function.update_of_ne ha, hm0 a]⟩

/-- Hoare triple for `stmtBacktrack` when `rDfsDepth = d + 1` (`d < act.length ≤ n`):
    decrements `rDfsDepth := d`, resets `g[act[d]] := n`, and increments `ch[d]`. -/
private lemma hoare_backtrack_succ {P_prog : List Instr} {base n d c : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {act : List (Fin n)} {m0 : ℕ → ℕ}
    (hbl : base + 20 ≤ valBound n)
    (hact_le : act.length ≤ n) (hd : d < act.length) (hc_lt : c < n) :
    Hoare P_prog base (valBound n) stmtBacktrack
      (fun m => StaticInv n R B m ∧ m rDfsDepth = d + 1 ∧
        m (baseAct n + d) = act[d].val ∧ m (baseCh n + d) = c ∧ ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧ m rDfsDepth = d ∧
        m (baseG n + act[d].val) = n ∧ m (baseCh n + d) = c + 1 ∧
        ∀ a, a ≠ rDfsDepth → a ≠ rT0 → a ≠ rT1 →
          a ≠ baseG n + act[d].val → a ≠ baseCh n + d → m a = m0 a)
      14 := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBA : rBaseAct = 10 := rfl; have hrBG : rBaseG = 12 := rfl; have hrBC : rBaseCh = 13 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hba_ge : 64 ≤ baseAct n := by unfold baseAct; omega
  have hbg_ge : 64 ≤ baseG n := by unfold baseG; omega
  have hbc_ge : 64 ≤ baseCh n := by unfold baseCh; omega
  have hdl : d < n := lt_of_lt_of_le hd hact_le
  have hv_lt : act[d].val < n := act[d].isLt
  have hba_vb : baseAct n + d ≤ valBound n := by
    have := valBound_ge_heapBase n; unfold baseAct heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbg_vb : baseG n + act[d].val ≤ valBound n := by
    have := valBound_ge_heapBase n; unfold baseG heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbc_vb : baseCh n + d ≤ valBound n := by
    have := valBound_ge_heapBase n; unfold baseCh heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hdisj_bg_bc : baseG n + act[d].val ≠ baseCh n + d := by unfold baseG baseCh; omega
  have hdisj_ba_bg : baseAct n + d ≠ baseG n + act[d].val := by unfold baseAct baseG; omega
  have hdisj_bg_br : ∀ a, baseR n ≤ a → a < baseAct n → a ≠ baseG n + act[d].val := fun a _ h2 => by
    unfold baseAct baseG at *; omega
  have hdisj_bc_br : ∀ a, baseR n ≤ a → a < baseAct n → a ≠ baseCh n + d := fun a _ h2 => by
    unfold baseAct baseCh at *; omega
  intro hc m ⟨hSt, hmD, hmAct, hmCh, hm0⟩
  have hce := hc.ifZero_else
  -- 1. dec r1 rDfsDepth
  have e1 := Exec.sub (P := P_prog) (B := valBound n) (m := m) hce.seq_left
    (by omega) (by omega) (by omega) (by rw [hmD]; omega) (by rw [hSt.r1_eq]; omega)
  rw [hmD, hSt.r1_eq] at e1
  have hd_eq : d + 1 - 1 = d := by omega
  rw [hd_eq] at e1
  let m1 := Function.update m rDfsDepth d
  have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
  -- 2. arrayLoad rT0 rBaseAct rDfsDepth rT1
  have hm1_BA : m1 rBaseAct = baseAct n := by dsimp only [m1]; rw [Function.update_of_ne (by omega), hSt.rBA_eq]
  have hm1_D : m1 rDfsDepth = d := by simp [m1]
  have hm1_act : m1 (baseAct n + d) = act[d].val := by
    dsimp only [m1]; rw [Function.update_of_ne (by omega), hmAct]
  have e2 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m1) hce.seq_right.seq_left
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm1_BA]; omega) (by rw [hm1_D]; omega) (by rw [hm1_BA, hm1_D]; omega)
    (by rw [hm1_BA, hm1_D, hm1_act]; omega) (by rw [hm1_BA, hm1_D]; omega)
  rw [hm1_BA, hm1_D] at e2
  rw [hm1_act] at e2
  let m2 := Function.update (Function.update m1 rT1 (baseAct n + d)) rT0 act[d].val
  have hm2B : MemB n m2 := memB_update (memB_update hm1B hba_vb) (by omega)
  -- 3. arrayStore rBaseG rT0 rN rT1
  have hm2_BG : m2 rBaseG = baseG n := by
    dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt.rBG_eq]
  have hm2_T0 : m2 rT0 = act[d].val := by simp [m2]
  have hm2_N : m2 rN = n := by
    dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt.rN_eq]
  have e3 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m2) hce.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (by rw [hm2_BG]; omega) (by rw [hm2_T0]; omega) (by rw [hm2_N]; exact hn_le) (by rw [hm2_BG, hm2_T0]; exact hbg_vb)
  rw [hm2_BG, hm2_T0, hm2_N] at e3
  let m3 := Function.update (Function.update m2 rT1 (baseG n + act[d].val)) (baseG n + act[d].val) n
  have hm3B : MemB n m3 := memB_update (memB_update hm2B hbg_vb) hn_le
  -- 4. arrayLoad rT0 rBaseCh rDfsDepth rT1
  have hm3_BC : m3 rBaseCh = baseCh n := by
    dsimp only [m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt.rBC_eq]
  have hm3_D : m3 rDfsDepth = d := by
    dsimp only [m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
  have hm3_ch : m3 (baseCh n + d) = c := by
    dsimp only [m3, m2, m1]
    rw [Function.update_of_ne hdisj_bg_bc.symm, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmCh]
  have e4 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m3) hce.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm3_BC]; omega) (by rw [hm3_D]; omega) (by rw [hm3_BC, hm3_D]; exact hbc_vb)
    (by rw [hm3_BC, hm3_D, hm3_ch]; omega) (by rw [hm3_BC, hm3_D]; omega)
  rw [hm3_BC, hm3_D] at e4
  rw [hm3_ch] at e4
  let m4 := Function.update (Function.update m3 rT1 (baseCh n + d)) rT0 c
  have hm4B : MemB n m4 := memB_update (memB_update hm3B hbc_vb) (by omega)
  -- 5. inc r1 rT0
  have hm4_T0 : m4 rT0 = c := by simp [m4]
  have hm4_1 : m4 r1 = 1 := by
    dsimp only [m4, m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hSt.r1_eq]
  have e5 := Exec.add (P := P_prog) (B := valBound n) (m := m4) hce.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm4_T0]; omega) (by rw [hm4_1]; omega)
  rw [hm4_T0, hm4_1] at e5
  let m5 := Function.update m4 rT0 (c + 1)
  have hm5B : MemB n m5 := memB_update hm4B (by omega)
  -- 6. arrayStore rBaseCh rDfsDepth rT0 rT1
  have hm5_BC : m5 rBaseCh = baseCh n := by
    dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_BC]
  have hm5_D : m5 rDfsDepth = d := by
    dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_D]
  have hm5_T0 : m5 rT0 = c + 1 := by simp [m5]
  have e6 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m5) hce.seq_right.seq_right.seq_right.seq_right.seq_right
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (by rw [hm5_BC]; omega) (by rw [hm5_D]; omega) (by rw [hm5_T0]; omega) (by rw [hm5_BC, hm5_D]; exact hbc_vb)
  rw [hm5_BC, hm5_D, hm5_T0] at e6
  let m6 := Function.update (Function.update m5 rT1 (baseCh n + d)) (baseCh n + d) (c + 1)
  have hm6B : MemB n m6 := memB_update (memB_update hm5B hbc_vb) (by omega)
  have hm6_eq : ∀ a, a ≠ rDfsDepth → a ≠ rT0 → a ≠ rT1 →
      a ≠ baseG n + act[d].val → a ≠ baseCh n + d → m6 a = m a := fun a h1 h2 h3 h4 h5 => by
    dsimp only [m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne h5, Function.update_of_ne h3, Function.update_of_ne h2,
        Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4,
        Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h3,
        Function.update_of_ne h1]
  have e_else := e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))
  have hif := Exec.ifZero_false (B := valBound n) (m := m) (m' := m6) hc
    (by omega) (by omega)
    (by simp [stmtBacktrack, Stmt.seqs, Stmt.len, Stmt.dec, Stmt.inc, arrayLoad_len, arrayStore_len]; omega)
    (by rw [hmD]; omega) (hSt.memB _) (by rw [hm6_eq rZ (by omega) (by omega) (by omega) (by omega) (by omega), hSt.rZ_eq])
    (by convert e_else using 1; simp [Stmt.seqs, Stmt.len, Stmt.inc, Stmt.dec, arrayLoad_len, arrayStore_len])
  refine ⟨m6, 1 + (1 + (2 + (2 + (2 + (1 + 2))))) + 1, by omega,
    hif,
    staticInv_frame hSt hm6B
      (fun r hr => hm6_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega)
        (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
      (fun a h1 h2 => hm6_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)
        (by unfold baseR at h1; omega) (hdisj_bg_br a h1 h2) (hdisj_bc_br a h1 h2)),
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm5_D],
    by dsimp only [m6, m5, m4, m3]
       rw [Function.update_of_ne hdisj_bg_bc, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
    by simp [m6],
    fun a h1 h2 h3 h4 h5 => (hm6_eq a h1 h2 h3 h4 h5).trans (hm0 a)⟩

/-- Hoare triple for `progSetupDP`: initializes all scalar registers for `StaticInv n R B m`
    from `m rN = n`, `R` at `baseR n`, and `B` at `baseB n`. -/
theorem hoare_setupDP {P_prog : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {m0 : ℕ → ℕ}
    (hbl : base + 40 ≤ valBound n) :
    Hoare P_prog base (valBound n) progSetupDP
      (fun m => MemB n m ∧ m rN = n ∧
        (∀ u v : Fin n, m (baseR n + u.val * n + v.val) = if R u v then 1 else 0) ∧
        (∀ u : Fin n, m (baseB n + u.val) = if u ∈ B then 1 else 0) ∧
        ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧ m rAns = 0 ∧
        ∀ a, 64 ≤ a → m a = m0 a)
      (5 * n + 30) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNN : rNN = 3 := rfl; have hrNp1 : rNp1 = 4 := rfl; have hrKL : rKeyLen = 5 := rfl
  have hrRW : rRecW = 6 := rfl; have hrAns : rAns = 7 := rfl
  have hrBR : rBaseR = 8 := rfl; have hrBB : rBaseB = 9 := rfl; have hrBA : rBaseAct = 10 := rfl
  have hrBG : rBaseG = 12 := rfl; have hrBC : rBaseCh = 13 := rfl; have hrBQ : rBaseQ = 14 := rfl
  have hrBK : rBaseKey = 15 := rfl; have hrHB : rHeapBase = 16 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl; have hr2N : r2N = 54 := rfl
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have h2n_vb : 2 * n + 10 ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hnn_vb : n * n ≤ valBound n := by unfold heapBase at hhb_vb; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hbr_vb : baseR n ≤ valBound n := by unfold baseR heapBase at *; omega
  have hbb_vb : baseB n ≤ valBound n := by unfold baseB heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hba_vb : baseAct n ≤ valBound n := by unfold baseAct heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbg_vb : baseG n ≤ valBound n := by unfold baseG heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbc_vb : baseCh n ≤ valBound n := by unfold baseCh heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbq_vb : baseQ n ≤ valBound n := by unfold baseQ heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbk_vb : baseKey n ≤ valBound n := by unfold baseKey heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  intro hc m ⟨hmB, hmN, hR_enc, hB_enc, hm0⟩
  -- 1. const rZ 0
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m rZ 0
  have hm1B : MemB n m1 := memB_update hmB (by omega)
  -- 2. const r1 1
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 r1 1
  have hm2B : MemB n m2 := memB_update hm1B (by omega)
  -- 3. stmtMul rNN rN rN rI rIRem
  have hmul := hoare_mul (P := P_prog) (base := base + 2) (n := n)
    (dst := rNN) (a := rN) (b := rN) (idx := rI) (rem := rIRem) (A := n) (Bv := n) (m0 := m2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hn_vb hn_vb hnn_vb
  rcases hmul (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right.seq_left) m2
    ⟨hm2B, by dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_self],
     by simp [m2],
     by dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmN],
     by dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmN],
     fun _ => rfl⟩ with
    ⟨m3, t_mul, ht_mul, e_mul, hm3B, hm3_Z, hm3_1, hm3_NN, hm3Fr⟩
  have hm3_N : m3 rN = n := by
    rw [hm3Fr _ (by omega) (by omega) (by omega)]; dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmN]
  have hc3 := hc.seq_right.seq_right.seq_right
  -- 4..17: 14 scalar ops
  have e4 := Exec.add (P := P_prog) (B := valBound n) (m := m3) hc3.seq_left
    (by omega) (by omega) (by omega) (by rw [hm3_N]; omega) (by rw [hm3_1]; omega)
  rw [hm3_N, hm3_1] at e4
  let m4 := Function.update m3 rNp1 (n + 1)
  have hm4B : MemB n m4 := memB_update hm3B (by omega)
  have e5 := Exec.add (P := P_prog) (B := valBound n) (m := m4) hc3.seq_right.seq_left
    (by omega) (by omega) (by omega)
    (by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_N]; omega)
    (by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_N]; omega)
  rw [show m4 rN = n by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_N]] at e5
  let m5 := Function.update m4 r2N (n + n)
  have hm5B : MemB n m5 := memB_update hm4B (by omega)
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc3.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m5]; omega)
    (by dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_1]; omega)
  rw [show m5 r2N = n + n by simp [m5],
      show m5 r1 = 1 by dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_1]] at e6
  let m6 := Function.update m5 rKeyLen (n + n + 1)
  have hm6B : MemB n m6 := memB_update hm5B (by omega)
  have e7 := Exec.add (P := P_prog) (B := valBound n) (m := m6) hc3.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m6]; omega)
    (by dsimp only [m6, m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_1]; omega)
  rw [show m6 rKeyLen = n + n + 1 by simp [m6],
      show m6 r1 = 1 by dsimp only [m6, m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_1]] at e7
  let m7 := Function.update m6 rRecW (n + n + 1 + 1)
  have hm7B : MemB n m7 := memB_update hm6B (by omega)
  have hc7 := hc3.seq_right.seq_right.seq_right.seq_right
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc7.seq_left
    (by omega) (by omega) (by omega) (by simp [m7]; omega)
    (by dsimp only [m7, m6, m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_1]; omega)
  rw [show m7 rRecW = n + n + 1 + 1 by simp [m7],
      show m7 r1 = 1 by dsimp only [m7, m6, m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_1]] at e8
  let m8 := Function.update m7 rRecW (n + n + 1 + 1 + 1)
  have hm8B : MemB n m8 := memB_update hm7B (by omega)
  have e9 := Exec.const (P := P_prog) (B := valBound n) (m := m8) hc7.seq_right.seq_left (by omega) (by omega)
  let m9 := Function.update m8 rAns 0
  have hm9B : MemB n m9 := memB_update hm8B (by omega)
  have e10 := Exec.const (P := P_prog) (B := valBound n) (m := m9) hc7.seq_right.seq_right.seq_left (by omega) (by omega)
  let m10 := Function.update m9 rBaseR 64
  have hm10B : MemB n m10 := memB_update hm9B (by omega)
  have hm10_NN : m10 rNN = n * n := by
    dsimp only [m10, m9, m8, m7, m6, m5, m4]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm3_NN]
  have hm10_N : m10 rN = n := by
    dsimp only [m10, m9, m8, m7, m6, m5, m4]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm3_N]
  have hm10_Np1 : m10 rNp1 = n + 1 := by
    dsimp only [m10, m9, m8, m7, m6, m5, m4]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
  have hm10_KL : m10 rKeyLen = n + n + 1 := by
    dsimp only [m10, m9, m8, m7, m6]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_self]
  have hm10_1 : m10 r1 = 1 := by
    dsimp only [m10, m9, m8, m7, m6, m5, m4]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm3_1]
  have hc10 := hc7.seq_right.seq_right.seq_right
  have e11 := Exec.add (P := P_prog) (B := valBound n) (m := m10) hc10.seq_left
    (by omega) (by omega) (by omega) (by simp [m10]; omega) (by rw [hm10_NN]; exact hnn_vb)
  rw [show m10 rBaseR = 64 by simp [m10], hm10_NN] at e11
  let m11 := Function.update m10 rBaseB (64 + n * n)
  have hm11B : MemB n m11 := memB_update hm10B (by unfold baseB at hbb_vb; omega)
  have e12 := Exec.add (P := P_prog) (B := valBound n) (m := m11) hc10.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m11]; unfold baseB at hbb_vb; omega)
    (by dsimp only [m11]; rw [Function.update_of_ne (by omega), hm10_N]; exact hn_vb)
  rw [show m11 rBaseB = 64 + n * n by simp [m11],
      show m11 rN = n by dsimp only [m11]; rw [Function.update_of_ne (by omega), hm10_N]] at e12
  let m12 := Function.update m11 rBaseAct (64 + n * n + n)
  have hm12B : MemB n m12 := memB_update hm11B (by unfold baseAct at hba_vb; omega)
  have e13 := Exec.add (P := P_prog) (B := valBound n) (m := m12) hc10.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m12]; unfold baseAct at hba_vb; omega)
    (by dsimp only [m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_N]; exact hn_vb)
  rw [show m12 rBaseAct = 64 + n * n + n by simp [m12],
      show m12 rN = n by dsimp only [m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_N]] at e13
  let m13 := Function.update m12 rBaseG (64 + n * n + n + n)
  have hm13B : MemB n m13 := memB_update hm12B (by unfold baseG at hbg_vb; omega)
  have e14 := Exec.add (P := P_prog) (B := valBound n) (m := m13) hc10.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m13]; unfold baseG at hbg_vb; omega)
    (by dsimp only [m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_N]; exact hn_vb)
  rw [show m13 rBaseG = 64 + n * n + n + n by simp [m13],
      show m13 rN = n by dsimp only [m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_N]] at e14
  let m14 := Function.update m13 rBaseCh (64 + n * n + n + n + n)
  have hm14B : MemB n m14 := memB_update hm13B (by unfold baseCh at hbc_vb; omega)
  have hc14 := hc10.seq_right.seq_right.seq_right.seq_right
  have e15 := Exec.add (P := P_prog) (B := valBound n) (m := m14) hc14.seq_left
    (by omega) (by omega) (by omega) (by simp [m14]; unfold baseCh at hbc_vb; omega)
    (by dsimp only [m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_Np1]; omega)
  rw [show m14 rBaseCh = 64 + n * n + n + n + n by simp [m14],
      show m14 rNp1 = n + 1 by dsimp only [m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_Np1]] at e15
  let m15 := Function.update m14 rBaseQ (64 + n * n + n + n + n + (n + 1))
  have hm15B : MemB n m15 := memB_update hm14B (by unfold baseQ at hbq_vb; omega)
  have e16 := Exec.add (P := P_prog) (B := valBound n) (m := m15) hc14.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m15]; unfold baseQ at hbq_vb; omega)
    (by dsimp only [m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_NN]; exact hnn_vb)
  rw [show m15 rBaseQ = 64 + n * n + n + n + n + (n + 1) by simp [m15],
      show m15 rNN = n * n by dsimp only [m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_NN]] at e16
  let m16 := Function.update m15 rBaseKey (64 + n * n + n + n + n + (n + 1) + n * n)
  have hm16B : MemB n m16 := memB_update hm15B (by unfold baseKey at hbk_vb; have : 2 * n * n = n * n + n * n := (by ring); omega)
  have e17 := Exec.add (P := P_prog) (B := valBound n) (m := m16) hc14.seq_right.seq_right
    (by omega) (by omega) (by omega) (by simp [m16]; unfold baseKey at hbk_vb; have : 2 * n * n = n * n + n * n := (by ring); omega)
    (by dsimp only [m16, m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_KL]; omega)
  rw [show m16 rBaseKey = 64 + n * n + n + n + n + (n + 1) + n * n by simp [m16],
      show m16 rKeyLen = n + n + 1 by dsimp only [m16, m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_KL]] at e17
  let m17 := Function.update m16 rHeapBase (64 + n * n + n + n + n + (n + 1) + n * n + (n + n + 1))
  have hm17B : MemB n m17 := memB_update hm16B (by unfold heapBase at hhb_vb; have : 2 * n * n = n * n + n * n := (by ring); omega)
  have hm17_hi : ∀ a, 64 ≤ a → m17 a = m a := fun a ha => by
    dsimp only [m17, m16, m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hm3Fr a (by omega) (by omega) (by omega)]
    dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have e_all := e1.seq (e2.seq (e_mul.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq e17)))))))))))))))
  have hSt17 : StaticInv n R B m17 := {
    memB := hm17B
    rN_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_N]
    rZ_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_Z]
    r1_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_1]
    rNN_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_NN]
    rNp1_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_Np1]
    r2N_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11, m10, m9, m8, m7, m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; omega
    rKL_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm10_KL]; omega
    rRW_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11, m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; omega
    rBR_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; rfl
    rBB_eq := by dsimp only [m17, m16, m15, m14, m13, m12, m11]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; rfl
    rBA_eq := by dsimp only [m17, m16, m15, m14, m13, m12]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; unfold baseAct; omega
    rBG_eq := by dsimp only [m17, m16, m15, m14, m13]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; unfold baseG; omega
    rBC_eq := by dsimp only [m17, m16, m15, m14]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; unfold baseCh; omega
    rBQ_eq := by dsimp only [m17, m16, m15]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; unfold baseQ; omega
    rBK_eq := by dsimp only [m17, m16]; rw [Function.update_of_ne (by omega), Function.update_self]; unfold baseKey; have : 2 * n * n = n * n + n * n := (by ring); omega
    rHB_eq := by dsimp only [m17]; rw [Function.update_self]; unfold heapBase; have : 2 * n * n = n * n + n * n := (by ring); omega
    R_mat := fun u v => by rw [hm17_hi _ (by unfold baseR; omega)]; exact hR_enc u v
    B_ind := fun u => by rw [hm17_hi _ (by unfold baseB; omega)]; exact hB_enc u
  }
  have ht_su : 1 + (1 + (t_mul + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))))) ≤ 5 * n + 30 := by omega
  exact ⟨m17, _, ht_su,
    by convert e_all using 1; simp [progSetupDP, stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, Stmt.inc],
    hSt17,
    by dsimp only [m17, m16, m15, m14, m13, m12, m11, m10, m9]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
    fun a ha => (hm17_hi a ha).trans (hm0 a)⟩

/-! ## Section 3: `hoare_buildActiveList` -/

private def buildActiveInnerBody : Stmt :=
  .seqs [
    .arrayLoad rT2 rBaseB rJ rT3,
    .ifZero rZ rT2
      (.seqs [
        .arrayLoad rT2 rT0 rJ rT3,
        .ifNz rZ rT2 (.const rT1 1) .nop
      ])
      .nop
  ]

private def buildActiveOuterBody : Stmt :=
  .seqs [
    .arrayLoad rT1 rBaseB rI rT2,
    .ifNz rZ rT1
      (.seqs [
        .const rT1 0,
        .forRange rZ r1 rJ rJRem rN buildActiveInnerBody,
        .ifNz rZ rT1
          (.seqs [
            .arrayStore rBaseAct rActLen rI rT2,
            .inc r1 rActLen
          ])
          .nop
      ])
      .nop,
    .add rT0 rT0 rN
  ]

private def buildActiveListStmt : Stmt :=
  .seqs [
    .const rActLen 0,
    .mov rZ rT0 rBaseR,
    .forRange rZ r1 rI rIRem rN buildActiveOuterBody
  ]

private lemma buildActiveInnerBody_len : buildActiveInnerBody.len = 9 := by decide
private lemma buildActiveOuterBody_len : buildActiveOuterBody.len = 26 := by decide
private lemma buildActiveListStmt_len : buildActiveListStmt.len = 34 := by decide

private def activePrefix {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n)) (k : ℕ) : List (Fin n) :=
  ((List.finRange n).take k).filter (fun v => decide (v ∈ B ∧ ∃ y : Fin n, y ∉ B ∧ R v y = true))

private lemma activePrefix_zero {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n)) :
    activePrefix R B 0 = [] := rfl

private lemma activePrefix_full {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n)) :
    activePrefix R B n = activeList R B := by
  simp [activePrefix, activeList, List.take_of_length_le]

private lemma activePrefix_length_le {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n)) (k : ℕ) :
    (activePrefix R B k).length ≤ k := by
  calc (activePrefix R B k).length ≤ ((List.finRange n).take k).length := List.length_filter_le _ _
    _ ≤ k := List.length_take_le k _

private lemma activePrefix_succ {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    {v : ℕ} (hv : v < n) :
    activePrefix R B (v + 1) =
      activePrefix R B v ++
        if (⟨v, hv⟩ : Fin n) ∈ B ∧ ∃ y : Fin n, y ∉ B ∧ R ⟨v, hv⟩ y = true
        then [⟨v, hv⟩] else [] := by
  unfold activePrefix
  have htake : (List.finRange n).take (v + 1) = (List.finRange n).take v ++ [⟨v, hv⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hv])]
    simp only [List.getElem_finRange]
    rfl
  rw [htake, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : (⟨v, hv⟩ : Fin n) ∈ B ∧ ∃ y : Fin n, y ∉ B ∧ R ⟨v, hv⟩ y = true
  · simp [h]
  · simp [h]

/-- Hoare triple for `buildActiveListStmt`: writes `activeList R B` to `baseAct n`
    and its length to `rActLen`. -/
private theorem hoare_buildActiveList {P_prog : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {m0 : ℕ → ℕ}
    (hbl : base + 45 ≤ valBound n) :
    Hoare P_prog base (valBound n) buildActiveListStmt
      (fun m => StaticInv n R B m ∧ ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧
        m rActLen = (activeList R B).length ∧
        (∀ i (hi : i < (activeList R B).length), m (baseAct n + i) = (activeList R B)[i].val) ∧
        ∀ a, a ≠ rActLen → a ≠ rI → a ≠ rIRem → a ≠ rJ → a ≠ rJRem →
          a ≠ rT0 → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 →
          (a < baseAct n ∨ baseAct n + n ≤ a) → m a = m0 a)
      (15 * n * n + 28 * n + 10) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBR : rBaseR = 8 := rfl; have hrBB : rBaseB = 9 := rfl
  have hrBA : rBaseAct = 10 := rfl; have hrAL : rActLen = 11 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT2 : rT2 = 38 := rfl; have hrT3 : rT3 = 39 := rfl; have hr2N : r2N = 54 := rfl
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hnn_vb : n * n ≤ valBound n := by unfold heapBase at hhb_vb; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hba_ge : 64 ≤ baseAct n := by unfold baseAct; omega
  have hba_vb : baseAct n + n ≤ valBound n := by
    unfold baseAct heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbb_vb : baseB n + n ≤ valBound n := by
    unfold baseB heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbr_vb : baseR n + n * n ≤ valBound n := by
    unfold baseR heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  intro hc m ⟨hSt, hm0⟩
  -- 1. const rActLen 0
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m rActLen 0
  have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
  -- 2. mov rZ rT0 rBaseR
  have hm1_Z : m1 rZ = 0 := by dsimp only [m1]; rw [Function.update_of_ne (by omega), hSt.rZ_eq]
  have hm1_BR : m1 rBaseR = baseR n := by dsimp only [m1]; rw [Function.update_of_ne (by omega), hSt.rBR_eq]
  have e2 := Exec.mov (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by omega) hm1_Z (by rw [hm1_BR]; unfold baseR; omega)
  rw [hm1_BR] at e2
  let m2 := Function.update m1 rT0 (baseR n)
  have hm2B : MemB n m2 := memB_update hm1B (by unfold baseR; omega)
  have hm2_eq : ∀ a, a ≠ rActLen → a ≠ rT0 → m2 a = m a := fun a h1 h2 => by
    dsimp only [m2, m1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hSt2 : StaticInv n R B m2 := staticInv_frame hSt hm2B
    (fun r hr => hm2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
    (fun a h1 _ => hm2_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
  -- 3. forRange rI = 0..n-1
  have hfor_outer := Hoare.forRange (P := P_prog) (base := base + 2) (rZ := rZ) (r1 := r1)
    (idx := rI) (rem := rIRem) (lim := rN) (B := valBound n) (N := n) (stepCap := 15 * n + 20)
    (body := buildActiveOuterBody)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_vb
    (by rw [buildActiveOuterBody_len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun v mv => StaticInv n R B mv ∧
      mv rT0 = baseR n + v * n ∧
      mv rActLen = (activePrefix R B v).length ∧
      (∀ i (hi : i < (activePrefix R B v).length), mv (baseAct n + i) = (activePrefix R B v)[i].val) ∧
      (∀ a, a ≠ rActLen → a ≠ rI → a ≠ rIRem → a ≠ rJ → a ≠ rJRem →
        a ≠ rT0 → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 →
        (a < baseAct n ∨ baseAct n + n ≤ a) → mv a = m0 a))
    (hInv_init := fun mv ⟨hStv, hT0v, hALv, hArrv, hFrv⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mv rI 0) rIRem n) :=
        memB_update (memB_update hStv.memB (by omega)) hn_vb
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update mv rI 0) rIRem n a = mv a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hStv hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hheq _ (by omega) (by omega), hT0v],
        by rw [hheq _ (by omega) (by omega), hALv],
        fun i hi => by rw [hheq _ (by omega) (by omega)]; exact hArrv i hi,
        fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by rw [hheq a h2 h3]; exact hFrv a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩)
    (hInv_step := fun v hv mv ⟨hStv, hT0v, hALv, hArrv, hFrv⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mv rI (v + 1)) rIRem (n - v - 1)) :=
        memB_update (memB_update hStv.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update mv rI (v + 1)) rIRem (n - v - 1) a = mv a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hStv hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hheq _ (by omega) (by omega), hT0v],
        by rw [hheq _ (by omega) (by omega), hALv],
        fun i hi => by rw [hheq _ (by omega) (by omega)]; exact hArrv i hi,
        fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by rw [hheq a h2 h3]; exact hFrv a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩)
    (hbody := fun v hv hcb mv ⟨⟨hStv, hT0v, hALv, hArrv, hFrv⟩, hmI, hmIR, hmZ, hm1⟩ => by
      let vf : Fin n := ⟨v, hv⟩
      have hvn_le : v * n + n ≤ n * n := by
        have h1 : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
        have h2 : (v + 1) * n = v * n + n := by ring
        omega
      have hbbv_vb : baseB n + v ≤ valBound n := by omega
      have hBv_eq : mv (baseB n + v) = if vf ∈ B then 1 else 0 := hStv.B_ind vf
      -- a. arrayLoad rT1 rBaseB rI rT2
      have eb1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := mv) hcb.seq_left
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hStv.rBB_eq]; omega) (by rw [hmI]; omega) (by rw [hStv.rBB_eq, hmI]; exact hbbv_vb)
        (by rw [hStv.rBB_eq, hmI, hBv_eq]; split_ifs <;> omega) (by rw [hStv.rBB_eq, hmI]; unfold baseB; omega)
      rw [hStv.rBB_eq, hmI, hBv_eq] at eb1
      let mb1 := Function.update (Function.update mv rT2 (baseB n + v)) rT1 (if vf ∈ B then 1 else 0)
      have hmb1B : MemB n mb1 := memB_update (memB_update hStv.memB hbbv_vb) (by split_ifs <;> omega)
      have hmb1_eq : ∀ a, a ≠ rT1 → a ≠ rT2 → mb1 a = mv a := fun a h1 h2 => by
        dsimp only [mb1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      have hSt_b1 : StaticInv n R B mb1 := staticInv_frame hStv hmb1B
        (fun r hr => hmb1_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hmb1_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
      -- b. ifNz rZ rT1 (...) .nop
      have hc_ifB := hcb.seq_right.seq_left
      have hbrB : ∃ mb2 t_b, t_b ≤ 15 * n + 16 ∧
          Exec P_prog (base + 2 + 3 + 2)
            (Stmt.ifNz rZ rT1 (.seqs [.const rT1 0, .forRange rZ r1 rJ rJRem rN buildActiveInnerBody,
              .ifNz rZ rT1 (.seqs [.arrayStore rBaseAct rActLen rI rT2, .inc r1 rActLen]) .nop]) .nop).len
            (valBound n) mb1 mb2 t_b ∧
          StaticInv n R B mb2 ∧
          mb2 rActLen = (activePrefix R B (v + 1)).length ∧
          (∀ i (hi : i < (activePrefix R B (v + 1)).length), mb2 (baseAct n + i) = (activePrefix R B (v + 1))[i].val) ∧
          (∀ a, a ≠ rActLen → a ≠ rJ → a ≠ rJRem → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 →
            (a < baseAct n ∨ baseAct n + n ≤ a) → mb2 a = mb1 a) := by
        by_cases hvfB : vf ∈ B
        · have hc_then := hc_ifB.ifZero_else
          -- b1. const rT1 0
          have ec1 := Exec.const (P := P_prog) (B := valBound n) (m := mb1) hc_then.seq_left (by omega) (by omega)
          let mc1 := Function.update mb1 rT1 0
          have hmc1B : MemB n mc1 := memB_update hmb1B (by omega)
          have hSt_c1 : StaticInv n R B mc1 := staticInv_frame hSt_b1 hmc1B
            (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
            (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
          -- b2. inner forRange rJ = 0..n-1
          have hfor_in := Hoare.forRange (P := P_prog) (base := base + 2 + 3 + 2 + 1 + 1)
            (rZ := rZ) (r1 := r1) (idx := rJ) (rem := rJRem) (lim := rN) (B := valBound n) (N := n)
            (stepCap := 11) (body := buildActiveInnerBody)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_vb
            (by rw [buildActiveInnerBody_len]; omega)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (Inv := fun j mj => StaticInv n R B mj ∧
              mj rT1 = (if ∃ y : Fin n, y.val < j ∧ y ∉ B ∧ R vf y = true then 1 else 0) ∧
              ∀ a, a ≠ rJ → a ≠ rJRem → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 → mj a = mc1 a)
            (hInv_init := fun mj ⟨hStj, hT1j, hFrj⟩ _ _ _ => by
              have hmB' : MemB n (Function.update (Function.update mj rJ 0) rJRem n) :=
                memB_update (memB_update hStj.memB (by omega)) hn_vb
              have hheq : ∀ a, a ≠ rJ → a ≠ rJRem → Function.update (Function.update mj rJ 0) rJRem n a = mj a :=
                fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
              exact ⟨staticInv_frame hStj hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
                (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
                by rw [hheq _ (by omega) (by omega), hT1j],
                fun a h1 h2 h3 h4 h5 => by rw [hheq a h1 h2]; exact hFrj a h1 h2 h3 h4 h5⟩)
            (hInv_step := fun j hj mj ⟨hStj, hT1j, hFrj⟩ _ _ _ _ => by
              have hmB' : MemB n (Function.update (Function.update mj rJ (j + 1)) rJRem (n - j - 1)) :=
                memB_update (memB_update hStj.memB (by omega)) (by omega)
              have hheq : ∀ a, a ≠ rJ → a ≠ rJRem → Function.update (Function.update mj rJ (j + 1)) rJRem (n - j - 1) a = mj a :=
                fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
              exact ⟨staticInv_frame hStj hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
                (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
                by rw [hheq _ (by omega) (by omega), hT1j],
                fun a h1 h2 h3 h4 h5 => by rw [hheq a h1 h2]; exact hFrj a h1 h2 h3 h4 h5⟩)
            (hbody := fun j hj hcb_in mj ⟨⟨hStj, hT1j, hFrj⟩, hmJ, hmJR, hmZj, hm1j⟩ => by
              let yf : Fin n := ⟨j, hj⟩
              have hBj_eq : mj (baseB n + j) = if yf ∈ B then 1 else 0 := hStj.B_ind yf
              have ein1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := mj) hcb_in.seq_left
                (by omega) (by omega) (by omega) (by omega)
                (by rw [hStj.rBB_eq]; omega) (by rw [hmJ]; omega) (by rw [hStj.rBB_eq, hmJ]; omega)
                (by rw [hStj.rBB_eq, hmJ, hBj_eq]; split_ifs <;> omega) (by rw [hStj.rBB_eq, hmJ]; unfold baseB; omega)
              rw [hStj.rBB_eq, hmJ, hBj_eq] at ein1
              let mj1 := Function.update (Function.update mj rT3 (baseB n + j)) rT2 (if yf ∈ B then 1 else 0)
              have hmj1B : MemB n mj1 := memB_update (memB_update hStj.memB (by omega)) (by split_ifs <;> omega)
              have hmj1_eq : ∀ a, a ≠ rT2 → a ≠ rT3 → mj1 a = mj a := fun a h1 h2 => by
                dsimp only [mj1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
              have hSt_j1 : StaticInv n R B mj1 := staticInv_frame hStj hmj1B
                (fun r hr => hmj1_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
                (fun a h1 _ => hmj1_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
              have hc_ifj := hcb_in.seq_right
              have hstep_iff : (∃ y : Fin n, y.val < j + 1 ∧ y ∉ B ∧ R vf y = true) ↔
                  (∃ y : Fin n, y.val < j ∧ y ∉ B ∧ R vf y = true) ∨ (yf ∉ B ∧ R vf yf = true) := by
                constructor
                · rintro ⟨y, hylt, hyB, hRvy⟩
                  by_cases hyj : y.val < j
                  · exact Or.inl ⟨y, hyj, hyB, hRvy⟩
                  · have : y = yf := Fin.ext (by dsimp [yf]; omega)
                    subst this; exact Or.inr ⟨hyB, hRvy⟩
                · rintro (⟨y, hylt, hyB, hRvy⟩ | ⟨hyB, hRvy⟩)
                  · exact ⟨y, by omega, hyB, hRvy⟩
                  · exact ⟨yf, by simp [yf], hyB, hRvy⟩
              by_cases hyfB : yf ∈ B
              · have hifj := Exec.ifZero_false (B := valBound n) (m := mj1) (m' := mj1) hc_ifj
                  (by omega) (by omega) (by simp [buildActiveInnerBody, Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len]; omega)
                  (by simp [mj1, hyfB]) (hmj1B _) (by rw [hmj1_eq rZ (by omega) (by omega), hmZj]) Exec.nop
                have hT1_same : mj1 rT1 = if ∃ y : Fin n, y.val < j + 1 ∧ y ∉ B ∧ R vf y = true then 1 else 0 := by
                  rw [hmj1_eq rT1 (by omega) (by omega), hT1j]
                  exact if_congr (by rw [hstep_iff]; simp [hyfB]) rfl rfl
                exact ⟨mj1, 2 + (1 + 0 + 1), by omega, ein1.seq hifj,
                  ⟨hSt_j1, hT1_same, fun a h1 h2 h3 h4 h5 => (hmj1_eq a h4 h5).trans (hFrj a h1 h2 h3 h4 h5)⟩,
                  by rw [hmj1_eq _ (by omega) (by omega), hmJ],
                  by rw [hmj1_eq _ (by omega) (by omega), hmJR],
                  hSt_j1.rZ_eq, hSt_j1.r1_eq⟩
              · have hmj1_T0 : mj1 rT0 = baseR n + v * n := by
                  rw [hmj1_eq rT0 (by omega) (by omega), hFrj rT0 (by omega) (by omega) (by omega) (by omega) (by omega)]
                  dsimp only [mc1]; rw [Function.update_of_ne (by omega), hmb1_eq rT0 (by omega) (by omega), hT0v]
                have hmj1_J : mj1 rJ = j := by rw [hmj1_eq rJ (by omega) (by omega), hmJ]
                have hR_eq : mj1 (baseR n + v * n + j) = if R vf yf = true then 1 else 0 := by
                  simpa [vf, yf] using hSt_j1.R_mat vf yf
                have ein2 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := mj1) hc_ifj.ifZero_then.seq_left
                  (by omega) (by omega) (by omega) (by omega)
                  (by rw [hmj1_T0]; omega) (by rw [hmj1_J]; omega) (by rw [hmj1_T0, hmj1_J]; omega)
                  (by rw [hmj1_T0, hmj1_J, hR_eq]; split_ifs <;> omega) (by rw [hmj1_T0, hmj1_J]; unfold baseR; omega)
                rw [hmj1_T0, hmj1_J, hR_eq] at ein2
                let mj2 := Function.update (Function.update mj1 rT3 (baseR n + v * n + j)) rT2 (if R vf yf = true then 1 else 0)
                have hmj2B : MemB n mj2 := memB_update (memB_update hmj1B (by omega)) (by split_ifs <;> omega)
                have hmj2_eq : ∀ a, a ≠ rT2 → a ≠ rT3 → mj2 a = mj1 a := fun a h1 h2 => by
                  dsimp only [mj2]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
                have hSt_j2 : StaticInv n R B mj2 := staticInv_frame hSt_j1 hmj2B
                  (fun r hr => hmj2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
                  (fun a h1 _ => hmj2_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
                have hc_ifR := hc_ifj.ifZero_then.seq_right
                by_cases hRvy : R vf yf = true
                · have ec_set := Exec.const (P := P_prog) (B := valBound n) (m := mj2) hc_ifR.ifZero_else (by omega) (by omega)
                  let mj3 := Function.update mj2 rT1 1
                  have hmj3B : MemB n mj3 := memB_update hmj2B (by omega)
                  have hifR := Exec.ifZero_false (B := valBound n) (m := mj2) (m' := mj3) hc_ifR
                    (by omega) (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                    (by simp [mj2, hRvy]) (hmj2B _) (by dsimp only [mj3]; rw [Function.update_of_ne (by omega), hSt_j2.rZ_eq]) ec_set
                  have hifj := Exec.ifZero_true (B := valBound n) (m := mj1) hc_ifj
                    (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                    (by simp [mj1, hyfB]) (ein2.seq hifR)
                  have hSt_j3 : StaticInv n R B mj3 := staticInv_frame hSt_j2 hmj3B
                    (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
                    (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
                  exact ⟨mj3, 2 + (1 + (2 + (1 + 1 + 1))), by omega, ein1.seq hifj,
                    ⟨hSt_j3,
                     by dsimp only [mj3]; rw [Function.update_self, if_pos (hstep_iff.mpr (Or.inr ⟨hyfB, hRvy⟩))],
                     fun a h1 h2 h3 h4 h5 => by dsimp only [mj3]; rw [Function.update_of_ne h3, hmj2_eq a h4 h5, hmj1_eq a h4 h5]; exact hFrj a h1 h2 h3 h4 h5⟩,
                    by dsimp only [mj3]; rw [Function.update_of_ne (by omega), hmj2_eq _ (by omega) (by omega), hmj1_J],
                    by dsimp only [mj3]; rw [Function.update_of_ne (by omega), hmj2_eq _ (by omega) (by omega), hmj1_eq _ (by omega) (by omega), hmJR],
                    hSt_j3.rZ_eq, hSt_j3.r1_eq⟩
                · have hifR := Exec.ifZero_true (B := valBound n) (m := mj2) hc_ifR
                    (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                    (by simp [mj2, hRvy]) Exec.nop
                  have hifj := Exec.ifZero_true (B := valBound n) (m := mj1) hc_ifj
                    (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                    (by simp [mj1, hyfB]) (ein2.seq hifR)
                  have hT1_same : mj2 rT1 = if ∃ y : Fin n, y.val < j + 1 ∧ y ∉ B ∧ R vf y = true then 1 else 0 := by
                    rw [hmj2_eq rT1 (by omega) (by omega), hmj1_eq rT1 (by omega) (by omega), hT1j]
                    exact if_congr (by rw [hstep_iff]; simp [hRvy]) rfl rfl
                  exact ⟨mj2, 2 + (1 + (2 + (1 + 0))), by omega, ein1.seq hifj,
                    ⟨hSt_j2, hT1_same, fun a h1 h2 h3 h4 h5 => (hmj2_eq a h4 h5).trans ((hmj1_eq a h4 h5).trans (hFrj a h1 h2 h3 h4 h5))⟩,
                    by rw [hmj2_eq _ (by omega) (by omega), hmj1_J],
                    by rw [hmj2_eq _ (by omega) (by omega), hmj1_eq _ (by omega) (by omega), hmJR],
                    hSt_j2.rZ_eq, hSt_j2.r1_eq⟩)
          rcases hfor_in (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_then.seq_right.seq_left) mc1
            ⟨⟨hSt_c1, by simp [mc1], fun _ _ _ _ _ _ => rfl⟩, hSt_c1.rN_eq, hSt_c1.rZ_eq, hSt_c1.r1_eq⟩ with
            ⟨mc2, t_in, ht_in, e_in, ⟨hSt_c2, hmc2_T1, hmc2Fr⟩, _, _, _, _⟩
          have hmc2_T1' : mc2 rT1 = if (∃ y : Fin n, y ∉ B ∧ R vf y = true) then 1 else 0 := by
            rw [hmc2_T1]
            refine if_congr ⟨?_, ?_⟩ rfl rfl
            · rintro ⟨y, _, h⟩; exact ⟨y, h⟩
            · rintro ⟨y, h⟩; exact ⟨y, y.isLt, h⟩
          -- b3. ifNz rZ rT1 (arrayStore rBaseAct rActLen rI rT2; inc r1 rActLen) .nop
          have hc_ifH := hc_then.seq_right.seq_right
          have hmc2_AL : mc2 rActLen = (activePrefix R B v).length := by
            rw [hmc2Fr rActLen (by omega) (by omega) (by omega) (by omega) (by omega)]
            dsimp only [mc1]; rw [Function.update_of_ne (by omega), hmb1_eq rActLen (by omega) (by omega), hALv]
          have hmc2_I : mc2 rI = v := by
            rw [hmc2Fr rI (by omega) (by omega) (by omega) (by omega) (by omega)]
            dsimp only [mc1]; rw [Function.update_of_ne (by omega), hmb1_eq rI (by omega) (by omega), hmI]
          have hAL_lt : (activePrefix R B v).length < n :=
            lt_of_le_of_lt (activePrefix_length_le R B v) hv
          by_cases hhas : ∃ y : Fin n, y ∉ B ∧ R vf y = true
          · have est := Exec.arrayStore (P := P_prog) (B := valBound n) (m := mc2) hc_ifH.ifZero_else.seq_left
              (by omega) (by omega) (by omega) (by omega) (by decide)
              (by rw [hSt_c2.rBA_eq]; omega) (by rw [hmc2_AL]; omega) (by rw [hmc2_I]; omega)
              (by rw [hSt_c2.rBA_eq, hmc2_AL]; omega)
            rw [hSt_c2.rBA_eq, hmc2_AL, hmc2_I] at est
            let mc3 := Function.update (Function.update mc2 rT2 (baseAct n + (activePrefix R B v).length))
              (baseAct n + (activePrefix R B v).length) v
            have hmc3B : MemB n mc3 := memB_update (memB_update hSt_c2.memB (by omega)) (by omega)
            have einc := Exec.add (P := P_prog) (B := valBound n) (m := mc3) hc_ifH.ifZero_else.seq_right
              (by omega) (by omega) (by omega)
              (by dsimp only [mc3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmc2_AL]; omega)
              (by dsimp only [mc3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt_c2.r1_eq]; omega)
            rw [show mc3 rActLen = (activePrefix R B v).length by dsimp only [mc3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmc2_AL],
                show mc3 r1 = 1 by dsimp only [mc3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt_c2.r1_eq]] at einc
            let mc4 := Function.update mc3 rActLen ((activePrefix R B v).length + 1)
            have hmc4B : MemB n mc4 := memB_update hmc3B (by omega)
            have hmc4_eq : ∀ a, a ≠ rActLen → a ≠ rT2 → a ≠ baseAct n + (activePrefix R B v).length → mc4 a = mc2 a :=
              fun a h1 h2 h3 => by dsimp only [mc4, mc3]; rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h2]
            have hifH := Exec.ifZero_false (B := valBound n) (m := mc2) (m' := mc4) hc_ifH
              (by omega) (by omega) (by simp [buildActiveInnerBody_len, forRange_len, Stmt.ifNz, Stmt.seqs, Stmt.len, arrayStore_len, Stmt.inc]; omega)
              (by rw [hmc2_T1', if_pos hhas]; omega) (hSt_c2.memB _)
              (by rw [hmc4_eq rZ (by omega) (by omega) (by omega), hSt_c2.rZ_eq]) (est.seq einc)
            have hifB := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mc4) hc_ifB
              (by omega) (by omega) (by simp [buildActiveInnerBody_len, forRange_len, Stmt.ifNz, Stmt.seqs, Stmt.len, arrayStore_len, Stmt.inc]; omega)
              (by simp [mb1, hvfB]) (hmb1B _)
              (by rw [hmc4_eq rZ (by omega) (by omega) (by omega), hSt_c2.rZ_eq])
              (ec1.seq (e_in.seq (by convert hifH using 1 <;> simp [Stmt.ifNz, buildActiveInnerBody_len, forRange_len, Stmt.seqs, Stmt.len, arrayLoad_len])))
            have hSt_c4 : StaticInv n R B mc4 := staticInv_frame hSt_c2 hmc4B
              (fun r hr => hmc4_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
              (fun a h1 h2 => hmc4_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by omega))
            have hsucc_eq : activePrefix R B (v + 1) = activePrefix R B v ++ [vf] := by
              rw [activePrefix_succ R B hv, if_pos ⟨hvfB, hhas⟩]
            refine ⟨mc4, 1 + (1 + (t_in + (1 + (2 + 1) + 1))) + 1, by omega,
              by convert hifB using 1 <;> simp [Stmt.ifNz, Stmt.len, arrayLoad_len],
              hSt_c4,
              by rw [hsucc_eq]; simp [mc4],
              fun i hi => by
                have hi' : i < (activePrefix R B v ++ [vf]).length := hsucc_eq ▸ hi
                have hget : (activePrefix R B (v + 1))[i] = (activePrefix R B v ++ [vf])[i] := by simp [hsucc_eq]
                rw [hget]
                simp only [List.length_append, List.length_singleton] at hi'
                by_cases hilt : i < (activePrefix R B v).length
                · rw [List.getElem_append_left hilt, hmc4_eq _ (by omega) (by omega) (by omega),
                      hmc2Fr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
                  dsimp only [mc1]; rw [Function.update_of_ne (by omega), hmb1_eq _ (by omega) (by omega)]
                  exact hArrv i hilt
                · have hieq : i = (activePrefix R B v).length := by omega
                  subst hieq
                  rw [List.getElem_append_right (le_refl _)]
                  dsimp only [mc4, mc3]
                  rw [Function.update_of_ne (by unfold baseAct; omega), Function.update_self]
                  simp [vf],
              fun a h1 h2 h3 h4 h5 h6 h7 => by
                rw [hmc4_eq a h1 h5 (by omega), hmc2Fr a h2 h3 h4 h5 h6]
                dsimp only [mc1]; rw [Function.update_of_ne h4]⟩
          · have hifH := Exec.ifZero_true (B := valBound n) (m := mc2) hc_ifH
              (by omega) (by simp [buildActiveInnerBody_len, forRange_len, Stmt.ifNz, Stmt.seqs, Stmt.len, arrayStore_len, Stmt.inc]; omega)
              (by rw [hmc2_T1', if_neg hhas]) Exec.nop
            have hifB := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mc2) hc_ifB
              (by omega) (by omega) (by simp [buildActiveInnerBody_len, forRange_len, Stmt.ifNz, Stmt.seqs, Stmt.len, arrayStore_len, Stmt.inc]; omega)
              (by simp [mb1, hvfB]) (hmb1B _) hSt_c2.rZ_eq
              (ec1.seq (e_in.seq (by convert hifH using 1 <;> simp [Stmt.ifNz, buildActiveInnerBody_len, forRange_len, Stmt.seqs, Stmt.len, arrayLoad_len])))
            have hsucc_eq : activePrefix R B (v + 1) = activePrefix R B v := by
              rw [activePrefix_succ R B hv, if_neg (fun h => hhas h.2), List.append_nil]
            refine ⟨mc2, 1 + (1 + (t_in + (1 + 0))) + 1, by omega,
              by convert hifB using 1 <;> simp [Stmt.ifNz, Stmt.len, arrayLoad_len, hSt_c2.r1_eq],
              hSt_c2,
              by rw [hsucc_eq]; exact hmc2_AL,
              fun i hi => by
                have hi' : i < (activePrefix R B v).length := hsucc_eq ▸ hi
                have hget : (activePrefix R B (v + 1))[i] = (activePrefix R B v)[i] := by simp [hsucc_eq]
                rw [hget, hmc2Fr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
                dsimp only [mc1]; rw [Function.update_of_ne (by omega), hmb1_eq _ (by omega) (by omega)]
                exact hArrv i hi',
              fun a h1 h2 h3 h4 h5 h6 h7 => by
                rw [hmc2Fr a h2 h3 h4 h5 h6]; dsimp only [mc1]; rw [Function.update_of_ne h4]⟩
        · have hifB := Exec.ifZero_true (B := valBound n) (m := mb1) hc_ifB
            (by omega) (by simp [buildActiveInnerBody_len, forRange_len, Stmt.ifNz, Stmt.seqs, Stmt.len, arrayStore_len, Stmt.inc]; omega)
            (by simp [mb1, hvfB]) Exec.nop
          have hsucc_eq : activePrefix R B (v + 1) = activePrefix R B v := by
            rw [activePrefix_succ R B hv, if_neg (fun h => hvfB h.1), List.append_nil]
          refine ⟨mb1, 1 + 0, by omega,
            by convert hifB using 1 <;> simp [Stmt.ifNz, Stmt.len, arrayLoad_len],
            hSt_b1,
            by rw [hsucc_eq, hmb1_eq _ (by omega) (by omega), hALv],
            fun i hi => by
              have hi' : i < (activePrefix R B v).length := hsucc_eq ▸ hi
              have hget : (activePrefix R B (v + 1))[i] = (activePrefix R B v)[i] := by simp [hsucc_eq]
              rw [hget, hmb1_eq _ (by omega) (by omega)]; exact hArrv i hi',
            fun _ _ _ _ _ _ _ _ => rfl⟩
      rcases hbrB with ⟨mb2, t_b, ht_b, e_b, hSt_b2, hAL_b2, hArr_b2, hFr_b2⟩
      -- c. add rT0 rT0 rN
      have hmb2_T0 : mb2 rT0 = baseR n + v * n := by
        rw [hFr_b2 rT0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)),
            hmb1_eq rT0 (by omega) (by omega), hT0v]
      have eb3 := Exec.add (P := P_prog) (B := valBound n) (m := mb2) hcb.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hmb2_T0]; omega) (by rw [hSt_b2.rN_eq]; exact hn_vb)
      rw [hmb2_T0, hSt_b2.rN_eq] at eb3
      let mb3 := Function.update mb2 rT0 (baseR n + v * n + n)
      have hmb3B : MemB n mb3 := memB_update hSt_b2.memB (by omega)
      have hSt_b3 : StaticInv n R B mb3 := staticInv_frame hSt_b2 hmb3B
        (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
        (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
      have e_body := eb1.seq (e_b.seq (by convert eb3 using 1; simp [buildActiveInnerBody_len, forRange_len, Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len, arrayStore_len, Stmt.inc]))
      refine ⟨mb3, 2 + (t_b + 1), by omega,
        by convert e_body using 1 <;> simp [buildActiveOuterBody, buildActiveInnerBody_len, forRange_len, Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len, arrayStore_len, Stmt.inc, hm1],
        ⟨hSt_b3,
         by dsimp only [mb3]; rw [Function.update_self]; have : (v + 1) * n = v * n + n := by ring
            omega,
         by dsimp only [mb3]; rw [Function.update_of_ne (by omega), hAL_b2],
         fun i hi => by dsimp only [mb3]; rw [Function.update_of_ne (by omega)]; exact hArr_b2 i hi,
         fun a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
           dsimp only [mb3]; rw [Function.update_of_ne h6, hFr_b2 a h1 h4 h5 h7 h8 h9 h10, hmb1_eq a h7 h8]
           exact hFrv a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩,
        by dsimp only [mb3]; rw [Function.update_of_ne (by omega), hFr_b2 rI (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), hmb1_eq rI (by omega) (by omega), hmI],
        by dsimp only [mb3]; rw [Function.update_of_ne (by omega), hFr_b2 rIRem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega)), hmb1_eq rIRem (by omega) (by omega), hmIR],
        hSt_b3.rZ_eq, hSt_b3.r1_eq⟩)
  rcases hfor_outer (by simpa [Stmt.seqs, Stmt.len, mov_len, Nat.add_assoc] using hc.seq_right.seq_right) m2
    ⟨⟨hSt2, by simp [m2], by dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_self]; rfl,
      fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun a h1 _ _ _ _ h6 _ _ _ _ => (hm2_eq a h1 h6).trans (hm0 a)⟩,
     hSt2.rN_eq, hSt2.rZ_eq, hSt2.r1_eq⟩ with
    ⟨m3, t_out, ht_out, e_out, ⟨hSt3, _, hAL3, hArr3, hFr3⟩, _, _, _, _⟩
  rw [activePrefix_full] at hAL3 hArr3
  have ht_all : 1 + (1 + t_out) ≤ 15 * n * n + 28 * n + 10 := by
    have : n * (15 * n + 20 + 4) = 15 * n * n + 24 * n := by ring
    omega
  exact ⟨m3, 1 + (1 + t_out), ht_all,
    by convert e1.seq (e2.seq (by convert e_out using 1; simp [Stmt.len, mov_len])) using 1; simp [buildActiveListStmt, Stmt.seqs, Stmt.len, mov_len],
    hSt3, hAL3, hArr3, hFr3⟩

/-! ## Section 4: `hoare_dfsLoop` and `hoare_dfsRun` -/

private def dfsTryBranchStmt : Stmt :=
  .seqs [
    .arrayLoad rT3 rBaseAct rDfsDepth rT4,
    .arrayLoad rT4 rBaseB rT1 rT5,
    .ifZero rZ rT4
      (.seqs [
        stmtMul rT4 rT3 rN rI rIRem,
        .add rT4 rT4 rBaseR,
        .arrayLoad rT5 rT4 rT1 rT6,
        .ifNz rZ rT5
          (.seqs [
            .arrayStore rBaseG rT3 rT1 rT6,
            progBuildAugAndClose,
            .ifNz rZ rT0
              (.seqs [
                .inc r1 rDfsDepth,
                .arrayStore rBaseCh rDfsDepth rZ rT6
              ])
              (.seqs [
                .arrayLoad rT3 rBaseAct rDfsDepth rT6,
                .arrayStore rBaseG rT3 rN rT6,
                .arrayLoad rT1 rBaseCh rDfsDepth rT6,
                .inc r1 rT1,
                .arrayStore rBaseCh rDfsDepth rT1 rT6
              ])
          ])
          (.seqs [
            .inc r1 rT1,
            .arrayStore rBaseCh rDfsDepth rT1 rT6
          ])
      ])
      (.seqs [
        .inc r1 rT1,
        .arrayStore rBaseCh rDfsDepth rT1 rT5
      ])
  ]

private lemma dfsTryBranchStmt_len : dfsTryBranchStmt.len = 145 := by decide

private def dfsLoopBodyStmt : Stmt :=
  .seqs [
    .sub rT0 rActLen rDfsDepth,
    .ifZero rZ rT0
      (.seqs [
        progBuildAugAndClose,
        progDPRun,
        stmtBacktrack
      ])
      (.seqs [
        .arrayLoad rT1 rBaseCh rDfsDepth rT2,
        .sub rT2 rN rT1,
        .ifZero rZ rT2
          stmtBacktrack
          dfsTryBranchStmt
      ])
  ]

private def dfsRunGroupedStmt : Stmt :=
  buildActiveListStmt.seq
    ((Stmt.forRange rZ r1 rI rIRem rN (.arrayStore rBaseG rI rN rT0)).seq
      ((Stmt.store rBaseCh rZ).seq
        ((Stmt.const rDfsDepth 0).seq
          ((Stmt.const rDfsActive 1).seq
            ((Stmt.const rAns 0).seq
              (Stmt.whileNz rZ rDfsActive dfsLoopBodyStmt))))))

private lemma progBuildAugAndClose_len_dfs : progBuildAugAndClose.len = 104 := by decide
private lemma progDPRun_len_dfs : progDPRun.len = 415 := by decide
private lemma dfsLoopBodyStmt_len : dfsLoopBodyStmt.len = 698 := by decide
private lemma progDFSRun_len_eq : progDFSRun.len = dfsRunGroupedStmt.len := by decide
private lemma progDFSRun_compile_eq (base : ℕ) :
    progDFSRun.compile base = dfsRunGroupedStmt.compile base := by
  simp only [progDFSRun, dfsRunGroupedStmt, buildActiveListStmt, buildActiveOuterBody,
    buildActiveInnerBody, dfsLoopBodyStmt, dfsTryBranchStmt, Stmt.forRange, Stmt.whileNz, Stmt.ifNz,
    Stmt.mov, Stmt.inc, Stmt.dec, Stmt.arrayLoad, Stmt.arrayStore, Stmt.seqs,
    Stmt.compile, Stmt.len, List.append_assoc, Nat.add_assoc]

private noncomputable def dpEval {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) : ℕ :=
  if hg : Compatible P B g then dpPaths P B g hg n (dpTerminal B) else 0

private noncomputable def dpCost {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) : ℕ :=
  if hg : Compatible P B g then
    (n + 1) * ((dpStates P B g hg).card * (56 * n * n * n + 330 * n * n + 420 * n + 340) + 10 * n + 40) +
      16 * n * n + 70 * n + 60
  else 0

private lemma extensionCount_le_valBound {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) : extensionCount P ≤ valBound n := by
  rw [← deadline_dp_count n P B hB]
  have h1 := deadlineCount_le_pow P B
  have h2 : (n + 1) ^ (3 * n) ≤ (n + 2) ^ (3 * n) := Nat.pow_le_pow_left (by omega) _
  have h3 : (n + 2) ^ (3 * n) ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (n + 2) ^ (3 * n + 8) ≤ valBound n := by unfold valBound; omega
  exact le_trans h1 (le_trans h2 (le_trans h3 h4))

private lemma gPrefix_compatible_of_full {n : ℕ} {P : PartialOrder (Fin n)}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v)
    {ch : ℕ → ℕ}
    (hch_lt : ∀ i < (activeList R B).length, ch i < n)
    (hch_ok : ∀ (i : ℕ) (hi : i < (activeList R B).length),
      (⟨ch i, hch_lt i hi⟩ : Fin n) ∉ B ∧ R (activeList R B)[i] ⟨ch i, hch_lt i hi⟩ = true)
    (hacyc : AugAcyclic P B (gPrefix (activeList R B) ch (activeList R B).length)) :
    Compatible P B (gPrefix (activeList R B) ch (activeList R B).length) := by
  have hnd := activeList_nodup R B
  have hval : ∀ (k : ℕ) (hk : k ≤ (activeList R B).length) (i : ℕ) (hi : i < k),
      gPrefix (activeList R B) ch k ((activeList R B)[i]'(by omega)) =
        some ⟨ch i, hch_lt i (by omega)⟩ := by
    intro k
    induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi
      rw [gPrefix_succ (activeList R B) ch (by omega) (hch_lt k (by omega))]
      by_cases hik : i = k
      · subst hik; simp
      · have hne : ((activeList R B)[i]'(by omega)) ≠ ((activeList R B)[k]'(by omega)) := fun heq =>
          hik ((List.Nodup.getElem_inj_iff hnd).mp heq)
        rw [Function.update_of_ne hne]
        exact ih (by omega) i (by omega)
  refine ⟨fun v => ?_, hacyc⟩
  constructor
  · intro hv
    have hv_act : v ∈ active P B := Finset.mem_filter.mpr ⟨hv.1, hv.2⟩
    have hv_mem : v ∈ activeList R B := (mem_activeList_iff hR B v).mpr hv_act
    rcases List.mem_iff_getElem.mp hv_mem with ⟨i, hi, rfl⟩
    refine ⟨⟨ch i, hch_lt i hi⟩, ?_, hval _ le_rfl i hi⟩
    have hok := hch_ok i hi
    simp only [successors, core, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨hok.1, (hR _ _).mp hok.2⟩
  · intro hv
    apply gPrefix_none_of_not_mem
    intro i hi heq
    have hmem : v ∈ activeList R B := by
      rw [← heq]; exact List.getElem_mem (by omega)
    have hact : v ∈ active P B := (mem_activeList_iff hR B v).mp hmem
    rcases hv with hv | hv
    · exact hv (Finset.mem_filter.mp hact).1
    · exact hv (Finset.mem_filter.mp hact).2

/-- Invariant of the iterative DFS stack at entry to `dfsLoopBodyStmt`. -/
private structure DFSInv {n : ℕ} (P : PartialOrder (Fin n)) (R : Fin n → Fin n → Bool)
    (B : Finset (Fin n)) (m : ℕ → ℕ) (d : ℕ) (ch : ℕ → ℕ) : Prop where
  st : StaticInv n R B m
  d_le : d ≤ (activeList R B).length
  rD_eq : m rDfsDepth = d
  rA_eq : m rDfsActive = 1
  rAL_eq : m rActLen = (activeList R B).length
  act_arr : ∀ i (hi : i < (activeList R B).length), m (baseAct n + i) = (activeList R B)[i].val
  ch_lt : ∀ i < d, ch i < n
  ch_d_le : ch d ≤ n
  ch_arr : ∀ i ≤ d, m (baseCh n + i) = ch i
  pat : PatEnc (gPrefix (activeList R B) ch d) m
  ch_ok : ∀ (i : ℕ) (hi : i < d),
    (⟨ch i, ch_lt i hi⟩ : Fin n) ∉ B ∧
      R ((activeList R B)[i]'(lt_of_lt_of_le hi d_le)) ⟨ch i, ch_lt i hi⟩ = true
  acyc : AugAcyclic P B (gPrefix (activeList R B) ch d)
  ans_eq : m rAns + stackRemSum R B (dpEval P B) (activeList R B) d ch = extensionCount P

private lemma stackRemIter_pos {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) (d : ℕ) (ch : ℕ → ℕ) (hcd : ch d ≤ n) :
    0 < stackRemIter R B act d ch := by
  unfold stackRemIter dfsIterRemFrom
  cases act.drop d with
  | nil => simp
  | cons v vs => dsimp only; omega

private lemma stackRemSum_backtrack_succ {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n)) {d : ℕ} {ch : ℕ → ℕ}
    (h0 : dfsRemFrom R B eval act (gPrefix act ch (d + 1)) (d + 1) (ch (d + 1)) = 0) :
    stackRemSum R B eval act d (Function.update ch d (ch d + 1)) =
      stackRemSum R B eval act (d + 1) ch := by
  unfold stackRemSum
  rw [Finset.sum_range_succ, h0, zero_add]
  have hpref : ∀ i ≤ d, gPrefix act (Function.update ch d (ch d + 1)) i = gPrefix act ch i :=
    fun i hi => gPrefix_congr act fun j hj => Function.update_of_ne (by omega) _ _
  rw [hpref d le_rfl, Function.update_self]
  have hsum : ∑ i ∈ Finset.range d,
      dfsRemFrom R B eval act (gPrefix act (Function.update ch d (ch d + 1)) i) i
        (Function.update ch d (ch d + 1) i + 1) =
      ∑ i ∈ Finset.range d, dfsRemFrom R B eval act (gPrefix act ch i) i (ch i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    rw [hpref i (by omega), Function.update_of_ne (by omega)]
  rw [hsum]; omega

private lemma stackRemIter_backtrack_succ {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) {d : ℕ} {ch : ℕ → ℕ}
    (h1 : dfsIterRemFrom R B act (gPrefix act ch (d + 1)) (d + 1) (ch (d + 1)) = 1) :
    stackRemIter R B act d (Function.update ch d (ch d + 1)) + 1 =
      stackRemIter R B act (d + 1) ch := by
  unfold stackRemIter
  rw [Finset.sum_range_succ, h1]
  have hpref : ∀ i ≤ d, gPrefix act (Function.update ch d (ch d + 1)) i = gPrefix act ch i :=
    fun i hi => gPrefix_congr act fun j hj => Function.update_of_ne (by omega) _ _
  rw [hpref d le_rfl, Function.update_self]
  have hsum : ∑ i ∈ Finset.range d,
      dfsIterRemFrom R B act (gPrefix act (Function.update ch d (ch d + 1)) i) i
        (Function.update ch d (ch d + 1) i + 1) =
      ∑ i ∈ Finset.range d, dfsIterRemFrom R B act (gPrefix act ch i) i (ch i + 1) := by
    apply Finset.sum_congr rfl; intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    rw [hpref i (by omega), Function.update_of_ne (by omega)]
  rw [hsum]; omega

private lemma stackRemSum_leaf_backtrack_succ {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n)) {d : ℕ} {ch : ℕ → ℕ}
    (hd : d + 1 = act.length) :
    stackRemSum R B eval act d (Function.update ch d (ch d + 1)) + eval (gPrefix act ch (d + 1)) =
      stackRemSum R B eval act (d + 1) ch := by
  unfold stackRemSum
  rw [hd, dfsRemFrom_leaf, ← hd, Finset.sum_range_succ]
  have hpref : ∀ i ≤ d, gPrefix act (Function.update ch d (ch d + 1)) i = gPrefix act ch i :=
    fun i hi => gPrefix_congr act fun j hj => Function.update_of_ne (by omega) _ _
  rw [hpref d le_rfl, Function.update_self]
  have hsum : ∑ i ∈ Finset.range d,
      dfsRemFrom R B eval act (gPrefix act (Function.update ch d (ch d + 1)) i) i
        (Function.update ch d (ch d + 1) i + 1) =
      ∑ i ∈ Finset.range d, dfsRemFrom R B eval act (gPrefix act ch i) i (ch i + 1) := by
    apply Finset.sum_congr rfl; intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    rw [hpref i (by omega), Function.update_of_ne (by omega)]
  rw [hsum]; omega

private lemma stackRemSum_advance_skip {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n)) {d : ℕ} {ch : ℕ → ℕ}
    (hd : d < act.length) (hy : ch d < n)
    (hfail : ¬((⟨ch d, hy⟩ : Fin n) ∉ B ∧ R act[d] ⟨ch d, hy⟩ = true ∧
      ∀ x, boolClosure (augAdj R B (Function.update (gPrefix act ch d) act[d] (some ⟨ch d, hy⟩))) x x = false)) :
    stackRemSum R B eval act d (Function.update ch d (ch d + 1)) =
      stackRemSum R B eval act d ch := by
  unfold stackRemSum
  have hpref : ∀ i ≤ d, gPrefix act (Function.update ch d (ch d + 1)) i = gPrefix act ch i :=
    fun i hi => gPrefix_congr act fun j hj => Function.update_of_ne (by omega) _ _
  rw [hpref d le_rfl, Function.update_self]
  have hstep := dfsRemFrom_step R B eval act (gPrefix act ch d) hd hy
  rw [if_neg hfail, zero_add] at hstep
  rw [hstep]
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  have hilt : i < d := Finset.mem_range.mp hi
  rw [hpref i (by omega), Function.update_of_ne (by omega)]

private lemma stackRemIter_advance_skip {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) {d : ℕ} {ch : ℕ → ℕ}
    (hd : d < act.length) (hy : ch d < n)
    (hfail : ¬((⟨ch d, hy⟩ : Fin n) ∉ B ∧ R act[d] ⟨ch d, hy⟩ = true ∧
      ∀ x, boolClosure (augAdj R B (Function.update (gPrefix act ch d) act[d] (some ⟨ch d, hy⟩))) x x = false)) :
    stackRemIter R B act d (Function.update ch d (ch d + 1)) + 1 =
      stackRemIter R B act d ch := by
  unfold stackRemIter
  have hpref : ∀ i ≤ d, gPrefix act (Function.update ch d (ch d + 1)) i = gPrefix act ch i :=
    fun i hi => gPrefix_congr act fun j hj => Function.update_of_ne (by omega) _ _
  rw [hpref d le_rfl, Function.update_self]
  have hstep := dfsIterRemFrom_step R B act (gPrefix act ch d) hd hy
  rw [if_neg hfail, Nat.add_zero] at hstep
  rw [hstep]
  have hsum : ∑ i ∈ Finset.range d,
      dfsIterRemFrom R B act (gPrefix act (Function.update ch d (ch d + 1)) i) i
        (Function.update ch d (ch d + 1) i + 1) =
      ∑ i ∈ Finset.range d, dfsIterRemFrom R B act (gPrefix act ch i) i (ch i + 1) := by
    apply Finset.sum_congr rfl; intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    rw [hpref i (by omega), Function.update_of_ne (by omega)]
  rw [hsum]; omega

private lemma stackRemSum_descend {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (eval : (Fin n → Option (Fin n)) → ℕ) (act : List (Fin n)) {d : ℕ} {ch : ℕ → ℕ}
    (hd : d < act.length) (hy : ch d < n)
    (hok : (⟨ch d, hy⟩ : Fin n) ∉ B ∧ R act[d] ⟨ch d, hy⟩ = true ∧
      ∀ x, boolClosure (augAdj R B (Function.update (gPrefix act ch d) act[d] (some ⟨ch d, hy⟩))) x x = false) :
    stackRemSum R B eval act (d + 1) (Function.update ch (d + 1) 0) =
      stackRemSum R B eval act d ch := by
  unfold stackRemSum
  let ch' := Function.update ch (d + 1) 0
  have hpref : ∀ i ≤ d + 1, gPrefix act ch' i = gPrefix act ch i :=
    fun i hi => gPrefix_congr act fun j hj => Function.update_of_ne (by omega) _ _
  rw [Finset.sum_range_succ, hpref (d + 1) le_rfl, hpref d (by omega)]
  have hch'd1 : ch' (d + 1) = 0 := Function.update_self _ _ _
  have hch'd : ch' d = ch d := Function.update_of_ne (by omega) _ _
  change dfsRemFrom R B eval act (gPrefix act ch (d + 1)) (d + 1) (ch' (d + 1)) +
    (∑ i ∈ Finset.range d, dfsRemFrom R B eval act (gPrefix act ch' i) i (ch' i + 1) +
      dfsRemFrom R B eval act (gPrefix act ch d) d (ch' d + 1)) = _
  rw [hch'd1, hch'd, dfsRemFrom_zero, gPrefix_succ act ch hd hy]
  have hstep := dfsRemFrom_step R B eval act (gPrefix act ch d) hd hy
  rw [if_pos hok] at hstep
  have hsum : ∑ i ∈ Finset.range d, dfsRemFrom R B eval act (gPrefix act ch' i) i (ch' i + 1) =
      ∑ i ∈ Finset.range d, dfsRemFrom R B eval act (gPrefix act ch i) i (ch i + 1) := by
    apply Finset.sum_congr rfl; intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    rw [hpref i (by omega), show ch' i = ch i from Function.update_of_ne (by omega) _ _]
  rw [hsum, hstep]; omega

private lemma stackRemIter_descend {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (act : List (Fin n)) {d : ℕ} {ch : ℕ → ℕ}
    (hd : d < act.length) (hy : ch d < n)
    (hok : (⟨ch d, hy⟩ : Fin n) ∉ B ∧ R act[d] ⟨ch d, hy⟩ = true ∧
      ∀ x, boolClosure (augAdj R B (Function.update (gPrefix act ch d) act[d] (some ⟨ch d, hy⟩))) x x = false) :
    stackRemIter R B act (d + 1) (Function.update ch (d + 1) 0) + 1 =
      stackRemIter R B act d ch := by
  unfold stackRemIter
  let ch' := Function.update ch (d + 1) 0
  have hpref : ∀ i ≤ d + 1, gPrefix act ch' i = gPrefix act ch i :=
    fun i hi => gPrefix_congr act fun j hj => Function.update_of_ne (by omega) _ _
  rw [Finset.sum_range_succ, hpref (d + 1) le_rfl, hpref d (by omega)]
  have hch'd1 : ch' (d + 1) = 0 := Function.update_self _ _ _
  have hch'd : ch' d = ch d := Function.update_of_ne (by omega) _ _
  change dfsIterRemFrom R B act (gPrefix act ch (d + 1)) (d + 1) (ch' (d + 1)) +
    (∑ i ∈ Finset.range d, dfsIterRemFrom R B act (gPrefix act ch' i) i (ch' i + 1) +
      dfsIterRemFrom R B act (gPrefix act ch d) d (ch' d + 1)) + 1 = _
  rw [hch'd1, hch'd, dfsIterRemFrom_zero, gPrefix_succ act ch hd hy]
  have hstep := dfsIterRemFrom_step R B act (gPrefix act ch d) hd hy
  rw [if_pos hok] at hstep
  have hsum : ∑ i ∈ Finset.range d, dfsIterRemFrom R B act (gPrefix act ch' i) i (ch' i + 1) =
      ∑ i ∈ Finset.range d, dfsIterRemFrom R B act (gPrefix act ch i) i (ch i + 1) := by
    apply Finset.sum_congr rfl; intro i hi
    have hilt : i < d := Finset.mem_range.mp hi
    rw [hpref i (by omega), show ch' i = ch i from Function.update_of_ne (by omega) _ _]
  rw [hsum, hstep]; omega

private def nonLeafCap (n : ℕ) : ℕ :=
  16 * n * n * n + 70 * n * n + 70 * n + 85

/-- Leaf branch of `dfsLoopBodyStmt` (`d = (activeList R B).length`):
    runs `progBuildAugAndClose`, `progDPRun`, and `stmtBacktrack`. -/
private lemma dfsLoop_leaf {P_prog : List Instr} {base n d : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (hB : Antichain P B)
    (hbl : base + 600 ≤ valBound n)
    {m : ℕ → ℕ} {ch : ℕ → ℕ} (hI : DFSInv P R B m d ch) (hd : d = (activeList R B).length)
    (hc : Contains P_prog base (.seqs [progBuildAugAndClose, progDPRun, stmtBacktrack])) :
    ∃ m' t,
      t ≤ nonLeafCap n - 10 + dpCost P B (gPrefix (activeList R B) ch d) ∧
      Exec P_prog base (Stmt.seqs [progBuildAugAndClose, progDPRun, stmtBacktrack]).len (valBound n) m m' t ∧
      m' rZ = 0 ∧
      ((m' rDfsActive = 0 ∧ m' rAns = extensionCount P ∧
        stackRemIter R B (activeList R B) d ch = 1) ∨
       (∃ d' ch', DFSInv P R B m' d' ch' ∧
        stackRemIter R B (activeList R B) d' ch' + 1 = stackRemIter R B (activeList R B) d ch ∧
        stackRemSum R B (dpCost P B) (activeList R B) d' ch' + dpCost P B (gPrefix (activeList R B) ch d) =
          stackRemSum R B (dpCost P B) (activeList R B) d ch)) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrAns : rAns = 7 := rfl; have hrAL : rActLen = 11 := rfl; have hrH : rHeap = 17 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl; have hr2N : r2N = 54 := rfl
  have hrAns : rAns = 7 := rfl; have hrAL : rActLen = 11 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hact_le : (activeList R B).length ≤ n := activeList_length_le R B
  let g := gPrefix (activeList R B) ch d
  have hcomp : Compatible P B g := by
    subst hd
    exact gPrefix_compatible_of_full hR hI.ch_lt hI.ch_ok hI.acyc
  have hdp_eval : dpEval P B g = dpPaths P B g hcomp n (dpTerminal B) := by
    simp [dpEval, hcomp]
  have hdp_cost : dpCost P B g =
      (n + 1) * ((dpStates P B g hcomp).card * (56 * n * n * n + 330 * n * n + 420 * n + 340) + 10 * n + 40) +
        16 * n * n + 70 * n + 60 := by
    simp [dpCost, hcomp]
  -- 1. progBuildAugAndClose
  have hg_B : ∀ v, v ∉ B → g v = none := fun v hv => (hcomp.1 v).2 (Or.inl hv)
  have haug := hoare_buildAugAndClose (P := P_prog) (base := base) (n := n) (R := R) (B := B)
    (g := g) (m0 := m) hg_B (by omega)
  rcases haug hc.seq_left m ⟨hI.st, hI.pat, fun _ => rfl⟩ with
    ⟨m1, t_aug, ht_aug, e_aug, hSt1, hPat1, hQ1, _, hm1Fr⟩
  -- 2. progDPRun
  have hans_cap : m1 rAns + dpPaths P B g hcomp n (dpTerminal B) ≤ valBound n := by
    rw [hm1Fr rAns (Or.inl (by omega))]
    have hrem : dpPaths P B g hcomp n (dpTerminal B) ≤ stackRemSum R B (dpEval P B) (activeList R B) d ch := by
      unfold stackRemSum
      rw [hd, dfsRemFrom_leaf, ← hd, hdp_eval]
      omega
    have hext := extensionCount_le_valBound P B hB
    have hI_ans := hI.ans_eq
    omega
  have hdp := hoare_dpRun (P_prog := P_prog) (base := base + 104) (n := n)
    (P := P) (R := R) (B := B) (g := g) (hg := hcomp) (m0 := m1) hR (by omega) hans_cap
  rcases hdp (by simpa [progBuildAugAndClose_len_dfs, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_left) m1
    ⟨hSt1, hPat1, hQ1, fun _ => rfl⟩ with
    ⟨m2, t_dp, ht_dp, e_dp, hSt2, hPat2, _, hm2Ans, hfr2⟩
  have hm2_lo : ∀ r, r ≤ 19 → r ≠ rAns → r ≠ rHeap → m2 r = m r := fun r hle ha hh => by
    rw [hfr2.reg_low r hle ha hh, hm1Fr r (Or.inl (by omega))]
  have hm2_act : ∀ i (hi : i < (activeList R B).length), m2 (baseAct n + i) = (activeList R B)[i].val := fun i hi => by
    have h1 : 64 ≤ baseAct n + i := by unfold baseAct; omega
    have h2 : baseAct n + i < baseQ n := by unfold baseAct baseQ; omega
    have h3 : baseAct n + i < baseKey n := by unfold baseAct baseKey; have : 2 * n * n = n * n + n * n := (by ring); omega
    rw [hfr2.mem_low _ h1 h3, hm1Fr _ (Or.inr (Or.inl ⟨by omega, h2⟩))]; exact hI.act_arr i hi
  have hm2_ch : ∀ i ≤ d, m2 (baseCh n + i) = ch i := fun i hi => by
    have h1 : 64 ≤ baseCh n + i := by unfold baseCh; omega
    have h2 : baseCh n + i < baseQ n := by unfold baseCh baseQ; omega
    have h3 : baseCh n + i < baseKey n := by unfold baseCh baseKey; have : 2 * n * n = n * n + n * n := (by ring); omega
    rw [hfr2.mem_low _ h1 h3, hm1Fr _ (Or.inr (Or.inl ⟨by omega, h2⟩))]; exact hI.ch_arr i hi
  have hm2_ans : m2 rAns = m rAns + dpPaths P B g hcomp n (dpTerminal B) := by
    rw [hm2Ans, hm1Fr rAns (Or.inl (by omega))]
  -- 3. stmtBacktrack
  cases d with
  | zero =>
    have hbt := hoare_backtrack_zero (P_prog := P_prog) (base := base + 104 + 415) (n := n)
      (R := R) (B := B) (m0 := m2) (by omega)
    rcases hbt (by simpa [progBuildAugAndClose_len_dfs, progDPRun_len_dfs, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right) m2
      ⟨hSt2, by rw [hm2_lo rDfsDepth (by omega) (by omega) (by omega), hI.rD_eq], fun _ => rfl⟩ with
      ⟨m3, t_bt, ht_bt, e_bt, hSt3, hm3A, hm3Fr⟩
    have hm3Ans : m3 rAns = extensionCount P := by
      rw [hm3Fr rAns (by omega), hm2_ans]
      have hrem : stackRemSum R B (dpEval P B) (activeList R B) 0 ch = dpPaths P B g hcomp n (dpTerminal B) := by
        unfold stackRemSum
        simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        rw [hd, dfsRemFrom_leaf, ← hd, hdp_eval]
      have := hI.ans_eq; rw [hrem] at this; omega
    have hiter1 : stackRemIter R B (activeList R B) 0 ch = 1 := by
      unfold stackRemIter
      simp only [Finset.range_zero, Finset.sum_empty, add_zero]
      rw [hd, dfsIterRemFrom_leaf]
    refine ⟨m3, t_aug + (t_dp + t_bt), ?_,
      by convert e_aug.seq (e_dp.seq (by convert e_bt using 1; simp [progDPRun_len_dfs])) using 1
         simp [Stmt.seqs, Stmt.len, progBuildAugAndClose_len_dfs, progDPRun_len_dfs],
      hSt3.rZ_eq, Or.inl ⟨hm3A, hm3Ans, hiter1⟩⟩
    rw [hdp_cost]; unfold nonLeafCap; omega
  | succ d' =>
    have hd'_lt : d' < (activeList R B).length := by omega
    have hcd'_lt : ch d' < n := hI.ch_lt d' (by omega)
    have hbt := hoare_backtrack_succ (P_prog := P_prog) (base := base + 104 + 415) (n := n)
      (d := d') (c := ch d') (R := R) (B := B) (act := activeList R B) (m0 := m2)
      (by omega) hact_le hd'_lt hcd'_lt
    rcases hbt (by simpa [progBuildAugAndClose_len_dfs, progDPRun_len_dfs, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right) m2
      ⟨hSt2, by rw [hm2_lo rDfsDepth (by omega) (by omega) (by omega), hI.rD_eq],
       hm2_act d' hd'_lt, hm2_ch d' (by omega), fun _ => rfl⟩ with
      ⟨m3, t_bt, ht_bt, e_bt, hSt3, hm3D, hm3G, hm3Ch, hm3Fr⟩
    let ch' := Function.update ch d' (ch d' + 1)
    have hpref_d' : gPrefix (activeList R B) ch' d' = gPrefix (activeList R B) ch d' :=
      gPrefix_congr _ fun i hi => Function.update_of_ne (by omega) _ _
    have hpat3 : PatEnc (gPrefix (activeList R B) ch' d') m3 := by
      intro u
      rw [hpref_d', ← gPrefix_undo (activeList_nodup R B) ch hd'_lt hcd'_lt]
      by_cases hu : u = (activeList R B)[d']
      · subst hu; simp [hm3G]
      · rw [Function.update_of_ne hu,
            hm3Fr _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega)
              (by intro h; apply hu; exact Fin.ext (by omega))
              (by unfold baseG baseCh; have := u.isLt; omega)]
        exact hPat2 u
    have hacyc3 : AugAcyclic P B (gPrefix (activeList R B) ch' d') := by
      rw [hpref_d']
      intro x hcyc
      apply hI.acyc x
      have hsub : ∀ a b, augmented P B (gPrefix (activeList R B) ch d') a b →
          augmented P B (gPrefix (activeList R B) ch (d' + 1)) a b := by
        intro a b hab
        rcases hab with hlt | ⟨v, hvB, hgv, hbv, hne⟩
        · exact Or.inl hlt
        · refine Or.inr ⟨v, hvB, ?_, hbv, hne⟩
          rw [gPrefix_succ _ ch hd'_lt hcd'_lt]
          by_cases hv : v = (activeList R B)[d']
          · subst hv
            have hnone : gPrefix (activeList R B) ch d' (activeList R B)[d'] = none := by
              apply gPrefix_none_of_not_mem; intro i hi heq
              have := (List.Nodup.getElem_inj_iff (activeList_nodup R B)).mp heq; omega
            rw [hnone] at hgv; cases hgv
          · rw [Function.update_of_ne hv]; exact hgv
      have hmono : ∀ a b, Relation.TransGen (augmented P B (gPrefix (activeList R B) ch d')) a b →
          Relation.TransGen (augmented P B (gPrefix (activeList R B) ch (d' + 1))) a b := by
        intro a b h; induction h with | single h => exact .single (hsub _ _ h) | tail _ h ih => exact ih.tail (hsub _ _ h)
      exact hmono x x hcyc
    have hI' : DFSInv P R B m3 d' ch' := {
      st := hSt3
      d_le := by omega
      rD_eq := hm3D
      rA_eq := by rw [hm3Fr rDfsActive (by omega) (by omega) (by omega) (by unfold baseG; omega) (by unfold baseCh; omega),
        hm2_lo rDfsActive (by omega) (by omega) (by omega), hI.rA_eq]
      rAL_eq := by rw [hm3Fr rActLen (by omega) (by omega) (by omega) (by unfold baseG; omega) (by unfold baseCh; omega),
        hm2_lo rActLen (by omega) (by omega) (by omega), hI.rAL_eq]
      act_arr := fun i hi => by
        rw [hm3Fr _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega)
            (by unfold baseAct baseG; omega) (by unfold baseAct baseCh; omega)]
        exact hm2_act i hi
      ch_lt := fun i hi => by dsimp only [ch']; rw [Function.update_of_ne (by omega)]; exact hI.ch_lt i (by omega)
      ch_d_le := by dsimp only [ch']; rw [Function.update_self]; omega
      ch_arr := fun i hi => by
        by_cases hid : i = d'
        · subst hid; dsimp only [ch']; rw [Function.update_self]; exact hm3Ch
        · dsimp only [ch']; rw [Function.update_of_ne hid,
            hm3Fr _ (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega)
              (by unfold baseG baseCh; have := ((activeList R B)[d']).isLt; omega) (by omega)]
          exact hm2_ch i (by omega)
      pat := hpat3
      ch_ok := fun i hi => by
        have hch_eq : ch' i = ch i := Function.update_of_ne (by omega) _ _
        have hok := hI.ch_ok i (by omega)
        simpa [hch_eq] using hok
      acyc := hacyc3
      ans_eq := by
        rw [hm3Fr rAns (by omega) (by omega) (by omega) (by unfold baseG; omega) (by unfold baseCh; omega)]
        dsimp only [g] at hm2_ans hdp_eval
        rw [hm2_ans]
        have hsum := stackRemSum_leaf_backtrack_succ R B (dpEval P B) (activeList R B) (d := d') (ch := ch) hd
        rw [hdp_eval] at hsum
        dsimp only [ch']
        have := hI.ans_eq; omega
    }
    have hiter_dec : stackRemIter R B (activeList R B) d' ch' + 1 = stackRemIter R B (activeList R B) (d' + 1) ch :=
      stackRemIter_backtrack_succ R B (activeList R B) (by rw [hd, dfsIterRemFrom_leaf])
    have hcost_dec : stackRemSum R B (dpCost P B) (activeList R B) d' ch' + dpCost P B g =
        stackRemSum R B (dpCost P B) (activeList R B) (d' + 1) ch :=
      stackRemSum_leaf_backtrack_succ R B (dpCost P B) (activeList R B) hd
    refine ⟨m3, t_aug + (t_dp + t_bt), ?_,
      by convert e_aug.seq (e_dp.seq (by convert e_bt using 1; simp [progDPRun_len_dfs])) using 1
         simp [Stmt.seqs, Stmt.len, progBuildAugAndClose_len_dfs, progDPRun_len_dfs],
      hSt3.rZ_eq, Or.inr ⟨d', ch', hI', hiter_dec, hcost_dec⟩⟩
    rw [hdp_cost]; unfold nonLeafCap; omega

/-- Internal-done branch (`d < (activeList R B).length`, `ch d = n`): runs `stmtBacktrack`. -/
private lemma dfsLoop_internal_done {P_prog : List Instr} {base n d : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hbl : base + 25 ≤ valBound n)
    {m : ℕ → ℕ} {ch : ℕ → ℕ} (hI : DFSInv P R B m d ch)
    (hd : d < (activeList R B).length) (hch : ch d = n)
    (hc : Contains P_prog base stmtBacktrack) :
    ∃ m' t,
      t ≤ 14 ∧
      Exec P_prog base stmtBacktrack.len (valBound n) m m' t ∧
      m' rZ = 0 ∧
      ((m' rDfsActive = 0 ∧ m' rAns = extensionCount P ∧
        stackRemIter R B (activeList R B) d ch = 1) ∨
       (∃ d' ch', DFSInv P R B m' d' ch' ∧
        stackRemIter R B (activeList R B) d' ch' + 1 = stackRemIter R B (activeList R B) d ch ∧
        stackRemSum R B (dpCost P B) (activeList R B) d' ch' =
          stackRemSum R B (dpCost P B) (activeList R B) d ch)) := by
  have hrAns : rAns = 7 := rfl; have hrAL : rActLen = 11 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hact_le : (activeList R B).length ≤ n := activeList_length_le R B
  cases d with
  | zero =>
    have hbt := hoare_backtrack_zero (P_prog := P_prog) (base := base) (n := n)
      (R := R) (B := B) (m0 := m) (by omega)
    rcases hbt hc m ⟨hI.st, hI.rD_eq, fun _ => rfl⟩ with ⟨m1, t_bt, ht_bt, e_bt, hSt1, hm1A, hm1Fr⟩
    have hm1Ans : m1 rAns = extensionCount P := by
      rw [hm1Fr rAns (by decide)]
      have hrem : stackRemSum R B (dpEval P B) (activeList R B) 0 ch = 0 := by
        unfold stackRemSum; simp [hch, dfsRemFrom_n R B _ _ _ hd]
      have := hI.ans_eq; rw [hrem] at this; omega
    have hiter1 : stackRemIter R B (activeList R B) 0 ch = 1 := by
      unfold stackRemIter; simp [hch, dfsIterRemFrom_n R B _ _ hd]
    exact ⟨m1, t_bt, by omega, e_bt, hSt1.rZ_eq, Or.inl ⟨hm1A, hm1Ans, hiter1⟩⟩
  | succ d' =>
    have hd'_lt : d' < (activeList R B).length := by omega
    have hcd'_lt : ch d' < n := hI.ch_lt d' (by omega)
    have hbt := hoare_backtrack_succ (P_prog := P_prog) (base := base) (n := n)
      (d := d') (c := ch d') (R := R) (B := B) (act := activeList R B) (m0 := m)
      (by omega) hact_le hd'_lt hcd'_lt
    rcases hbt hc m ⟨hI.st, hI.rD_eq, hI.act_arr d' hd'_lt, hI.ch_arr d' (by omega), fun _ => rfl⟩ with
      ⟨m1, t_bt, ht_bt, e_bt, hSt1, hm1D, hm1G, hm1Ch, hm1Fr⟩
    let ch' := Function.update ch d' (ch d' + 1)
    have hpref_d' : gPrefix (activeList R B) ch' d' = gPrefix (activeList R B) ch d' :=
      gPrefix_congr _ fun i hi => Function.update_of_ne (by omega) _ _
    have hpat1 : PatEnc (gPrefix (activeList R B) ch' d') m1 := by
      intro u
      rw [hpref_d', ← gPrefix_undo (activeList_nodup R B) ch hd'_lt hcd'_lt]
      by_cases hu : u = (activeList R B)[d']
      · subst hu; simp [hm1G]
      · rw [Function.update_of_ne hu,
            hm1Fr _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega)
              (by intro h; apply hu; exact Fin.ext (by omega))
              (by unfold baseG baseCh; have := u.isLt; omega)]
        exact hI.pat u
    have hacyc1 : AugAcyclic P B (gPrefix (activeList R B) ch' d') := by
      rw [hpref_d']
      intro x hcyc
      apply hI.acyc x
      have hsub : ∀ a b, augmented P B (gPrefix (activeList R B) ch d') a b →
          augmented P B (gPrefix (activeList R B) ch (d' + 1)) a b := by
        intro a b hab
        rcases hab with hlt | ⟨v, hvB, hgv, hbv, hne⟩
        · exact Or.inl hlt
        · refine Or.inr ⟨v, hvB, ?_, hbv, hne⟩
          rw [gPrefix_succ _ ch hd'_lt hcd'_lt]
          by_cases hv : v = (activeList R B)[d']
          · subst hv
            have hnone : gPrefix (activeList R B) ch d' (activeList R B)[d'] = none := by
              apply gPrefix_none_of_not_mem; intro i hi heq
              have := (List.Nodup.getElem_inj_iff (activeList_nodup R B)).mp heq; omega
            rw [hnone] at hgv; cases hgv
          · rw [Function.update_of_ne hv]; exact hgv
      have hmono : ∀ a b, Relation.TransGen (augmented P B (gPrefix (activeList R B) ch d')) a b →
          Relation.TransGen (augmented P B (gPrefix (activeList R B) ch (d' + 1))) a b := by
        intro a b h; induction h with | single h => exact .single (hsub _ _ h) | tail _ h ih => exact ih.tail (hsub _ _ h)
      exact hmono x x hcyc
    have hI' : DFSInv P R B m1 d' ch' := {
      st := hSt1
      d_le := by omega
      rD_eq := hm1D
      rA_eq := by rw [hm1Fr rDfsActive (by decide) (by decide) (by decide) (by unfold baseG; omega) (by unfold baseCh; omega), hI.rA_eq]
      rAL_eq := by rw [hm1Fr rActLen (by decide) (by decide) (by decide) (by unfold baseG; omega) (by unfold baseCh; omega), hI.rAL_eq]
      act_arr := fun i hi => by
        rw [hm1Fr _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega)
            (by unfold baseAct baseG; omega) (by unfold baseAct baseCh; omega)]
        exact hI.act_arr i hi
      ch_lt := fun i hi => by dsimp only [ch']; rw [Function.update_of_ne (by omega)]; exact hI.ch_lt i (by omega)
      ch_d_le := by dsimp only [ch']; rw [Function.update_self]; omega
      ch_arr := fun i hi => by
        by_cases hid : i = d'
        · subst hid; dsimp only [ch']; rw [Function.update_self]; exact hm1Ch
        · dsimp only [ch']; rw [Function.update_of_ne hid,
            hm1Fr _ (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega)
              (by unfold baseG baseCh; have := ((activeList R B)[d']).isLt; omega) (by omega)]
          exact hI.ch_arr i (by omega)
      pat := hpat1
      ch_ok := fun i hi => by
        have hch_eq : ch' i = ch i := Function.update_of_ne (by omega) _ _
        simpa [hch_eq] using hI.ch_ok i (by omega)
      acyc := hacyc1
      ans_eq := by
        rw [hm1Fr rAns (by decide) (by decide) (by decide) (by unfold baseG; omega) (by unfold baseCh; omega)]
        rw [stackRemSum_backtrack_succ R B (dpEval P B) (activeList R B) (by rw [hch]; exact dfsRemFrom_n R B _ _ _ hd)]
        exact hI.ans_eq
    }
    refine ⟨m1, t_bt, ht_bt, e_bt, hSt1.rZ_eq, Or.inr ⟨d', ch', hI',
      stackRemIter_backtrack_succ R B (activeList R B) (by rw [hch]; exact dfsIterRemFrom_n R B _ _ hd),
      stackRemSum_backtrack_succ R B (dpCost P B) (activeList R B) (by rw [hch]; exact dfsRemFrom_n R B _ _ _ hd)⟩⟩

set_option maxHeartbeats 2000000 in
/-- Internal-try branch (`d < (activeList R B).length`, `ch d < n`):
    checks `y ∉ B`, `R v y`, and acyclicity, then either descends to `d + 1` or advances `ch d`. -/
private lemma dfsLoop_internal_try {P_prog : List Instr} {base n d : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v)
    (hbl : base + 170 ≤ valBound n)
    {m : ℕ → ℕ} {ch : ℕ → ℕ} (hI : DFSInv P R B m d ch)
    (hd : d < (activeList R B).length) (hy : ch d < n)
    (hmT1 : m rT1 = ch d)
    (hc : Contains P_prog base dfsTryBranchStmt) :
    ∃ m' t d' ch',
      t ≤ nonLeafCap n - 15 ∧
      Exec P_prog base dfsTryBranchStmt.len (valBound n) m m' t ∧
      m' rZ = 0 ∧
      DFSInv P R B m' d' ch' ∧
      stackRemIter R B (activeList R B) d' ch' + 1 = stackRemIter R B (activeList R B) d ch ∧
      stackRemSum R B (dpCost P B) (activeList R B) d' ch' =
        stackRemSum R B (dpCost P B) (activeList R B) d ch := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrAns : rAns = 7 := rfl; have hrBR : rBaseR = 8 := rfl; have hrBB : rBaseB = 9 := rfl
  have hrBA : rBaseAct = 10 := rfl; have hrAL : rActLen = 11 := rfl
  have hrBG : rBaseG = 12 := rfl; have hrBC : rBaseCh = 13 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT3 : rT3 = 39 := rfl; have hrT4 : rT4 = 40 := rfl
  have hrT5 : rT5 = 41 := rfl; have hrT6 : rT6 = 42 := rfl; have hr2N : r2N = 54 := rfl
  have hrAns : rAns = 7 := rfl; have hrAL : rActLen = 11 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hact_le : (activeList R B).length ≤ n := activeList_length_le R B
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hnn_vb : n * n ≤ valBound n := by unfold heapBase at hhb_vb; have : 2 * n * n = n * n + n * n := (by ring); omega
  let vf : Fin n := (activeList R B)[d]
  let yf : Fin n := ⟨ch d, hy⟩
  have hba_vb : baseAct n + d ≤ valBound n := by unfold baseAct heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbb_vb : baseB n + ch d ≤ valBound n := by unfold baseB heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbg_vb : baseG n + vf.val ≤ valBound n := by unfold baseG heapBase at *; have := vf.isLt; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbc_vb : baseCh n + d ≤ valBound n := by unfold baseCh heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbc1_vb : baseCh n + (d + 1) ≤ valBound n := by unfold baseCh heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  -- Helper: build DFSInv after advancing ch[d] := ch d + 1 when trial failed
  have mkSkipInv : ∀ (mf : ℕ → ℕ), StaticInv n R B mf →
      mf (baseCh n + d) = ch d + 1 →
      (∀ r, r ≤ 19 → mf r = m r) →
      (∀ i (hi : i < (activeList R B).length), mf (baseAct n + i) = (activeList R B)[i].val) →
      (∀ i < d, mf (baseCh n + i) = ch i) →
      PatEnc (gPrefix (activeList R B) ch d) mf →
      ¬(yf ∉ B ∧ R vf yf = true ∧
        ∀ x, boolClosure (augAdj R B (Function.update (gPrefix (activeList R B) ch d) vf (some yf))) x x = false) →
      DFSInv P R B mf d (Function.update ch d (ch d + 1)) := fun mf hStf hChf hReg hAct hChOld hPatf hfail => by
    let ch' := Function.update ch d (ch d + 1)
    have hpref : gPrefix (activeList R B) ch' d = gPrefix (activeList R B) ch d :=
      gPrefix_congr _ fun i hi => Function.update_of_ne (by omega) _ _
    exact {
      st := hStf
      d_le := hI.d_le
      rD_eq := (hReg rDfsDepth (by omega)).trans hI.rD_eq
      rA_eq := (hReg rDfsActive (by omega)).trans hI.rA_eq
      rAL_eq := (hReg rActLen (by omega)).trans hI.rAL_eq
      act_arr := hAct
      ch_lt := fun i hi => by rw [Function.update_of_ne (by omega)]; exact hI.ch_lt i hi
      ch_d_le := by rw [Function.update_self]; omega
      ch_arr := fun i hi => by
        by_cases hid : i = d
        · subst hid; rw [Function.update_self]; exact hChf
        · rw [Function.update_of_ne hid]; exact hChOld i (by omega)
      pat := by rw [hpref]; exact hPatf
      ch_ok := fun i hi => by
        have hce : Function.update ch d (ch d + 1) i = ch i := Function.update_of_ne (by omega) _ _
        simpa [hce] using hI.ch_ok i hi
      acyc := by rw [hpref]; exact hI.acyc
      ans_eq := by
        rw [hReg rAns (by omega), stackRemSum_advance_skip R B (dpEval P B) (activeList R B) hd hy hfail]
        exact hI.ans_eq
    }
  -- 1. arrayLoad rT3 rBaseAct rDfsDepth rT4
  have e1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m) hc.seq_left
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hI.st.rBA_eq]; omega) (by rw [hI.rD_eq]; omega) (by rw [hI.st.rBA_eq, hI.rD_eq]; exact hba_vb)
    (by rw [hI.st.rBA_eq, hI.rD_eq, hI.act_arr d hd]; have := vf.isLt; omega) (by rw [hI.st.rBA_eq, hI.rD_eq]; unfold baseAct; omega)
  rw [hI.st.rBA_eq, hI.rD_eq, hI.act_arr d hd] at e1
  let m1 := Function.update (Function.update m rT4 (baseAct n + d)) rT3 vf.val
  have hm1B : MemB n m1 := memB_update (memB_update hI.st.memB hba_vb) (by have := vf.isLt; omega)
  have hm1_eq : ∀ a, a ≠ rT3 → a ≠ rT4 → m1 a = m a := fun a h1 h2 => by
    dsimp only [m1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
  have hSt1 : StaticInv n R B m1 := staticInv_frame hI.st hm1B
    (fun r hr => hm1_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
    (fun a h1 _ => hm1_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
  -- 2. arrayLoad rT4 rBaseB rT1 rT5
  have hm1_T1 : m1 rT1 = ch d := by rw [hm1_eq rT1 (by omega) (by omega), hmT1]
  have hm1_By : m1 (baseB n + ch d) = if yf ∈ B then 1 else 0 := hSt1.B_ind yf
  have e2 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hSt1.rBB_eq]; omega) (by rw [hm1_T1]; omega) (by rw [hSt1.rBB_eq, hm1_T1]; exact hbb_vb)
    (by rw [hSt1.rBB_eq, hm1_T1, hm1_By]; split_ifs <;> omega) (by rw [hSt1.rBB_eq, hm1_T1]; unfold baseB; omega)
  rw [hSt1.rBB_eq, hm1_T1, hm1_By] at e2
  let m2 := Function.update (Function.update m1 rT5 (baseB n + ch d)) rT4 (if yf ∈ B then 1 else 0)
  have hm2B : MemB n m2 := memB_update (memB_update hm1B hbb_vb) (by split_ifs <;> omega)
  have hm2_eq : ∀ a, a ≠ rT3 → a ≠ rT4 → a ≠ rT5 → m2 a = m a := fun a h1 h2 h3 => by
    dsimp only [m2]; rw [Function.update_of_ne h2, Function.update_of_ne h3, hm1_eq a h1 h2]
  have hSt2 : StaticInv n R B m2 := staticInv_frame hI.st hm2B
    (fun r hr => hm2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
    (fun a h1 _ => hm2_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
  have hc_ifB := hc.seq_right.seq_right
  by_cases hyB : yf ∈ B
  · -- Branch 1: yf ∈ B -> inc r1 rT1; arrayStore rBaseCh rDfsDepth rT1 rT5
    have hce := hc_ifB.ifZero_else
    have hm2_T1 : m2 rT1 = ch d := (hm2_eq rT1 (by omega) (by omega) (by omega)).trans hmT1
    have ea1 := Exec.add (P := P_prog) (B := valBound n) (m := m2) hce.seq_left
      (by omega) (by omega) (by omega) (by rw [hm2_T1]; omega) (by rw [hSt2.r1_eq]; omega)
    rw [hm2_T1, hSt2.r1_eq] at ea1
    let m3 := Function.update m2 rT1 (ch d + 1)
    have hm3B : MemB n m3 := memB_update hm2B (by omega)
    have hm3_BC : m3 rBaseCh = baseCh n := by dsimp only [m3]; rw [Function.update_of_ne (by omega), hSt2.rBC_eq]
    have hm3_D : m3 rDfsDepth = d := by dsimp only [m3]; rw [Function.update_of_ne (by omega), hm2_eq rDfsDepth (by omega) (by omega) (by omega), hI.rD_eq]
    have ea2 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m3) hce.seq_right
      (by omega) (by omega) (by omega) (by omega) (by decide)
      (by rw [hm3_BC]; omega) (by rw [hm3_D]; omega) (by simp [m3]; omega) (by rw [hm3_BC, hm3_D]; exact hbc_vb)
    rw [hm3_BC, hm3_D, show m3 rT1 = ch d + 1 by simp [m3]] at ea2
    let m4 := Function.update (Function.update m3 rT5 (baseCh n + d)) (baseCh n + d) (ch d + 1)
    have hm4B : MemB n m4 := memB_update (memB_update hm3B hbc_vb) (by omega)
    have hm4_eq : ∀ a, a ≠ rT1 → a ≠ rT3 → a ≠ rT4 → a ≠ rT5 → a ≠ baseCh n + d → m4 a = m a := fun a h1 h2 h3 h4 h5 => by
      dsimp only [m4, m3]; rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h1, hm2_eq a h2 h3 h4]
    have hifB := Exec.ifZero_false (B := valBound n) (m := m2) (m' := m4) hc_ifB
      (by omega) (by omega)
      (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
      (by simp [m2, hyB]) (hm2B _) (by rw [hm4_eq rZ (by omega) (by omega) (by omega) (by omega) (by unfold baseCh; omega), hI.st.rZ_eq]) (ea1.seq ea2)
    have hfail : ¬(yf ∉ B ∧ R vf yf = true ∧
        ∀ x, boolClosure (augAdj R B (Function.update (gPrefix (activeList R B) ch d) vf (some yf))) x x = false) :=
      fun h => h.1 hyB
    have hSt4 : StaticInv n R B m4 := staticInv_frame hI.st hm4B
      (fun r hr => hm4_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseCh; rcases hr with ⟨_, _, _⟩ | _ <;> omega))
      (fun a h1 h2 => hm4_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct baseCh at *; omega))
    refine ⟨m4, 2 + (2 + (1 + (1 + 2) + 1)), d, Function.update ch d (ch d + 1), by unfold nonLeafCap; omega,
      by convert e1.seq (e2.seq hifB) using 1; simp [dfsTryBranchStmt, Stmt.seqs, Stmt.len, arrayLoad_len], hSt4.rZ_eq,
      mkSkipInv m4 hSt4 (by simp [m4])
        (fun r hle => hm4_eq r (by omega) (by omega) (by omega) (by omega) (by unfold baseCh; omega))
        (fun i hi => by rw [hm4_eq _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct baseCh; omega)]; exact hI.act_arr i hi)
        (fun i hi => by rw [hm4_eq _ (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by omega)]; exact hI.ch_arr i (by omega))
        (fun u => by rw [hm4_eq _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG baseCh; have := u.isLt; omega)]; exact hI.pat u)
        hfail,
      stackRemIter_advance_skip R B (activeList R B) hd hy hfail,
      stackRemSum_advance_skip R B (dpCost P B) (activeList R B) hd hy hfail⟩
  · -- Branch 2: yf ∉ B
    have hct := hc_ifB.ifZero_then
    have hm2_T3 : m2 rT3 = vf.val := by dsimp only [m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
    have hvn_le : vf.val * n + ch d < n * n := by
      have h1 : (vf.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n vf.isLt
      have h2 : (vf.val + 1) * n = vf.val * n + n := by ring
      omega
    -- 2a. stmtMul rT4 rT3 rN rI rIRem
    have hmul := hoare_mul (P := P_prog) (base := base + 9) (n := n)
      (dst := rT4) (a := rT3) (b := rN) (idx := rI) (rem := rIRem) (A := vf.val) (Bv := n) (m0 := m2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by have := vf.isLt; omega) hn_vb (by omega)
    rcases hmul (by simpa [Stmt.seqs, Stmt.len, arrayLoad_len, arrayStore_len, Stmt.inc, Nat.add_assoc] using hct.seq_left) m2
      ⟨hm2B, hSt2.rZ_eq, hSt2.r1_eq, hm2_T3, hSt2.rN_eq, fun _ => rfl⟩ with
      ⟨m3, t_mul, ht_mul, e_mul, hm3B, _, _, hm3_T4, hm3Fr⟩
    have hm3_eq : ∀ a, a ≠ rI → a ≠ rIRem → a ≠ rT3 → a ≠ rT4 → a ≠ rT5 → m3 a = m a := fun a h1 h2 h3 h4 h5 => by
      rw [hm3Fr a h4 h1 h2, hm2_eq a h3 h4 h5]
    -- 2b. add rT4 rT4 rBaseR
    have hm3_BR : m3 rBaseR = baseR n := (hm3_eq rBaseR (by omega) (by omega) (by omega) (by omega) (by omega)).trans hI.st.rBR_eq
    have eb2 := Exec.add (P := P_prog) (B := valBound n) (m := m3) hct.seq_right.seq_left
      (by omega) (by omega) (by omega) (by rw [hm3_T4]; omega) (by rw [hm3_BR]; unfold baseR; omega)
    rw [hm3_T4, hm3_BR] at eb2
    let m4 := Function.update m3 rT4 (vf.val * n + baseR n)
    have hm4B : MemB n m4 := memB_update hm3B (by unfold baseR heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega)
    -- 2c. arrayLoad rT5 rT4 rT1 rT6
    have hm4_T1 : m4 rT1 = ch d := by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_eq rT1 (by omega) (by omega) (by omega) (by omega) (by omega), hmT1]
    have hm4_R : m4 (vf.val * n + baseR n + ch d) = if R vf yf = true then 1 else 0 := by
      have hcomm : vf.val * n + baseR n + ch d = baseR n + vf.val * n + yf.val := by dsimp only [yf]; omega
      rw [hcomm]; dsimp only [m4]
      rw [Function.update_of_ne (by unfold baseR; omega), hm3_eq _ (by unfold baseR; omega) (by unfold baseR; omega) (by unfold baseR; omega) (by unfold baseR; omega) (by unfold baseR; omega)]
      exact hI.st.R_mat vf yf
    have eb3 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m4) hct.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega) (by omega)
      (by simp [m4]; unfold baseR heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega)
      (by rw [hm4_T1]; omega)
      (by rw [show m4 rT4 = vf.val * n + baseR n by simp [m4], hm4_T1]; unfold baseR heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega)
      (by rw [show m4 rT4 = vf.val * n + baseR n by simp [m4], hm4_T1, hm4_R]; split_ifs <;> omega)
      (by rw [show m4 rT4 = vf.val * n + baseR n by simp [m4], hm4_T1]; unfold baseR; omega)
    rw [show m4 rT4 = vf.val * n + baseR n by simp [m4], hm4_T1, hm4_R] at eb3
    let m5 := Function.update (Function.update m4 rT6 (vf.val * n + baseR n + ch d)) rT5 (if R vf yf = true then 1 else 0)
    have hm5B : MemB n m5 := memB_update (memB_update hm4B (by unfold baseR heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega)) (by split_ifs <;> omega)
    have hm5_eq : ∀ a, a ≠ rI → a ≠ rIRem → a ≠ rT3 → a ≠ rT4 → a ≠ rT5 → a ≠ rT6 → m5 a = m a := fun a h1 h2 h3 h4 h5 h6 => by
      dsimp only [m5, m4]; rw [Function.update_of_ne h5, Function.update_of_ne h6, Function.update_of_ne h4, hm3_eq a h1 h2 h3 h4 h5]
    have hSt5 : StaticInv n R B m5 := staticInv_frame hI.st hm5B
      (fun r hr => hm5_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
      (fun a h1 _ => hm5_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
    have hc_ifR := hct.seq_right.seq_right.seq_right
    have hm5_T1 : m5 rT1 = ch d := (hm5_eq rT1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hmT1
    have hm5_D : m5 rDfsDepth = d := (hm5_eq rDfsDepth (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hI.rD_eq
    have hm5_T3 : m5 rT3 = vf.val := by
      dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3Fr rT3 (by omega) (by omega) (by omega), hm2_T3]
    by_cases hRvy : R vf yf = true
    · -- Branch 2a: R vf yf = true
      have hc_Rthen := hc_ifR.ifZero_else
      -- arrayStore rBaseG rT3 rT1 rT6
      have eg1 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m5) hc_Rthen.seq_left
        (by omega) (by omega) (by omega) (by omega) (by decide)
        (by rw [hSt5.rBG_eq]; omega) (by rw [hm5_T3]; have := vf.isLt; omega) (by rw [hm5_T1]; omega)
        (by rw [hSt5.rBG_eq, hm5_T3]; exact hbg_vb)
      rw [hSt5.rBG_eq, hm5_T3, hm5_T1] at eg1
      let m6 := Function.update (Function.update m5 rT6 (baseG n + vf.val)) (baseG n + vf.val) (ch d)
      have hm6B : MemB n m6 := memB_update (memB_update hm5B hbg_vb) (by omega)
      have hm6_eq : ∀ a, a ≠ rI → a ≠ rIRem → a ≠ rT3 → a ≠ rT4 → a ≠ rT5 → a ≠ rT6 → a ≠ baseG n + vf.val → m6 a = m a :=
        fun a h1 h2 h3 h4 h5 h6 h7 => by
          dsimp only [m6]; rw [Function.update_of_ne h7, Function.update_of_ne h6, hm5_eq a h1 h2 h3 h4 h5 h6]
      have hSt6 : StaticInv n R B m6 := staticInv_frame hI.st hm6B
        (fun r hr => hm6_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseG; rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 h2 => hm6_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct baseG at *; omega))
      let g' := Function.update (gPrefix (activeList R B) ch d) vf (some yf)
      have hPat6 : PatEnc g' m6 := fun u => by
        by_cases huv : u = vf
        · subst huv; dsimp only [g']; simp [m6, yf]
        · dsimp only [g']; rw [Function.update_of_ne huv,
            hm6_eq _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by intro h; apply huv; exact Fin.ext (by omega))]
          exact hI.pat u
      -- progBuildAugAndClose
      have hg'_B : ∀ v, v ∉ B → g' v = none := fun v hv => by
        dsimp only [g']
        have hv_ne : v ≠ vf := fun h => by
          subst h
          have hmem : vf ∈ activeList R B := List.getElem_mem hd
          have hact := (mem_activeList_iff hR B vf).mp hmem
          exact hv (Finset.mem_filter.mp hact).1
        rw [Function.update_of_ne hv_ne]
        apply gPrefix_none_of_not_mem; intro i hi heq
        have hmem : v ∈ activeList R B := by rw [← heq]; exact List.getElem_mem (lt_of_lt_of_le hi (Nat.min_le_right _ _))
        exact hv (Finset.mem_filter.mp ((mem_activeList_iff hR B v).mp hmem)).1
      have haug := hoare_buildAugAndClose (P := P_prog) (base := base + 23) (n := n)
        (R := R) (B := B) (g := g') (m0 := m6) hg'_B (by omega)
      rcases haug (by simpa [Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, Stmt.ifNz, arrayLoad_len, arrayStore_len, Nat.add_assoc] using hc_Rthen.seq_right.seq_left) m6
        ⟨hSt6, hPat6, fun _ => rfl⟩ with
        ⟨m7, t_aug, ht_aug, e_aug, hSt7, hPat7, _, hm7_T0, hm7Fr⟩
      have hm7_lo : ∀ r, r ≤ 19 → m7 r = m r := fun r hle => by
        rw [hm7Fr r (Or.inl (by omega)), hm6_eq r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold baseG; omega)]
      have hm7_act : ∀ i (hi : i < (activeList R B).length), m7 (baseAct n + i) = (activeList R B)[i].val := fun i hi => by
        rw [hm7Fr _ (Or.inr (Or.inl ⟨by unfold baseAct; omega, by unfold baseAct baseQ; omega⟩)),
            hm6_eq _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct baseG; omega)]
        exact hI.act_arr i hi
      have hm7_ch : ∀ i ≤ d, m7 (baseCh n + i) = ch i := fun i hi => by
        rw [hm7Fr _ (Or.inr (Or.inl ⟨by unfold baseCh; omega, by unfold baseCh baseQ; omega⟩)),
            hm6_eq _ (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseG baseCh; have := vf.isLt; omega)]
        exact hI.ch_arr i hi
      have hc_ifA := hc_Rthen.seq_right.seq_right
      by_cases hcl : ∀ x : Fin n, boolClosure (augAdj R B g') x x = false
      · -- Acyclic: descend! inc r1 rDfsDepth; arrayStore rBaseCh rDfsDepth rZ rT6
        have hc_Athen := hc_ifA.ifZero_else
        have ed1 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc_Athen.seq_left
          (by omega) (by omega) (by omega) (by rw [hm7_lo rDfsDepth (by omega), hI.rD_eq]; omega) (by rw [hSt7.r1_eq]; omega)
        rw [hm7_lo rDfsDepth (by omega), hI.rD_eq, hSt7.r1_eq] at ed1
        let m8 := Function.update m7 rDfsDepth (d + 1)
        have hm8B : MemB n m8 := memB_update hSt7.memB (by omega)
        have hm8_BC : m8 rBaseCh = baseCh n := by dsimp only [m8]; rw [Function.update_of_ne (by omega), hSt7.rBC_eq]
        have hm8_Z : m8 rZ = 0 := by dsimp only [m8]; rw [Function.update_of_ne (by omega), hSt7.rZ_eq]
        have ed2 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m8) hc_Athen.seq_right
          (by omega) (by omega) (by omega) (by omega) (by decide)
          (by rw [hm8_BC]; omega) (by simp [m8]; omega) (by rw [hm8_Z]; omega) (by rw [hm8_BC]; simp only [m8, Function.update_self]; exact hbc1_vb)
        rw [hm8_BC, show m8 rDfsDepth = d + 1 by simp [m8], hm8_Z] at ed2
        let m9 := Function.update (Function.update m8 rT6 (baseCh n + (d + 1))) (baseCh n + (d + 1)) 0
        have hm9B : MemB n m9 := memB_update (memB_update hm8B hbc1_vb) (by omega)
        have hm9_eq : ∀ a, a ≠ rDfsDepth → a ≠ rT6 → a ≠ baseCh n + (d + 1) → m9 a = m7 a := fun a h1 h2 h3 => by
          dsimp only [m9, m8]; rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
        have hifA := Exec.ifZero_false (B := valBound n) (m := m7) (m' := m9) hc_ifA
          (by omega) (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
          (by rw [hm7_T0, if_pos hcl]; omega) (hSt7.memB _)
          (by rw [hm9_eq rZ (by omega) (by omega) (by unfold baseCh; omega), hSt7.rZ_eq]) (ed1.seq ed2)
        have hifR := Exec.ifZero_false (B := valBound n) (m := m5) (m' := m9) hc_ifR
          (by omega) (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
          (by simp [m5, hRvy]) (hm5B _)
          (by rw [hm9_eq rZ (by omega) (by omega) (by unfold baseCh; omega), hSt7.rZ_eq])
          (eg1.seq (by convert e_aug.seq (by convert hifA using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, progBuildAugAndClose_len_dfs]) using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc]))
        have hifB := Exec.ifZero_true (B := valBound n) (m := m2) hc_ifB
          (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
          (by simp [m2, hyB])
          (by convert e_mul.seq (eb2.seq (eb3.seq (by convert hifR using 1; simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len]))) using 1
              · simp [Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc]
              · simp [Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc])
        have hSt9 : StaticInv n R B m9 := staticInv_frame hSt7 hm9B
          (fun r hr => hm9_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseCh; rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 h2 => hm9_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct baseCh at *; omega))
        let ch' := Function.update ch (d + 1) 0
        have hpref' : gPrefix (activeList R B) ch' (d + 1) = g' := by
          rw [gPrefix_congr _ (fun i hi => Function.update_of_ne (by omega) _ _), gPrefix_succ _ ch hd hy]
        have hok_all : yf ∉ B ∧ R vf yf = true ∧ ∀ x, boolClosure (augAdj R B g') x x = false := ⟨hyB, hRvy, hcl⟩
        have hI' : DFSInv P R B m9 (d + 1) ch' := {
          st := hSt9
          d_le := by omega
          rD_eq := by dsimp only [m9]; rw [Function.update_of_ne (by unfold baseCh; omega), Function.update_of_ne (by omega)]; simp [m8]
          rA_eq := by rw [hm9_eq rDfsActive (by omega) (by omega) (by unfold baseCh; omega), hm7_lo rDfsActive (by omega), hI.rA_eq]
          rAL_eq := by rw [hm9_eq rActLen (by omega) (by omega) (by unfold baseCh; omega), hm7_lo rActLen (by omega), hI.rAL_eq]
          act_arr := fun i hi => by rw [hm9_eq _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct baseCh; omega)]; exact hm7_act i hi
          ch_lt := fun i hi => by
            dsimp only [ch']; rw [Function.update_of_ne (by omega)]
            by_cases hid : i = d
            · subst hid; exact hy
            · exact hI.ch_lt i (by omega)
          ch_d_le := by dsimp only [ch']; rw [Function.update_self]; omega
          ch_arr := fun i hi => by
            by_cases hid : i = d + 1
            · subst hid; dsimp only [ch']; rw [Function.update_self]; simp [m9]
            · dsimp only [ch']; rw [Function.update_of_ne hid, hm9_eq _ (by unfold baseCh; omega) (by unfold baseCh; omega) (by omega)]; exact hm7_ch i (by omega)
          pat := fun u => by rw [hpref', hm9_eq _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG baseCh; have := u.isLt; omega)]; exact hPat7 u
          ch_ok := fun i hi => by
            have hce : ch' i = ch i := Function.update_of_ne (by omega) _ _
            by_cases hid : i = d
            · subst hid; simpa [hce, vf, yf] using And.intro hyB hRvy
            · simpa [hce] using hI.ch_ok i (by omega)
          acyc := by rw [hpref']; exact (augAcyclic_iff_boolClosure hR B g').mpr hcl
          ans_eq := by
            rw [hm9_eq rAns (by omega) (by omega) (by unfold baseCh; omega), hm7_lo rAns (by omega),
                stackRemSum_descend R B (dpEval P B) (activeList R B) hd hy hok_all]
            exact hI.ans_eq
        }
        refine ⟨m9, 2 + (2 + (1 + (t_mul + (1 + (2 + (1 + (2 + (t_aug + (1 + (1 + 2) + 1))) + 1)))))),
          d + 1, ch', by unfold nonLeafCap; omega,
          by convert e1.seq (e2.seq hifB) using 1; simp [dfsTryBranchStmt, Stmt.seqs, Stmt.len, arrayLoad_len], hSt9.rZ_eq, hI',
          stackRemIter_descend R B (activeList R B) hd hy hok_all,
          stackRemSum_descend R B (dpCost P B) (activeList R B) hd hy hok_all⟩
      · -- Not acyclic: undo g[v] := n and advance ch[d]
        have hc_Aelse := hc_ifA.ifZero_then
        have eu1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m7) hc_Aelse.seq_left
          (by omega) (by omega) (by omega) (by omega)
          (by rw [hSt7.rBA_eq]; omega) (by rw [hm7_lo rDfsDepth (by omega), hI.rD_eq]; omega)
          (by rw [hSt7.rBA_eq, hm7_lo rDfsDepth (by omega), hI.rD_eq]; exact hba_vb)
          (by rw [hSt7.rBA_eq, hm7_lo rDfsDepth (by omega), hI.rD_eq, hm7_act d hd]; have := vf.isLt; omega)
          (by rw [hSt7.rBA_eq, hm7_lo rDfsDepth (by omega), hI.rD_eq]; unfold baseAct; omega)
        rw [hSt7.rBA_eq, hm7_lo rDfsDepth (by omega), hI.rD_eq, hm7_act d hd] at eu1
        let m8 := Function.update (Function.update m7 rT6 (baseAct n + d)) rT3 vf.val
        have hm8B : MemB n m8 := memB_update (memB_update hSt7.memB hba_vb) (by have := vf.isLt; omega)
        have hm8_BG : m8 rBaseG = baseG n := by dsimp only [m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt7.rBG_eq]
        have hm8_N : m8 rN = n := by dsimp only [m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt7.rN_eq]
        have eu2 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m8) hc_Aelse.seq_right.seq_left
          (by omega) (by omega) (by omega) (by omega) (by decide)
          (by rw [hm8_BG]; omega) (by simp [m8]; have := vf.isLt; omega) (by rw [hm8_N]; exact hn_vb)
          (by rw [hm8_BG]; simp only [m8, Function.update_self]; exact hbg_vb)
        rw [hm8_BG, show m8 rT3 = vf.val by simp [m8], hm8_N] at eu2
        let m9 := Function.update (Function.update m8 rT6 (baseG n + vf.val)) (baseG n + vf.val) n
        have hm9B : MemB n m9 := memB_update (memB_update hm8B hbg_vb) hn_vb
        have hm9_BC : m9 rBaseCh = baseCh n := by dsimp only [m9, m8]; rw [Function.update_of_ne (by unfold baseG; omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt7.rBC_eq]
        have hm9_D : m9 rDfsDepth = d := by dsimp only [m9, m8]; rw [Function.update_of_ne (by unfold baseG; omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm7_lo rDfsDepth (by omega), hI.rD_eq]
        have hm9_chd : m9 (baseCh n + d) = ch d := by dsimp only [m9, m8]; rw [Function.update_of_ne (by unfold baseG baseCh; have := vf.isLt; omega), Function.update_of_ne (by unfold baseCh; omega), Function.update_of_ne (by unfold baseCh; omega), Function.update_of_ne (by unfold baseCh; omega), hm7_ch d le_rfl]
        have eu3 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m9) hc_Aelse.seq_right.seq_right.seq_left
          (by omega) (by omega) (by omega) (by omega)
          (by rw [hm9_BC]; omega) (by rw [hm9_D]; omega) (by rw [hm9_BC, hm9_D]; exact hbc_vb)
          (by rw [hm9_BC, hm9_D, hm9_chd]; omega) (by rw [hm9_BC, hm9_D]; unfold baseCh; omega)
        rw [hm9_BC, hm9_D, hm9_chd] at eu3
        let m10 := Function.update (Function.update m9 rT6 (baseCh n + d)) rT1 (ch d)
        have hm10B : MemB n m10 := memB_update (memB_update hm9B hbc_vb) (by omega)
        have hm10_1 : m10 r1 = 1 := by dsimp only [m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by unfold baseG; omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt7.r1_eq]
        have eu4 := Exec.add (P := P_prog) (B := valBound n) (m := m10) hc_Aelse.seq_right.seq_right.seq_right.seq_left
          (by omega) (by omega) (by omega) (by simp [m10]; omega) (by rw [hm10_1]; omega)
        rw [show m10 rT1 = ch d by simp [m10], hm10_1] at eu4
        let m11 := Function.update m10 rT1 (ch d + 1)
        have hm11B : MemB n m11 := memB_update hm10B (by omega)
        have hm11_BC : m11 rBaseCh = baseCh n := by dsimp only [m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm9_BC]
        have hm11_D : m11 rDfsDepth = d := by dsimp only [m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm9_D]
        have eu5 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m11) hc_Aelse.seq_right.seq_right.seq_right.seq_right
          (by omega) (by omega) (by omega) (by omega) (by decide)
          (by rw [hm11_BC]; omega) (by rw [hm11_D]; omega) (by simp [m11]; omega) (by rw [hm11_BC, hm11_D]; exact hbc_vb)
        rw [hm11_BC, hm11_D, show m11 rT1 = ch d + 1 by simp [m11]] at eu5
        let m12 := Function.update (Function.update m11 rT6 (baseCh n + d)) (baseCh n + d) (ch d + 1)
        have hm12B : MemB n m12 := memB_update (memB_update hm11B hbc_vb) (by omega)
        have hm12_eq : ∀ a, a ≠ rT1 → a ≠ rT3 → a ≠ rT6 → a ≠ baseG n + vf.val → a ≠ baseCh n + d → m12 a = m7 a :=
          fun a h1 h2 h3 h4 h5 => by
            dsimp only [m12, m11, m10, m9, m8]
            rw [Function.update_of_ne h5, Function.update_of_ne h3, Function.update_of_ne h1,
                Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h4,
                Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h3]
        have hifA := Exec.ifZero_true (B := valBound n) (m := m7) hc_ifA
          (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
          (by rw [hm7_T0, if_neg hcl]) (eu1.seq (eu2.seq (eu3.seq (eu4.seq eu5))))
        have hifR := Exec.ifZero_false (B := valBound n) (m := m5) (m' := m12) hc_ifR
          (by omega) (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
          (by simp [m5, hRvy]) (hm5B _)
          (by rw [hm12_eq rZ (by omega) (by omega) (by omega) (by unfold baseG; omega) (by unfold baseCh; omega), hSt7.rZ_eq])
          (eg1.seq (by convert e_aug.seq (by convert hifA using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, progBuildAugAndClose_len_dfs]) using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc]))
        have hifB := Exec.ifZero_true (B := valBound n) (m := m2) hc_ifB
          (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
          (by simp [m2, hyB])
          (by convert e_mul.seq (eb2.seq (eb3.seq (by convert hifR using 1; simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len]))) using 1
              · simp [Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc]
              · simp [Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc])
        have hSt12 : StaticInv n R B m12 := staticInv_frame hSt7 hm12B
          (fun r hr => hm12_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseG; rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseCh; rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 h2 => hm12_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct baseG at *; omega) (by unfold baseAct baseCh at *; omega))
        have hfail : ¬(yf ∉ B ∧ R vf yf = true ∧
            ∀ x, boolClosure (augAdj R B (Function.update (gPrefix (activeList R B) ch d) vf (some yf))) x x = false) :=
          fun h => hcl h.2.2
        have hPat12 : PatEnc (gPrefix (activeList R B) ch d) m12 := fun u => by
          by_cases huv : u = vf
          · subst huv
            have hnone : gPrefix (activeList R B) ch d vf = none := by
              apply gPrefix_none_of_not_mem; intro i hi heq
              have := (List.Nodup.getElem_inj_iff (activeList_nodup R B)).mp heq; omega
            rw [hnone]; dsimp only [m12, m11, m10, m9]
            rw [Function.update_of_ne (by unfold baseG baseCh; have := vf.isLt; omega),
                Function.update_of_ne (by unfold baseG; omega), Function.update_of_ne (by unfold baseG; omega),
                Function.update_of_ne (by unfold baseG; omega), Function.update_of_ne (by unfold baseG; omega),
                Function.update_self]
          · rw [hm12_eq _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega)
              (by intro h; apply huv; exact Fin.ext (by omega))
              (by unfold baseG baseCh; have := u.isLt; omega)]
            have hp7 := hPat7 u; dsimp only [g'] at hp7; rwa [Function.update_of_ne huv] at hp7
        refine ⟨m12, 2 + (2 + (1 + (t_mul + (1 + (2 + (1 + (2 + (t_aug + (1 + (2 + (2 + (2 + (1 + 2))))))) + 1)))))),
          d, Function.update ch d (ch d + 1), by unfold nonLeafCap; omega,
          by convert e1.seq (e2.seq hifB) using 1; simp [dfsTryBranchStmt, Stmt.seqs, Stmt.len, arrayLoad_len], hSt12.rZ_eq,
          mkSkipInv m12 hSt12 (by simp [m12])
            (fun r hle => (hm12_eq r (by omega) (by omega) (by omega) (by unfold baseG; omega) (by unfold baseCh; omega)).trans (hm7_lo r hle))
            (fun i hi => by rw [hm12_eq _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct baseG; omega) (by unfold baseAct baseCh; omega)]; exact hm7_act i hi)
            (fun i hi => by rw [hm12_eq _ (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseG baseCh; have := vf.isLt; omega) (by omega)]; exact hm7_ch i (by omega))
            hPat12 hfail,
          stackRemIter_advance_skip R B (activeList R B) hd hy hfail,
          stackRemSum_advance_skip R B (dpCost P B) (activeList R B) hd hy hfail⟩
    · -- Branch 2b: R vf yf = false -> inc r1 rT1; arrayStore rBaseCh rDfsDepth rT1 rT6
      have hc_Relse := hc_ifR.ifZero_then
      have ec1 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc_Relse.seq_left
        (by omega) (by omega) (by omega) (by rw [hm5_T1]; omega) (by rw [hSt5.r1_eq]; omega)
      rw [hm5_T1, hSt5.r1_eq] at ec1
      let m6 := Function.update m5 rT1 (ch d + 1)
      have hm6B : MemB n m6 := memB_update hm5B (by omega)
      have hm6_BC : m6 rBaseCh = baseCh n := by dsimp only [m6]; rw [Function.update_of_ne (by omega), hSt5.rBC_eq]
      have hm6_D : m6 rDfsDepth = d := by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_D]
      have ec2 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := m6) hc_Relse.seq_right
        (by omega) (by omega) (by omega) (by omega) (by decide)
        (by rw [hm6_BC]; omega) (by rw [hm6_D]; omega) (by simp [m6]; omega) (by rw [hm6_BC, hm6_D]; exact hbc_vb)
      rw [hm6_BC, hm6_D, show m6 rT1 = ch d + 1 by simp [m6]] at ec2
      let m7 := Function.update (Function.update m6 rT6 (baseCh n + d)) (baseCh n + d) (ch d + 1)
      have hm7B : MemB n m7 := memB_update (memB_update hm6B hbc_vb) (by omega)
      have hm7_eq : ∀ a, a ≠ rI → a ≠ rIRem → a ≠ rT1 → a ≠ rT3 → a ≠ rT4 → a ≠ rT5 → a ≠ rT6 → a ≠ baseCh n + d → m7 a = m a :=
        fun a h1 h2 h3 h4 h5 h6 h7 h8 => by
          dsimp only [m7, m6]; rw [Function.update_of_ne h8, Function.update_of_ne h7, Function.update_of_ne h3, hm5_eq a h1 h2 h4 h5 h6 h7]
      have hifR := Exec.ifZero_true (B := valBound n) (m := m5) hc_ifR
        (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
        (by simp [m5, hRvy]) (ec1.seq ec2)
      have hifB := Exec.ifZero_true (B := valBound n) (m := m2) hc_ifB
        (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc, progBuildAugAndClose_len_dfs]; omega)
        (by simp [m2, hyB])
        (by convert e_mul.seq (eb2.seq (eb3.seq (by convert hifR using 1; simp [Stmt.ifNz, Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len]))) using 1
            · simp [Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc]
            · simp [Stmt.seqs, Stmt.len, stmtMul, Stmt.forRange, arrayLoad_len, arrayStore_len, Stmt.inc])
      have hSt7 : StaticInv n R B m7 := staticInv_frame hI.st hm7B
        (fun r hr => hm7_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseCh; rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 h2 => hm7_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct baseCh at *; omega))
      have hfail : ¬(yf ∉ B ∧ R vf yf = true ∧
          ∀ x, boolClosure (augAdj R B (Function.update (gPrefix (activeList R B) ch d) vf (some yf))) x x = false) :=
        fun h => hRvy h.2.1
      refine ⟨m7, 2 + (2 + (1 + (t_mul + (1 + (2 + (1 + (1 + 2))))))),
        d, Function.update ch d (ch d + 1), by unfold nonLeafCap; omega,
        by convert e1.seq (e2.seq hifB) using 1; simp [dfsTryBranchStmt, Stmt.seqs, Stmt.len, arrayLoad_len], hSt7.rZ_eq,
        mkSkipInv m7 hSt7 (by simp [m7])
          (fun r hle => hm7_eq r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by unfold baseCh; omega))
          (fun i hi => by rw [hm7_eq _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct baseCh; omega)]; exact hI.act_arr i hi)
          (fun i hi => by rw [hm7_eq _ (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega) (by omega)]; exact hI.ch_arr i (by omega))
          (fun u => by rw [hm7_eq _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG baseCh; have := u.isLt; omega)]; exact hI.pat u)
          hfail,
        stackRemIter_advance_skip R B (activeList R B) hd hy hfail,
        stackRemSum_advance_skip R B (dpCost P B) (activeList R B) hd hy hfail⟩

/-- One iteration of `dfsLoopBodyStmt` starting from `DFSInv P R B m d ch`. -/
private lemma dfsLoop_step {P_prog : List Instr} {base n d : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (hB : Antichain P B)
    (hbl : base + 900 ≤ valBound n)
    {m : ℕ → ℕ} {ch : ℕ → ℕ} (hI : DFSInv P R B m d ch)
    (hc : Contains P_prog base dfsLoopBodyStmt) :
    ∃ m' t,
      t ≤ nonLeafCap n + (if d = (activeList R B).length then dpCost P B (gPrefix (activeList R B) ch d) else 0) ∧
      Exec P_prog base dfsLoopBodyStmt.len (valBound n) m m' t ∧
      m' rZ = 0 ∧
      ((m' rDfsActive = 0 ∧ m' rAns = extensionCount P ∧
        stackRemIter R B (activeList R B) d ch = 1) ∨
       (∃ d' ch', DFSInv P R B m' d' ch' ∧
        stackRemIter R B (activeList R B) d' ch' + 1 = stackRemIter R B (activeList R B) d ch ∧
        stackRemSum R B (dpCost P B) (activeList R B) d' ch' +
            (if d = (activeList R B).length then dpCost P B (gPrefix (activeList R B) ch d) else 0) =
          stackRemSum R B (dpCost P B) (activeList R B) d ch)) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrAL : rActLen = 11 := rfl; have hrBC : rBaseCh = 13 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl; have hrT2 : rT2 = 38 := rfl
  have hr2N : r2N = 54 := rfl
  have hrAns : rAns = 7 := rfl; have hrAL : rActLen = 11 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hact_le : (activeList R B).length ≤ n := activeList_length_le R B
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hbc_vb : baseCh n + d ≤ valBound n := by
    have := hI.d_le; unfold baseCh heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  -- 1. sub rT0 rActLen rDfsDepth
  have e1 := Exec.sub (P := P_prog) (B := valBound n) (m := m) hc.seq_left
    (by omega) (by omega) (by omega) (by rw [hI.rAL_eq]; omega) (by rw [hI.rD_eq]; have := hI.d_le; omega)
  rw [hI.rAL_eq, hI.rD_eq] at e1
  let m1 := Function.update m rT0 ((activeList R B).length - d)
  have hm1B : MemB n m1 := memB_update hI.st.memB (by omega)
  have hSt1 : StaticInv n R B m1 := staticInv_frame hI.st hm1B
    (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
    (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
  have hI1 : DFSInv P R B m1 d ch := {
    st := hSt1
    d_le := hI.d_le
    rD_eq := by dsimp only [m1]; rw [Function.update_of_ne (by omega), hI.rD_eq]
    rA_eq := by dsimp only [m1]; rw [Function.update_of_ne (by omega), hI.rA_eq]
    rAL_eq := by dsimp only [m1]; rw [Function.update_of_ne (by omega), hI.rAL_eq]
    act_arr := fun i hi => by dsimp only [m1]; rw [Function.update_of_ne (by unfold baseAct; omega)]; exact hI.act_arr i hi
    ch_lt := hI.ch_lt
    ch_d_le := hI.ch_d_le
    ch_arr := fun i hi => by dsimp only [m1]; rw [Function.update_of_ne (by unfold baseCh; omega)]; exact hI.ch_arr i hi
    pat := fun u => by dsimp only [m1]; rw [Function.update_of_ne (by unfold baseG; omega)]; exact hI.pat u
    ch_ok := hI.ch_ok
    acyc := hI.acyc
    ans_eq := by dsimp only [m1]; rw [Function.update_of_ne (by omega)]; exact hI.ans_eq
  }
  have hc_if0 := hc.seq_right
  by_cases hd : d = (activeList R B).length
  · -- Leaf branch
    rcases dfsLoop_leaf hR hB (by simp [dfsTryBranchStmt_len, stmtBacktrack_len, Stmt.seqs, Stmt.len, arrayLoad_len]; omega) hI1 hd hc_if0.ifZero_then with ⟨m', t', ht', e', hm'Z, hres⟩
    have hif0 := Exec.ifZero_true (B := valBound n) (m := m1) hc_if0
      (by omega) (by simp [dfsTryBranchStmt_len, stmtBacktrack_len, progBuildAugAndClose_len_dfs, progDPRun_len_dfs, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
      (by simp [m1, hd]) e'
    refine ⟨m', 1 + (1 + t'), by rw [if_pos hd]; unfold nonLeafCap at ht' ⊢; omega,
      by convert e1.seq hif0 using 1; simp [dfsLoopBodyStmt, Stmt.seqs, Stmt.len], hm'Z, ?_⟩
    rcases hres with hdone | ⟨d', ch', hI', hiter, hcost⟩
    · exact Or.inl hdone
    · exact Or.inr ⟨d', ch', hI', hiter, by rw [if_pos hd]; exact hcost⟩
  · -- Internal branch: d < (activeList R B).length
    have hd_lt : d < (activeList R B).length := lt_of_le_of_ne hI.d_le hd
    have hce := hc_if0.ifZero_else
    -- arrayLoad rT1 rBaseCh rDfsDepth rT2
    have ei1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := m1) hce.seq_left
      (by omega) (by omega) (by omega) (by omega)
      (by rw [hSt1.rBC_eq]; omega) (by rw [hI1.rD_eq]; omega) (by rw [hSt1.rBC_eq, hI1.rD_eq]; exact hbc_vb)
      (by rw [hSt1.rBC_eq, hI1.rD_eq, hI1.ch_arr d le_rfl]; have := hI.ch_d_le; omega) (by rw [hSt1.rBC_eq, hI1.rD_eq]; unfold baseCh; omega)
    rw [hSt1.rBC_eq, hI1.rD_eq, hI1.ch_arr d le_rfl] at ei1
    let m2 := Function.update (Function.update m1 rT2 (baseCh n + d)) rT1 (ch d)
    have hm2B : MemB n m2 := memB_update (memB_update hm1B hbc_vb) (by have := hI.ch_d_le; omega)
    have hm2_N : m2 rN = n := by dsimp only [m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hSt1.rN_eq]
    -- sub rT2 rN rT1
    have ei2 := Exec.sub (P := P_prog) (B := valBound n) (m := m2) hce.seq_right.seq_left
      (by omega) (by omega) (by omega) (by rw [hm2_N]; exact hn_vb) (by simp [m2]; have := hI.ch_d_le; omega)
    rw [hm2_N, show m2 rT1 = ch d by simp [m2]] at ei2
    let m3 := Function.update m2 rT2 (n - ch d)
    have hm3B : MemB n m3 := memB_update hm2B (by omega)
    have hm3_eq : ∀ a, a ≠ rT0 → a ≠ rT1 → a ≠ rT2 → m3 a = m a := fun a h1 h2 h3 => by
      dsimp only [m3, m2, m1]; rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h1]
    have hSt3 : StaticInv n R B m3 := staticInv_frame hI.st hm3B
      (fun r hr => hm3_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
      (fun a h1 _ => hm3_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
    have hI3 : DFSInv P R B m3 d ch := {
      st := hSt3
      d_le := hI.d_le
      rD_eq := (hm3_eq rDfsDepth (by omega) (by omega) (by omega)).trans hI.rD_eq
      rA_eq := (hm3_eq rDfsActive (by omega) (by omega) (by omega)).trans hI.rA_eq
      rAL_eq := (hm3_eq rActLen (by omega) (by omega) (by omega)).trans hI.rAL_eq
      act_arr := fun i hi => (hm3_eq _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega)).trans (hI.act_arr i hi)
      ch_lt := hI.ch_lt
      ch_d_le := hI.ch_d_le
      ch_arr := fun i hi => (hm3_eq _ (by unfold baseCh; omega) (by unfold baseCh; omega) (by unfold baseCh; omega)).trans (hI.ch_arr i hi)
      pat := fun u => (hm3_eq _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega)).trans (hI.pat u)
      ch_ok := hI.ch_ok
      acyc := hI.acyc
      ans_eq := by rw [hm3_eq rAns (by omega) (by omega) (by omega)]; exact hI.ans_eq
    }
    have hc_ifn := hce.seq_right.seq_right
    by_cases hch : ch d = n
    · -- ch d = n: backtrack
      rcases dfsLoop_internal_done (by simp [dfsTryBranchStmt_len, Stmt.seqs, Stmt.len, arrayLoad_len]; omega) hI3 hd_lt hch hc_ifn.ifZero_then with ⟨m', t', ht', e', hm'Z, hres⟩
      have hifn := Exec.ifZero_true (B := valBound n) (m := m3) hc_ifn
        (by omega) (by simp [dfsTryBranchStmt_len, stmtBacktrack_len, Stmt.len, arrayLoad_len]; omega)
        (by simp [m3, hch]) e'
      have hif0 := Exec.ifZero_false (B := valBound n) (m := m1) (m' := m') hc_if0
        (by omega) (by omega) (by simp [dfsTryBranchStmt_len, stmtBacktrack_len, progBuildAugAndClose_len_dfs, progDPRun_len_dfs, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
        (by simp [m1]; omega) (hm1B _) hm'Z (ei1.seq (ei2.seq hifn))
      refine ⟨m', 1 + (1 + (2 + (1 + (1 + t'))) + 1), by rw [if_neg hd]; unfold nonLeafCap; omega,
        by convert e1.seq hif0 using 1; simp [dfsLoopBodyStmt, Stmt.seqs, Stmt.len], hm'Z, ?_⟩
      rcases hres with hdone | ⟨d', ch', hI', hiter, hcost⟩
      · exact Or.inl hdone
      · exact Or.inr ⟨d', ch', hI', hiter, by rw [if_neg hd, Nat.add_zero]; exact hcost⟩
    · -- ch d < n: try branch
      have hy : ch d < n := lt_of_le_of_ne hI.ch_d_le hch
      have hm3_T1 : m3 rT1 = ch d := by dsimp only [m3]; rw [Function.update_of_ne (by omega)]; simp [m2]
      rcases dfsLoop_internal_try hR (by simp [Stmt.len, arrayLoad_len]; omega) hI3 hd_lt hy hm3_T1 hc_ifn.ifZero_else with
        ⟨m', t', d', ch', ht', e', hm'Z, hI', hiter, hcost⟩
      have hifn := Exec.ifZero_false (B := valBound n) (m := m3) (m' := m') hc_ifn
        (by omega) (by omega) (by simp [dfsTryBranchStmt_len, stmtBacktrack_len, Stmt.len, arrayLoad_len]; omega)
        (by simp [m3]; omega) (hm3B _) hm'Z e'
      have hif0 := Exec.ifZero_false (B := valBound n) (m := m1) (m' := m') hc_if0
        (by omega) (by omega) (by simp [dfsTryBranchStmt_len, stmtBacktrack_len, progBuildAugAndClose_len_dfs, progDPRun_len_dfs, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
        (by simp [m1]; omega) (hm1B _) hm'Z (ei1.seq (ei2.seq hifn))
      exact ⟨m', 1 + (1 + (2 + (1 + (1 + t' + 1))) + 1), by rw [if_neg hd]; unfold nonLeafCap at ht' ⊢; omega,
        by convert e1.seq hif0 using 1; simp [dfsLoopBodyStmt, Stmt.seqs, Stmt.len], hm'Z,
        Or.inr ⟨d', ch', hI', hiter, by rw [if_neg hd, Nat.add_zero]; exact hcost⟩⟩

/-- Induction on `k = stackRemIter R B (activeList R B) d ch` for the DFS `whileNz` loop. -/
private lemma hoare_dfsLoop_ind {P_prog : List Instr} {base n : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (hB : Antichain P B)
    (hbl : base + 910 ≤ valBound n)
    (hc : Contains P_prog base (.whileNz rZ rDfsActive dfsLoopBodyStmt)) :
    ∀ k m d ch,
      DFSInv P R B m d ch →
      stackRemIter R B (activeList R B) d ch = k →
      ∃ m' t,
        t ≤ k * (nonLeafCap n + 2) + stackRemSum R B (dpCost P B) (activeList R B) d ch + 1 ∧
        Exec P_prog base (Stmt.whileNz rZ rDfsActive dfsLoopBodyStmt).len (valBound n) m m' t ∧
        m' rAns = extensionCount P ∧ m' rZ = 0 := by
  have hB1000 := valBound_ge_1000 n
  have hrZ : rZ = 1 := rfl; have hrA : rDfsActive = 19 := rfl
  intro k
  induction k with
  | zero =>
    intro m d ch hI hk0
    have hpos := stackRemIter_pos R B (activeList R B) d ch hI.ch_d_le
    omega
  | succ k ih =>
    intro m d ch hI hk
    rcases dfsLoop_step hR hB (by omega) hI hc.whileNz_body with ⟨m1, t1, ht1, e1, hm1Z, hres⟩
    rcases hres with ⟨hm1A, hm1Ans, hiter1⟩ | ⟨d', ch', hI', hiter', hcost'⟩
    · have e_stop := Exec.whileNz_exit (B := valBound n) (m := m1) hc (by omega)
        (by simp [Stmt.len, dfsLoopBodyStmt_len]; omega) hm1A
      have e_tot := Exec.whileNz_step (B := valBound n) (m := m) (m₁ := m1) (m₂ := m1) hc
        (by omega) (by omega) (by simp [Stmt.len, dfsLoopBodyStmt_len]; omega)
        (by rw [hI.rA_eq]; omega) (hI.st.memB _) hm1Z e1 e_stop
      refine ⟨m1, 1 + t1 + 1 + 1, ?_, e_tot, hm1Ans, hm1Z⟩
      by_cases hd : d = (activeList R B).length
      · rw [if_pos hd] at ht1
        have hcost_le : dpCost P B (gPrefix (activeList R B) ch d) ≤
            stackRemSum R B (dpCost P B) (activeList R B) d ch := by
          unfold stackRemSum; rw [hd, dfsRemFrom_leaf, ← hd]; omega
        have hmul : (k + 1) * (nonLeafCap n + 2) = k * (nonLeafCap n + 2) + (nonLeafCap n + 2) := by ring
        omega
      · rw [if_neg hd, Nat.add_zero] at ht1
        have hmul : (k + 1) * (nonLeafCap n + 2) = k * (nonLeafCap n + 2) + (nonLeafCap n + 2) := by ring
        omega
    · rcases ih m1 d' ch' hI' (by omega) with ⟨m2, t2, ht2, e2, hm2Ans, hm2Z⟩
      have e_tot := Exec.whileNz_step (B := valBound n) (m := m) (m₁ := m1) (m₂ := m2) hc
        (by omega) (by omega) (by simp [Stmt.len, dfsLoopBodyStmt_len]; omega)
        (by rw [hI.rA_eq]; omega) (hI.st.memB _) hm1Z e1 e2
      refine ⟨m2, 1 + t1 + 1 + t2, ?_, e_tot, hm2Ans, hm2Z⟩
      have hmul : (k + 1) * (nonLeafCap n + 2) = k * (nonLeafCap n + 2) + (nonLeafCap n + 2) := by ring
      omega

/-- Total `dpCost` over all compatible patterns is bounded by `O(n^4) * (1 + totalStates P B)`. -/
private lemma dfsTreeSum_dpCost_le {n : ℕ} {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (B : Finset (Fin n)) :
    dfsTreeSum R B (dpCost P B) (activeList R B) (fun _ => none) ≤
      (1 + totalStates P B) * ((n + 1) * (56 * n * n * n + 330 * n * n + 430 * n + 380) + 16 * n * n + 70 * n + 60) := by
  have hsub_tr : ∀ {r s : Fin n → Fin n → Prop}, (∀ a b, r a b → s a b) →
      ∀ {a b}, Relation.TransGen r a b → Relation.TransGen s a b := by
    intro r s hrs a b h; induction h with | single h => exact .single (hrs _ _ h) | tail _ h ih => exact ih.tail (hrs _ _ h)
  have hcov : (∅ : Finset (Fin n)) ∪ (activeList R B).toFinset = active P B := by
    ext v; simp [mem_activeList_iff hR]
  rw [dfsTreeSum_eq_sum_compatible hR B (dpCost P B) (activeList R B) ∅ (fun _ => none)
      (activeList_nodup R B) (Finset.disjoint_empty_left _) hcov
      (fun v => ⟨fun h => by simp at h, fun _ => rfl⟩)
      (by intro x hcyc
          have hsub : ∀ a b, augmented P B (fun _ => none) a b → P.lt a b := by
            intro a b hab; rcases hab with hlt | ⟨_, _, hgv, _, _⟩
            · exact hlt
            · cases hgv
          have htrans : ∀ a b, Relation.TransGen P.lt a b → P.lt a b := by
            intro a b h; induction h with | single h => exact h | tail _ h ih => exact lt_trans ih h
          exact lt_irrefl x (htrans x x (hsub_tr hsub hcyc)))]
  have hbij : ∑ g' ∈ Finset.univ.filter (fun g' : Fin n → Option (Fin n) =>
      Compatible P B g' ∧ ∀ u ∈ (∅ : Finset (Fin n)), g' u = none), dpCost P B g' =
      ∑ g : {g : Fin n → Option (Fin n) // Compatible P B g}, dpCost P B g.1 := by
    symm
    refine Finset.sum_bij (fun g _ => g.1) (fun g _ => by simp [g.2])
      (fun g₁ _ g₂ _ h => Subtype.ext h)
      (fun g hg => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg; exact ⟨⟨g, hg.1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij]
  let K := 56 * n * n * n + 330 * n * n + 420 * n + 340
  let C0 := (n + 1) * (10 * n + 40) + 16 * n * n + 70 * n + 60
  have hsum_eq : ∑ g : {g : Fin n → Option (Fin n) // Compatible P B g}, dpCost P B g.1 =
      (n + 1) * K * totalStates P B + C0 * numCompatible P B := by
    have hterm : ∀ g : {g : Fin n → Option (Fin n) // Compatible P B g},
        dpCost P B g.1 = (n + 1) * K * (dpStates P B g.1 g.2).card + C0 := fun g => by
      simp only [dpCost, g.2, ↓reduceDIte, K, C0]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
    unfold totalStates numCompatible patternSum
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    ring
  rw [hsum_eq]
  have hnc := numCompatible_le_totalStates P B
  have h1 : C0 * numCompatible P B ≤ C0 * totalStates P B := Nat.mul_le_mul_left C0 hnc
  have h2 : (n + 1) * K * totalStates P B + C0 * totalStates P B =
      totalStates P B * ((n + 1) * (56 * n * n * n + 330 * n * n + 430 * n + 380) + 16 * n * n + 70 * n + 60) := by
    dsimp only [K, C0]; ring
  have h3 := Nat.mul_le_mul_right ((n + 1) * (56 * n * n * n + 330 * n * n + 430 * n + 380) + 16 * n * n + 70 * n + 60) (Nat.le_add_left (totalStates P B) 1)
  omega

/-- Top-level Hoare triple for `progDFSRun`: computes `extensionCount P` in `rAns`
    in `O(n^5 * (1 + totalStates P B))` RAM steps. -/
theorem hoare_dfsRun {P_prog : List Instr} {base n : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (hB : Antichain P B)
    (hbl : base + 980 ≤ valBound n) :
    Hoare P_prog base (valBound n) progDFSRun
      (fun m => StaticInv n R B m)
      (fun m => m rAns = extensionCount P ∧ m rZ = 0)
      ((1 + totalStates P B) * (17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600) +
        16 * n * n + 40 * n + 30) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrAns : rAns = 7 := rfl; have hrBA : rBaseAct = 10 := rfl; have hrAL : rActLen = 11 := rfl
  have hrBG : rBaseG = 12 := rfl; have hrBC : rBaseCh = 13 := rfl
  have hrD : rDfsDepth = 18 := rfl; have hrA : rDfsActive = 19 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl; have hrT0 : rT0 = 36 := rfl
  have hr2N : r2N = 54 := rfl
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hbg_vb : baseG n + n ≤ valBound n := by unfold baseG heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbc_vb : baseCh n ≤ valBound n := by unfold baseCh heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  intro hc_raw m hSt
  have hc : Contains P_prog base dfsRunGroupedStmt := fun k hk => by
    have := hc_raw k (by rw [progDFSRun_len_eq]; exact hk)
    rwa [progDFSRun_compile_eq] at this
  -- 1. buildActiveListStmt
  have hba := hoare_buildActiveList (P_prog := P_prog) (base := base) (n := n) (R := R) (B := B) (m0 := m) (by omega)
  rcases hba hc.seq_left m ⟨hSt, fun _ => rfl⟩ with ⟨m1, t_ba, ht_ba, e_ba, hSt1, hm1AL, hm1Arr, _⟩
  -- 2. forRange rI = 0..n-1: g[i] := n
  have hfor_g := Hoare.forRange (P := P_prog) (base := base + 34) (rZ := rZ) (r1 := r1)
    (idx := rI) (rem := rIRem) (lim := rN) (B := valBound n) (N := n) (stepCap := 2)
    (body := .arrayStore rBaseG rI rN rT0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_vb
    (by rw [arrayStore_len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k mk => StaticInv n R B mk ∧ mk rActLen = (activeList R B).length ∧
      (∀ i (hi : i < (activeList R B).length), mk (baseAct n + i) = (activeList R B)[i].val) ∧
      (∀ u : Fin n, u.val < k → mk (baseG n + u.val) = n))
    (hInv_init := fun mk ⟨hStk, hALk, hArrk, hGk⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mk rI 0) rIRem n) :=
        memB_update (memB_update hStk.memB (by omega)) hn_vb
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update mk rI 0) rIRem n a = mk a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hStk hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hheq _ (by omega) (by omega), hALk],
        fun i hi => by rw [hheq _ (by unfold baseAct; omega) (by unfold baseAct; omega)]; exact hArrk i hi,
        fun u hu => by rw [hheq _ (by unfold baseG; omega) (by unfold baseG; omega)]; exact hGk u hu⟩)
    (hInv_step := fun k hk mk ⟨hStk, hALk, hArrk, hGk⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mk rI (k + 1)) rIRem (n - k - 1)) :=
        memB_update (memB_update hStk.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update mk rI (k + 1)) rIRem (n - k - 1) a = mk a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hStk hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hheq _ (by omega) (by omega), hALk],
        fun i hi => by rw [hheq _ (by unfold baseAct; omega) (by unfold baseAct; omega)]; exact hArrk i hi,
        fun u hu => by rw [hheq _ (by unfold baseG; omega) (by unfold baseG; omega)]; exact hGk u hu⟩)
    (hbody := fun k hk hcb mk ⟨⟨hStk, hALk, hArrk, hGk⟩, hmI, hmIR, _, _⟩ => by
      have est := Exec.arrayStore (P := P_prog) (B := valBound n) (m := mk) hcb
        (by omega) (by omega) (by omega) (by omega) (by decide)
        (by rw [hStk.rBG_eq]; omega) (by rw [hmI]; omega) (by rw [hStk.rN_eq]; exact hn_vb)
        (by rw [hStk.rBG_eq, hmI]; omega)
      rw [hStk.rBG_eq, hmI, hStk.rN_eq] at est
      let mk' := Function.update (Function.update mk rT0 (baseG n + k)) (baseG n + k) n
      have hmk'B : MemB n mk' := memB_update (memB_update hStk.memB (by omega)) hn_vb
      have hmk'_eq : ∀ a, a ≠ rT0 → a ≠ baseG n + k → mk' a = mk a := fun a h1 h2 => by
        dsimp only [mk']; rw [Function.update_of_ne h2, Function.update_of_ne h1]
      have hStk' : StaticInv n R B mk' := staticInv_frame hStk hmk'B
        (fun r hr => hmk'_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseG; rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 h2 => hmk'_eq a (by unfold baseR at h1; omega) (by unfold baseAct baseG at *; omega))
      exact ⟨mk', 2, le_rfl, est,
        ⟨hStk', by rw [hmk'_eq _ (by omega) (by unfold baseG; omega), hALk],
         fun i hi => by rw [hmk'_eq _ (by unfold baseAct; omega) (by unfold baseAct baseG; have := activeList_length_le R B; omega)]; exact hArrk i hi,
         fun u hu => by
           by_cases huk : u.val = k
           · rw [huk]; simp [mk']
           · rw [hmk'_eq _ (by unfold baseG; omega) (by omega)]; exact hGk u (by omega)⟩,
        by rw [hmk'_eq _ (by omega) (by unfold baseG; omega), hmI],
        by rw [hmk'_eq _ (by omega) (by unfold baseG; omega), hmIR],
        hStk'.rZ_eq, hStk'.r1_eq⟩)
  rcases hfor_g (by simpa [buildActiveListStmt_len, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_left) m1
    ⟨⟨hSt1, hm1AL, hm1Arr, fun _ hu => absurd hu (Nat.not_lt_zero _)⟩, hSt1.rN_eq, hSt1.rZ_eq, hSt1.r1_eq⟩ with
    ⟨m2, t_g, ht_g, e_g, ⟨hSt2, hm2AL, hm2Arr, hm2G⟩, _, _, _, _⟩
  -- 3..6: store rBaseCh rZ; const rDfsDepth 0; const rDfsActive 1; const rAns 0
  have hc2 := hc.seq_right.seq_right
  have es1 := Exec.store (P := P_prog) (B := valBound n) (m := m2) hc2.seq_left
    (by omega) (by omega) (by rw [hSt2.rBC_eq]; exact hbc_vb) (by rw [hSt2.rZ_eq]; omega)
  rw [hSt2.rBC_eq, hSt2.rZ_eq] at es1
  let m3 := Function.update m2 (baseCh n) 0
  have hm3B : MemB n m3 := memB_update hSt2.memB (by omega)
  have es2 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc2.seq_right.seq_left (by omega) (by omega)
  let m4 := Function.update m3 rDfsDepth 0
  have hm4B : MemB n m4 := memB_update hm3B (by omega)
  have es3 := Exec.const (P := P_prog) (B := valBound n) (m := m4) hc2.seq_right.seq_right.seq_left (by omega) (by omega)
  let m5 := Function.update m4 rDfsActive 1
  have hm5B : MemB n m5 := memB_update hm4B (by omega)
  have es4 := Exec.const (P := P_prog) (B := valBound n) (m := m5) hc2.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m6 := Function.update m5 rAns 0
  have hm6B : MemB n m6 := memB_update hm5B (by omega)
  have hm6_eq : ∀ a, a ≠ rAns → a ≠ rDfsActive → a ≠ rDfsDepth → a ≠ baseCh n → m6 a = m2 a := fun a h1 h2 h3 h4 => by
    dsimp only [m6, m5, m4, m3]
    rw [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4]
  have hSt6 : StaticInv n R B m6 := staticInv_frame hSt2 hm6B
    (fun r hr => hm6_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseCh; rcases hr with ⟨_, _, _⟩ | _ <;> omega))
    (fun a h1 h2 => hm6_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct baseCh at *; omega))
  -- 7. whileNz rZ rDfsActive dfsLoopBodyStmt
  have hI_init : DFSInv P R B m6 0 (fun _ => 0) := {
    st := hSt6
    d_le := Nat.zero_le _
    rD_eq := by dsimp only [m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m4]
    rA_eq := by dsimp only [m6]; rw [Function.update_of_ne (by omega)]; simp [m5]
    rAL_eq := (hm6_eq rActLen (by omega) (by omega) (by omega) (by unfold baseCh; omega)).trans hm2AL
    act_arr := fun i hi => (hm6_eq _ (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct; omega) (by unfold baseAct baseCh; have := activeList_length_le R B; omega)).trans (hm2Arr i hi)
    ch_lt := fun _ hi => absurd hi (Nat.not_lt_zero _)
    ch_d_le := Nat.zero_le _
    ch_arr := fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; dsimp only [m6, m5, m4, m3]
      rw [Nat.add_zero, Function.update_of_ne (by unfold baseCh; omega), Function.update_of_ne (by unfold baseCh; omega),
          Function.update_of_ne (by unfold baseCh; omega), Function.update_self]
    pat := fun u => by
      rw [gPrefix_zero, hm6_eq _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG baseCh; have := u.isLt; omega)]
      exact hm2G u u.isLt
    ch_ok := fun _ hi => absurd hi (Nat.not_lt_zero _)
    acyc := by
      rw [gPrefix_zero]
      intro x hcyc
      have hsub : ∀ a b, augmented P B (fun _ => none) a b → P.lt a b := by
        intro a b hab; rcases hab with hlt | ⟨_, _, hgv, _, _⟩
        · exact hlt
        · cases hgv
      have htrans : ∀ a b, Relation.TransGen P.lt a b → P.lt a b := by
        intro a b h; induction h with | single h => exact h | tail _ h ih => exact lt_trans ih h
      have hmono : ∀ a b, Relation.TransGen (augmented P B (fun _ => none)) a b → Relation.TransGen P.lt a b := by
        intro a b h; induction h with | single h => exact .single (hsub _ _ h) | tail _ h ih => exact ih.tail (hsub _ _ h)
      exact lt_irrefl x (htrans x x (hmono x x hcyc))
    ans_eq := by
      simp only [m6, Function.update_self, zero_add, stackRemSum, Finset.range_zero, Finset.sum_empty, add_zero,
        gPrefix_zero, dfsRemFrom_zero, List.drop_zero]
      exact dfsTreeSum_activeList hR B hB (dpEval P B) (fun g hg => by simp [dpEval, hg])
  }
  have hc_wh : Contains P_prog (base + 34 + 8 + 4) (.whileNz rZ rDfsActive dfsLoopBodyStmt) := by
    simpa [buildActiveListStmt_len, forRange_len, arrayStore_len, Stmt.len, Nat.add_assoc] using
      hc2.seq_right.seq_right.seq_right.seq_right
  rcases hoare_dfsLoop_ind hR hB (by omega) hc_wh
      (stackRemIter R B (activeList R B) 0 (fun _ => 0)) m6 0 (fun _ => 0) hI_init rfl with
    ⟨m_end, t_wh, ht_wh, e_wh, hm_end_ans, hm_end_Z⟩
  -- Time bound algebra
  have hiter_bound : stackRemIter R B (activeList R B) 0 (fun _ => 0) ≤ (n + 1) * (n + 1) * (1 + totalStates P B) := by
    simp only [stackRemIter, Finset.range_zero, Finset.sum_empty, add_zero, gPrefix_zero,
      dfsIterRemFrom_zero, List.drop_zero]
    calc dfsIterCount R B (activeList R B) (fun _ => none)
        ≤ (n + 1) * dfsTreeNodes R B (activeList R B) (fun _ => none) := dfsIterCount_le R B _ _
      _ ≤ (n + 1) * ((n + 1) * numCompatible P B) := Nat.mul_le_mul_left _ (dfsTreeNodes_activeList_le hR B hB)
      _ = (n + 1) * (n + 1) * numCompatible P B := by ring
      _ ≤ (n + 1) * (n + 1) * (1 + totalStates P B) := Nat.mul_le_mul_left _ (le_trans (numCompatible_le_totalStates P B) (Nat.le_add_left _ 1))
  have hcost_bound : stackRemSum R B (dpCost P B) (activeList R B) 0 (fun _ => 0) ≤
      (1 + totalStates P B) * ((n + 1) * (56 * n * n * n + 330 * n * n + 430 * n + 380) + 16 * n * n + 70 * n + 60) := by
    simp only [stackRemSum, Finset.range_zero, Finset.sum_empty, add_zero, gPrefix_zero,
      dfsRemFrom_zero, List.drop_zero]
    exact dfsTreeSum_dpCost_le hR B
  have ht_all : t_ba + (t_g + (1 + (1 + (1 + (1 + t_wh))))) ≤
      (1 + totalStates P B) * (17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600) +
        16 * n * n + 40 * n + 30 := by
    have hmul_iter : stackRemIter R B (activeList R B) 0 (fun _ => 0) * (nonLeafCap n + 2) ≤
        (1 + totalStates P B) * ((n + 1) * (n + 1) * (nonLeafCap n + 2)) := by
      calc stackRemIter R B (activeList R B) 0 (fun _ => 0) * (nonLeafCap n + 2)
          ≤ (n + 1) * (n + 1) * (1 + totalStates P B) * (nonLeafCap n + 2) := Nat.mul_le_mul_right _ hiter_bound
        _ = (1 + totalStates P B) * ((n + 1) * (n + 1) * (nonLeafCap n + 2)) := by ring
    have hpoly : (n + 1) * (n + 1) * (nonLeafCap n + 2) +
        ((n + 1) * (56 * n * n * n + 330 * n * n + 430 * n + 380) + 16 * n * n + 70 * n + 60) ≤
        17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600 := by
      unfold nonLeafCap
      have h1 : (n + 1) * (n + 1) * (16 * n * n * n + 70 * n * n + 70 * n + 85 + 2) +
          ((n + 1) * (56 * n * n * n + 330 * n * n + 430 * n + 380) + 16 * n * n + 70 * n + 60) =
          16 * n ^ 5 + 158 * n ^ 4 + 612 * n ^ 3 + 1073 * n ^ 2 + 1124 * n + 527 := by ring
      rw [h1]
      have h5 : 16 * n ^ 5 ≤ 17 * n ^ 5 := Nat.mul_le_mul_right _ (by omega)
      have h4 : 158 * n ^ 4 ≤ 180 * n ^ 4 := Nat.mul_le_mul_right _ (by omega)
      have h3 : 612 * n ^ 3 ≤ 800 * n ^ 3 := Nat.mul_le_mul_right _ (by omega)
      have h2 : 1073 * n ^ 2 ≤ 1500 * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
      omega
    have hsum_ts : stackRemIter R B (activeList R B) 0 (fun _ => 0) * (nonLeafCap n + 2) +
        stackRemSum R B (dpCost P B) (activeList R B) 0 (fun _ => 0) ≤
        (1 + totalStates P B) * (17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600) := by
      calc _ ≤ (1 + totalStates P B) * ((n + 1) * (n + 1) * (nonLeafCap n + 2)) +
              (1 + totalStates P B) * ((n + 1) * (56 * n * n * n + 330 * n * n + 430 * n + 380) + 16 * n * n + 70 * n + 60) :=
            Nat.add_le_add hmul_iter hcost_bound
        _ = (1 + totalStates P B) * (((n + 1) * (n + 1) * (nonLeafCap n + 2)) +
              ((n + 1) * (56 * n * n * n + 330 * n * n + 430 * n + 380) + 16 * n * n + 70 * n + 60)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hpoly
    have htg : n * (2 + 4) + 3 = 6 * n + 3 := by ring
    have h1516 : 15 * n * n ≤ 16 * n * n := by nlinarith
    omega
  have e_tail := es1.seq (es2.seq (es3.seq (es4.seq (by convert e_wh using 1; simp [buildActiveListStmt_len, forRange_len, arrayStore_len, Stmt.len]))))
  have e_all : Exec P_prog base dfsRunGroupedStmt.len (valBound n) m m_end (t_ba + (t_g + (1 + (1 + (1 + (1 + t_wh)))))) := by
    have e2 := e_g.seq (by convert e_tail using 1; simp [buildActiveListStmt_len, forRange_len, arrayStore_len, Stmt.len])
    convert e_ba.seq (by convert e2 using 1; simp [buildActiveListStmt_len]) using 1
    simp [dfsRunGroupedStmt, Stmt.len]
  exact ⟨m_end, _, ht_all, by rw [progDFSRun_len_eq]; exact e_all, hm_end_ans, hm_end_Z⟩

/-! ## Section 5: Top-Level `hoare_deadlineDP` -/

private lemma progSetupDP_len : progSetupDP.len = 24 := by decide

/-- Top-level Hoare triple for `progDeadlineDP`:
    given `m rN = n`, `R` at `baseR n`, and `B` at `baseB n`, computes `extensionCount P` in `rAns`
    in `O(n^5 * (1 + totalStates P B))` RAM steps. -/
theorem hoare_deadlineDP {P_prog : List Instr} {base n : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (hB : Antichain P B)
    (hbl : base + 1020 ≤ valBound n) :
    Hoare P_prog base (valBound n) progDeadlineDP
      (fun m => MemB n m ∧ m rN = n ∧
        (∀ u v : Fin n, m (baseR n + u.val * n + v.val) = if R u v then 1 else 0) ∧
        (∀ u : Fin n, m (baseB n + u.val) = if u ∈ B then 1 else 0))
      (fun m => m rAns = extensionCount P ∧ m rZ = 0)
      ((1 + totalStates P B) * (17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600) +
        16 * n * n + 50 * n + 60) := by
  intro hc m ⟨hmB, hmN, hR_enc, hB_enc⟩
  have hsu := hoare_setupDP (P_prog := P_prog) (base := base) (n := n) (R := R) (B := B) (m0 := m) (by omega)
  rcases hsu hc.seq_left m ⟨hmB, hmN, hR_enc, hB_enc, fun _ => rfl⟩ with
    ⟨m1, t_su, ht_su, e_su, hSt1, _, _⟩
  have hdfs := hoare_dfsRun (P_prog := P_prog) (base := base + 24) (n := n)
    (P := P) (R := R) (B := B) hR hB (by omega)
  rcases hdfs (by simpa [progSetupDP_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right) m1 hSt1 with
    ⟨m2, t_dfs, ht_dfs, e_dfs, hm2Ans, hm2Z⟩
  have e_all : Exec P_prog base progDeadlineDP.len (valBound n) m m2 (t_su + t_dfs) := by
    convert e_su.seq (by convert e_dfs using 1; simp [progSetupDP_len]) using 1
    simp [progDeadlineDP, Stmt.seqs, Stmt.len]
  have ht_all : t_su + t_dfs ≤
      (1 + totalStates P B) * (17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600) +
        16 * n * n + 50 * n + 60 := by
    omega
  exact ⟨m2, t_su + t_dfs, ht_all, e_all, hm2Ans, hm2Z⟩

end DeadlineDPRAM


