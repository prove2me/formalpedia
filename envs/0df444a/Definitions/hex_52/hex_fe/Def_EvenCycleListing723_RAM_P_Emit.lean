-- Prove2me | Definitions.hex_52.hex_fe.Def_EvenCycleListing723_RAM_P_Emit
-- name    : EvenCycleListing723_RAM_P_Emit
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:47:58.905961+00:00
-- url     : https://prove2.me/theorems/52fefe03-bef3-44f0-a794-a544ba948b39
-- title:
--   Proofs: canonical output and the first-row test
-- statement:
--   The emitted list is the platform's canonical form (rotation from the minimum towards the smaller neighbour), and the completion test emits exactly when no earlier row makes the path colorful in either direction.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_31.hex_9a.Def_EvenCycleListing723_RAM_Help

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace ECL
open Light EvenCycleListing723.Main

section canon
variable {n : ℕ}

theorem emit_cmp_gt0 {y W : List (Fin n)} (hy : 1 ≤ y.length) (hW : 1 ≤ W.length)
    (h : (W[0]'(by omega)).val < (y[0]'(by omega)).val) : compare y W = .gt := by
  match y, W, hy, hW with
  | a :: ys, b :: ws, _, _ =>
    simp only [List.getElem_cons_zero] at h
    rw [List.compare_cons_cons]
    have : compare a b = .gt := Nat.compare_eq_gt.mpr h
    rw [this]; rfl

theorem emit_cmp_gt1 {y W : List (Fin n)} (hy : 2 ≤ y.length) (hW : 2 ≤ W.length)
    (h0 : y[0]'(by omega) = W[0]'(by omega))
    (h : (W[1]'(by omega)).val < (y[1]'(by omega)).val) : compare y W = .gt := by
  match y, W, hy, hW with
  | a :: a' :: ys, b :: b' :: ws, _, _ =>
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0 h
    subst h0
    rw [List.compare_cons_cons, List.compare_cons_cons]
    have h1 : compare a' b' = .gt := Nat.compare_eq_gt.mpr h
    have h2 : compare a a = .eq := Nat.compare_eq_eq.mpr rfl
    rw [h1, h2]; rfl

theorem emit_bne_gt (o : Ordering) : (o != Ordering.gt) = o.isLE := by cases o <;> rfl

theorem emit_head_mergeSort (l : List (List (Fin n))) (W : List (Fin n)) (hW : W ∈ l)
    (hgt : ∀ y ∈ l, y ≠ W → compare y W = .gt) :
    (l.mergeSort (fun a b => (compare a b != Ordering.gt))).headD [] = W := by
  have hp := List.pairwise_mergeSort (le := fun a b : List (Fin n) => (compare a b != Ordering.gt))
    (by
      intro a b c hab hbc
      rw [emit_bne_gt] at *
      exact Std.TransCmp.isLE_trans hab hbc)
    (by
      intro a b
      rw [emit_bne_gt, emit_bne_gt]
      cases h : compare a b
      · rfl
      · rfl
      · have := Std.OrientedCmp.gt_iff_lt.mp h
        rw [this]; rfl) l
  have hmem : ∀ x, x ∈ l.mergeSort (fun a b => (compare a b != Ordering.gt)) ↔ x ∈ l :=
    fun x => List.mem_mergeSort
  generalize l.mergeSort (fun a b => (compare a b != Ordering.gt)) = S at hp hmem
  match S, hp, hmem with
  | [], _, hm => exact absurd ((hm W).2 hW) (by simp)
  | h :: t, hp, hm =>
    simp only [List.headD_cons]
    by_contra hne
    have hWt : W ∈ t := by
      rcases List.mem_cons.1 ((hm W).2 hW) with h1 | h1
      · exact absurd h1.symm hne
      · exact h1
    have h1 := List.rel_of_pairwise_cons hp hWt
    have h2 := hgt h ((hm h).1 (by simp)) hne
    simp [h2] at h1

/-- The index of the `j`-th written entry. -/
def emit_g (dir : Bool) (pos N j : ℕ) : ℕ :=
  if dir then (if pos + j < N then pos + j else pos + j - N) else (if j ≤ pos then pos - j else pos + N - j)

theorem emit_g_lt {dir : Bool} {pos N j : ℕ} (hpos : pos < N) (hj : j < N) : emit_g dir pos N j < N := by
  unfold emit_g; split_ifs <;> omega

def emit_nx (pos N : ℕ) : ℕ := if pos + 1 = N then 0 else pos + 1
def emit_pv (pos N : ℕ) : ℕ := if pos = 0 then N - 1 else pos - 1

theorem emit_nx_lt {pos N : ℕ} (h : pos < N) : emit_nx pos N < N := by unfold emit_nx; split_ifs <;> omega
theorem emit_pv_lt {pos N : ℕ} (h : pos < N) : emit_pv pos N < N := by unfold emit_pv; split_ifs <;> omega

theorem emit_getElem_congr {α : Type*} (l : List α) {i j : ℕ} (h : i = j) (hi : i < l.length) :
    l[i] = l[j]'(h ▸ hi) := by subst h; rfl

theorem emit_mod2 {a b N : ℕ} (ha : a < N) (hb : b < N) :
    (a + b) % N = if a + b < N then a + b else a + b - N := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The written list. -/
def emit_W (p : List (Fin n)) (dir : Bool) (pos : ℕ) (hpos : pos < p.length) : List (Fin n) :=
  List.ofFn (fun j : Fin p.length => p[emit_g dir pos p.length j]'(emit_g_lt hpos j.2))

theorem emit_canonical (p : List (Fin n)) (hN : 3 ≤ p.length) (hnd : p.Nodup) (pos : ℕ)
    (hpos : pos < p.length) (hmin : ∀ i (h : i < p.length), (p[pos]).val ≤ (p[i]).val) (dir : Bool)
    (hdir : dir = decide ((p[emit_nx pos p.length]'(emit_nx_lt hpos)).val <
      (p[emit_pv pos p.length]'(emit_pv_lt hpos)).val)) :
    canonical p = emit_W p dir pos hpos := by
  set N := p.length with hNdef
  set W := emit_W p dir pos hpos with hWdef
  have hWlen : W.length = N := by simp [W, emit_W, N]
  have hW0 : W[0]'(by omega) = p[pos] := by
    simp only [W, emit_W, List.getElem_ofFn]
    exact emit_getElem_congr p (by unfold emit_g; split_ifs <;> omega) _
  have hW1 : W[1]'(by omega) = p[if dir then emit_nx pos N else emit_pv pos N]'(by
      split_ifs; exact emit_nx_lt hpos; exact emit_pv_lt hpos) := by
    simp only [W, emit_W, List.getElem_ofFn]
    exact emit_getElem_congr p (by unfold emit_g emit_nx emit_pv; split_ifs <;> omega) _
  -- the two rotations starting at the minimum
  have hR1 : dir = true → W = p.rotate pos := by
    intro hd
    apply List.ext_getElem (by simp [hWlen, N])
    intro j h1 h2
    simp only [W, emit_W, List.getElem_ofFn, List.getElem_rotate]
    refine emit_getElem_congr p ?_ _
    have hj : j < N := by simpa [hWlen] using h1
    rw [add_comm, emit_mod2 hpos hj]
    simp only [emit_g, hd, if_true]
    split_ifs <;> omega
  have hR2 : dir = false → W = p.reverse.rotate (N - 1 - pos) := by
    intro hd
    apply List.ext_getElem (by simp [hWlen, N])
    intro j h1 h2
    simp only [W, emit_W, List.getElem_ofFn, List.getElem_rotate, List.getElem_reverse,
      List.length_reverse]
    refine emit_getElem_congr p ?_ _
    have hj : j < N := by simpa [hWlen] using h1
    rw [emit_mod2 hj (by omega : N - 1 - pos < N)]
    simp only [emit_g, hd, Bool.false_eq_true, if_false]
    split_ifs <;> omega
  unfold canonical
  apply emit_head_mergeSort
  · rw [List.mem_flatMap]
    cases hd : dir
    · exact ⟨N - 1 - pos, List.mem_range.2 (by omega), by simp [hR2 hd]⟩
    · exact ⟨pos, List.mem_range.2 hpos, by simp [hR1 hd]⟩
  · intro y hy hne
    rw [List.mem_flatMap] at hy
    obtain ⟨i, hi, hy⟩ := hy
    rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · -- y = p.rotate i
      have hy0 : (p.rotate i)[0]'(by simp; omega) = p[i] := by
        rw [List.getElem_rotate]; exact emit_getElem_congr p (by simp [Nat.mod_eq_of_lt hi]) _
      by_cases hip : i = pos
      · subst hip
        cases hd : dir
        · have hW1' : W[1]'(by omega) = p[emit_pv i N]'(emit_pv_lt hpos) := by
            rw [hW1]; exact emit_getElem_congr p (by simp [hd]) _
          refine emit_cmp_gt1 (by simp; omega) (by omega) (by rw [hy0, hW0]) ?_
          rw [hW1', List.getElem_rotate]
          rw [emit_getElem_congr p (show (1 + i) % p.length = emit_nx i N from by
            rw [add_comm, emit_mod2 hpos (by omega)]; unfold emit_nx; split_ifs <;> omega)]
          have hne' : emit_nx i N ≠ emit_pv i N := by unfold emit_nx emit_pv; split_ifs <;> omega
          have h1 : p[emit_nx i N]'(emit_nx_lt hpos) ≠ p[emit_pv i N]'(emit_pv_lt hpos) := by
            rw [Ne, hnd.getElem_inj_iff]; exact hne'
          have h2 : ¬ ((p[emit_nx i N]'(emit_nx_lt hpos)).val < (p[emit_pv i N]'(emit_pv_lt hpos)).val) := by
            simpa [hd] using hdir
          have h3 : (p[emit_nx i N]'(emit_nx_lt hpos)).val ≠ (p[emit_pv i N]'(emit_pv_lt hpos)).val :=
            fun h => h1 (Fin.ext h)
          omega
        · exact absurd (hR1 hd).symm hne
      · apply emit_cmp_gt0 (by simp; omega) (by omega)
        rw [hy0, hW0]
        have h1 : p[i] ≠ p[pos] := by rw [Ne, hnd.getElem_inj_iff]; exact hip
        have h3 : (p[i]).val ≠ (p[pos]).val := fun h => h1 (Fin.ext h)
        have := hmin i hi
        omega
    · -- y = p.reverse.rotate i
      have hy0 : (p.reverse.rotate i)[0]'(by simp; omega) = p[N - 1 - i]'(by omega) := by
        rw [List.getElem_rotate, List.getElem_reverse]
        exact emit_getElem_congr p (by simp [Nat.mod_eq_of_lt hi, N]) _
      by_cases hip : N - 1 - i = pos
      · have hi' : i = N - 1 - pos := by omega
        subst hi'
        cases hd : dir
        · exact absurd (hR2 hd).symm hne
        · have hW1' : W[1]'(by omega) = p[emit_nx pos N]'(emit_nx_lt hpos) := by
            rw [hW1]; exact emit_getElem_congr p (by simp [hd]) _
          refine emit_cmp_gt1 (by simp; omega) (by omega) (by rw [hy0, hW0]; exact emit_getElem_congr p hip _) ?_
          rw [hW1', List.getElem_rotate, List.getElem_reverse]
          rw [emit_getElem_congr p (show p.length - 1 - (1 + (N - 1 - pos)) % p.reverse.length = emit_pv pos N from by
            simp only [List.length_reverse]
            rw [emit_mod2 (by omega : 1 < N) (by omega : N - 1 - pos < N)]; unfold emit_pv; split_ifs <;> omega)]
          have h2 : (p[emit_nx pos N]'(emit_nx_lt hpos)).val < (p[emit_pv pos N]'(emit_pv_lt hpos)).val := by
            simpa [hd] using hdir
          exact h2
      · apply emit_cmp_gt0 (by simp; omega) (by omega)
        rw [hy0, hW0]
        have h1 : p[N - 1 - i]'(by omega) ≠ p[pos] := by rw [Ne, hnd.getElem_inj_iff]; exact hip
        have h3 : (p[N - 1 - i]'(by omega)).val ≠ (p[pos]).val := fun h => h1 (Fin.ext h)
        have := hmin (N - 1 - i) (by omega)
        omega

end canon

/-! ## Program-level helpers -/

theorem emit_then {lim : Limits} {P : Program} {d : ℕ} {s₁ s₂ : Stmt} {σ : State} {T₁ T₂ T : ℕ}
    {Q₁ Q : State → Prop} (h1 : Ends lim P d s₁ σ T₁ Q₁) (h2 : ∀ σ', Q₁ σ' → Ends lim P d s₂ σ' T₂ Q)
    (hT : T₁ + T₂ ≤ T) : Ends lim P d (s₁ ;; s₂) σ T Q :=
  Ends.seq' T₁ T₂ (Ends.mono' h1 le_rfl h2) hT


theorem emit_kB (c : Ctx) : (4 * c.kk + 100 : ℤ) ≤ c.B := by
  have h := c.hKC
  unfold KC at h
  push_cast at h
  have : (0:ℤ) ≤ 2 ^ (sC c.kk - 1) := by positivity
  have : (0:ℤ) ≤ (nDig c.kk : ℤ) := by positivity
  linarith

/-- Locals bounded, memory unchanged, return slot `0`. -/
def emit_St (c : Ctx) (m : ℕ → ℤ) (σ : State) : Prop :=
  (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ σ.mem = m ∧ σ.loc 0 = 0

theorem emit_St_set {c : Ctx} {m : ℕ → ℤ} {σ : State} (h : emit_St c m σ) {x : ℕ} (hx : x ≠ 0) {v : ℤ}
    (hv0 : 0 ≤ v) (hvB : v ≤ c.B) : emit_St c m { σ with loc := Function.update σ.loc x v } :=
  ⟨locs_update h.1 x hv0 hvB, h.2.1, by simp [Function.update_of_ne (Ne.symm hx), h.2.2]⟩

theorem emit_St_PB {c : Ctx} {m : ℕ → ℤ} {σ : State} (h : emit_St c m σ) (hm : Std c m) : PB c.B σ :=
  ⟨h.1, h.2.1 ▸ hm.1⟩

/-- Phase 1: the position of the minimum. -/
theorem emit_loop1 (c : Ctx) (m : ℕ → ℤ) (hstd : Std c m) (d : ℕ) (σ1 : State) (hσ1 : emit_St c m σ1)
    (h11 : σ1.loc 1 = 0) :
    Ends c.lim (prog c.kk) d
      (forL 2 (C 1) (C (2 * c.kk))
        (.ite (rdE 12 (V 2) <' rdE 12 (V 1)) (.set 1 (V 2)) .skip)) σ1 (200 * c.kk)
      (fun σ' => emit_St c m σ' ∧ ∃ pos : ℕ, pos < 2 * c.kk ∧ σ'.loc 1 = pos ∧
        ∀ i < 2 * c.kk, ar c.n m 12 pos ≤ ar c.n m 12 i) := by
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hKC := emit_kB c
  have h0 := hstd.2
  let I : ℕ → State → Prop := fun j σ' => emit_St c m σ' ∧ σ'.loc 2 = j ∧
    ∃ pos : ℕ, pos < j ∧ σ'.loc 1 = pos ∧ ∀ i < j, ar c.n m 12 pos ≤ ar c.n m 12 i
  refine Ends.forL' 1 (2 * c.kk) (by omega) I (fun _ => 60)
    (Expr.safe (emit_St_PB hσ1 hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨emit_St_set hσ1 (by norm_num) (by norm_num) (by omega), by simp, 0, by omega, ?_, ?_⟩
    · simp [Function.update_of_ne, h11]
    · intro i hi; obtain rfl : i = 0 := by omega
      exact le_rfl
  · intro j σ' _ _ hI
    exact ⟨hI.2.1, Expr.safe (emit_St_PB hI.1 hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' hj1 hj hI
    obtain ⟨hS, h2, pos, hpos, h1, hmin⟩ := hI
    have hPB := emit_St_PB hS hstd
    have hm0 : σ'.mem 0 = c.n := by rw [hS.2.1]; exact h0
    have v1 : (rdE 12 (V 2)).val σ' = ar c.n m 12 j := by
      rw [val_rdE hm0 12 (V 2) j (by simp [h2]), arr_eq_ar, hS.2.1]
    have v2 : (rdE 12 (V 1)).val σ' = ar c.n m 12 pos := by
      rw [val_rdE hm0 12 (V 1) pos (by simp [h1]), arr_eq_ar, hS.2.1]
    refine Ends.ite' 10 ⟨Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
      ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
    · intro hc
      simp only [Cond.Holds, v1, v2] at hc
      refine Ends.set' trivial (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_
      refine ⟨by simp [h2], emit_St_set (emit_St_set hS (by norm_num) ?_ ?_) (by norm_num) ?_ ?_,
        by simp, j, by omega, by simp [h2], ?_⟩
      · simp [h2]
      · simp [h2] <;> omega
      · push_cast; omega
      · push_cast; omega
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · have := hmin i hi; linarith
        · exact le_rfl
    · intro hc
      simp only [Cond.Holds, v1, v2, not_lt] at hc
      refine Ends.skip' ⟨h2, emit_St_set hS (by norm_num) (by push_cast; omega) ?_, by simp, pos,
        by omega, by simp [h1], ?_⟩
      · push_cast; omega
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact hmin i hi
        · exact hc
  · intro σ' hI
    obtain ⟨hS, _, pos, hpos, h1, hmin⟩ := hI
    exact ⟨hS, pos, hpos, h1, hmin⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost]
    norm_num
    omega

/-- Phase 2: neighbours, direction, output base. -/
theorem emit_phase2 (c : Ctx) (m : ℕ → ℤ) (hstd : Std c m) (d : ℕ) (pos : ℕ) (hpos : pos < 2 * c.kk)
    (hOl0 : 0 ≤ ar c.n m 13 2) (hOl : (ar c.n m 13 2 + 1) * (2 * c.kk) + 2 * c.kk + 2 ≤ c.B)
    (rest : Stmt) (T : ℕ) (Q : State → Prop) (σ : State) (hσ : emit_St c m σ) (h1 : σ.loc 1 = pos)
    (hrest : ∀ σ', emit_St c m σ' → σ'.loc 1 = pos →
      σ'.loc 3 = (if ar c.n m 12 (emit_nx pos (2 * c.kk)) < ar c.n m 12 (emit_pv pos (2 * c.kk))
        then 1 else 0) →
      σ'.loc 4 = ar c.n m 13 2 → σ'.loc 5 = 1 + ar c.n m 13 2 * (2 * c.kk) → σ'.loc 6 = pos →
      Ends c.lim (prog c.kk) d rest σ' T Q) :
    Ends c.lim (prog c.kk) d (.set 7 (V 1 +' C 1) ;; .ite (V 7 =' C (2 * c.kk)) (.set 7 (C 0)) .skip ;;
      .ite (V 1 =' C 0) (.set 8 (C (2 * c.kk - 1))) (.set 8 (V 1 -' C 1)) ;;
      .set 3 (C 0) ;; .ite (rdE 12 (V 7) <' rdE 12 (V 8)) (.set 3 (C 1)) .skip ;;
      .set 4 (rdE 13 (C 2)) ;; .set 5 (C 1 +' V 4 *' C (2 * c.kk)) ;; .set 6 (V 1) ;; rest) σ (T + 400) Q := by
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hKC := emit_kB c
  have h0 := hstd.2
  have hB12 : ∀ i, 0 ≤ ar c.n m 12 i ∧ ar c.n m 12 i ≤ c.B := fun i => hstd.1 _
  -- set 7
  refine emit_then (T₁ := 10) (T₂ := T + 390)
    (Q₁ := fun σ' => emit_St c m σ' ∧ σ'.loc 1 = pos ∧ σ'.loc 7 = pos + 1)
    (Ends.set' (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_) ?_ (by omega)
  · refine ⟨emit_St_set hσ (by norm_num) ?_ ?_, ?_, ?_⟩
    · simp [h1]; omega
    · simp [h1]; omega
    · simp [h1]
    · simp [h1]
  rintro σ ⟨hσ, h1, h7⟩
  -- 7 := nx
  refine emit_then (T₁ := 20) (T₂ := T + 370)
    (Q₁ := fun σ' => emit_St c m σ' ∧ σ'.loc 1 = pos ∧ σ'.loc 7 = emit_nx pos (2 * c.kk))
    (Ends.ite' 5 ⟨trivial, Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))) ?_
    (by omega)
  · intro hc
    simp only [Cond.Holds, val_V, val_C, h7] at hc
    refine Ends.set' (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_
    refine ⟨emit_St_set hσ (by norm_num) (by simp) (by simpa using hB0), by simp [h1], ?_⟩
    have : pos + 1 = 2 * c.kk := by exact_mod_cast hc
    simp [emit_nx, this]
  · intro hc
    simp only [Cond.Holds, val_V, val_C, h7] at hc
    refine Ends.skip' ⟨hσ, h1, ?_⟩
    have : pos + 1 ≠ 2 * c.kk := fun h => hc (by exact_mod_cast h)
    simp [emit_nx, this, h7]
  rintro σ ⟨hσ, h1, h7⟩
  -- 8 := pv
  refine emit_then (T₁ := 20) (T₂ := T + 350)
    (Q₁ := fun σ' => emit_St c m σ' ∧ σ'.loc 1 = pos ∧ σ'.loc 7 = emit_nx pos (2 * c.kk) ∧
      σ'.loc 8 = emit_pv pos (2 * c.kk))
    (Ends.ite' 8 ⟨trivial, Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))) ?_
    (by omega)
  · intro hc
    simp only [Cond.Holds, val_V, val_C, h1] at hc
    have hp0 : pos = 0 := by exact_mod_cast hc
    refine Ends.set' (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_
    refine ⟨emit_St_set hσ (by norm_num) (by simp) ?_, by simp [h1], by simp [h7], ?_⟩
    · simp; omega
    · simp [emit_pv, hp0] <;> omega
  · intro hc
    simp only [Cond.Holds, val_V, val_C, h1] at hc
    have hp0 : pos ≠ 0 := fun h => hc (by simp [h])
    refine Ends.set' (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_
    refine ⟨emit_St_set hσ (by norm_num) ?_ ?_, by simp [h1], by simp [h7], ?_⟩
    · simp [h1]; omega
    · simp [h1]; omega
    · simp [emit_pv, hp0, h1]; omega
  rintro σ ⟨hσ, h1, h7, h8⟩
  -- 3 := 0
  refine emit_then (T₁ := 5) (T₂ := T + 345)
    (Q₁ := fun σ' => emit_St c m σ' ∧ σ'.loc 1 = pos ∧ σ'.loc 7 = emit_nx pos (2 * c.kk) ∧
      σ'.loc 8 = emit_pv pos (2 * c.kk) ∧ σ'.loc 3 = 0)
    (Ends.set' (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
      ⟨emit_St_set hσ (by norm_num) (by simp) (by simpa using hB0), by simp [h1], by simp [h7],
        by simp [h8], by simp⟩) ?_ (by omega)
  rintro σ ⟨hσ, h1, h7, h8, h3⟩
  -- 3 := dir
  have hm0 : σ.mem 0 = c.n := by rw [hσ.2.1]; exact h0
  have hnx := emit_nx_lt (N := 2 * c.kk) hpos
  have hpv := emit_pv_lt (N := 2 * c.kk) hpos
  refine emit_then (T₁ := 50) (T₂ := T + 295)
    (Q₁ := fun σ' => emit_St c m σ' ∧ σ'.loc 1 = pos ∧
      σ'.loc 3 = (if ar c.n m 12 (emit_nx pos (2 * c.kk)) < ar c.n m 12 (emit_pv pos (2 * c.kk))
        then 1 else 0))
    (Ends.ite' 5 ⟨Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))),
      Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))) ?_ (by omega)
  · intro hc
    simp only [Cond.Holds] at hc
    rw [val_rdE hm0 12 (V 7) (emit_nx pos (2 * c.kk)) (by simp [h7]),
      val_rdE hm0 12 (V 8) (emit_pv pos (2 * c.kk)) (by simp [h8])] at hc
    simp only [arr_eq_ar, hσ.2.1] at hc
    refine Ends.set' (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_
    refine ⟨emit_St_set hσ (by norm_num) (by simp) (by simp; omega), by simp [h1], ?_⟩
    simp [hc]
  · intro hc
    simp only [Cond.Holds] at hc
    rw [val_rdE hm0 12 (V 7) (emit_nx pos (2 * c.kk)) (by simp [h7]),
      val_rdE hm0 12 (V 8) (emit_pv pos (2 * c.kk)) (by simp [h8])] at hc
    simp only [arr_eq_ar, hσ.2.1] at hc
    exact Ends.skip' ⟨hσ, h1, by simp [hc, h3]⟩
  rintro σ ⟨hσ, h1, h3⟩
  have hm0 : σ.mem 0 = c.n := by rw [hσ.2.1]; exact h0
  -- 4 := cnt
  refine emit_then (T₁ := 20) (T₂ := T + 275)
    (Q₁ := fun σ' => emit_St c m σ' ∧ σ'.loc 1 = pos ∧
      σ'.loc 3 = (if ar c.n m 12 (emit_nx pos (2 * c.kk)) < ar c.n m 12 (emit_pv pos (2 * c.kk))
        then 1 else 0) ∧ σ'.loc 4 = ar c.n m 13 2)
    (Ends.set' (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_) ?_ (by omega)
  · have hv : (rdE 13 (C 2)).val σ = ar c.n m 13 2 := by
      rw [val_rdE hm0 13 (C 2) 2 (by simp), arr_eq_ar, hσ.2.1]
    rw [hv]
    exact ⟨emit_St_set hσ (by norm_num) hOl0 (hstd.1 _).2, by simp [h1], by simp [h3], by simp⟩
  rintro σ ⟨hσ, h1, h3, h4⟩
  -- 5 := base
  have hNB : 0 ≤ ar c.n m 13 2 * (2 * c.kk) := by positivity
  refine emit_then (T₁ := 10) (T₂ := T + 265)
    (Q₁ := fun σ' => emit_St c m σ' ∧ σ'.loc 1 = pos ∧
      σ'.loc 3 = (if ar c.n m 12 (emit_nx pos (2 * c.kk)) < ar c.n m 12 (emit_pv pos (2 * c.kk))
        then 1 else 0) ∧ σ'.loc 4 = ar c.n m 13 2 ∧ σ'.loc 5 = 1 + ar c.n m 13 2 * (2 * c.kk))
    (Ends.set' (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_) ?_ (by omega)
  · have hv : (C 1 +' V 4 *' C (2 * c.kk)).val σ = 1 + ar c.n m 13 2 * (2 * c.kk) := by
      simp [h4]
    rw [hv]
    exact ⟨emit_St_set hσ (by norm_num) (by omega) (by nlinarith), by simp [h1], by simp [h3],
      by simp [h4], by simp⟩
  rintro σ ⟨hσ, h1, h3, h4, h5⟩
  -- 6 := pos
  refine emit_then (T₁ := 5) (T₂ := T)
    (Q₁ := fun σ' => emit_St c m σ' ∧ σ'.loc 1 = pos ∧
      σ'.loc 3 = (if ar c.n m 12 (emit_nx pos (2 * c.kk)) < ar c.n m 12 (emit_pv pos (2 * c.kk))
        then 1 else 0) ∧ σ'.loc 4 = ar c.n m 13 2 ∧ σ'.loc 5 = 1 + ar c.n m 13 2 * (2 * c.kk) ∧
        σ'.loc 6 = pos)
    (Ends.set' trivial (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_)
    (fun σ' h => hrest σ' h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) (by omega)
  simp only [val_V, h1]
  refine ⟨emit_St_set hσ (by norm_num) (by positivity) (by omega), ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [h1, h3, h4, h5]

theorem emit_g_succ_true {pos N j : ℕ} (hpos : pos < N) (hj : j < N) :
    emit_g true pos N (j + 1) =
      if emit_g true pos N j + 1 = N then 0 else emit_g true pos N j + 1 := by
  unfold emit_g; simp only [if_true]; split_ifs <;> omega

theorem emit_g_succ_false {pos N j : ℕ} (hpos : pos < N) (hj : j < N) :
    emit_g false pos N (j + 1) =
      if emit_g false pos N j = 0 then N - 1 else emit_g false pos N j - 1 := by
  unfold emit_g; simp only [Bool.false_eq_true, if_false]; split_ifs <;> omega

/-- The update of the read position. -/
theorem emit_step6 (c : Ctx) (d : ℕ) (σ : State) (hPB : PB c.B σ) (dir : Bool) (pos j : ℕ)
    (hpos : pos < 2 * c.kk) (hj : j < 2 * c.kk) (h3 : σ.loc 3 = 1 ↔ dir = true)
    (h6 : σ.loc 6 = emit_g dir pos (2 * c.kk) j) :
    Ends c.lim (prog c.kk) d
      (.ite (V 3 =' C 1)
        (.set 6 (V 6 +' C 1) ;; .ite (V 6 =' C (2 * c.kk)) (.set 6 (C 0)) .skip)
        (.ite (V 6 =' C 0) (.set 6 (C (2 * c.kk - 1))) (.set 6 (V 6 -' C 1)))) σ 40
      (fun σ' => σ'.mem = σ.mem ∧ σ'.loc 6 = emit_g dir pos (2 * c.kk) (j + 1) ∧
        ∀ x, x ≠ 6 → σ'.loc x = σ.loc x) := by
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hKC := emit_kB c
  have hg := emit_g_lt (dir := dir) hpos hj
  refine Ends.ite' 30 ⟨trivial, Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
  · intro hc
    simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc
    have hd : dir = true := h3.1 hc
    subst hd
    have hsucc := emit_g_succ_true (j := j) hpos hj
    refine emit_then (T₁ := 5) (T₂ := 20)
      (Q₁ := fun σ' => σ'.mem = σ.mem ∧ σ'.loc 6 = emit_g true pos (2 * c.kk) j + 1 ∧
        (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧ ∀ x, x ≠ 6 → σ'.loc x = σ.loc x)
      (Ends.set' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ⟨rfl, by simp [h6], ?_, ?_⟩) ?_
      (by omega)
    · refine locs_update hPB.1 6 (by simp [h6]; positivity) ?_
      simp [h6]; omega
    · intro x hx; simp [hx]
    rintro σ' ⟨hm, h6', hl, hx⟩
    have hPB' : PB c.B σ' := ⟨hl, hm ▸ hPB.2⟩
    refine Ends.ite' 5 ⟨trivial, Expr.safe hPB' c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
    · intro hc
      simp only [Cond.Holds, val_V, val_C, h6'] at hc
      have : emit_g true pos (2 * c.kk) j + 1 = 2 * c.kk := by exact_mod_cast hc
      refine Ends.set' (Expr.safe hPB' c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ⟨hm, ?_, ?_⟩
      · simp [hsucc, this]
      · intro y hy; simp [hy, hx y hy]
    · intro hc
      simp only [Cond.Holds, val_V, val_C, h6'] at hc
      have : emit_g true pos (2 * c.kk) j + 1 ≠ 2 * c.kk := fun h => hc (by exact_mod_cast h)
      exact Ends.skip' ⟨hm, by rw [h6', hsucc, if_neg this]; push_cast; ring, hx⟩
  · intro hc
    simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc
    have hd : dir = false := by
      cases h : dir
      · rfl
      · exact absurd (h3.2 h) hc
    subst hd
    have hsucc := emit_g_succ_false (j := j) hpos hj
    refine Ends.ite' 10 ⟨trivial, Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
    · intro hc
      simp only [Cond.Holds, val_V, val_C, h6, CharP.cast_eq_zero] at hc
      have : emit_g false pos (2 * c.kk) j = 0 := by exact_mod_cast hc
      refine Ends.set' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ⟨rfl, ?_, ?_⟩
      · simp [hsucc, this] <;> omega
      · intro y hy; simp [hy]
    · intro hc
      simp only [Cond.Holds, val_V, val_C, h6, CharP.cast_eq_zero] at hc
      have : emit_g false pos (2 * c.kk) j ≠ 0 := fun h => hc (by exact_mod_cast h)
      refine Ends.set' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ⟨rfl, ?_, ?_⟩
      · simp [hsucc, this, h6]; omega
      · intro y hy; simp [hy]

/-- Invariant of the output loop. -/
def emit_I2 (c : Ctx) (m : ℕ → ℤ) (dir : Bool) (pos bs : ℕ) (v4 : ℤ) (j : ℕ) (σ : State) : Prop :=
  (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ σ.loc 0 = 0 ∧ σ.loc 2 = j ∧ (σ.loc 3 = 1 ↔ dir = true) ∧
    σ.loc 4 = v4 ∧ σ.loc 5 = bs ∧ σ.loc 6 = emit_g dir pos (2 * c.kk) j ∧ Std c σ.mem ∧
    Same c.n [14] m σ.mem ∧ (∀ i, (i < bs ∨ bs + j ≤ i) → ar c.n σ.mem 14 i = ar c.n m 14 i) ∧
    ∀ t < j, ar c.n σ.mem 14 (bs + t) = ar c.n m 12 (emit_g dir pos (2 * c.kk) t)

theorem emit_loop2 (c : Ctx) (m : ℕ → ℤ) (hstd : Std c m) (d : ℕ) (dir : Bool) (pos bs : ℕ) (v4 : ℤ)
    (hpos : pos < 2 * c.kk) (hbs : (bs : ℤ) + 2 * c.kk ≤ c.B) (σ : State)
    (hI : emit_I2 c m dir pos bs v4 0 { σ with loc := Function.update σ.loc 2 0 })
    (hσ : (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ σ.mem = m) :
    Ends c.lim (prog c.kk) d
      (forL 2 (C 0) (C (2 * c.kk)) (
        wr 14 (V 5 +' V 2) (rdE 12 (V 6)) ;;
        .ite (V 3 =' C 1)
          (.set 6 (V 6 +' C 1) ;; .ite (V 6 =' C (2 * c.kk)) (.set 6 (C 0)) .skip)
          (.ite (V 6 =' C 0) (.set 6 (C (2 * c.kk - 1))) (.set 6 (V 6 -' C 1))))) σ (200 * c.kk + 10)
      (fun σ' => emit_I2 c m dir pos bs v4 (2 * c.kk) σ') := by
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hKC := emit_kB c
  have hPB0 : PB c.B σ := ⟨hσ.1, hσ.2 ▸ hstd.1⟩
  refine Ends.forL' 0 (2 * c.kk) (Nat.zero_le _) (emit_I2 c m dir pos bs v4) (fun _ => 70)
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) (by simpa using hI) ?_ ?_ ?_ (fun _ h => h) ?_
  · intro j σ' _ _ hI
    exact ⟨hI.2.2.1, Expr.safe ⟨hI.1, hI.2.2.2.2.2.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    obtain ⟨hl, h0, h2, h3, h4, h5, h6, hst, hsame, hfr, hwr⟩ := hI
    have hPB : PB c.B σ' := ⟨hl, hst.1⟩
    have hg := emit_g_lt (dir := dir) hpos hj
    have haddr : (A 14 (V 5 +' V 2)).val σ' = (cell c.n 14 (bs + j) : ℤ) :=
      val_A_nat hst.2 14 _ (bs + j) (by simp [h5, h2])
    have hval : (rdE 12 (V 6)).val σ' = ar c.n m 12 (emit_g dir pos (2 * c.kk) j) := by
      rw [val_rdE hst.2 12 (V 6) (emit_g dir pos (2 * c.kk) j) (by simp [h6]), arr_eq_ar]
      exact hsame.2 12 (by norm_num) (by simp) _
    have hv0 := (hstd.1 (cell c.n 12 (emit_g dir pos (2 * c.kk) j)))
    refine emit_then (T₁ := 30) (T₂ := 40)
      (Q₁ := fun σ'' => σ''.loc = σ'.loc ∧ Std c σ''.mem ∧ Same c.n [14] m σ''.mem ∧
        (∀ i, (i < bs ∨ bs + (j + 1) ≤ i) → ar c.n σ''.mem 14 i = ar c.n m 14 i) ∧
        ∀ t < j + 1, ar c.n σ''.mem 14 (bs + t) = ar c.n m 12 (emit_g dir pos (2 * c.kk) t))
      ?_ ?_ (by omega)
    · unfold wr
      refine Ends.store' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
        (by rw [haddr]; exact c.addr (by norm_num) (by push_cast; omega)) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_
      rw [haddr, hval]
      simp only [Int.toNat_natCast]
      refine ⟨trivial, Std.store hst hv0.1 hv0.2, hsame.trans (Same.store (by simp) (by norm_num) _ _), ?_, ?_⟩
      · intro i hi
        rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega))]
        exact hfr i (by omega)
      · intro t ht
        by_cases htj : t = j
        · subst htj; exact ar_update_same _ _
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr (by omega))]
          exact hwr t (by omega)
    · rintro σ'' ⟨hloc, hst', hsame', hfr', hwr'⟩
      have hPB'' : PB c.B σ'' := ⟨hloc ▸ hl, hst'.1⟩
      refine Ends.mono' (emit_step6 c d σ'' hPB'' dir pos j hpos hj (by rw [hloc]; exact h3)
        (by rw [hloc]; exact h6)) le_rfl ?_
      rintro σ3 ⟨hm3, h63, hx3⟩
      refine ⟨by rw [hx3 2 (by norm_num), hloc, h2], ?_⟩
      have hg' : emit_g dir pos (2 * c.kk) (j + 1) < 2 * c.kk := by
        unfold emit_g; split_ifs <;> omega
      refine ⟨locs_update (fun x => ?_) 2 (by positivity) (by push_cast; omega), ?_, by simp, ?_, ?_, ?_,
        by simp [h63], hm3 ▸ hst', hm3 ▸ hsame', fun i hi => hm3 ▸ hfr' i hi, fun t ht => hm3 ▸ hwr' t ht⟩
      · by_cases hx : x = 6
        · subst hx; rw [h63]; exact ⟨by positivity, by push_cast; omega⟩
        · rw [hx3 x hx, hloc]; exact hl x
      · simp [hx3 0 (by norm_num), hloc, h0]
      · simp [hx3 3 (by norm_num), hloc, h3]
      · simp [hx3 4 (by norm_num), hloc, h4]
      · simp [hx3 5 (by norm_num), hloc, h5]
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost]
    norm_num
    omega

theorem emit_flatten_len {α : Type*} (O : List (List α)) (N : ℕ) (h : ∀ l ∈ O, l.length = N) :
    O.flatten.length = O.length * N := by
  induction O with
  | nil => simp
  | cons a O ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun l hl => h l (by simp [hl]))]; ring

theorem emit_ok (c : Ctx) (O : List (List (Fin c.n))) (p : List (Fin c.n)) : S_emit c O p := by
  intro _ d m _ hstd ⟨hout, hroom, hlen, hnd, hpath⟩
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hKC := emit_kB c
  obtain ⟨hcnt, hlens, hflat⟩ := hout
  have hroom' : ((O.length : ℤ) + 1) * (2 * c.kk) + 2 * c.kk + 2 ≤ c.B := by
    have := hroom; unfold RoomOK at this; push_cast at this; exact this
  have hσ0 : emit_St c m ⟨frame [0], m⟩ :=
    ⟨fun x => by rw [show (⟨frame [0], m⟩ : State).loc x = frame [0] x from rfl, frame_zero]; exact ⟨le_rfl, hB0⟩,
      rfl, rfl⟩
  unfold emitB
  refine emit_then (T₁ := 2) (T₂ := 400 * c.kk + 460) (Q₁ := fun σ => emit_St c m σ ∧ σ.loc 1 = 0)
    (Ends.set' (Expr.safe (emit_St_PB hσ0 hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
      ⟨emit_St_set hσ0 (by norm_num) (by simp) (by simpa using hB0), by simp⟩) ?_ (by beta_reduce; unfold K; omega)
  rintro σ1 ⟨hσ1, h11⟩
  refine emit_then (T₂ := 200 * c.kk + 460) (emit_loop1 c m hstd d σ1 hσ1 h11) ?_ (by omega)
  rintro σ2 ⟨hσ2, pos, hpos, h21, hmin⟩
  have hOl0 : 0 ≤ ar c.n m 13 2 := by rw [hcnt]; positivity
  have hOl : (ar c.n m 13 2 + 1) * (2 * c.kk) + 2 * c.kk + 2 ≤ c.B := by rw [hcnt]; exact hroom'
  refine Ends.mono' (emit_phase2 c m hstd d pos hpos hOl0 hOl _ (200 * c.kk + 60) _ σ2 hσ2 h21 ?_)
    (by omega) (fun _ h => h)
  intro σ3 hσ3 h31 h33 h34 h35 h36
  have hposp : pos < p.length := by omega
  set dir : Bool := decide (ar c.n m 12 (emit_nx pos (2 * c.kk)) < ar c.n m 12 (emit_pv pos (2 * c.kk)))
    with hdir
  set bs : ℕ := 1 + O.length * (2 * c.kk) with hbs
  have h3' : σ3.loc 3 = 1 ↔ dir = true := by
    rw [h33, hdir]; split_ifs with hP <;> simp [hP]
  have hg0 : emit_g dir pos (2 * c.kk) 0 = pos := by unfold emit_g; split_ifs <;> omega
  have hm3 : σ3.mem = m := hσ3.2.1
  have hI : emit_I2 c m dir pos bs (ar c.n m 13 2) 0 { σ3 with loc := Function.update σ3.loc 2 0 } := by
    refine ⟨locs_update hσ3.1 2 le_rfl hB0, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show Function.update σ3.loc 2 0 0 = 0
      rw [Function.update_of_ne (by norm_num)]; exact hσ3.2.2
    · show Function.update σ3.loc 2 0 3 = 1 ↔ _
      rw [Function.update_of_ne (by norm_num)]; exact h3'
    · show Function.update σ3.loc 2 0 4 = _
      rw [Function.update_of_ne (by norm_num)]; exact h34
    · show Function.update σ3.loc 2 0 5 = _
      rw [Function.update_of_ne (by norm_num), h35, hcnt, hbs]; push_cast; ring
    · show Function.update σ3.loc 2 0 6 = _
      rw [Function.update_of_ne (by norm_num), h36, hg0]
    · show Std c σ3.mem
      rw [hm3]; exact hstd
    · show Same c.n [14] m σ3.mem
      rw [hm3]; exact Same.refl _ _ _
    · intro i _
      show ar c.n σ3.mem 14 i = _
      rw [hm3]
    · intro t ht; exact absurd ht (Nat.not_lt_zero _)
  have hbsB : (bs : ℤ) + 2 * c.kk ≤ c.B := by rw [hbs]; push_cast; nlinarith
  refine emit_then (T₂ := 50)
    (emit_loop2 c m hstd d dir pos bs (ar c.n m 13 2) hpos hbsB σ3 hI ⟨hσ3.1, hm3⟩) ?_ (by omega)
  rintro σ4 ⟨hl, h0, _, _, h4, _, _, hst, hsame, hfr, hwr⟩
  have hPB : PB c.B σ4 := ⟨hl, hst.1⟩
  have haddr : (A 13 (C 2)).val σ4 = (cell c.n 13 2 : ℤ) := val_A_nat hst.2 13 (C 2) 2 (by simp)
  have hval : (V 4 +' C 1).val σ4 = (O.length : ℤ) + 1 := by simp [h4, hcnt]
  -- the canonical form
  have hmin' : ∀ i (h : i < p.length), (p[pos]).val ≤ (p[i]).val := by
    intro i h
    have := hmin i (by omega)
    rw [hpath pos hposp, hpath i h] at this
    exact_mod_cast this
  have hdir' : dir = decide ((p[emit_nx pos p.length]'(emit_nx_lt hposp)).val <
      (p[emit_pv pos p.length]'(emit_pv_lt hposp)).val) := by
    have e1 : ar c.n m 12 (emit_nx pos (2 * c.kk)) = (p[emit_nx pos p.length]'(emit_nx_lt hposp)).val := by
      rw [hpath (emit_nx pos (2 * c.kk)) (by rw [hlen]; exact emit_nx_lt hpos),
        emit_getElem_congr p (show emit_nx pos (2 * c.kk) = emit_nx pos p.length by rw [hlen])]
    have e2 : ar c.n m 12 (emit_pv pos (2 * c.kk)) = (p[emit_pv pos p.length]'(emit_pv_lt hposp)).val := by
      rw [hpath (emit_pv pos (2 * c.kk)) (by rw [hlen]; exact emit_pv_lt hpos),
        emit_getElem_congr p (show emit_pv pos (2 * c.kk) = emit_pv pos p.length by rw [hlen])]
    rw [hdir, e1, e2]
    simp only [Nat.cast_lt]
  have hcan : canonical p = emit_W p dir pos hposp :=
    emit_canonical p (by omega) hnd pos hposp hmin' dir hdir'
  have hF := emit_flatten_len O (2 * c.kk) hlens
  unfold wr
  refine Ends.store' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
    (by rw [haddr]; exact c.addr (by norm_num) (by push_cast; omega)) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_
  rw [haddr, hval]
  simp only [Int.toNat_natCast]
  refine ⟨Std.store hst (by positivity) (by nlinarith), by rw [h0], by rw [h0]; exact hB0,
    (hsame.mono (by simp)).trans (Same.store (by simp) (by norm_num) _ _), ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hi)]
    exact hsame.2 13 (by norm_num) (by simp) i
  · rw [ar_update_same]; simp
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact hlens l h
    · rw [List.mem_singleton] at h
      rw [h, hcan]; simp [emit_W, hlen]
  · intro i hi
    rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num))]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at hi ⊢
    rw [List.getElem_append]
    split_ifs with hi1
    · rw [hfr (1 + i) (Or.inl (by omega))]; exact hflat i hi1
    · have hlenW : (canonical p).length = 2 * c.kk := by rw [hcan]; simp [emit_W, hlen]
      have hi2 : i - O.flatten.length < 2 * c.kk := by
        rw [List.length_append] at hi; omega
      have hg := emit_g_lt (dir := dir) hpos hi2
      rw [show 1 + i = bs + (i - O.flatten.length) by omega, hwr _ hi2,
        hpath _ (by omega)]
      simp only [hcan, emit_W, List.getElem_ofFn]
      rw [emit_getElem_congr p (show emit_g dir pos (2 * c.kk) (i - O.flatten.length) =
        emit_g dir pos p.length (i - O.flatten.length) by rw [hlen])]

/-! ## complete -/

section complete
variable {n : ℕ}

/-- Forward colorfulness of the first `j` entries. -/
def cmp_FW (F : ℕ → ℕ → ℕ) (c' : ℕ) (q : List (Fin n)) (j : ℕ) : Prop :=
  ∀ i (h : i < q.length), i < j → F c' (q[i]).val = i

/-- Backward colorfulness of the first `j` entries. -/
def cmp_BW (F : ℕ → ℕ → ℕ) (c' : ℕ) (q : List (Fin n)) (j : ℕ) : Prop :=
  ∀ i (h : i < q.length), i < j → F c' (q[i]).val + i + 1 = q.length

theorem cmp_FW_zero (F : ℕ → ℕ → ℕ) (c' : ℕ) (q : List (Fin n)) : cmp_FW F c' q 0 :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem cmp_BW_zero (F : ℕ → ℕ → ℕ) (c' : ℕ) (q : List (Fin n)) : cmp_BW F c' q 0 :=
  fun _ _ h => absurd h (Nat.not_lt_zero _)

theorem cmp_FW_succ (F : ℕ → ℕ → ℕ) (c' : ℕ) (q : List (Fin n)) (k : ℕ) (hk : k < q.length) :
    cmp_FW F c' q (k + 1) ↔ cmp_FW F c' q k ∧ F c' (q[k]).val = k := by
  constructor
  · intro h; exact ⟨fun i hi hik => h i hi (by omega), h k hk (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi hik
    rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | rfl
    · exact h1 i hi h
    · exact h2

theorem cmp_BW_succ (F : ℕ → ℕ → ℕ) (c' : ℕ) (q : List (Fin n)) (k : ℕ) (hk : k < q.length) :
    cmp_BW F c' q (k + 1) ↔ cmp_BW F c' q k ∧ F c' (q[k]).val + k + 1 = q.length := by
  constructor
  · intro h; exact ⟨fun i hi hik => h i hi (by omega), h k hk (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi hik
    rcases Nat.lt_succ_iff_lt_or_eq.1 hik with h | rfl
    · exact h1 i hi h
    · exact h2

theorem cmp_colorful (F : ℕ → ℕ → ℕ) (c' : ℕ) (q : List (Fin n)) :
    M.colorful F c' q ↔ cmp_FW F c' q q.length ∨ cmp_BW F c' q q.length := by
  unfold M.colorful cmp_FW cmp_BW
  constructor
  · rintro (h | h)
    · exact Or.inl fun i hi _ => h i hi
    · exact Or.inr fun i hi _ => h i hi
  · rintro (h | h)
    · exact Or.inl fun i hi => h i hi hi
    · exact Or.inr fun i hi => h i hi hi

end complete

theorem cmp_sB (c : Ctx) : (sC c.kk : ℤ) + 2 ≤ c.B := by
  have := emit_kB c; have := c.hk; unfold sC; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * c.kk)]; omega

open Classical in
theorem cmp_inner (c : Ctx) (F : ℕ → ℕ → ℕ) (m : ℕ → ℤ) (hstd : Std c m) (d : ℕ)
    (hfam : FamOK c.n m (M.NFof c.kk c.n) F) (q : List (Fin c.n)) (hqlen : q.length = sC c.kk)
    (hq : ∀ i (h : i < q.length), ar c.n m 12 (i + 1) = (q[i]).val) (c' : ℕ)
    (hc' : c' < M.NFof c.kk c.n)
    (σ : State) (hσ : emit_St c m σ) (h3 : σ.loc 3 = c') (h4 : σ.loc 4 = 1) (h5 : σ.loc 5 = 1) :
    Ends c.lim (prog c.kk) d
      (forL 6 (C 1) (C (sC c.kk + 1)) (
        .set 7 (rdE 11 (V 3 *' nE +' rdE 12 (V 6))) ;;
        .ite (V 7 +' C 1 =' V 6) .skip (.set 4 (C 0)) ;;
        .ite (V 7 +' V 6 =' C (sC c.kk)) .skip (.set 5 (C 0)))) σ (70 * sC c.kk + 10)
      (fun σ' => emit_St c m σ' ∧ (∀ x, x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → σ'.loc x = σ.loc x) ∧
        σ'.loc 4 = (if cmp_FW F c' q q.length then 1 else 0) ∧
        σ'.loc 5 = (if cmp_BW F c' q q.length then 1 else 0)) := by
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hKC := emit_kB c
  have hsB := cmp_sB c
  have h0 := hstd.2
  let J : ℕ → State → Prop := fun j τ => emit_St c m τ ∧
    (∀ x, x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → τ.loc x = σ.loc x) ∧ τ.loc 6 = j ∧
    τ.loc 4 = (if cmp_FW F c' q (j - 1) then 1 else 0) ∧ τ.loc 5 = (if cmp_BW F c' q (j - 1) then 1 else 0)
  refine Ends.forL' 1 (sC c.kk + 1) (by omega) J (fun _ => 60)
    (Expr.safe (emit_St_PB hσ hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨emit_St_set hσ (by norm_num) (by norm_num) (by omega), fun x _ _ hx _ => ?_, by simp, ?_, ?_⟩
    · simp [Function.update_of_ne hx]
    · simp only [Nat.sub_self]
      rw [if_pos (cmp_FW_zero F c' q)]; simp [h4]
    · simp only [Nat.sub_self]
      rw [if_pos (cmp_BW_zero F c' q)]; simp [h5]
  · intro j τ _ _ hJ
    exact ⟨hJ.2.2.1, Expr.safe (emit_St_PB hJ.1 hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp⟩
  · intro j τ _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j τ hj1 hj hJ
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    obtain ⟨hS, hx, h6, h4', h5'⟩ := hJ
    simp only [Nat.add_sub_cancel] at h4' h5'
    have hkq : k < q.length := by omega
    have hPB := emit_St_PB hS hstd
    have hm0 : τ.mem 0 = c.n := by rw [hS.2.1]; exact h0
    have h3τ : τ.loc 3 = c' := by rw [hx 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h3]
    have hidx : (V 3 *' nE +' rdE 12 (V 6)).val τ = ((c' * c.n + (q[k]).val : ℕ) : ℤ) := by
      have : (rdE 12 (V 6)).val τ = (q[k]).val := by
        rw [val_rdE hm0 12 (V 6) (k + 1) (by simp [h6]), arr_eq_ar, hS.2.1, hq k hkq]
      simp only [Expr.val, Op.eval, val_V, val_nE, hm0, h3τ, this]
      push_cast; ring
    have hcol : (rdE 11 (V 3 *' nE +' rdE 12 (V 6))).val τ = (F c' (q[k]).val : ℤ) := by
      rw [val_rdE hm0 11 _ _ hidx, arr_eq_ar, hS.2.1]
      exact hfam c' hc' _ (q[k]).isLt
    have hFB : (0 : ℤ) ≤ F c' (q[k]).val ∧ (F c' (q[k]).val : ℤ) ≤ c.B := by
      rw [← hcol, val_rdE hm0 11 _ _ hidx, arr_eq_ar, hS.2.1]; exact hstd.1 _
    have fin : ∀ τ3 : State, emit_St c m τ3 → (∀ x, x ≠ 4 → x ≠ 5 → x ≠ 7 → τ3.loc x = τ.loc x) →
        τ3.loc 4 = (if cmp_FW F c' q (k + 1) then 1 else 0) →
        τ3.loc 5 = (if cmp_BW F c' q (k + 1) then 1 else 0) →
        τ3.loc 6 = ((k + 1 : ℕ) : ℤ) ∧
          J (k + 1 + 1) { τ3 with loc := Function.update τ3.loc 6 (((k + 1 : ℕ) : ℤ) + 1) } := by
      intro τ3 hS3 hx3 h43 h53
      have h63 : τ3.loc 6 = ((k + 1 : ℕ) : ℤ) := by
        rw [hx3 6 (by norm_num) (by norm_num) (by norm_num), h6]
      refine ⟨h63, emit_St_set hS3 (by norm_num) (by positivity) (by push_cast; omega),
        fun x a b hx6 e => ?_, by simp, ?_, ?_⟩
      · simp only [Function.update_of_ne hx6]
        rw [hx3 x a b e, hx x a b hx6 e]
      · simp only [Nat.add_sub_cancel]
        rw [Function.update_of_ne (by norm_num)]; exact h43
      · simp only [Nat.add_sub_cancel]
        rw [Function.update_of_ne (by norm_num)]; exact h53
    refine emit_then (T₁ := 35) (T₂ := 25)
      (Q₁ := fun τ1 => emit_St c m τ1 ∧ (∀ x, x ≠ 7 → τ1.loc x = τ.loc x) ∧
        τ1.loc 7 = F c' (q[k]).val)
      (Ends.set' (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_) ?_ (by omega)
    · rw [hcol]
      exact ⟨emit_St_set hS (by norm_num) hFB.1 hFB.2, fun x hx7 => by simp [hx7], by simp⟩
    rintro τ1 ⟨hS1, hx1, h71⟩
    have hPB1 := emit_St_PB hS1 hstd
    have h61 : τ1.loc 6 = ((k + 1 : ℕ) : ℤ) := by rw [hx1 6 (by norm_num), h6]
    refine emit_then (T₁ := 12) (T₂ := 12)
      (Q₁ := fun τ2 => emit_St c m τ2 ∧ (∀ x, x ≠ 4 → τ2.loc x = τ1.loc x) ∧
        τ2.loc 4 = (if cmp_FW F c' q (k + 1) then 1 else 0))
      (Ends.ite' 6 ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), trivial⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))) ?_ (by omega)
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, val_V, val_C, h71, h61] at hc
      have hFk : F c' (q[k]).val = k := by push_cast at hc; omega
      refine Ends.skip' ⟨hS1, fun x _ => rfl, ?_⟩
      rw [hx1 4 (by norm_num), h4']
      by_cases hW : cmp_FW F c' q k
      · rw [if_pos hW, if_pos ((cmp_FW_succ F c' q k hkq).2 ⟨hW, hFk⟩)]
      · rw [if_neg hW, if_neg (fun h => hW ((cmp_FW_succ F c' q k hkq).1 h).1)]
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, val_V, val_C, h71, h61] at hc
      have hFk : F c' (q[k]).val ≠ k := by
        intro h; rw [h] at hc; push_cast at hc; omega
      refine Ends.set' (Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
        ⟨emit_St_set hS1 (by norm_num) (by simp) (by simpa using hB0), fun x hx4 => by simp [hx4], ?_⟩
      rw [if_neg (fun h => hFk ((cmp_FW_succ F c' q k hkq).1 h).2)]; simp
    rintro τ2 ⟨hS2, hx2, h42⟩
    have hPB2 := emit_St_PB hS2 hstd
    have h62 : τ2.loc 6 = ((k + 1 : ℕ) : ℤ) := by rw [hx2 6 (by norm_num), h61]
    have h72 : τ2.loc 7 = F c' (q[k]).val := by rw [hx2 7 (by norm_num), h71]
    have hx2' : ∀ x, x ≠ 4 → x ≠ 5 → x ≠ 7 → τ2.loc x = τ.loc x := fun x a _ e => by
      rw [hx2 x a, hx1 x e]
    refine Ends.ite' 6 ⟨Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
      ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, val_V, val_C, h72, h62] at hc
      have hFk : F c' (q[k]).val + k + 1 = q.length := by
        rw [hqlen]; push_cast at hc; omega
      refine Ends.skip' (fin τ2 hS2 hx2' h42 ?_)
      rw [hx2 5 (by norm_num), hx1 5 (by norm_num), h5']
      by_cases hW : cmp_BW F c' q k
      · rw [if_pos hW, if_pos ((cmp_BW_succ F c' q k hkq).2 ⟨hW, hFk⟩)]
      · rw [if_neg hW, if_neg (fun h => hW ((cmp_BW_succ F c' q k hkq).1 h).1)]
    · intro hc
      simp only [Cond.Holds, Expr.val, Op.eval, val_V, val_C, h72, h62] at hc
      have hFk : F c' (q[k]).val + k + 1 ≠ q.length := by
        intro h; rw [hqlen] at h; apply hc; push_cast; omega
      refine Ends.set' (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega)) ?_
      refine fin _ (emit_St_set hS2 (by norm_num) (by simp) (by simpa using hB0))
        (fun x a b e => by simp [b, hx2' x a b e]) (by simp [h42]) ?_
      rw [if_neg (fun h => hFk ((cmp_BW_succ F c' q k hkq).1 h).2)]; simp
  · intro τ hJ
    obtain ⟨hS, hx, _, h4', h5'⟩ := hJ
    simp only [Nat.add_sub_cancel, ← hqlen] at h4' h5'
    exact ⟨hS, hx, h4', h5'⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost]
    norm_num
    omega

theorem cmp_P_succ {n : ℕ} (F : ℕ → ℕ → ℕ) (q : List (Fin n)) (j : ℕ) :
    (∀ c' < j + 1, ¬ M.colorful F c' q) ↔ (∀ c' < j, ¬ M.colorful F c' q) ∧ ¬ M.colorful F j q := by
  constructor
  · intro h; exact ⟨fun c' hc' => h c' (by omega), h j (by omega)⟩
  · rintro ⟨h1, h2⟩ c' hc'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
    · exact h1 c' h
    · exact h2

theorem cmp_cost (s ci kk : ℕ) :
    2 + (6 + ci * (70 * s + 68) + (K * (kk + 2) + 7)) ≤ K * (s + 2) * (ci + kk + 2) := by
  unfold K; nlinarith

open Classical in
/-- One round of the outer loop (row `j`). -/
theorem cmp_outer_body (c : Ctx) (F : ℕ → ℕ → ℕ) (m : ℕ → ℤ) (hstd : Std c m) (d : ℕ)
    (hfam : FamOK c.n m (M.NFof c.kk c.n) F) (q : List (Fin c.n)) (hqlen : q.length = sC c.kk)
    (hq : ∀ i (h : i < q.length), ar c.n m 12 (i + 1) = (q[i]).val) (ci j : ℕ)
    (hj : j < M.NFof c.kk c.n) (τ : State) (hS : emit_St c m τ) (h1 : τ.loc 1 = ci)
    (h3 : τ.loc 3 = j) (h2 : τ.loc 2 = if (∀ c' < j, ¬ M.colorful F c' q) then 1 else 0) :
    Ends c.lim (prog c.kk) d
      (.set 4 (C 1) ;; .set 5 (C 1) ;;
        forL 6 (C 1) (C (sC c.kk + 1)) (
          .set 7 (rdE 11 (V 3 *' nE +' rdE 12 (V 6))) ;;
          .ite (V 7 +' C 1 =' V 6) .skip (.set 4 (C 0)) ;;
          .ite (V 7 +' V 6 =' C (sC c.kk)) .skip (.set 5 (C 0))) ;;
        .ite (V 4 =' C 1) (.set 2 (C 0)) .skip ;;
        .ite (V 5 =' C 1) (.set 2 (C 0)) .skip) τ (70 * sC c.kk + 60)
      (fun τ' => emit_St c m τ' ∧ τ'.loc 1 = ci ∧ τ'.loc 3 = j ∧
        τ'.loc 2 = if (∀ c' < j + 1, ¬ M.colorful F c' q) then 1 else 0) := by
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hKC := emit_kB c
  refine emit_then (T₁ := 2) (T₂ := 70 * sC c.kk + 58)
    (Q₁ := fun τ' => emit_St c m τ' ∧ (∀ x, x ≠ 4 → τ'.loc x = τ.loc x) ∧ τ'.loc 4 = 1)
    (Ends.set' (Expr.safe (emit_St_PB hS hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
      ⟨emit_St_set hS (by norm_num) (by simp) (by simp; omega), fun x hx => by simp [hx], by simp⟩)
    ?_ (by omega)
  rintro τ1 ⟨hS1, hx1, h41⟩
  refine emit_then (T₁ := 2) (T₂ := 70 * sC c.kk + 56)
    (Q₁ := fun τ' => emit_St c m τ' ∧ (∀ x, x ≠ 4 → x ≠ 5 → τ'.loc x = τ.loc x) ∧ τ'.loc 4 = 1 ∧
      τ'.loc 5 = 1)
    (Ends.set' (Expr.safe (emit_St_PB hS1 hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
      ⟨emit_St_set hS1 (by norm_num) (by simp) (by simp; omega),
        fun x hx hx5 => by simp [hx5, hx1 x hx], by simp [h41], by simp⟩)
    ?_ (by omega)
  rintro τ2 ⟨hS2, hx2, h42, h52⟩
  have h32 : τ2.loc 3 = j := by rw [hx2 3 (by norm_num) (by norm_num), h3]
  refine emit_then (T₁ := 70 * sC c.kk + 10) (T₂ := 46)
    (cmp_inner c F m hstd d hfam q hqlen hq j hj τ2 hS2 h32 h42 h52) ?_ (by omega)
  rintro τ3 ⟨hS3, hx3, h43, h53⟩
  have hx3' : ∀ x, x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → τ3.loc x = τ.loc x := fun x a b e f => by
    rw [hx3 x a b e f, hx2 x a b]
  have hPB3 := emit_St_PB hS3 hstd
  set Pj := ∀ c' < j, ¬ M.colorful F c' q with hPj
  set FW := cmp_FW F j q q.length with hFW
  set BW := cmp_BW F j q q.length with hBW
  refine emit_then (T₁ := 20) (T₂ := 26)
    (Q₁ := fun τ' => emit_St c m τ' ∧ (∀ x, x ≠ 2 → τ'.loc x = τ3.loc x) ∧
      τ'.loc 2 = if (Pj ∧ ¬ FW) then 1 else 0)
    (Ends.ite' 6 ⟨trivial, Expr.safe hPB3 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))) ?_ (by omega)
  · intro hc
    simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc
    have hW : FW := by
      by_contra h; rw [h43, if_neg h] at hc; norm_num at hc
    refine Ends.set' (Expr.safe hPB3 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
      ⟨emit_St_set hS3 (by norm_num) (by simp) (by simpa using hB0), fun x hx => by simp [hx], ?_⟩
    rw [if_neg (fun h => h.2 hW)]; simp
  · intro hc
    simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc
    have hW : ¬ FW := fun h => hc (by rw [h43, if_pos h])
    refine Ends.skip' ⟨hS3, fun x _ => rfl, ?_⟩
    rw [hx3' 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h2]
    by_cases hP : Pj
    · rw [if_pos hP, if_pos ⟨hP, hW⟩]
    · rw [if_neg hP, if_neg (fun h => hP h.1)]
  rintro τ4 ⟨hS4, hx4, h24⟩
  have hPB4 := emit_St_PB hS4 hstd
  have h54 : τ4.loc 5 = if BW then 1 else 0 := by rw [hx4 5 (by norm_num), h53]
  have hfin : ∀ τ5 : State, emit_St c m τ5 → (∀ x, x ≠ 2 → τ5.loc x = τ4.loc x) →
      τ5.loc 2 = (if (Pj ∧ ¬ FW ∧ ¬ BW) then 1 else 0) →
      emit_St c m τ5 ∧ τ5.loc 1 = ci ∧ τ5.loc 3 = j ∧
        τ5.loc 2 = if (∀ c' < j + 1, ¬ M.colorful F c' q) then 1 else 0 := by
    intro τ5 hS5 hx5 h25
    refine ⟨hS5, ?_, ?_, ?_⟩
    · rw [hx5 1 (by norm_num), hx4 1 (by norm_num),
        hx3' 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h1]
    · rw [hx5 3 (by norm_num), hx4 3 (by norm_num),
        hx3' 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h3]
    · rw [h25]
      have e : (∀ c' < j + 1, ¬ M.colorful F c' q) ↔ (Pj ∧ ¬ FW ∧ ¬ BW) := by
        rw [cmp_P_succ, cmp_colorful, not_or]
      by_cases hP : Pj ∧ ¬ FW ∧ ¬ BW
      · rw [if_pos hP, if_pos (e.2 hP)]
      · rw [if_neg hP, if_neg (fun h => hP (e.1 h))]
  refine Ends.ite' 6 ⟨trivial, Expr.safe hPB4 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
  · intro hc
    simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc
    have hW : BW := by
      by_contra h; rw [h54, if_neg h] at hc; norm_num at hc
    refine Ends.set' (Expr.safe hPB4 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
      (hfin _ (emit_St_set hS4 (by norm_num) (by simp) (by simpa using hB0)) (fun x hx => by simp [hx]) ?_)
    rw [if_neg (fun h => h.2.2 hW)]; simp
  · intro hc
    simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc
    have hW : ¬ BW := fun h => hc (by rw [h54, if_pos h])
    refine Ends.skip' (hfin τ4 hS4 (fun x _ => rfl) ?_)
    rw [h24]
    by_cases hP : Pj ∧ ¬ FW
    · rw [if_pos hP, if_pos ⟨hP.1, hP.2, hW⟩]
    · rw [if_neg hP, if_neg (fun h => hP ⟨h.1, h.2.1⟩)]

open Classical in
theorem complete_ok (c : Ctx) (F : ℕ → ℕ → ℕ) (ci : ℕ) (O : List (List (Fin c.n))) (u : Fin c.n)
    (q : List (Fin c.n)) : S_complete c F ci O u q := by
  intro hargs d m hd hstd ⟨hout, hroom, hqlen, hnd, hfam, hci, hu, hq⟩
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hKC := emit_kB c
  have hciB : (ci : ℤ) ≤ c.B := (hargs _ (by simp)).2
  have hfr : ∀ x, 0 ≤ frame [0, (ci : ℤ)] x ∧ frame [0, (ci : ℤ)] x ≤ c.B :=
    frame_bnd _ (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨le_rfl, hB0⟩
      · exact ⟨by positivity, hciB⟩) hB0
  have hσ0 : emit_St c m ⟨frame [0, (ci : ℤ)], m⟩ := ⟨hfr, rfl, rfl⟩
  have hq' : ∀ i (h : i < q.length), ar c.n m 12 (i + 1) = (q[i]).val := hq
  unfold completeB
  refine emit_then (T₁ := 2) (T₂ := 6 + ci * (70 * sC c.kk + 68) + (K * (c.kk + 2) + 7))
    (Q₁ := fun τ => emit_St c m τ ∧ τ.loc 1 = ci ∧ τ.loc 2 = 1)
    (Ends.set' (Expr.safe (emit_St_PB hσ0 hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
      ⟨emit_St_set hσ0 (by norm_num) (by simp) (by simp; omega), by simp, by simp⟩) ?_
    (cmp_cost (sC c.kk) ci c.kk)
  rintro σ1 ⟨hS1, h11, h21⟩
  let I : ℕ → State → Prop := fun j τ => emit_St c m τ ∧ τ.loc 1 = ci ∧ τ.loc 3 = j ∧
    τ.loc 2 = if (∀ c' < j, ¬ M.colorful F c' q) then 1 else 0
  refine emit_then (T₁ := 6 + ci * (70 * sC c.kk + 68)) (T₂ := K * (c.kk + 2) + 7)
    (Ends.forL' 0 ci (Nat.zero_le _) I (fun _ => 70 * sC c.kk + 60)
      (Expr.safe (emit_St_PB hS1 hstd) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ (fun _ h => h) ?_)
    ?_ (by omega)
  · refine ⟨emit_St_set hS1 (by norm_num) (by simp) hB0, by simp [h11], by simp, ?_⟩
    show Function.update σ1.loc 3 ((0:ℕ):ℤ) 2 = _
    rw [Function.update_of_ne (by norm_num), h21, if_pos (fun c' h => absurd h (Nat.not_lt_zero _))]
  · intro j τ _ _ hI
    exact ⟨hI.2.2.1, trivial, by simp [hI.2.1]⟩
  · intro j τ _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j τ _ hj hI
    obtain ⟨hS, h1, h3, h2⟩ := hI
    refine Ends.mono' (cmp_outer_body c F m hstd d hfam q hqlen hq' ci j (by omega) τ hS h1 h3 h2)
      le_rfl ?_
    rintro τ' ⟨hS', h1', h3', h2'⟩
    refine ⟨h3', emit_St_set hS' (by norm_num) (by positivity) (by push_cast; omega), ?_, by simp, ?_⟩
    · show Function.update τ'.loc 3 ((j:ℤ) + 1) 1 = _
      rw [Function.update_of_ne (by norm_num), h1']
    · show Function.update τ'.loc 3 ((j:ℤ) + 1) 2 = _
      rw [Function.update_of_ne (by norm_num), h2']
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost]
    have : 1 + 3 + (70 * sC c.kk + 60 + 4) = 70 * sC c.kk + 68 := by ring
    rw [Nat.sub_zero, this]; omega
  rintro σ2 ⟨hS2, _, _, h22⟩
  have hPB2 := emit_St_PB hS2 hstd
  have hm2 : σ2.mem = m := hS2.2.1
  refine Ends.ite' (3 + K * (c.kk + 2)) ⟨trivial, Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by ((try simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]) <;> omega))
  · intro hc
    simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc
    have hF : M.isFirst F ci q := by
      by_contra h
      rw [h22, if_neg (show ¬ ∀ c' < ci, ¬ M.colorful F c' q from h)] at hc; norm_num at hc
    rw [if_pos hF] at hroom
    have hlenp : (u :: q).length = 2 * c.kk := by
      simp [hqlen, sC]; omega
    refine SpecP.call (emit_ok c O (u :: q)) (by simp [prog, pEmit]) (by omega) (by omega)
      (by simp) rfl (by simp) (by rw [hm2]; exact hstd) ?_ ?_ (by simp)
    · rw [hm2]
      refine ⟨hout, hroom, hlenp, hnd, ?_⟩
      intro i hi
      cases i with
      | zero => simpa using hu
      | succ i => simpa using hq i (by simp at hi; omega)
    · intro m' r hst' hr0 hrB hpost
      rw [hm2] at hpost
      refine ⟨hst', by simpa using hr0, by simpa using hrB, ?_⟩
      rw [if_pos hF]
      exact hpost
  · intro hc
    simp only [Cond.Holds, val_V, val_C, Nat.cast_one] at hc
    have hF : ¬ M.isFirst F ci q := by
      intro h; apply hc; rw [h22, if_pos (show ∀ c' < ci, ¬ M.colorful F c' q from h)]
    refine Ends.skip' ⟨by rw [hm2]; exact hstd, by rw [hS2.2.2], by rw [hS2.2.2]; exact hB0, ?_⟩
    rw [if_neg hF, hm2]
    refine ⟨Same.refl _ _ _, fun _ _ => rfl, ?_⟩
    rw [hm2] at *
    exact hout

end ECL


