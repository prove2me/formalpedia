-- Prove2me | Definitions.hex_e4.hex_fb.Def_EvenCycleListing723_RAM_P_GraphOps
-- name    : EvenCycleListing723_RAM_P_GraphOps
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:40:31.032802+00:00
-- url     : https://prove2.me/theorems/e4fbcd3d-1683-428f-83fa-09e9566a7f35
-- title:
--   Proofs: deletion, breadth-first search, clearing
-- statement:
--   Swap deletion of the root from all adjacency arrays keeps them exact for the smaller alive set; the layered breadth-first search marks exactly the ball of radius $k$ with distances plus one, within $O(k(n+W_u))$ steps.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_31.hex_9a.Def_EvenCycleListing723_RAM_Help

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace ECL
open Light EvenCycleListing723.Main

/-! ## Generic helpers -/

/-- Store into array `r` at an index of known value. -/
theorem gops_wr {c : Ctx} {d : ℕ} {σ : State} {r : ℕ} (hr : r < 20) {e x : Expr} {i : ℕ}
    {Q : State → Prop} {T : ℕ} (hloc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (hst : Std c σ.mem)
    (he1 : (A r e).eclOK = true) (hc1 : (A r e).eclCLe c.B)
    (he2 : x.eclOK = true) (hc2 : x.eclCLe c.B) (hi : e.val σ = i) (hiB : (i : ℤ) ≤ c.B)
    {v : ℤ} (hx : x.val σ = v) (hT : (A r e).cost + x.cost + 1 ≤ T)
    (hQ : Q { σ with mem := Function.update σ.mem (cell c.n r i) v }) :
    Ends c.lim (prog c.kk) d (wr r e x) σ T Q := by
  have hPB : PB c.B σ := ⟨hloc, hst.1⟩
  have hs1 := Expr.safe hPB c.hl _ he1 hc1
  have hs2 := Expr.safe hPB c.hl _ he2 hc2
  have h0 := hst.2
  have haddr : (A r e).val σ = (cell c.n r i : ℤ) := val_A_nat h0 r e i hi
  unfold wr
  refine Ends.store' hs1 hs2 (by rw [haddr]; exact c.addr hr hiB) hT ?_
  rw [haddr, Int.toNat_natCast, hx]
  exact hQ

/-- Assignment to a local with a known value. -/
theorem gops_set {c : Ctx} {d : ℕ} {σ : State} {x : ℕ} {e : Expr} {v : ℤ}
    {Q : State → Prop} {T : ℕ} (hloc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (hst : Std c σ.mem)
    (he : e.eclOK = true) (hc : e.eclCLe c.B) (hv : e.val σ = v) (hT : e.cost + 1 ≤ T)
    (hQ : Q { σ with loc := Function.update σ.loc x v }) :
    Ends c.lim (prog c.kk) d (.set x e) σ T Q := by
  have hPB : PB c.B σ := ⟨hloc, hst.1⟩
  refine Ends.set' (Expr.safe hPB c.hl _ he hc) hT ?_
  rw [hv]; exact hQ

theorem gops_locs_frame (c : Ctx) (args : List ℤ) (h : ∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) :
    ∀ x, 0 ≤ frame args x ∧ frame args x ≤ c.B :=
  frame_bnd args h c.B_nonneg


/-! ## clearColoring -/

theorem clearCol_ok (c : Ctx) : S_clearCol c := by
  intro _ d m _ hstd _
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  unfold clearColB
  let I : ℕ → State → Prop := fun j σ' =>
    σ'.loc 1 = j ∧ σ'.loc 0 = 0 ∧ (∀ x, 0 ≤ σ'.loc x ∧ σ'.loc x ≤ c.B) ∧ Std c σ'.mem ∧
      Same c.n [6, 7, 9] m σ'.mem ∧
      ∀ v < j, ar c.n σ'.mem 6 v = 0 ∧ ar c.n σ'.mem 7 v = 0 ∧ ar c.n σ'.mem 9 v = 0
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [frame_zero, hB0], hstd.1⟩
  refine Ends.forL' 0 c.n (Nat.zero_le _) I (fun _ => 100)
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [frame_zero], locs_update (fun x => by simp [frame_zero, hB0]) 1 le_rfl hB0,
      hstd, Same.refl _ _ _, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
  · intro j σ' _ _ hI
    exact ⟨hI.1, Expr.safe ⟨hI.2.2.1, hI.2.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, hI.2.2.2.1.2]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    obtain ⟨h1, h0, hloc, hst, hsame, hdone⟩ := hI
    have hPB : PB c.B σ' := ⟨hloc, hst.1⟩
    have hjB : (j : ℤ) ≤ c.B := by push_cast; omega
    refine Ends.seq' 20 80 (gops_wr (by norm_num) hloc hst rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
      (by simp [h1]) hjB rfl (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
    have hst1 := Std.store (r := 6) (i := j) hst (le_refl (0:ℤ)) hB0
    refine Ends.seq' 20 20 (gops_wr (by norm_num) hloc hst1 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
      (by simp [h1]) hjB rfl (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
    have hst2 := Std.store (r := 7) (i := j) hst1 (le_refl (0:ℤ)) hB0
    refine gops_wr (by norm_num) hloc hst2 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
      (by simp [h1]) hjB rfl (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    simp only [val_C, Nat.cast_zero]
    refine ⟨h1, by simp [h1], by simp [h0], locs_update hloc 1 (by positivity) (by push_cast; omega),
      Std.store hst2 le_rfl hB0, ?_, fun v hv => ?_⟩
    · exact hsame.trans ((Same.store (by simp) (by norm_num) _ _).trans
        ((Same.store (by simp) (by norm_num) _ _).trans (Same.store (by simp) (by norm_num) _ _)))
    · by_cases hvj : v = j
      · subst hvj
        refine ⟨?_, ?_, ar_update_same _ _⟩
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num)),
            ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num)), ar_update_same]
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num)), ar_update_same]
      · obtain ⟨a6, a7, a9⟩ := hdone v (by omega)
        refine ⟨?_, ?_, ?_⟩ <;>
        · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hvj),
            ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hvj),
            ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hvj)]
          assumption
  · intro σ' hI
    obtain ⟨_, h0, _, hst, hsame, hdone⟩ := hI
    exact ⟨hst, by rw [h0], by rw [h0]; exact hB0, hsame, hdone⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, K, nE, C, Expr.cost, Nat.sub_zero]
    omega

/-! ## Adjacency rows -/

/-- Row `v` of the adjacency structure represents the set `S`. -/
def gops_LOK (n : ℕ) (m : ℕ → ℤ) (v : ℕ) (S : Finset (Fin n)) : Prop :=
  0 ≤ ar n m 2 v ∧
  (∀ i < (ar n m 2 v).toNat, ∀ j < (ar n m 2 v).toNat, ar n m 0 (v * n + i) = ar n m 0 (v * n + j) → i = j) ∧
  (∀ w : Fin n, (∃ i < (ar n m 2 v).toNat, ar n m 0 (v * n + i) = w) ↔ w ∈ S) ∧
  (∀ i < (ar n m 2 v).toNat, 0 ≤ ar n m 0 (v * n + i) ∧ ar n m 0 (v * n + i) < n) ∧
  ∀ w ∈ S, 0 ≤ ar n m 1 (v * n + w) ∧ ar n m 1 (v * n + w) < ar n m 2 v ∧
    ar n m 0 (v * n + (ar n m 1 (v * n + w)).toNat) = w

theorem gops_LOK_iff (n : ℕ) (m : ℕ → ℤ) (v : ℕ) (S : Finset (Fin n)) :
    (0 ≤ ar n m 2 v ∧ (adjList n m v).Nodup ∧
      (∀ w : Fin n, (w.val : ℤ) ∈ adjList n m v ↔ w ∈ S) ∧
      (∀ x ∈ adjList n m v, 0 ≤ x ∧ x < n) ∧
      ∀ w ∈ S, 0 ≤ ar n m 1 (v * n + w) ∧ ar n m 1 (v * n + w) < ar n m 2 v ∧
        ar n m 0 (v * n + (ar n m 1 (v * n + w)).toNat) = w) ↔ gops_LOK n m v S := by
  unfold gops_LOK adjList
  rw [List.nodup_map_iff_inj_on List.nodup_range]
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun i hi j hj he => h2 i hi j hj he, fun w => ?_, fun i hi => h4 _ i hi rfl, h5⟩
    rw [← h3 w]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun i hi j hj he => h2 i hi j hj he, fun w => ?_, ?_, h5⟩
    · rw [← h3 w]
    · rintro x i hi rfl; exact h4 i hi

theorem gops_rowne {n v w i i' : ℕ} (hvw : v ≠ w) (hi : i < n) (hi' : i' < n) :
    v * n + i ≠ w * n + i' := by
  intro h
  rcases Nat.lt_or_gt_of_ne hvw with h' | h'
  · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at this; linarith
  · have := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h')
    rw [Nat.succ_mul] at this; linarith

theorem gops_LOK_len {n : ℕ} {m : ℕ → ℤ} {v : ℕ} {S : Finset (Fin n)} (h : gops_LOK n m v S) :
    (ar n m 2 v).toNat ≤ n := by
  obtain ⟨_, hinj, _, hb, _⟩ := h
  have := Finset.card_le_card_of_injOn (s := Finset.range (ar n m 2 v).toNat) (t := Finset.range n)
    (fun i => (ar n m 0 (v * n + i)).toNat) (fun i hi => by
      simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢
      have := hb i hi; omega) (fun i hi j hj he => by
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have := hb i hi; have := hb j hj
      exact hinj i hi j hj (by simp only at he; omega))
  simpa using this

theorem gops_LOK_frame {n : ℕ} {m m' : ℕ → ℤ} {v : ℕ} {S : Finset (Fin n)} (h : gops_LOK n m v S)
    (h2 : ar n m' 2 v = ar n m 2 v) (h0 : ∀ i < n, ar n m' 0 (v * n + i) = ar n m 0 (v * n + i))
    (h1 : ∀ w < n, ar n m' 1 (v * n + w) = ar n m 1 (v * n + w)) : gops_LOK n m' v S := by
  have hl := gops_LOK_len h
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨h2 ▸ a1, fun i hi j hj he => ?_, fun w => ?_, fun i hi => ?_, fun w hw => ?_⟩
  · rw [h2] at hi hj
    rw [h0 i (by omega), h0 j (by omega)] at he
    exact a2 i hi j hj he
  · rw [h2, ← a3 w]
    constructor
    · rintro ⟨i, hi, he⟩; exact ⟨i, hi, by rw [← h0 i (by omega)]; exact he⟩
    · rintro ⟨i, hi, he⟩; exact ⟨i, hi, by rw [h0 i (by omega)]; exact he⟩
  · rw [h2] at hi; rw [h0 i (by omega)]; exact a4 i hi
  · obtain ⟨b1, b2, b3⟩ := a5 w hw
    rw [h1 w w.isLt, h2, h0 _ (by omega)]
    exact ⟨b1, b2, b3⟩

theorem gops_nbr_erase {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u w : Fin n) :
    neighbors G (A.erase u) w = (neighbors G A w).erase u := by
  ext x
  simp only [neighbors, Finset.mem_filter, Finset.mem_erase]
  tauto

theorem gops_ar_upd {n r r' i j : ℕ} (hr : r < 20) (hr' : r' < 20) (m : ℕ → ℤ) (v : ℤ) :
    ar n (Function.update m (cell n r i) v) r' j = if r' = r ∧ j = i then v else ar n m r' j :=
  arr_update hr hr' ⟨fun _ => 0, m⟩ v

/-- Swap-remove of `u` from row `w`. -/
theorem gops_swap {n : ℕ} {m : ℕ → ℤ} {w : ℕ} {S : Finset (Fin n)} {u : Fin n}
    (h : gops_LOK n m w S) (hu : u ∈ S) (p lw last : ℤ)
    (hp : p = ar n m 1 (w * n + u)) (hlw : lw = ar n m 2 w - 1)
    (hlast : last = ar n m 0 (w * n + lw.toNat)) :
    gops_LOK n (Function.update (Function.update (Function.update m (cell n 0 (w * n + p.toNat)) last)
      (cell n 1 (w * n + last.toNat)) p) (cell n 2 w) lw) w (S.erase u) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨p0, pl, pu⟩ := a5 u hu
  rw [← hp] at p0 pl pu
  set m' := Function.update (Function.update (Function.update m (cell n 0 (w * n + p.toNat)) last)
      (cell n 1 (w * n + last.toNat)) p) (cell n 2 w) lw with hm'
  have h2 : ar n m' 2 w = lw := by
    rw [hm', gops_ar_upd (by norm_num) (by norm_num)]; simp
  have h0 : ∀ i, ar n m' 0 (w * n + i) = if i = p.toNat then last else ar n m 0 (w * n + i) := by
    intro i
    rw [hm', gops_ar_upd (by norm_num) (by norm_num), gops_ar_upd (by norm_num) (by norm_num),
      gops_ar_upd (by norm_num) (by norm_num)]
    simp
  have h1 : ∀ x, ar n m' 1 (w * n + x) = if x = last.toNat then p else ar n m 1 (w * n + x) := by
    intro x
    rw [hm', gops_ar_upd (by norm_num) (by norm_num), gops_ar_upd (by norm_num) (by norm_num),
      gops_ar_upd (by norm_num) (by norm_num)]
    simp
  have hlwN : lw.toNat = (ar n m 2 w).toNat - 1 := by omega
  have hpN : p.toNat < (ar n m 2 w).toNat := by omega
  rw [hlwN] at hlast
  have hlastb := a4 ((ar n m 2 w).toNat - 1) (by omega)
  rw [← hlast] at hlastb
  have hlc : (last.toNat : ℤ) = last := Int.toNat_of_nonneg hlastb.1
  unfold gops_LOK
  rw [h2, hlwN]
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj he
    rw [h0, h0] at he
    split_ifs at he with hi' hj' hj'
    · omega
    · rw [hlast] at he; have := a2 _ (by omega) _ (by omega) he; omega
    · rw [hlast] at he; have := a2 _ (by omega) _ (by omega) he; omega
    · exact a2 _ (by omega) _ (by omega) he
  · intro w'
    constructor
    · rintro ⟨i, hi, he⟩
      rw [h0] at he
      rw [Finset.mem_erase]
      split_ifs at he with hi'
      · refine ⟨?_, (a3 w').1 ⟨(ar n m 2 w).toNat - 1, by omega, by rw [← hlast, he]⟩⟩
        rintro rfl
        rw [← pu, hlast] at he
        have := a2 _ (by omega) _ (by omega) he; omega
      · refine ⟨?_, (a3 w').1 ⟨i, by omega, he⟩⟩
        rintro rfl
        rw [← pu] at he
        exact hi' (a2 _ (by omega) _ (by omega) he)
    · intro hw
      rw [Finset.mem_erase] at hw
      obtain ⟨i, hi, he⟩ := (a3 w').2 hw.2
      have hip : i ≠ p.toNat := by
        rintro rfl
        exact hw.1 (Fin.ext (by have := he.symm.trans pu; exact_mod_cast this))
      by_cases hil : i = (ar n m 2 w).toNat - 1
      · refine ⟨p.toNat, by omega, ?_⟩
        rw [h0, if_pos rfl, hlast, ← hil]; exact he
      · refine ⟨i, by omega, ?_⟩
        rw [h0, if_neg hip]; exact he
  · intro i hi
    rw [h0]; split_ifs
    · exact hlastb
    · exact a4 i (by omega)
  · intro w' hw
    rw [Finset.mem_erase] at hw
    obtain ⟨q0, ql, qa⟩ := a5 w' hw.2
    rw [h1]
    by_cases hx : (w' : ℕ) = last.toNat
    · rw [if_pos hx]
      have hpl : p.toNat ≠ (ar n m 2 w).toNat - 1 := by
        intro hpe
        apply hw.1
        apply Fin.ext
        have e1 : ((w' : ℕ) : ℤ) = last := by rw [hx]; exact hlc
        have e3 : last = ((u : ℕ) : ℤ) := by rw [hlast, ← hpe, pu]
        exact_mod_cast e1.trans e3
      refine ⟨p0, by omega, ?_⟩
      rw [h0, if_pos rfl, ← hlc, hx]
    · rw [if_neg hx]
      have hq1 : (ar n m 1 (w * n + w')).toNat ≠ p.toNat := by
        intro hq
        apply hw.1
        apply Fin.ext
        rw [hq, pu] at qa
        exact_mod_cast qa.symm
      have hq2 : (ar n m 1 (w * n + w')).toNat ≠ (ar n m 2 w).toNat - 1 := by
        intro hq
        apply hx
        rw [hq, ← hlast] at qa
        rw [qa]; simp
      refine ⟨q0, by omega, ?_⟩
      rw [h0, if_neg hq1]; exact qa

theorem gops_idx (c : Ctx) {w i : ℕ} (hw : w < c.n) (hi : i < c.n) : ((w * c.n + i : ℕ) : ℤ) ≤ c.B := by
  have h1 := Nat.mul_le_mul_right c.n (Nat.succ_le_of_lt hw)
  rw [Nat.succ_mul] at h1
  have h2 : w * c.n + i ≤ c.n * c.n := by omega
  have := c.nn_le
  have h3 : ((w * c.n + i : ℕ) : ℤ) ≤ ((c.n * c.n : ℕ) : ℤ) := by exact_mod_cast h2
  push_cast at h3 this ⊢; linarith

theorem gops_rdS {n : ℕ} (L M : ℕ → ℤ) (h0 : M 0 = n) (r : ℕ) (e : Expr) (i : ℕ)
    (hi : e.val ⟨L, M⟩ = i) : (rdE r e).val ⟨L, M⟩ = ar n M r i :=
  val_rdE (σ := ⟨L, M⟩) h0 r e i hi

theorem gops_mem_le (c : Ctx) {m : ℕ → ℤ} (hst : Std c m) (r i : ℕ) :
    0 ≤ ar c.n m r i ∧ ar c.n m r i ≤ c.B := hst.1 _

/-- The memory after the swap-remove of `u` from row `w`. -/
def gops_swapM (n : ℕ) (M : ℕ → ℤ) (w u : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update M
    (cell n 0 (w * n + (ar n M 1 (w * n + u)).toNat)) (ar n M 0 (w * n + (ar n M 2 w - 1).toNat)))
    (cell n 1 (w * n + (ar n M 0 (w * n + (ar n M 2 w - 1).toNat)).toNat)) (ar n M 1 (w * n + u)))
    (cell n 2 w) (ar n M 2 w - 1)

/-- The swap branch of `deleteRoot`. -/
theorem gops_del_swap (c : Ctx) {d : ℕ} (σ : State) {S : Finset (Fin c.n)} (u : Fin c.n) (w : ℕ)
    (hw : w < c.n) (hloc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (hst : Std c σ.mem)
    (h1 : σ.loc 1 = u) (h2 : σ.loc 2 = w) (hL : gops_LOK c.n σ.mem w S) (hu : u ∈ S) :
    Ends c.lim (prog c.kk) d
      (.set 3 (rdE 1 (V 2 *' nE +' V 1)) ;;
         .set 5 (rdE 2 (V 2) -' C 1) ;;
         .set 4 (rdE 0 (V 2 *' nE +' V 5)) ;;
         wr 0 (V 2 *' nE +' V 3) (V 4) ;;
         wr 1 (V 2 *' nE +' V 4) (V 3) ;;
         wr 2 (V 2) (V 5)) σ 200
      (fun σ'' => σ''.loc 2 = w ∧ σ''.loc 1 = u ∧ σ''.loc 0 = σ.loc 0 ∧
        (∀ x, 0 ≤ σ''.loc x ∧ σ''.loc x ≤ c.B) ∧
        σ''.mem = gops_swapM c.n σ.mem w u) := by
  unfold gops_swapM
  have hlen := gops_LOK_len hL
  obtain ⟨a1, a2, a3, a4, a5⟩ := hL
  obtain ⟨p0, pl, pu⟩ := a5 u hu
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have h0 := hst.2
  have hpB := gops_mem_le c hst 1 (w * c.n + u)
  have hlB := gops_mem_le c hst 2 w
  obtain ⟨p, hp⟩ : ∃ p, p = ar c.n σ.mem 1 (w * c.n + u) := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓ⟩ : ∃ l, l = ar c.n σ.mem 2 w := ⟨_, rfl⟩
  rw [← hp] at p0 pl pu hpB ⊢
  rw [← hℓ] at a1 a2 a3 a4 hlen pl hlB ⊢
  have hlN : (ℓ - 1).toNat = ℓ.toNat - 1 := by omega
  obtain ⟨last, hlast⟩ : ∃ l, l = ar c.n σ.mem 0 (w * c.n + (ℓ - 1).toNat) := ⟨_, rfl⟩
  rw [← hlast]
  have hlastb := a4 (ℓ.toNat - 1) (by omega)
  rw [← hlN, ← hlast] at hlastb
  have hlastB : last ≤ c.B := by omega
  have hlc : (last.toNat : ℤ) = last := Int.toNat_of_nonneg hlastb.1
  have hpc : (p.toNat : ℤ) = p := Int.toNat_of_nonneg p0
  have hl1c : ((ℓ - 1).toNat : ℤ) = ℓ - 1 := Int.toNat_of_nonneg (by omega)
  -- 1. i := pos[w*n+u]
  refine Ends.seq' 25 175 (gops_set hloc hst rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (v := p) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
  · rw [gops_rdS _ _ h0 1 _ (w * c.n + u) (by simp [V, nE, h1, h2, h0])]; exact hp.symm
  have hloc1 := locs_update hloc 3 p0 hpB.2
  -- 2. lw := len[w] - 1
  refine Ends.seq' 25 150 (gops_set hloc1 hst rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (v := ℓ - 1) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
  · simp only [Expr.val, Op.eval]
    rw [gops_rdS _ _ h0 2 _ w ?_]
    · simp [hℓ, C]
    · simp [V, h2]
  have hloc2 := locs_update hloc1 5 (v := ℓ - 1) (by omega) (by omega)
  -- 3. last := adj[w*n+lw]
  refine Ends.seq' 25 125 (gops_set hloc2 hst rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (v := last) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
  · rw [gops_rdS _ _ h0 0 _ (w * c.n + (ℓ - 1).toNat) ?_]
    · exact hlast.symm
    · simp [V, nE, h0, h2, hl1c]; omega
  have hloc3 := locs_update hloc2 4 hlastb.1 hlastB
  -- 4. adj[w*n+i] := last
  refine Ends.seq' 25 100 (gops_wr (by norm_num) hloc3 hst rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl trivial
    (i := w * c.n + p.toNat) (by simp [V, nE, h0, h2, hpc]) (gops_idx c hw (by omega))
    (v := last) (by simp [V]) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
  have hst4 := Std.store (r := 0) (i := w * c.n + p.toNat) hst hlastb.1 hlastB
  -- 5. pos[w*n+last] := i
  refine Ends.seq' 25 75 (gops_wr (by norm_num) hloc3 hst4 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl trivial
    (i := w * c.n + last.toNat) (by simp [V, nE, hst4.2, h2, hlc]) (gops_idx c hw (by omega))
    (v := p) (by simp [V]) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
  have hst5 := Std.store (r := 1) (i := w * c.n + last.toNat) hst4 p0 hpB.2
  -- 6. len[w] := lw
  refine gops_wr (by norm_num) hloc3 hst5 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl trivial
    (i := w) (by simp [V, h2]) (by omega) (v := ℓ - 1) (by simp [V]) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  refine ⟨by simp [h2], by simp [h1], by simp, hloc3, ?_⟩
  simp only [hlN]

theorem gops_swapM_LOK {n : ℕ} {m : ℕ → ℤ} {w : ℕ} {S : Finset (Fin n)} {u : Fin n}
    (h : gops_LOK n m w S) (hu : u ∈ S) : gops_LOK n (gops_swapM n m w u) w (S.erase u) :=
  gops_swap h hu _ _ _ rfl rfl rfl

theorem gops_swapM_other {n : ℕ} {m : ℕ → ℤ} {w v : ℕ} {S T : Finset (Fin n)} {u : Fin n}
    (h : gops_LOK n m w S) (hu : u ∈ S) (hvw : v ≠ w) (hLv : gops_LOK n m v T) :
    gops_LOK n (gops_swapM n m w u) v T := by
  have hlen := gops_LOK_len h
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨p0, pl, pu⟩ := a5 u hu
  have hlb := a4 ((ar n m 2 w).toNat - 1) (by omega)
  have hl1 : (ar n m 2 w - 1).toNat = (ar n m 2 w).toNat - 1 := by omega
  rw [← hl1] at hlb
  refine gops_LOK_frame hLv ?_ (fun i hi => ?_) (fun x hx => ?_)
  · unfold gops_swapM
    rw [gops_ar_upd (by norm_num) (by norm_num), gops_ar_upd (by norm_num) (by norm_num),
      gops_ar_upd (by norm_num) (by norm_num)]
    simp [hvw]
  · unfold gops_swapM
    rw [gops_ar_upd (by norm_num) (by norm_num), gops_ar_upd (by norm_num) (by norm_num),
      gops_ar_upd (by norm_num) (by norm_num)]
    have := gops_rowne (n := n) hvw hi (i' := (ar n m 1 (w * n + u)).toNat) (by omega)
    simp [this]
  · unfold gops_swapM
    rw [gops_ar_upd (by norm_num) (by norm_num), gops_ar_upd (by norm_num) (by norm_num),
      gops_ar_upd (by norm_num) (by norm_num)]
    have := gops_rowne (n := n) hvw hx
      (i' := (ar n m 0 (w * n + (ar n m 2 w - 1).toNat)).toNat) (by omega)
    rw [hl1] at this
    simp [this, hl1]

theorem gops_swapM_ar3 {n : ℕ} (m : ℕ → ℤ) (w u v : ℕ) : ar n (gops_swapM n m w u) 3 v = ar n m 3 v := by
  unfold gops_swapM
  rw [gops_ar_upd (by norm_num) (by norm_num), gops_ar_upd (by norm_num) (by norm_num),
    gops_ar_upd (by norm_num) (by norm_num)]
  simp

theorem gops_swapM_std (c : Ctx) {m : ℕ → ℤ} {w : ℕ} {S : Finset (Fin c.n)} {u : Fin c.n}
    (hst : Std c m) (h : gops_LOK c.n m w S) (hu : u ∈ S) : Std c (gops_swapM c.n m w u) := by
  obtain ⟨p0, pl, pu⟩ := h.2.2.2.2 u hu
  have := gops_mem_le c hst 2 w
  unfold gops_swapM
  exact Std.store (Std.store (Std.store hst (gops_mem_le c hst _ _).1 (gops_mem_le c hst _ _).2)
    (gops_mem_le c hst _ _).1 (gops_mem_le c hst _ _).2) (by omega) (by omega)

theorem gops_swapM_same (n : ℕ) (m : ℕ → ℤ) (w u : ℕ) : Same n [0, 1, 2, 3] m (gops_swapM n m w u) := by
  unfold gops_swapM
  exact ((Same.store (by simp) (by norm_num) _ _).trans (Same.store (by simp) (by norm_num) _ _)).trans
    (Same.store (by simp) (by norm_num) _ _)

/-- Loop invariant of `deleteRoot` before iteration `j`. -/
def gops_DelInv (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n)
    (m : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 2 = j ∧ σ.loc 1 = u ∧ σ.loc 0 = 0 ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ Std c σ.mem ∧
    Same c.n [0, 1, 2, 3] m σ.mem ∧ (∀ v : Fin c.n, ar c.n σ.mem 3 v = if v ∈ A.erase u then 1 else 0) ∧
    ∀ v : Fin c.n, v ∈ A.erase u →
      gops_LOK c.n σ.mem v (if v.val < j then neighbors G (A.erase u) v else neighbors G A v)

theorem gops_del_next (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n)
    (m : ℕ → ℤ) (j : ℕ) (σ : State) (M : ℕ → ℤ) (L : ℕ → ℤ)
    (hjB : (j : ℤ) + 1 ≤ c.B) (h2 : L 2 = j) (h1 : L 1 = u) (h0 : L 0 = 0)
    (hloc : ∀ x, 0 ≤ L x ∧ L x ≤ c.B) (hst : Std c M) (hsame : Same c.n [0, 1, 2, 3] m M)
    (halive : ∀ v : Fin c.n, ar c.n M 3 v = if v ∈ A.erase u then 1 else 0)
    (hrows : ∀ v : Fin c.n, v ∈ A.erase u →
      gops_LOK c.n M v (if v.val < j + 1 then neighbors G (A.erase u) v else neighbors G A v)) :
    L 2 = j ∧ gops_DelInv c G A u m (j + 1) ⟨Function.update L 2 ((j : ℤ) + 1), M⟩ := by
  refine ⟨h2, by simp, by simp [h1], by simp [h0], locs_update hloc 2 (by positivity) hjB, hst, hsame,
    halive, hrows⟩

theorem gops_del_rows_skip {c : Ctx} {G : SimpleGraph (Fin c.n)} {A : Finset (Fin c.n)} {u : Fin c.n}
    {M : ℕ → ℤ} {j : ℕ}
    (hrows : ∀ v : Fin c.n, v ∈ A.erase u →
      gops_LOK c.n M v (if v.val < j then neighbors G (A.erase u) v else neighbors G A v))
    (hrow : ∀ w : Fin c.n, w.val = j → w ∈ A.erase u → neighbors G (A.erase u) w = neighbors G A w) :
    ∀ v : Fin c.n, v ∈ A.erase u →
      gops_LOK c.n M v (if v.val < j + 1 then neighbors G (A.erase u) v else neighbors G A v) := by
  intro v hv
  have := hrows v hv
  by_cases hvj : v.val = j
  · rw [if_pos (by omega), hrow v hvj hv]
    rwa [if_neg (by omega)] at this
  · by_cases hlt : v.val < j
    · rw [if_pos (by omega)]; rwa [if_pos hlt] at this
    · rw [if_neg (by omega)]; rwa [if_neg hlt] at this

theorem delete_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n) :
    S_delete c G A u := by
  classical
  intro hargs d m _ hstd ⟨hin, hadj, huA⟩
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hun := u.isLt
  have huB : ((u.val : ℕ) : ℤ) ≤ c.B := by omega
  have hloc0 : ∀ x, 0 ≤ frame [0, (u.val : ℤ)] x ∧ frame [0, (u.val : ℤ)] x ≤ c.B :=
    frame_bnd _ (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> constructor <;> omega) hB0
  unfold deleteB
  refine Ends.seq' 15 (K * c.n + 9000) (gops_wr (by norm_num) hloc0 hstd rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
    (i := u.val) (by simp [V]) huB (v := 0) rfl (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by simp only [K]; omega)
  have hst0 := Std.store (r := 3) (i := u.val) hstd le_rfl hB0
  refine Ends.forL' 0 c.n (Nat.zero_le _) (gops_DelInv c G A u m) (fun _ => 300)
    (Expr.safe (PB.mk' (σ := ⟨frame [0, (u.val : ℤ)], Function.update m (cell c.n 3 u.val) 0⟩)
      hloc0 hst0.1) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · -- initialisation
    refine ⟨by simp, by simp, by simp, locs_update hloc0 2 le_rfl hB0, hst0,
      Same.store (by simp) (by norm_num) _ _, fun v => ?_, fun v hv => ?_⟩
    · rw [gops_ar_upd (by norm_num) (by norm_num)]
      by_cases hvu : v = u
      · subst hvu; simp
      · have : ¬ (v : ℕ) = u := fun h => hvu (Fin.ext h)
        simp only [true_and, this, if_false, Finset.mem_erase, ne_eq, hvu, not_false_eq_true]
        exact (hadj v).1
    · rw [Finset.mem_erase] at hv
      have hL := (gops_LOK_iff c.n m v _).mp ((hadj v).2 hv.2)
      rw [if_neg (by omega)]
      refine gops_LOK_frame hL ?_ (fun i _ => ?_) (fun x _ => ?_) <;>
        rw [gops_ar_upd (by norm_num) (by norm_num)] <;> simp
  · intro j σ' _ _ hI
    exact ⟨hI.1, Expr.safe ⟨hI.2.2.2.1, hI.2.2.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))),
      by simp [nE, hI.2.2.2.2.1.2]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    have hjB : (j : ℤ) + 1 ≤ c.B := by omega
    obtain ⟨h2, h1, h0, hloc, hst, hsame, halive, hrows⟩ := hI
    have hPB : PB c.B σ' := ⟨hloc, hst.1⟩
    set w : Fin c.n := ⟨j, hj⟩ with hw
    have hin' : InputOK G σ'.mem := by
      intro a b
      rw [hsame.1 _ (by
        have := gops_idx c a.isLt b.isLt
        have h3 : ((a.val * c.n + b.val : ℕ) : ℤ) < c.n * c.n := by
          have h4 := Nat.mul_le_mul_right c.n (Nat.succ_le_of_lt a.isLt)
          rw [Nat.succ_mul] at h4
          have : a.val * c.n + b.val < c.n * c.n := by have := b.isLt; omega
          exact_mod_cast this
        have : a.val * c.n + b.val < c.n * c.n := by exact_mod_cast h3
        omega)]
      exact hin a b
    have hcv : (adjE (V 1) (V 2)).val σ' = if G.Adj u w then 1 else 0 := by
      rw [val_adjE hst.2 _ _ u.val j (by simp [V, h1]) (by simp [V, h2])]
      exact hin' u w
    refine Ends.ite' 280 ⟨Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
      ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
    · intro hc
      have hadjuw : G.Adj u w := by
        by_contra hn
        simp only [Cond.Holds, hcv, if_neg hn] at hc
        simp [C] at hc
      have hcv2 : (rdE 3 (V 2)).val σ' = if w ∈ A.erase u then 1 else 0 := by
        rw [val_rdE hst.2 3 _ j (by simp [V, h2])]; exact halive w
      refine Ends.ite' 250 ⟨Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
        ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
      · intro hc2
        have hwA : w ∈ A.erase u := by
          by_contra hn
          simp only [Cond.Holds, hcv2, if_neg hn] at hc2
          simp [C] at hc2
        have hL := hrows w hwA
        rw [if_neg (lt_irrefl _)] at hL
        have huN : u ∈ neighbors G A w := by
          simp only [neighbors, Finset.mem_filter]; exact ⟨huA, hadjuw.symm⟩
        refine Ends.mono' (gops_del_swap c σ' u j hj hloc hst h1 h2 hL huN) (by norm_num) ?_
        rintro σ'' ⟨g2, g1, g0, gloc, gmem⟩
        rw [gmem]
        refine gops_del_next c G A u m j σ' _ _ hjB g2 g1 (by rw [g0, h0]) gloc
          (gops_swapM_std c hst hL huN) (hsame.trans (gops_swapM_same _ _ _ _))
          (fun v => by rw [gops_swapM_ar3]; exact halive v) (fun v hv => ?_)
        by_cases hvw : v = w
        · subst hvw
          rw [if_pos (show (w : ℕ) < j + 1 by simp [hw]), gops_nbr_erase]
          exact gops_swapM_LOK hL huN
        · have hvj : v.val ≠ j := fun h => hvw (Fin.ext h)
          have := gops_swapM_other hL huN hvj (hrows v hv)
          by_cases hlt : v.val < j
          · rw [if_pos (by omega)]; rwa [if_pos hlt] at this
          · rw [if_neg (by omega)]; rwa [if_neg hlt] at this
      · intro hc2
        have hwA : w ∉ A.erase u := by
          intro hn
          simp only [Cond.Holds, hcv2, if_pos hn] at hc2
          simp [C] at hc2
        refine Ends.skip' (gops_del_next c G A u m j σ' _ _ hjB h2 h1 h0 hloc hst hsame halive
          (gops_del_rows_skip hrows ?_))
        intro w' hw' hw'A
        exact absurd hw'A (by rwa [show w' = w from Fin.ext hw'])
    · intro hc
      have hnadj : ¬ G.Adj u w := by
        intro ha
        apply hc
        simp only [Cond.Holds, hcv, if_pos ha]; simp [C]
      refine Ends.skip' (gops_del_next c G A u m j σ' _ _ hjB h2 h1 h0 hloc hst hsame halive
        (gops_del_rows_skip hrows ?_))
      intro w' hw' _
      rw [show w' = w from Fin.ext hw', gops_nbr_erase]
      apply Finset.erase_eq_of_notMem
      simp only [neighbors, Finset.mem_filter, not_and]
      exact fun _ h => hnadj h.symm
  · intro σ' hI
    obtain ⟨_, _, h0, _, hst, hsame, halive, hrows⟩ := hI
    refine ⟨hst, by rw [h0], by rw [h0]; exact hB0, hsame, fun v => ⟨halive v, fun hv => ?_⟩⟩
    have := hrows v hv
    rw [if_pos v.isLt] at this
    exact (gops_LOK_iff c.n σ'.mem v _).mpr this
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, K, nE, C, Expr.cost, Nat.sub_zero]
    omega

/-! ## Breadth-first search: mathematics -/

section bfsmath
variable {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n)

/-- Marks after the passes `0, …, d-1`: `level + 1` inside `ball d`, `0` outside. -/
noncomputable def gops_lv : ℕ → Fin n → ℕ
  | 0, y => if y ∈ ball G A u 0 then 1 else 0
  | d + 1, y => if gops_lv d y ≠ 0 then gops_lv d y else if y ∈ ball G A u (d + 1) then d + 2 else 0

theorem gops_ball_succ (d : ℕ) : ball G A u d ⊆ ball G A u (d + 1) := by
  intro x hx
  simp only [ball]
  exact Finset.mem_union_left _ hx

theorem gops_ball_mono {d e : ℕ} (h : d ≤ e) : ball G A u d ⊆ ball G A u e := by
  induction e, h using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih => exact ih.trans (gops_ball_succ G A u e)

theorem gops_ball_sub (d : ℕ) : ball G A u d ⊆ A := by
  induction d with
  | zero =>
    intro x hx
    simp only [ball] at hx
    split_ifs at hx with h
    · rw [Finset.mem_singleton] at hx; rw [hx]; exact h
    · simp at hx
  | succ d ih =>
    intro x hx
    simp only [ball, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨v, _, hv⟩
    · exact ih hx
    · simp only [neighbors, Finset.mem_filter] at hv; exact hv.1

theorem gops_nbr_ball {d : ℕ} {v y : Fin n} (hv : v ∈ ball G A u d) (hy : y ∈ neighbors G A v) :
    y ∈ ball G A u (d + 1) := by
  simp only [ball, Finset.mem_union, Finset.mem_biUnion]
  exact Or.inr ⟨v, hv, hy⟩

theorem gops_lv_ne0 (d : ℕ) (y : Fin n) : gops_lv G A u d y ≠ 0 ↔ y ∈ ball G A u d := by
  induction d with
  | zero => simp only [gops_lv]; split_ifs with h <;> simp [h]
  | succ d ih =>
    simp only [gops_lv]
    by_cases h : gops_lv G A u d y ≠ 0
    · rw [if_pos h]; exact ⟨fun _ => gops_ball_succ G A u d (ih.mp h), fun _ => h⟩
    · rw [if_neg h]; split_ifs with h' <;> simp [h']

theorem gops_lv_le (d : ℕ) (y : Fin n) : gops_lv G A u d y ≤ d + 1 := by
  induction d with
  | zero => simp only [gops_lv]; split_ifs <;> omega
  | succ d ih => simp only [gops_lv]; split_ifs <;> omega

theorem gops_lv_frontier (d : ℕ) (y : Fin n) (hy : y ∉ ball G A u d) :
    y ∈ ball G A u (d + 1) ↔ ∃ v, gops_lv G A u d v = d + 1 ∧ y ∈ neighbors G A v := by
  constructor
  · intro h
    simp only [ball, Finset.mem_union, Finset.mem_biUnion] at h
    rcases h with h | ⟨v, hv, hyv⟩
    · exact absurd h hy
    refine ⟨v, ?_, hyv⟩
    cases d with
    | zero => simp only [gops_lv]; rw [if_pos hv]
    | succ d =>
      simp only [gops_lv]
      have h0 : ¬ gops_lv G A u d v ≠ 0 := by
        intro h0
        exact hy (gops_nbr_ball G A u ((gops_lv_ne0 G A u d v).mp h0) hyv)
      rw [if_neg h0, if_pos hv]
  · rintro ⟨v, hv, hyv⟩
    have : gops_lv G A u d v ≠ 0 := by omega
    exact gops_nbr_ball G A u ((gops_lv_ne0 G A u d v).mp this) hyv

theorem gops_lv_eq (d : ℕ) (y : Fin n) : ∀ e ≤ d,
    (gops_lv G A u d y = e + 1 ↔ y ∈ ball G A u e ∧ ∀ e' < e, y ∉ ball G A u e') := by
  induction d with
  | zero =>
    intro e he
    obtain rfl : e = 0 := by omega
    simp only [gops_lv, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    split_ifs with h <;> simp [h]
  | succ d ih =>
    intro e he
    simp only [gops_lv]
    by_cases h : gops_lv G A u d y ≠ 0
    · rw [if_pos h]
      have hle := gops_lv_le G A u d y
      rcases Nat.lt_or_ge e (d + 1) with he' | he'
      · exact ih e (by omega)
      · obtain rfl : e = d + 1 := by omega
        constructor
        · intro h'; omega
        · rintro ⟨_, h2⟩
          exact absurd ((gops_lv_ne0 G A u d y).mp h) (h2 d (by omega))
    · rw [if_neg h]
      have hy : y ∉ ball G A u d := fun h' => h ((gops_lv_ne0 G A u d y).mpr h')
      rcases Nat.lt_or_ge e (d + 1) with he' | he'
      · have : ¬ y ∈ ball G A u e := fun h' => hy (gops_ball_mono G A u (by omega) h')
        split_ifs <;> (simp only [this, false_and, iff_false]; try omega)
      · obtain rfl : e = d + 1 := by omega
        split_ifs with h2
        · refine ⟨fun _ => ⟨h2, fun e' he' h3 => hy (gops_ball_mono G A u (by omega) h3)⟩, fun _ => rfl⟩
        · simp only [h2, false_and, iff_false]

theorem gops_lv_bfsOK (kk : ℕ) (m : ℕ → ℤ) (h : ∀ y : Fin n, ar n m 4 y = gops_lv G A u kk y) :
    BfsOK G m kk A u := by
  intro y
  rw [h y]
  refine ⟨?_, fun e he => ?_⟩
  · have := gops_lv_ne0 G A u kk y
    constructor
    · intro h0 hb; exact this.mpr hb (by exact_mod_cast h0)
    · intro hb; by_contra h0; exact hb (this.mp (by exact_mod_cast h0))
  · rw [← gops_lv_eq G A u kk y e he]
    constructor
    · intro h'; exact_mod_cast h'
    · intro h'; exact_mod_cast h'

end bfsmath

/-- Mark semantics during pass `d`: marks agree with `lvf` where it is nonzero; elsewhere they are `0`
or `d+2`, and `d+2` exactly on `P`. -/
def gops_MS (n : ℕ) (lvf : Fin n → ℕ) (d : ℕ) (P : Fin n → Prop) (M : ℕ → ℤ) : Prop :=
  ∀ y : Fin n, (lvf y ≠ 0 → ar n M 4 y = lvf y) ∧
    (lvf y = 0 → (ar n M 4 y = 0 ∨ ar n M 4 y = d + 2) ∧ (ar n M 4 y = d + 2 ↔ P y))

theorem gops_MS_congr {n : ℕ} {lvf : Fin n → ℕ} {d : ℕ} {P P' : Fin n → Prop} {M : ℕ → ℤ}
    (h : gops_MS n lvf d P M) (hP : ∀ y, lvf y = 0 → (P y ↔ P' y)) : gops_MS n lvf d P' M := by
  intro y
  refine ⟨(h y).1, fun h0 => ⟨((h y).2 h0).1, ?_⟩⟩
  rw [← hP y h0]; exact ((h y).2 h0).2

theorem gops_MS_init {n : ℕ} {lvf : Fin n → ℕ} {d : ℕ} {M : ℕ → ℤ}
    (h : ∀ y : Fin n, ar n M 4 y = lvf y) : gops_MS n lvf d (fun _ => False) M := by
  intro y
  refine ⟨fun _ => h y, fun h0 => ?_⟩
  rw [h y, h0]
  refine ⟨Or.inl (by simp), ⟨fun h1 => by push_cast at h1; omega, fun h1 => h1.elim⟩⟩

theorem gops_MS_skip {n : ℕ} {lvf : Fin n → ℕ} {d : ℕ} {P P' : Fin n → Prop} {M : ℕ → ℤ}
    (h : gops_MS n lvf d P M) (y : Fin n) (hy : ar n M 4 y ≠ 0)
    (hP : ∀ y', P' y' ↔ P y' ∨ y' = y) : gops_MS n lvf d P' M := by
  intro y'
  refine ⟨(h y').1, fun h0 => ⟨((h y').2 h0).1, ?_⟩⟩
  rw [hP y', ← ((h y').2 h0).2]
  constructor
  · exact Or.inl
  · rintro (h1 | rfl)
    · exact h1
    · rcases ((h y').2 h0).1 with h2 | h2
      · exact absurd h2 hy
      · exact h2

theorem gops_MS_write {n : ℕ} {lvf : Fin n → ℕ} {d : ℕ} {P P' : Fin n → Prop} {M : ℕ → ℤ}
    (h : gops_MS n lvf d P M) (y : Fin n) (hy : ar n M 4 y = 0) (hd : (d : ℤ) + 2 ≠ 0)
    (hP : ∀ y', P' y' ↔ P y' ∨ y' = y) :
    gops_MS n lvf d P' (Function.update M (cell n 4 y) ((d : ℤ) + 2)) := by
  have hly : lvf y = 0 := by
    by_contra hne
    have := (h y).1 hne
    rw [hy] at this
    have : lvf y = 0 := by exact_mod_cast this.symm
    exact hne this
  intro y'
  by_cases hyy : y' = y
  · subst hyy
    rw [ar_update_same]
    exact ⟨fun h1 => absurd hly h1, fun _ => ⟨Or.inr rfl, by simp [hP]⟩⟩
  · have hne : (y' : ℕ) ≠ y := fun h' => hyy (Fin.ext h')
    rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hne)]
    refine ⟨(h y').1, fun h0 => ⟨((h y').2 h0).1, ?_⟩⟩
    rw [((h y').2 h0).2, hP y']
    simp [hyy]

theorem gops_MS_test {n : ℕ} {lvf : Fin n → ℕ} {d : ℕ} {P : Fin n → Prop} {M : ℕ → ℤ}
    (h : gops_MS n lvf d P M) (y : Fin n) : ar n M 4 y = (d : ℤ) + 1 ↔ lvf y = d + 1 := by
  by_cases h0 : lvf y = 0
  · rw [h0]
    rcases ((h y).2 h0).1 with h1 | h1 <;> rw [h1] <;> omega
  · rw [(h y).1 h0]; omega

theorem gops_MS_final {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) (d : ℕ)
    {M : ℕ → ℤ}
    (h : gops_MS n (gops_lv G A u d) d (fun y => ∃ v, gops_lv G A u d v = d + 1 ∧ y ∈ neighbors G A v) M) :
    ∀ y : Fin n, ar n M 4 y = gops_lv G A u (d + 1) y := by
  intro y
  simp only [gops_lv]
  by_cases h0 : gops_lv G A u d y ≠ 0
  · rw [if_pos h0]; exact (h y).1 h0
  · rw [if_neg h0]
    have h0' : gops_lv G A u d y = 0 := by omega
    have hy : y ∉ ball G A u d := fun h' => h0 ((gops_lv_ne0 G A u d y).mpr h')
    have hf := gops_lv_frontier G A u d y hy
    obtain ⟨h1, h2⟩ := (h y).2 h0'
    split_ifs with h3
    · push_cast; exact h2.mpr (hf.mp h3)
    · rcases h1 with h1 | h1
      · rw [h1]; simp
      · exact absurd (hf.mpr (h2.mp h1)) h3

theorem gops_LOK_card {n : ℕ} {m : ℕ → ℤ} {v : ℕ} {S : Finset (Fin n)} (h : gops_LOK n m v S) :
    (ar n m 2 v).toNat = S.card := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  rw [← Finset.card_range (ar n m 2 v).toNat]
  refine Finset.card_bij (fun i hi => (⟨(ar n m 0 (v * n + i)).toNat,
      by have := a4 i (Finset.mem_range.mp hi); omega⟩ : Fin n)) ?_ ?_ ?_
  · intro i hi
    have := a4 i (Finset.mem_range.mp hi)
    rw [← a3]; exact ⟨i, Finset.mem_range.mp hi, by simp; omega⟩
  · intro i hi j hj he
    simp only [Fin.mk.injEq] at he
    have := a4 i (Finset.mem_range.mp hi); have := a4 j (Finset.mem_range.mp hj)
    exact a2 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) (by omega)
  · intro w hw
    obtain ⟨i, hi, he⟩ := (a3 w).2 hw
    exact ⟨i, Finset.mem_range.mpr hi, Fin.ext (by simp [he])⟩

/-- Per-vertex cost of one BFS pass. -/
noncomputable def gops_cv {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) (d j : ℕ) : ℕ :=
  300 + if h : j < n then
    (if (⟨j, h⟩ : Fin n) ∈ ball G A u d then 300 * ((neighbors G A ⟨j, h⟩).card + 1) else 0) else 0

theorem gops_cost_sum {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n)
    (kk d : ℕ) (hd : d ≤ kk - 1) :
    ∑ j ∈ Finset.Ico 0 n, gops_cv G A u d j ≤ 600 * n + 300 * Xr G kk A u := by
  classical
  unfold gops_cv
  rw [Finset.sum_add_distrib, ← Finset.range_eq_Ico, Finset.sum_range (fun j => if h : j < n then
    (if (⟨j, h⟩ : Fin n) ∈ ball G A u d then 300 * ((neighbors G A ⟨j, h⟩).card + 1) else 0) else 0)]
  simp only [Fin.is_lt, dite_true, Fin.eta]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum, Finset.sum_add_distrib]
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
  have h1 : ∑ x ∈ ball G A u d, (neighbors G A x).card ≤ Xr G kk A u :=
    Finset.sum_le_sum_of_subset (gops_ball_mono G A u hd)
  have h2 : (ball G A u d).card ≤ n := by simpa using Finset.card_le_univ (ball G A u d)
  omega

/-! ## Breadth-first search: the program -/

theorem gops_kk_le (c : Ctx) : (c.kk : ℤ) + 2 ≤ c.B := by
  have h := c.hKC; unfold KC at h; push_cast at h
  have : (0 : ℤ) ≤ (nDig c.kk : ℤ) := by positivity
  have : (0 : ℤ) ≤ (2 : ℤ) ^ (sC c.kk - 1) := by positivity
  omega

theorem gops_ex_succ {α : Type} (f : ℕ → α) (y : α) (i : ℕ) :
    (∃ k < i + 1, f k = y) ↔ (∃ k < i, f k = y) ∨ f i = y := by
  constructor
  · rintro ⟨k, hk, he⟩
    by_cases hki : k = i
    · subst hki; exact Or.inr he
    · exact Or.inl ⟨k, by omega, he⟩
  · rintro (⟨k, hk, he⟩ | he)
    · exact ⟨k, by omega, he⟩
    · exact ⟨i, by omega, he⟩

/-- Middle invariant: pass `dd`, before vertex `j`. -/
def gops_IM (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n) (m : ℕ → ℤ)
    (dd j : ℕ) (σ : State) : Prop :=
  σ.loc 3 = j ∧ σ.loc 1 = u ∧ σ.loc 2 = dd ∧ σ.loc 0 = 0 ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧
    Std c σ.mem ∧ Same c.n [4] m σ.mem ∧
    gops_MS c.n (gops_lv G A u dd) dd
      (fun y => ∃ v : Fin c.n, v.val < j ∧ gops_lv G A u dd v = dd + 1 ∧ y ∈ neighbors G A v) σ.mem

/-- Inner invariant: pass `dd`, vertex `j`, before adjacency entry `i`. -/
def gops_IN (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n) (m : ℕ → ℤ)
    (dd j i : ℕ) (σ : State) : Prop :=
  σ.loc 4 = i ∧ σ.loc 1 = u ∧ σ.loc 2 = dd ∧ σ.loc 3 = j ∧ σ.loc 0 = 0 ∧
    (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧ Std c σ.mem ∧ Same c.n [4] m σ.mem ∧
    gops_MS c.n (gops_lv G A u dd) dd
      (fun y => (∃ v : Fin c.n, v.val < j ∧ gops_lv G A u dd v = dd + 1 ∧ y ∈ neighbors G A v) ∨
        ∃ k < i, ar c.n m 0 (j * c.n + k) = y) σ.mem

/-- The scan of the adjacency list of a vertex `j` of level `dd`. -/
theorem gops_bfs_inner (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n)
    (m : ℕ → ℤ) {d : ℕ} (dd j : ℕ) (hj : j < c.n) (hdd : dd < c.kk) (σ : State)
    (hI : gops_IM c G A u m dd j σ) (hlv : gops_lv G A u dd ⟨j, hj⟩ = dd + 1)
    (hL : gops_LOK c.n m j (neighbors G A ⟨j, hj⟩)) :
    Ends c.lim (prog c.kk) d
      (forL 4 (C 0) (rdE 2 (V 3)) (
          .set 5 (rdE 0 (V 3 *' nE +' V 4)) ;;
          .ite (rdE 4 (V 5) =' C 0) (wr 4 (V 5) (V 2 +' C 2)) .skip)) σ
      (20 + 121 * (neighbors G A ⟨j, hj⟩).card)
      (fun σ'' => σ''.loc 3 = j ∧
        gops_IM c G A u m dd (j + 1) { σ'' with loc := Function.update σ''.loc 3 ((j : ℤ) + 1) }) := by
  obtain ⟨h3, h1, h2, h0, hloc, hst, hsame, hms⟩ := hI
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hkB := gops_kk_le c
  have hlen := gops_LOK_len hL
  have hcard := gops_LOK_card hL
  obtain ⟨a1, a2, a3, a4, a5⟩ := hL
  have hsm : ∀ r, r < 20 → r ≠ 4 → ∀ i, ∀ M : ℕ → ℤ, Same c.n [4] m M → ar c.n M r i = ar c.n m r i :=
    fun r hr hr4 i M hM => hM.2 r hr (by simp [hr4]) i
  have hPB : PB c.B σ := ⟨hloc, hst.1⟩
  refine Ends.forL' 0 (ar c.n m 2 j).toNat (Nat.zero_le _) (gops_IN c G A u m dd j) (fun _ => 100)
    (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp [C]) ?_ ?_ ?_ ?_ ?_ ?_
  · -- init
    refine ⟨by simp, by simp [h1], by simp [h2], by simp [h3], by simp [h0],
      locs_update hloc 4 le_rfl hB0, hst, hsame, gops_MS_congr hms (fun y _ => ?_)⟩
    simp
  · intro i σ' _ _ hI
    obtain ⟨g4, g1, g2, g3, g0, gloc, gst, gsame, gms⟩ := hI
    refine ⟨g4, Expr.safe ⟨gloc, gst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), ?_⟩
    rw [gops_rdS _ _ gst.2 2 _ j (by simp [V, g3]), hsm 2 (by norm_num) (by norm_num) j _ gsame]
    exact (Int.toNat_of_nonneg a1).symm
  · intro i σ' _ hi _
    exact c.small_word (by push_cast; omega)
  · -- body
    intro i σ' _ hi hI
    obtain ⟨g4, g1, g2, g3, g0, gloc, gst, gsame, gms⟩ := hI
    have hyb := a4 i hi
    obtain ⟨yv, hyv⟩ : ∃ yv, yv = ar c.n m 0 (j * c.n + i) := ⟨_, rfl⟩
    rw [← hyv] at hyb
    have hyc : ((yv.toNat : ℕ) : ℤ) = yv := Int.toNat_of_nonneg hyb.1
    have hyn : yv.toNat < c.n := by omega
    set y : Fin c.n := ⟨yv.toNat, hyn⟩ with hy
    refine Ends.seq' 25 70 (gops_set gloc gst rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (v := yv) ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by norm_num)
    · rw [gops_rdS _ _ gst.2 0 _ (j * c.n + i) (by simp [V, nE, g3, g4, gst.2]),
        hsm 0 (by norm_num) (by norm_num) _ _ gsame, hyv]
    have gloc1 := locs_update gloc 5 hyb.1 (by omega)
    have hmv : (rdE 4 (V 5)).val { σ' with loc := Function.update σ'.loc 5 yv } = ar c.n σ'.mem 4 y := by
      rw [gops_rdS _ _ gst.2 4 _ y.val (by simp [V, hy, hyc])]
    have hP : ∀ y' : Fin c.n,
        ((∃ v : Fin c.n, v.val < j ∧ gops_lv G A u dd v = dd + 1 ∧ y' ∈ neighbors G A v) ∨
          ∃ k < i + 1, ar c.n m 0 (j * c.n + k) = y') ↔
        (((∃ v : Fin c.n, v.val < j ∧ gops_lv G A u dd v = dd + 1 ∧ y' ∈ neighbors G A v) ∨
          ∃ k < i, ar c.n m 0 (j * c.n + k) = y') ∨ y' = y) := by
      intro y'
      rw [gops_ex_succ (fun k => ar c.n m 0 (j * c.n + k)) _ i, ← hyv]
      have : yv = ((y' : ℕ) : ℤ) ↔ y' = y := by
        constructor
        · intro h; apply Fin.ext; simp only [hy]; omega
        · intro h; rw [h, hy]; simp only; exact hyc.symm
      rw [this, or_assoc]
    have hPB1 := PB.mk' (σ := { σ' with loc := Function.update σ'.loc 5 yv }) gloc1 gst.1
    refine Ends.ite' 50 ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))),
      Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
    · intro hc
      have hm0 : ar c.n σ'.mem 4 y = 0 := by
        simp only [Cond.Holds, hmv] at hc; simpa [C] using hc
      refine gops_wr (by norm_num) gloc1 gst rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (i := y.val)
        (by simp [V, hy, hyc]) (by simp only [hy]; omega) (v := (dd : ℤ) + 2) (by simp [V, C, g2])
        (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
      refine ⟨by simp [g4], by simp [g4], by simp [g1], by simp [g2], by simp [g3], by simp [g0],
        locs_update gloc1 4 (by positivity) (by push_cast; omega),
        Std.store gst (by positivity) (by omega),
        gsame.trans (Same.store (by simp) (by norm_num) _ _), ?_⟩
      exact gops_MS_write gms y hm0 (by positivity) hP
    · intro hc
      have hm0 : ar c.n σ'.mem 4 y ≠ 0 := by
        intro h; apply hc; simp only [Cond.Holds, hmv, h]; simp [C]
      refine Ends.skip' ⟨by simp [g4], by simp [g4], by simp [g1], by simp [g2], by simp [g3],
        by simp [g0], locs_update gloc1 4 (by positivity) (by push_cast; omega), gst, gsame, ?_⟩
      exact gops_MS_skip gms y hm0 hP
  · -- after the scan
    intro σ' hI
    obtain ⟨g4, g1, g2, g3, g0, gloc, gst, gsame, gms⟩ := hI
    refine ⟨g3, by simp, by simp [g1], by simp [g2], by simp [g0],
      locs_update gloc 3 (by positivity) (by push_cast; omega), gst, gsame,
      gops_MS_congr gms (fun y _ => ?_)⟩
    constructor
    · rintro (⟨v, hv, hv2, hv3⟩ | ⟨k, hk, he⟩)
      · exact ⟨v, by omega, hv2, hv3⟩
      · exact ⟨⟨j, hj⟩, by simp, hlv, (a3 y).mp ⟨k, hk, he⟩⟩
    · rintro ⟨v, hv, hv2, hv3⟩
      by_cases hvj : v.val = j
      · have : v = ⟨j, hj⟩ := Fin.ext hvj
        subst this
        exact Or.inr ((a3 y).mpr hv3)
      · exact Or.inl ⟨v, by omega, hv2, hv3⟩
  · -- cost
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, rdE, ECL.A, nE, C, V, addE, mulE,
      Expr.cost, Nat.sub_zero]
    rw [hcard]; omega

/-- Outer invariant: before pass `dd`. -/
def gops_IO (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n) (m : ℕ → ℤ)
    (dd : ℕ) (σ : State) : Prop :=
  σ.loc 2 = dd ∧ σ.loc 1 = u ∧ σ.loc 0 = 0 ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧
    Std c σ.mem ∧ Same c.n [4] m σ.mem ∧ ∀ y : Fin c.n, ar c.n σ.mem 4 y = gops_lv G A u dd y

/-- One pass of the breadth-first search. -/
theorem gops_bfs_pass (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n)
    (m : ℕ → ℤ) {d : ℕ} (hadj : AdjOK G m A) (dd : ℕ) (hdd : dd < c.kk) (σ : State)
    (hI : gops_IO c G A u m dd σ) :
    Ends c.lim (prog c.kk) d
      (forL 3 (C 0) nE (
        .ite (rdE 4 (V 3) =' V 2 +' C 1)
          (forL 4 (C 0) (rdE 2 (V 3)) (
            .set 5 (rdE 0 (V 3 *' nE +' V 4)) ;;
            .ite (rdE 4 (V 5) =' C 0) (wr 4 (V 5) (V 2 +' C 2)) .skip))
          .skip)) σ
      (1000 * (c.n + 1 + Xr G c.kk A u))
      (fun σ'' => σ''.loc 2 = dd ∧
        gops_IO c G A u m (dd + 1) { σ'' with loc := Function.update σ''.loc 2 ((dd : ℤ) + 1) }) := by
  classical
  obtain ⟨h2, h1, h0, hloc, hst, hsame, hmk⟩ := hI
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hkB := gops_kk_le c
  have hPB : PB c.B σ := ⟨hloc, hst.1⟩
  refine Ends.forL' 0 c.n (Nat.zero_le _) (gops_IM c G A u m dd) (gops_cv G A u dd)
    (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp [C]) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [h1], by simp [h2], by simp [h0], locs_update hloc 3 le_rfl hB0, hst, hsame,
      gops_MS_congr (gops_MS_init hmk) (fun y _ => ?_)⟩
    simp
  · intro j σ' _ _ hI
    obtain ⟨g3, g1, g2, g0, gloc, gst, gsame, gms⟩ := hI
    exact ⟨g3, Expr.safe ⟨gloc, gst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, gst.2]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    have hI' := hI
    obtain ⟨g3, g1, g2, g0, gloc, gst, gsame, gms⟩ := hI
    have gPB : PB c.B σ' := ⟨gloc, gst.1⟩
    have hcv : 300 ≤ gops_cv G A u dd j := by unfold gops_cv; omega
    have hmv : (rdE 4 (V 3)).val σ' = ar c.n σ'.mem 4 (⟨j, hj⟩ : Fin c.n) :=
      val_rdE gst.2 4 (V 3) j (by simp [V, g3])
    refine Ends.ite' (gops_cv G A u dd j - 19) ⟨Expr.safe gPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))),
      Expr.safe gPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
    · intro hc
      have hlv : gops_lv G A u dd ⟨j, hj⟩ = dd + 1 := by
        rw [← gops_MS_test gms ⟨j, hj⟩, ← hmv]
        simp only [Cond.Holds] at hc; rw [hc]; simp [V, C, g2]
      have hvb : (⟨j, hj⟩ : Fin c.n) ∈ ball G A u dd := (gops_lv_ne0 G A u dd _).mp (by omega)
      have hvA := gops_ball_sub G A u dd hvb
      have hL := (gops_LOK_iff c.n m j _).mp ((hadj ⟨j, hj⟩).2 hvA)
      refine Ends.mono' (gops_bfs_inner c G A u m dd j hj hdd σ' hI' hlv hL) ?_ (fun _ h => h)
      have hcv2 : gops_cv G A u dd j = 300 + 300 * ((neighbors G A ⟨j, hj⟩).card + 1) := by
        unfold gops_cv; rw [dif_pos hj, if_pos hvb]
      rw [hcv2]; omega
    · intro hc
      have hlv : gops_lv G A u dd ⟨j, hj⟩ ≠ dd + 1 := by
        intro hlv
        apply hc
        show (rdE 4 (V 3)).val σ' = (V 2 +' C 1).val σ'
        have : (V 2 +' C 1).val σ' = (dd : ℤ) + 1 := by simp [V, C, g2]
        rw [hmv, this]
        exact (gops_MS_test gms _).mpr hlv
      refine Ends.skip' ⟨g3, by simp, by simp [g1], by simp [g2], by simp [g0],
        locs_update gloc 3 (by positivity) (by push_cast; omega), gst, gsame,
        gops_MS_congr gms (fun y _ => ?_)⟩
      constructor
      · rintro ⟨v, hv, hv2, hv3⟩; exact ⟨v, by omega, hv2, hv3⟩
      · rintro ⟨v, hv, hv2, hv3⟩
        refine ⟨v, ?_, hv2, hv3⟩
        by_contra hvj
        have : v = ⟨j, hj⟩ := Fin.ext (show v.val = j by omega)
        subst this; exact hlv hv2
  · intro σ' hI
    obtain ⟨g3, g1, g2, g0, gloc, gst, gsame, gms⟩ := hI
    refine ⟨g2, by simp, by simp [g1], by simp [g0], locs_update gloc 2 (by positivity) (by push_cast; omega),
      gst, gsame, gops_MS_final G A u dd (gops_MS_congr gms (fun y _ => ?_))⟩
    constructor
    · rintro ⟨v, _, hv2, hv3⟩; exact ⟨v, hv2, hv3⟩
    · rintro ⟨v, hv2, hv3⟩; exact ⟨v, v.isLt, hv2, hv3⟩
  · have hs := gops_cost_sum G A u c.kk dd (by omega)
    have e : ∀ j, nE.cost + 3 + (gops_cv G A u dd j + 4) = gops_cv G A u dd j + 9 := fun j => by
      simp [nE, C, Expr.cost]; omega
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico]
    simp only [smul_eq_mul, Nat.sub_zero, nE, C, Expr.cost]
    omega

theorem bfs_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n) :
    S_bfs c G A u := by
  classical
  intro hargs d m _ hstd ⟨hadj, huA, hclean⟩
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hkB := gops_kk_le c
  have hun := u.isLt
  have huB : ((u.val : ℕ) : ℤ) ≤ c.B := by omega
  have hloc0 : ∀ x, 0 ≤ frame [0, (u.val : ℤ)] x ∧ frame [0, (u.val : ℤ)] x ≤ c.B :=
    frame_bnd _ (by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> constructor <;> omega) hB0
  obtain ⟨X, hX⟩ : ∃ X, X = Xr G c.kk A u := ⟨_, rfl⟩
  unfold bfsB
  have hT : 15 + (2 + c.kk * (1 + 3 + (1000 * (c.n + 1 + X) + 4)) + (1 + 3)) ≤
      K * (c.kk + 1) * (c.n + 1 + X) := by
    unfold K
    have hY : 1 ≤ c.n + 1 + X := by omega
    nlinarith
  refine Ends.seq' 15 _ (gops_wr (by norm_num) hloc0 hstd rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
    (i := u.val) (by simp [V]) huB (v := 1) rfl (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by rw [← hX]; exact hT)
  have hst0 := Std.store (r := 4) (i := u.val) (v := 1) hstd (by norm_num) (by omega)
  refine Ends.forL' 0 c.kk (Nat.zero_le _) (gops_IO c G A u m) (fun _ => 1000 * (c.n + 1 + X))
    (Expr.safe (PB.mk' (σ := ⟨frame [0, (u.val : ℤ)], Function.update m (cell c.n 4 u.val) 1⟩)
      hloc0 hst0.1) c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp [C]) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp, by simp, locs_update hloc0 2 le_rfl hB0, hst0,
      Same.store (by simp) (by norm_num) _ _, fun y => ?_⟩
    rw [gops_ar_upd (by norm_num) (by norm_num)]
    simp only [gops_lv, ball, if_pos huA, Finset.mem_singleton, true_and]
    by_cases hyu : y = u
    · subst hyu; simp
    · have : (y : ℕ) ≠ u := fun h => hyu (Fin.ext h)
      rw [if_neg this, if_neg hyu, hclean y y.isLt]; simp
  · intro j σ' _ _ hI
    exact ⟨hI.1, Expr.safe ⟨hI.2.2.2.1, hI.2.2.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [C]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    rw [hX]
    exact gops_bfs_pass c G A u m hadj j hj σ' hI
  · intro σ' hI
    obtain ⟨_, _, h0, _, hst, hsame, hmk⟩ := hI
    exact ⟨hst, by rw [h0], by rw [h0]; exact hB0, hsame, gops_lv_bfsOK G A u c.kk σ'.mem hmk⟩
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost, Nat.sub_zero]
    exact le_rfl

end ECL


