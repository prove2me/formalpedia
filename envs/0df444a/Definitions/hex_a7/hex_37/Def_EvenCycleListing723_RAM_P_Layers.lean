-- Prove2me | Definitions.hex_a7.hex_37.Def_EvenCycleListing723_RAM_P_Layers
-- name    : EvenCycleListing723_RAM_P_Layers
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:44:08.792854+00:00
-- url     : https://prove2.me/theorems/a7379e06-49ea-4140-ab53-34967c3afb3b
-- title:
--   Proofs: layer assignment, backward pruning, out-lists
-- statement:
--   The layer values, the survivors of the backward pruning, and out-lists containing exactly the layered edges between survivors are computed within $O(s(n+W_u))$ steps.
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
open Light EvenCycleListing723.Main M
open Classical

/-! ## Generic statement helpers (prefixed `lay_`) -/

section lay_stmt
variable {c : Ctx} {P : Program} {d : ℕ}

theorem lay_set {σ : State} {x : ℕ} {e : Expr} {T : ℕ} {Q : State → Prop}
    (hPB : PB c.B σ) (he : e.eclOK = true) (hc : e.eclCLe c.B)
    (hv0 : 0 ≤ e.val σ) (hvB : e.val σ ≤ c.B) (hT : e.cost + 1 ≤ T)
    (hQ : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc x = e.val σ → (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      PB c.B σ' → Q σ') :
    Ends c.lim P d (.set x e) σ T Q := by
  refine Ends.set' (Expr.safe hPB c.hl e he hc) hT
    (hQ _ rfl (by simp) (fun y hy => by simp [Function.update_of_ne hy]) ?_)
  exact ⟨locs_update hPB.1 x hv0 hvB, hPB.2⟩

theorem lay_store {σ : State} {r : ℕ} (hr : r < 20) {ie e : Expr} {i : ℕ} {T : ℕ}
    {Q : State → Prop}
    (hPB : PB c.B σ) (h0 : σ.mem 0 = c.n) (hie : ie.val σ = i) (hiB : (i : ℤ) ≤ c.B)
    (ha : (A r ie).eclOK = true) (hac : (A r ie).eclCLe c.B)
    (he : e.eclOK = true) (hc : e.eclCLe c.B)
    (hv0 : 0 ≤ e.val σ) (hvB : e.val σ ≤ c.B) (hT : (A r ie).cost + e.cost + 1 ≤ T)
    (hQ : ∀ σ' : State, σ'.loc = σ.loc → σ'.mem = Function.update σ.mem (cell c.n r i) (e.val σ) →
      PB c.B σ' → σ'.mem 0 = c.n → Q σ') :
    Ends c.lim P d (wr r ie e) σ T Q := by
  have haddr := val_A_nat h0 r ie i hie
  unfold wr
  refine Ends.store' (Expr.safe hPB c.hl _ ha hac) (Expr.safe hPB c.hl _ he hc)
    (by rw [haddr]; exact c.addr hr hiB) hT ?_
  rw [haddr, Int.toNat_natCast]
  refine hQ _ rfl rfl ⟨hPB.1, ?_⟩ ?_
  · intro a
    simp only [Function.update_apply]
    split_ifs
    · exact ⟨hv0, hvB⟩
    · exact hPB.2 a
  · have hne : (0 : ℕ) ≠ cell c.n r i := by unfold cell; omega
    show Function.update σ.mem (cell c.n r i) (e.val σ) 0 = c.n
    rw [Function.update_of_ne hne]; exact h0

/-- A skip-else `ite`. -/
theorem lay_ite_skip {lim : Limits} {σ : State} {cd : Cond} {S : Stmt} {T : ℕ} {Q : State → Prop}
    (hs : cd.Safe lim σ) (h1 : cd.Holds σ → Ends lim P d S σ T Q) (h2 : ¬ cd.Holds σ → Q σ) :
    Ends lim P d (.ite cd S .skip) σ (cd.cost + 1 + T) Q :=
  Ends.ite' T hs h1 (fun h => Ends.skip' (h2 h)) le_rfl

theorem lay_forL_nil {lim : Limits} {σ : State} {x : ℕ} {lo hi : Expr} {body : Stmt}
    {Q : State → Prop} {T : ℕ}
    (a b : ℕ) (hba : b ≤ a) (hlo : lo.Safe lim σ) (hloval : lo.val σ = a)
    (hhi : hi.Safe lim { σ with loc := Function.update σ.loc x (a : ℤ) })
    (hhival : hi.val { σ with loc := Function.update σ.loc x (a : ℤ) } = b)
    (hQ : Q { σ with loc := Function.update σ.loc x (a : ℤ) })
    (hT : lo.cost + 1 + (hi.cost + 3) ≤ T) :
    Ends lim P d (forL x lo hi body) σ T Q := by
  unfold forL
  refine Ends.seq' (lo.cost + 1) (hi.cost + 3) (Ends.set' hlo le_rfl ?_) hT
  rw [hloval]
  refine ⟨_, _, Exec.whileFalse ⟨trivial, hhi⟩ ?_, ?_, hQ⟩
  · show ¬ (V x).val _ < hi.val _
    rw [hhival]; simp [V]; omega
  · simp [Cond.cost, V, Expr.cost]; omega

end lay_stmt

/-! ## Graph facts -/

section lay_graph
variable {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n)

theorem lay_mem_nbr {x y : Fin n} : y ∈ neighbors G A x ↔ y ∈ A ∧ G.Adj x y := by
  unfold neighbors; simp [Finset.mem_filter]

theorem lay_ball_succ (d : ℕ) : ball G A u d ⊆ ball G A u (d + 1) := by
  intro y hy
  show y ∈ ball G A u d ∪ (ball G A u d).biUnion (neighbors G A)
  exact Finset.mem_union_left _ hy

theorem lay_ball_mono {d d' : ℕ} (h : d ≤ d') : ball G A u d ⊆ ball G A u d' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (lay_ball_succ G A u _)

theorem lay_ball_nbr {d : ℕ} {x y : Fin n} (hx : x ∈ ball G A u d) (hy : y ∈ neighbors G A x) :
    y ∈ ball G A u (d + 1) := by
  show y ∈ ball G A u d ∪ (ball G A u d).biUnion (neighbors G A)
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hy⟩)

theorem lay_ball_sub (d : ℕ) : ball G A u d ⊆ A := by
  induction d with
  | zero =>
    intro y hy
    simp only [ball] at hy
    split_ifs at hy with h
    · rw [Finset.mem_singleton] at hy; exact hy ▸ h
    · simp at hy
  | succ d ih =>
    intro y hy
    change y ∈ ball G A u d ∪ (ball G A u d).biUnion (neighbors G A) at hy
    rcases Finset.mem_union.mp hy with h | h
    · exact ih h
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp h
      exact ((lay_mem_nbr G A).mp hx).1

end lay_graph

/-! ## Marks and adjacency lists -/

section lay_mark
variable {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (u : Fin n) (m : ℕ → ℤ) (kk : ℕ)

theorem lay_mark_val (hb : BfsOK G m kk A u) {y : Fin n} (hy : y ∈ ball G A u kk) :
    ∃ d ≤ kk, ar n m 4 y = d + 1 ∧ (y ∈ ball G A u (kk - 1) ↔ d ≤ kk - 1) := by
  have hex : ∃ d, y ∈ ball G A u d := ⟨kk, hy⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hy, ?_, ?_⟩
  · refine ((hb y).2 _ (Nat.find_min' hex hy)).mpr ⟨Nat.find_spec hex, fun d' hd' => ?_⟩
    exact Nat.find_min hex hd'
  · constructor
    · intro h; exact Nat.find_min' hex h
    · intro h; exact lay_ball_mono G A u h (Nat.find_spec hex)

theorem lay_mark_inner (hb : BfsOK G m kk A u) (hk : 1 ≤ kk) (y : Fin n) :
    (0 < ar n m 4 y ∧ ar n m 4 y < kk + 1) ↔ y ∈ ball G A u (kk - 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hy : y ∈ ball G A u kk
    · obtain ⟨d, hd, hv, hiff⟩ := lay_mark_val G A u m kk hb hy
      exact hiff.mpr (by omega)
    · have := ((hb y).1).mpr hy; omega
  · intro h
    have hy : y ∈ ball G A u kk := lay_ball_mono G A u (by omega) h
    obtain ⟨d, hd, hv, hiff⟩ := lay_mark_val G A u m kk hb hy
    have := hiff.mp h
    omega

theorem lay_mark_last (hb : BfsOK G m kk A u) (hk : 1 ≤ kk) {y : Fin n} (hy : y ∈ ball G A u kk) :
    ar n m 4 y = kk + 1 ↔ y ∉ ball G A u (kk - 1) := by
  obtain ⟨d, hd, hv, hiff⟩ := lay_mark_val G A u m kk hb hy
  rw [hv, hiff]; omega

end lay_mark

section lay_adj
variable {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (m : ℕ → ℤ)

theorem lay_adj_entry (h : AdjOK G m A) {x : Fin n} (hx : x ∈ A) {i : ℕ}
    (hi : i < (ar n m 2 x).toNat) :
    ∃ y : Fin n, ar n m 0 (x * n + i) = y.val ∧ y ∈ neighbors G A x := by
  obtain ⟨_, _, hmem, hrange, _⟩ := ((h x).2 hx)
  have hin : ar n m 0 (x * n + i) ∈ adjList n m x :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  obtain ⟨h0, hlt⟩ := hrange _ hin
  refine ⟨⟨(ar n m 0 (x * n + i)).toNat, by omega⟩, by simp; omega, ?_⟩
  refine (hmem _).mp ?_
  simp only
  rw [Int.toNat_of_nonneg h0]; exact hin

theorem lay_adj_inj (h : AdjOK G m A) {x : Fin n} (hx : x ∈ A) {i i' : ℕ}
    (hi : i < (ar n m 2 x).toNat) (hi' : i' < (ar n m 2 x).toNat)
    (he : ar n m 0 (x * n + i) = ar n m 0 (x * n + i')) : i = i' := by
  obtain ⟨_, hnd, _, _, _⟩ := ((h x).2 hx)
  exact List.inj_on_of_nodup_map hnd (List.mem_range.mpr hi) (List.mem_range.mpr hi') he

theorem lay_adj_complete (h : AdjOK G m A) {x y : Fin n} (hx : x ∈ A) (hy : y ∈ neighbors G A x) :
    ∃ i < (ar n m 2 x).toNat, ar n m 0 (x * n + i) = y.val := by
  obtain ⟨_, _, hmem, _, _⟩ := ((h x).2 hx)
  obtain ⟨i, hi, he⟩ := List.mem_map.mp ((hmem y).mpr hy)
  exact ⟨i, List.mem_range.mp hi, he⟩

theorem lay_len (h : AdjOK G m A) {x : Fin n} (hx : x ∈ A) :
    (ar n m 2 x).toNat = (neighbors G A x).card := by
  obtain ⟨_, hnd, hmem, hrange, _⟩ := ((h x).2 hx)
  have hl : (adjList n m x).length = (ar n m 2 x).toNat := by simp [adjList]
  rw [← hl, ← List.toFinset_card_of_nodup hnd]
  have : (adjList n m x).toFinset = (neighbors G A x).image (fun w : Fin n => (w.val : ℤ)) := by
    ext z
    simp only [List.mem_toFinset, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨h0, hlt⟩ := hrange z hz
      refine ⟨⟨z.toNat, by omega⟩, (hmem _).mp ?_, by simp; omega⟩
      simp only; rw [Int.toNat_of_nonneg h0]; exact hz
    · rintro ⟨w, hw, rfl⟩; exact (hmem w).mpr hw
  rw [this, Finset.card_image_of_injective]
  intro a b hab; simp only at hab; exact Fin.ext (by exact_mod_cast hab)

end lay_adj

/-! ## Layer values and survivors -/

section lay_layv
variable {n : ℕ} (G : SimpleGraph (Fin n)) (kk : ℕ) (F : ℕ → ℕ → ℕ) (ci : ℕ) (A : Finset (Fin n))
  (u : Fin n)

theorem lay_layv_in {y : Fin n} (hy : y ∈ ball G A u kk) (hyu : y ≠ u) :
    layv G kk F ci A u y =
      if (F ci y.val = 0 ∨ F ci y.val = sC kk - 1) ∧ ¬ G.Adj u y then 0 else F ci y.val + 1 := by
  unfold layv; rw [if_pos ⟨hy, hyu⟩]

theorem lay_layv_out {y : Fin n} (h : ¬ (y ∈ ball G A u kk ∧ y ≠ u)) : layv G kk F ci A u y = 0 := by
  unfold layv; rw [if_neg h]

theorem lay_layv_le (hF : ∀ ci v, F ci v < sC kk) (y : Fin n) : layv G kk F ci A u y ≤ sC kk := by
  unfold layv
  have := hF ci y.val
  split_ifs <;> omega

theorem lay_layv_pos {y : Fin n} (h : 1 ≤ layv G kk F ci A u y) : y ∈ ball G A u kk ∧ y ≠ u := by
  by_contra hc
  rw [lay_layv_out G kk F ci A u hc] at h; omega

theorem lay_Sv_layv : ∀ (t : ℕ) (y : Fin n), Sv G kk F ci A u t y → layv G kk F ci A u y + t = sC kk
  | 0, y, h => by simpa [Sv] using h
  | t + 1, y, h => h.1

theorem lay_Sv_of {t : ℕ} {y : Fin n} (h : surv G kk F ci A u y) (ht : layv G kk F ci A u y + t = sC kk) :
    Sv G kk F ci A u t y := by
  obtain ⟨t', ht'⟩ := h
  have := lay_Sv_layv G kk F ci A u t' y ht'
  obtain rfl : t = t' := by omega
  exact ht'

theorem lay_surv_pos (hs : 1 ≤ sC kk) {y : Fin n} (h : surv G kk F ci A u y) : 1 ≤ layv G kk F ci A u y := by
  obtain ⟨t, ht⟩ := h
  cases t with
  | zero => simp only [Sv] at ht; omega
  | succ t => exact ht.2.1

theorem lay_s_ge (hk : 2 ≤ kk) : 3 ≤ sC kk := by unfold sC; omega

end lay_layv

/-! ## assign -/

/-- Invariant of the assign loop before iteration `j`. -/
def lay_AI (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
    (ci : ℕ) (m0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 3 = j ∧ σ.loc 1 = u.val ∧ σ.loc 2 = ci ∧ (∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) ∧
    Std c σ.mem ∧ Same c.n [6, 7] m0 σ.mem ∧ ∀ y : Fin c.n,
      ar c.n σ.mem 6 y = (if y.val < j then (layv G c.kk F ci A u y : ℤ) else 0) ∧
      ar c.n σ.mem 7 y = (if y.val < j ∧ layv G c.kk F ci A u y = sC c.kk then 1 else 0)

theorem lay_AI_next (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (m0 : ℕ → ℤ) (j : ℕ) (hj : j < c.n) (σ σ'' : State)
    (hI : lay_AI c G F A u ci m0 j σ)
    (h3 : σ''.loc 3 = j) (h1 : σ''.loc 1 = u.val) (h2 : σ''.loc 2 = ci)
    (hloc : ∀ x, 0 ≤ σ''.loc x ∧ σ''.loc x ≤ c.B) (hst : Std c σ''.mem)
    (hsame : Same c.n [6, 7] σ.mem σ''.mem)
    (hoth : ∀ y : Fin c.n, y.val ≠ j → ar c.n σ''.mem 6 y = ar c.n σ.mem 6 y ∧
      ar c.n σ''.mem 7 y = ar c.n σ.mem 7 y)
    (h6 : ar c.n σ''.mem 6 j = layv G c.kk F ci A u ⟨j, hj⟩)
    (h7 : ar c.n σ''.mem 7 j = if layv G c.kk F ci A u ⟨j, hj⟩ = sC c.kk then 1 else 0) :
    σ''.loc 3 = j ∧ lay_AI c G F A u ci m0 (j + 1)
      { σ'' with loc := Function.update σ''.loc 3 ((j : ℤ) + 1) } := by
  obtain ⟨_, _, _, _, _, hs0, harr⟩ := hI
  refine ⟨h3, by simp, by simp [Function.update_of_ne, h1], by simp [Function.update_of_ne, h2],
    locs_update hloc 3 (by positivity) (by have := c.n_le; push_cast; omega), hst, hs0.trans hsame,
    fun y => ?_⟩
  show ar c.n σ''.mem 6 y = _ ∧ ar c.n σ''.mem 7 y = _
  by_cases hyj : y.val = j
  · have hy : y = ⟨j, hj⟩ := Fin.ext hyj
    subst hy
    simp only [hyj] at h6 h7 ⊢
    rw [h6, h7]
    simp
  · obtain ⟨e6, e7⟩ := hoth y hyj
    rw [e6, e7, (harr y).1, (harr y).2]
    have : (y.val < j + 1) ↔ y.val < j := by omega
    simp only [this]; trivial

theorem lay_sC_le (c : Ctx) : (sC c.kk : ℤ) ≤ c.B := by
  have h := c.hKC
  have hpow : (0:ℤ) ≤ (2:ℤ) ^ (sC c.kk - 1) := by positivity
  simp only [KC, nDig] at h
  push_cast at h ⊢
  omega

theorem lay_AI_fin (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (m0 : ℕ → ℤ) (hF : ∀ ci v, F ci v < sC c.kk) (j : ℕ) (hj : j < c.n)
    (σ σ'' : State)
    (hI : lay_AI c G F A u ci m0 j σ)
    (h3 : σ''.loc 3 = j) (h1 : σ''.loc 1 = u.val) (h2 : σ''.loc 2 = ci)
    (hloc : ∀ x, 0 ≤ σ''.loc x ∧ σ''.loc x ≤ c.B) (v6 v7 : ℤ)
    (hv6 : v6 = layv G c.kk F ci A u ⟨j, hj⟩)
    (hv7 : v7 = if layv G c.kk F ci A u ⟨j, hj⟩ = sC c.kk then 1 else 0)
    (hmem : σ''.mem = Function.update (Function.update σ.mem (cell c.n 6 j) v6) (cell c.n 7 j) v7) :
    σ''.loc 3 = j ∧ lay_AI c G F A u ci m0 (j + 1)
      { σ'' with loc := Function.update σ''.loc 3 ((j : ℤ) + 1) } := by
  have hle := lay_layv_le G c.kk F ci A u hF ⟨j, hj⟩
  have hsB := lay_sC_le c
  have h60 : 0 ≤ v6 := by rw [hv6]; positivity
  have h6B : v6 ≤ c.B := by rw [hv6]; push_cast; omega
  have h70 : 0 ≤ v7 := by rw [hv7]; split_ifs <;> norm_num
  have h7B : v7 ≤ c.B := by have := c.B_ge; rw [hv7]; split_ifs <;> omega
  have hst := hI.2.2.2.2.1
  refine lay_AI_next c G F A u ci m0 j hj σ σ'' hI h3 h1 h2 hloc ?_ ?_ ?_ ?_ ?_
  · rw [hmem]; exact (hst.store h60 h6B).store h70 h7B
  · rw [hmem]
    exact (Same.store (by simp) (by norm_num) _ _).trans (Same.store (by simp) (by norm_num) _ _)
  · intro y hy
    rw [hmem, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hy),
      ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hy),
      ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hy),
      ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hy)]
    exact ⟨rfl, rfl⟩
  · rw [hmem, ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num)), ar_update_same, hv6]
  · rw [hmem, ar_update_same, hv7]

theorem lay_upd_zero (m : ℕ → ℤ) (a b : ℕ) (ha : m a = 0) (hb : m b = 0) :
    m = Function.update (Function.update m a 0) b 0 := by
  ext x; simp only [Function.update_apply]; split_ifs <;> simp_all

theorem lay_nn_lt {n a b : ℕ} (ha : a < n) (hb : b < n) : a * n + b < n * n := by
  have : a * n + n ≤ n * n := by
    have : (a + 1) * n ≤ n * n := Nat.mul_le_mul_right n ha
    linarith [this]
  omega

/-- assign, for any start state whose locals 1, 2 hold `u` and `ci`. -/
theorem lay_assign_run (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (d : ℕ) (σ : State)
    (hloc : ∀ x, 0 ≤ σ.loc x ∧ σ.loc x ≤ c.B) (h1 : σ.loc 1 = u.val) (h2 : σ.loc 2 = ci)
    (hstd : Std c σ.mem) (hpre : RoundPre c G F A u σ.mem) (hci : ci < NFof c.kk c.n)
    (hcl : CleanCol c.n σ.mem) :
    Ends c.lim (prog c.kk) d (assignB c.kk) σ (K * (c.n + 1))
      (fun σ' => Std c σ'.mem ∧ 0 ≤ σ'.loc 0 ∧ σ'.loc 0 ≤ c.B ∧
        (Same c.n [6, 7] σ.mem σ'.mem ∧ ∀ y : Fin c.n,
          ar c.n σ'.mem 6 y = layv G c.kk F ci A u y ∧
          ar c.n σ'.mem 7 y = if layv G c.kk F ci A u y = sC c.kk then 1 else 0)) := by
  obtain ⟨hinp, hadj, huA, hbfs, hfam, hFs, _⟩ := hpre
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hs3 := lay_s_ge c.kk c.hk
  have hsB := lay_sC_le c
  unfold assignB
  refine Ends.forL' 0 c.n (Nat.zero_le _) (lay_AI c G F A u ci σ.mem) (fun _ => 400)
    (Expr.safe ⟨hloc, hstd.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · -- init
    refine ⟨by simp, by simp [Function.update_of_ne, h1], by simp [Function.update_of_ne, h2],
      locs_update hloc 3 le_rfl hB0, hstd, Same.refl _ _ _, fun y => ?_⟩
    have := hcl y.val y.isLt
    exact ⟨by simp [this.1], by simp [this.2.1]⟩
  · intro j σ' _ _ hI
    exact ⟨hI.1, Expr.safe ⟨hI.2.2.2.1, hI.2.2.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))),
      by simp [nE, hI.2.2.2.2.1.2]⟩
  · intro j σ' _ hj _; exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    have hI0 := hI
    obtain ⟨h3, h1', h2', hl', hst', hs', harr⟩ := hI
    have hPB : PB c.B σ' := ⟨hl', hst'.1⟩
    have hmk : (rdE 4 (V 3)).val σ' = ar c.n σ.mem 4 (⟨j, hj⟩ : Fin c.n) := by
      rw [val_rdE hst'.2 4 (V 3) j (by simp [h3]), arr_eq_ar]; exact hs'.2 4 (by norm_num) (by simp) j
    have hz6 : σ'.mem (cell c.n 6 j) = 0 := by
      have := (harr ⟨j, hj⟩).1; simp only [lt_irrefl, if_false] at this; exact this
    have hz7 : σ'.mem (cell c.n 7 j) = 0 := by
      have := (harr ⟨j, hj⟩).2; simp only [lt_irrefl, false_and, if_false] at this; exact this
    have hskip : ¬ ((⟨j, hj⟩ : Fin c.n) ∈ ball G A u c.kk ∧ (⟨j, hj⟩ : Fin c.n) ≠ u) →
        σ'.loc 3 = j ∧ lay_AI c G F A u ci σ.mem (j + 1)
          { σ' with loc := Function.update σ'.loc 3 ((j : ℤ) + 1) } := by
      intro hn
      have hlv := lay_layv_out G c.kk F ci A u hn
      refine lay_AI_fin c G F A u ci σ.mem hFs j hj σ' σ' hI0 h3 h1' h2' hl' 0 0
        (by rw [hlv]; simp) (by rw [hlv]; simp; omega) ?_
      exact lay_upd_zero _ _ _ hz6 hz7
    refine Ends.ite' 380 ⟨Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
      ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
    · intro hc
      refine Ends.skip' (hskip ?_)
      simp only [Cond.Holds] at hc
      rw [hmk] at hc
      have := ((hbfs ⟨j, hj⟩).1.mp (by simpa [C] using hc))
      tauto
    · intro hc
      have hyb : (⟨j, hj⟩ : Fin c.n) ∈ ball G A u c.kk := by
        by_contra h; apply hc
        simp only [Cond.Holds]; rw [hmk, (hbfs _).1.mpr h]; simp [C]
      refine Ends.ite' 360 ⟨trivial, trivial⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
      · intro hc2
        refine Ends.skip' (hskip ?_)
        have : (⟨j, hj⟩ : Fin c.n) = u := by
          apply Fin.ext
          simp only [Cond.Holds, val_V, h3, h1'] at hc2
          exact_mod_cast hc2
        tauto
      · intro hc2
        have hyu : (⟨j, hj⟩ : Fin c.n) ≠ u := by
          intro h; apply hc2; simp only [Cond.Holds, val_V, h3, h1', ← h]
        have hlv := lay_layv_in G c.kk F ci A u hyb hyu
        have hcol : (rdE 11 (V 2 *' nE +' V 3)).val σ' = (F ci j : ℤ) := by
          rw [val_rdE hst'.2 11 _ (ci * c.n + j) (by simp [V, h2', h3, hst'.2]), arr_eq_ar,
]
          exact (hs'.2 11 (by norm_num) (by simp) _).trans (hfam ci hci j hj)
        have hFj := hFs ci j
        have hadjv : ∀ σ1 : State, σ1.mem = σ'.mem → σ1.loc 1 = u.val → σ1.loc 3 = j →
            (adjE (V 1) (V 3)).val σ1 = if G.Adj u ⟨j, hj⟩ then 1 else 0 := by
          intro σ1 hm e1 e3
          rw [val_adjE (hm ▸ hst'.2) (V 1) (V 3) u.val j (by simp [e1]) (by simp [e3]), hm,
            hs'.1 _ (by have := lay_nn_lt u.isLt hj; omega)]
          exact hinp u ⟨j, hj⟩
        refine Ends.seq' 30 320 (lay_set hPB rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by rw [hcol]; positivity)
          (by rw [hcol]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
        intro σ1 hm1 e4 eo hPB1
        rw [hcol] at e4
        have e1 : σ1.loc 1 = u.val := by rw [eo 1 (by norm_num), h1']
        have e2 : σ1.loc 2 = ci := by rw [eo 2 (by norm_num), h2']
        have e3 : σ1.loc 3 = j := by rw [eo 3 (by norm_num), h3]
        have hst1 : Std c σ1.mem := hm1 ▸ hst'
        refine Ends.ite' 300 ⟨trivial, Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
        · -- color 0
          intro hc0
          have hF0 : F ci j = 0 := by
            simp only [Cond.Holds, val_V, val_C, e4] at hc0; exact_mod_cast hc0
          refine Ends.ite' 200 ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB1 c.hl _ rfl
            (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
          · intro ha
            have hA : G.Adj u ⟨j, hj⟩ := by
              by_contra hn
              simp only [Cond.Holds, hadjv σ1 hm1 e1 e3, if_neg hn, val_C] at ha; norm_num at ha
            refine lay_store (i := j) (by norm_num) hPB1 hst1.2 (by simp [e3]) (by push_cast; omega) rfl
              (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
            intro σ2 hl2 hm2 hPB2 _
            refine lay_AI_fin c G F A u ci σ.mem hFs j hj σ' σ2 hI0 (by rw [hl2, e3])
              (by rw [hl2, e1]) (by rw [hl2, e2]) hPB2.1 1 (σ'.mem (cell c.n 7 j))
              (by rw [hlv]; simp [hF0, hA]) (by rw [hlv, hz7]; simp [hF0, hA]; omega) ?_
            rw [hm2, hm1]
            simp [Function.update_apply, show cell c.n 7 j ≠ cell c.n 6 j by unfold cell; omega]
          · intro ha
            have hA : ¬ G.Adj u ⟨j, hj⟩ := by
              intro hA'; apply ha; simp [Cond.Holds, hadjv σ1 hm1 e1 e3, hA', C]
            refine Ends.skip' (lay_AI_fin c G F A u ci σ.mem hFs j hj σ' σ1 hI0 e3 e1 e2 hPB1.1 0 0
              (by rw [hlv]; simp [hF0, hA]) (by rw [hlv]; simp [hF0, hA]; omega) ?_)
            rw [hm1]; exact lay_upd_zero _ _ _ hz6 hz7
        · intro hc0
          have hF0 : F ci j ≠ 0 := by
            intro h; apply hc0; simp [Cond.Holds, e4, h, C]
          refine Ends.ite' 200 ⟨trivial, Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
          · intro hcs
            have hFs1 : F ci j = sC c.kk - 1 := by
              simp only [Cond.Holds, val_V, val_C, e4] at hcs; exact_mod_cast hcs
            refine Ends.ite' 180 ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB1 c.hl _ rfl
              (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
            · intro ha
              have hA : G.Adj u ⟨j, hj⟩ := by
                by_contra hn
                simp only [Cond.Holds, hadjv σ1 hm1 e1 e3, if_neg hn, val_C] at ha; norm_num at ha
              refine Ends.seq' 80 80 (lay_store (i := j) (by norm_num) hPB1 hst1.2 (by simp [e3])
                (by push_cast; omega) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega)
                (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
              intro σ2 hl2 hm2 hPB2 h02
              refine lay_store (i := j) (by norm_num) hPB2 h02 (by simp [hl2, e3]) (by push_cast; omega) rfl
                (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; have := c.B_ge; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
              intro σ3 hl3 hm3 hPB3 _
              refine lay_AI_fin c G F A u ci σ.mem hFs j hj σ' σ3 hI0 (by rw [hl3, hl2, e3])
                (by rw [hl3, hl2, e1]) (by rw [hl3, hl2, e2]) hPB3.1 (sC c.kk) 1
                (by rw [hlv]; simp [hFs1, hA]; omega) (by rw [hlv]; simp [hFs1, hA]; omega) ?_
              rw [hm3, hm2, hm1]; simp
            · intro ha
              have hA : ¬ G.Adj u ⟨j, hj⟩ := by
                intro hA'; apply ha; simp [Cond.Holds, hadjv σ1 hm1 e1 e3, hA', C]
              refine Ends.skip' (lay_AI_fin c G F A u ci σ.mem hFs j hj σ' σ1 hI0 e3 e1 e2 hPB1.1 0 0
                (by rw [hlv]; simp [hFs1, hA]) (by rw [hlv]; simp [hFs1, hA]; omega) ?_)
              rw [hm1]; exact lay_upd_zero _ _ _ hz6 hz7
          · intro hcs
            have hFs1 : F ci j ≠ sC c.kk - 1 := by
              intro h; apply hcs; simp [Cond.Holds, e4, h, C]
            refine lay_store (i := j) (by norm_num) hPB1 hst1.2 (by simp [e3]) (by push_cast; omega) rfl
              (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp [e4]; positivity) (by simp [e4]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
            intro σ2 hl2 hm2 hPB2 _
            refine lay_AI_fin c G F A u ci σ.mem hFs j hj σ' σ2 hI0 (by rw [hl2, e3])
              (by rw [hl2, e1]) (by rw [hl2, e2]) hPB2.1 ((F ci j : ℤ) + 1) (σ'.mem (cell c.n 7 j))
              (by rw [hlv]; simp [hF0, hFs1]) (by rw [hlv, hz7]; simp [hF0, hFs1]; omega) ?_
            rw [hm2, hm1]
            simp [Function.update_apply, e4, show cell c.n 7 j ≠ cell c.n 6 j by unfold cell; omega]
  · intro σ' hI
    obtain ⟨_, _, _, hl', hst', hs', harr⟩ := hI
    refine ⟨hst', (hl' 0).1, (hl' 0).2, hs', fun y => ?_⟩
    rw [(harr y).1, (harr y).2]; simp [y.isLt]
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, K, nE, C, Expr.cost, Nat.sub_zero]; omega

theorem assign_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) : S_assign c G F A u ci := by
  intro hargs d m _ hstd hpre
  have hb : ∀ a ∈ (0 :: [(u.val : ℤ), (ci : ℤ)]), 0 ≤ a ∧ a ≤ c.B := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨le_rfl, c.B_nonneg⟩
    · exact hargs a ha
  exact lay_assign_run c G F A u ci d _ (frame_bnd _ hb c.B_nonneg) rfl rfl hstd hpre.1 hpre.2.1
    hpre.2.2

/-! ## prune: pure flag logic -/

section lay_prune_math
variable (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
  (ci : ℕ) (m0 : ℕ → ℤ)

/-- The pair `(a, b)` was scanned from `a` before position `(j, jj)`. -/
def lay_scn (j jj : ℕ) (a b : Fin c.n) : Prop :=
  a ∈ ball G A u (c.kk - 1) ∧ (a.val < j ∨ (a.val = j ∧ ∃ i < jj, ar c.n m0 0 (a.val * c.n + i) = b.val))

def lay_flagP (i j jj : ℕ) (y : Fin c.n) : Prop :=
  (surv G c.kk F ci A u y ∧ sC c.kk ≤ layv G c.kk F ci A u y + i) ∨
  (layv G c.kk F ci A u y + i + 1 = sC c.kk ∧ ∃ z, ledge G c.kk F ci A u y z ∧ surv G c.kk F ci A u z ∧
    (lay_scn c G A u m0 j jj y z ∨ lay_scn c G A u m0 j jj z y))

def lay_FO (i j jj : ℕ) (m : ℕ → ℤ) : Prop :=
  ∀ y : Fin c.n, ar c.n m 7 y = if lay_flagP c G F A u ci m0 i j jj y then 1 else 0

theorem lay_ledge_nbr {y z : Fin c.n} (h : ledge G c.kk F ci A u y z) :
    z ∈ neighbors G A y ∧ y ∈ neighbors G A z := by
  obtain ⟨hy, hz, _, hadj, _⟩ := h
  exact ⟨(lay_mem_nbr G A).mpr ⟨lay_ball_sub G A u _ hz, hadj⟩,
    (lay_mem_nbr G A).mpr ⟨lay_ball_sub G A u _ hy, hadj.symm⟩⟩

theorem lay_ball_k1 {x Y : Fin c.n} (hx : x ∈ ball G A u (c.kk - 1)) (hY : Y ∈ neighbors G A x) :
    x ∈ ball G A u c.kk ∧ Y ∈ ball G A u c.kk := by
  have hk := c.hk
  refine ⟨lay_ball_mono G A u (by omega) hx, ?_⟩
  have := lay_ball_nbr G A u hx hY
  rwa [show c.kk - 1 + 1 = c.kk by omega] at this

theorem lay_ledge_fwd {x Y : Fin c.n} (hx : x ∈ ball G A u (c.kk - 1)) (hY : Y ∈ neighbors G A x) :
    ledge G c.kk F ci A u x Y ↔
      1 ≤ layv G c.kk F ci A u x ∧ layv G c.kk F ci A u Y = layv G c.kk F ci A u x + 1 := by
  obtain ⟨h1, h2⟩ := lay_ball_k1 c G A u hx hY
  have hadj := ((lay_mem_nbr G A).mp hY).2
  constructor
  · rintro ⟨_, _, _, _, a, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨h1, h2, Or.inl hx, hadj, a, b⟩

theorem lay_ledge_bwd {x Y : Fin c.n} (hx : x ∈ ball G A u (c.kk - 1)) (hY : Y ∈ neighbors G A x) :
    ledge G c.kk F ci A u Y x ↔
      1 ≤ layv G c.kk F ci A u Y ∧ layv G c.kk F ci A u x = layv G c.kk F ci A u Y + 1 := by
  obtain ⟨h1, h2⟩ := lay_ball_k1 c G A u hx hY
  have hadj := ((lay_mem_nbr G A).mp hY).2
  constructor
  · rintro ⟨_, _, _, _, a, b⟩; exact ⟨a, b⟩
  · rintro ⟨a, b⟩; exact ⟨h2, h1, Or.inr hx, hadj.symm, a, b⟩

theorem lay_flagP_congr {i j jj j' jj' : ℕ}
    (h : ∀ a b, ledge G c.kk F ci A u a b →
      ((lay_scn c G A u m0 j jj a b ∨ lay_scn c G A u m0 j jj b a) ↔
        (lay_scn c G A u m0 j' jj' a b ∨ lay_scn c G A u m0 j' jj' b a))) (y : Fin c.n) :
    lay_flagP c G F A u ci m0 i j jj y ↔ lay_flagP c G F A u ci m0 i j' jj' y := by
  unfold lay_flagP
  constructor
  · rintro (h1 | ⟨h1, z, hz, hs, hsc⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, z, hz, hs, (h y z hz).mp hsc⟩
  · rintro (h1 | ⟨h1, z, hz, hs, hsc⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, z, hz, hs, (h y z hz).mpr hsc⟩

theorem lay_FO_congr {i j jj j' jj' : ℕ} {m : ℕ → ℤ}
    (h : ∀ a b, ledge G c.kk F ci A u a b →
      ((lay_scn c G A u m0 j jj a b ∨ lay_scn c G A u m0 j jj b a) ↔
        (lay_scn c G A u m0 j' jj' a b ∨ lay_scn c G A u m0 j' jj' b a)))
    (hf : lay_FO c G F A u ci m0 i j jj m) : lay_FO c G F A u ci m0 i j' jj' m := by
  intro y
  rw [hf y]
  simp only [lay_flagP_congr c G F A u ci m0 h y]

theorem lay_flagP_init (i : ℕ) (y : Fin c.n) :
    lay_flagP c G F A u ci m0 i 0 0 y ↔
      surv G c.kk F ci A u y ∧ sC c.kk ≤ layv G c.kk F ci A u y + i := by
  unfold lay_flagP lay_scn
  constructor
  · rintro (h | ⟨_, z, _, _, h⟩)
    · exact h
    · exfalso; rcases h with ⟨_, h | ⟨_, i', hi', _⟩⟩ | ⟨_, h | ⟨_, i', hi', _⟩⟩ <;> omega
  · exact Or.inl

theorem lay_flagP_fin (i : ℕ) (y : Fin c.n) :
    lay_flagP c G F A u ci m0 i c.n 0 y ↔
      surv G c.kk F ci A u y ∧ sC c.kk ≤ layv G c.kk F ci A u y + i + 1 := by
  unfold lay_flagP
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, z, hz, hs, _⟩)
    · exact ⟨h1, by omega⟩
    · refine ⟨⟨i + 1, ?_⟩, by omega⟩
      refine ⟨h1, hz.2.2.2.2.1, z, hz, lay_Sv_of G c.kk F ci A u hs ?_⟩
      have := hz.2.2.2.2.2; omega
  · rintro ⟨h1, h2⟩
    by_cases h3 : sC c.kk ≤ layv G c.kk F ci A u y + i
    · exact Or.inl ⟨h1, h3⟩
    · right
      have hSv := lay_Sv_of G c.kk F ci A u h1 (t := i + 1) (by omega)
      obtain ⟨e1, _, z, hz, hSz⟩ := hSv
      refine ⟨by omega, z, hz, ⟨i, hSz⟩, ?_⟩
      unfold lay_scn
      rcases hz.2.2.1 with hb | hb
      · exact Or.inl ⟨hb, Or.inl y.isLt⟩
      · exact Or.inr ⟨hb, Or.inl z.isLt⟩

/-- Skipping a vertex outside the inner ball. -/
theorem lay_scn_skip {j : ℕ} (hj : j < c.n) (hx : (⟨j, hj⟩ : Fin c.n) ∉ ball G A u (c.kk - 1))
    (a b : Fin c.n) : lay_scn c G A u m0 j 0 a b ↔ lay_scn c G A u m0 (j + 1) 0 a b := by
  unfold lay_scn
  constructor
  · rintro ⟨h1, h | ⟨_, i', hi', _⟩⟩
    · exact ⟨h1, Or.inl (by omega)⟩
    · omega
  · rintro ⟨h1, h | ⟨_, i', hi', _⟩⟩
    · refine ⟨h1, Or.inl ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact h
      · exact absurd ((Fin.ext h : a = ⟨j, hj⟩) ▸ h1) hx
    · omega

/-- Finishing the scan of a vertex of the inner ball. -/
theorem lay_scn_done (hadj : AdjOK G m0 A) {j : ℕ} (hj : j < c.n)
    (hx : (⟨j, hj⟩ : Fin c.n) ∈ ball G A u (c.kk - 1)) (a b : Fin c.n)
    (hab : b ∈ neighbors G A a) :
    lay_scn c G A u m0 j (ar c.n m0 2 j).toNat a b ↔ lay_scn c G A u m0 (j + 1) 0 a b := by
  unfold lay_scn
  constructor
  · rintro ⟨h1, h | ⟨h, _⟩⟩
    · exact ⟨h1, Or.inl (by omega)⟩
    · exact ⟨h1, Or.inl (by omega)⟩
  · rintro ⟨h1, h | ⟨_, i', hi', _⟩⟩
    · refine ⟨h1, ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact Or.inl h
      · right
        refine ⟨h, ?_⟩
        have ha : a = ⟨j, hj⟩ := Fin.ext h
        subst ha
        exact lay_adj_complete G A m0 hadj (lay_ball_sub G A u _ h1) hab
    · omega

section lay_step
variable {j jj : ℕ} (hj : j < c.n) {Y : Fin c.n}
  (hY : ar c.n m0 0 (j * c.n + jj) = Y.val)
  (hx : (⟨j, hj⟩ : Fin c.n) ∈ ball G A u (c.kk - 1))
include hY hx

theorem lay_scn_step (a b : Fin c.n) :
    lay_scn c G A u m0 j (jj + 1) a b ↔
      lay_scn c G A u m0 j jj a b ∨ (a = ⟨j, hj⟩ ∧ b = Y) := by
  unfold lay_scn
  constructor
  · rintro ⟨h1, h | ⟨h2, i', hi', he⟩⟩
    · exact Or.inl ⟨h1, Or.inl h⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | hi'
      · exact Or.inl ⟨h1, Or.inr ⟨h2, i', hi', he⟩⟩
      · right
        subst hi'
        rw [h2, hY] at he
        exact ⟨Fin.ext h2, Fin.ext (by exact_mod_cast he.symm)⟩
  · rintro (⟨h1, h | ⟨h2, i', hi', he⟩⟩ | ⟨rfl, rfl⟩)
    · exact ⟨h1, Or.inl h⟩
    · exact ⟨h1, Or.inr ⟨h2, i', by omega, he⟩⟩
    · exact ⟨hx, Or.inr ⟨rfl, jj, by omega, hY⟩⟩

theorem lay_flagP_step (i : ℕ) (y : Fin c.n) :
    lay_flagP c G F A u ci m0 i j (jj + 1) y ↔
      lay_flagP c G F A u ci m0 i j jj y ∨
      (y = ⟨j, hj⟩ ∧ (layv G c.kk F ci A u ⟨j, hj⟩ + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u ⟨j, hj⟩ Y ∧ surv G c.kk F ci A u Y)) ∨
      (y = Y ∧ (layv G c.kk F ci A u Y + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u Y ⟨j, hj⟩ ∧ surv G c.kk F ci A u ⟨j, hj⟩)) := by
  have hs := lay_scn_step c G A u m0 hj hY hx
  unfold lay_flagP
  simp only [hs]
  constructor
  · rintro (h1 | ⟨h1, z, hz, hsz, (h2 | ⟨rfl, rfl⟩) | (h2 | ⟨rfl, rfl⟩)⟩)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr ⟨h1, z, hz, hsz, Or.inl h2⟩)
    · exact Or.inr (Or.inl ⟨rfl, h1, hz, hsz⟩)
    · exact Or.inl (Or.inr ⟨h1, z, hz, hsz, Or.inr h2⟩)
    · exact Or.inr (Or.inr ⟨rfl, h1, hz, hsz⟩)
  · rintro ((h1 | ⟨h1, z, hz, hsz, h2 | h2⟩) | ⟨rfl, h1, hz, hsz⟩ | ⟨rfl, h1, hz, hsz⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, z, hz, hsz, Or.inl (Or.inl h2)⟩
    · exact Or.inr ⟨h1, z, hz, hsz, Or.inr (Or.inl h2)⟩
    · exact Or.inr ⟨h1, Y, hz, hsz, Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
    · exact Or.inr ⟨h1, ⟨j, hj⟩, hz, hsz, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩

theorem lay_FO_stepA (i : ℕ) {m : ℕ → ℤ} (hf : lay_FO c G F A u ci m0 i j jj m)
    (hA : layv G c.kk F ci A u ⟨j, hj⟩ + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u ⟨j, hj⟩ Y ∧ surv G c.kk F ci A u Y) :
    lay_FO c G F A u ci m0 i j (jj + 1) (Function.update m (cell c.n 7 j) 1) := by
  intro y
  rw [lay_flagP_step c G F A u ci m0 hj hY hx]
  by_cases hyx : y = ⟨j, hj⟩
  · subst hyx; rw [ar_update_same]; simp [hA]
  · have hyv : y.val ≠ j := fun h => hyx (Fin.ext h)
    rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hyv), hf y]
    have : ¬ (y = Y ∧ (layv G c.kk F ci A u Y + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u Y ⟨j, hj⟩ ∧ surv G c.kk F ci A u ⟨j, hj⟩)) := by
      rintro ⟨_, _, h2, _⟩
      have := h2.2.2.2.2; have := hA.2.1.2.2.2.2; omega
    simp [hyx, this]

theorem lay_FO_stepB (i : ℕ) {m : ℕ → ℤ} (hf : lay_FO c G F A u ci m0 i j jj m)
    (hB : layv G c.kk F ci A u Y + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u Y ⟨j, hj⟩ ∧ surv G c.kk F ci A u ⟨j, hj⟩) :
    lay_FO c G F A u ci m0 i j (jj + 1) (Function.update m (cell c.n 7 Y) 1) := by
  intro y
  rw [lay_flagP_step c G F A u ci m0 hj hY hx]
  by_cases hyx : y = Y
  · subst hyx; rw [ar_update_same]; simp [hB]
  · have hyv : y.val ≠ Y.val := fun h => hyx (Fin.ext h)
    rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hyv), hf y]
    have : ¬ (y = ⟨j, hj⟩ ∧ (layv G c.kk F ci A u ⟨j, hj⟩ + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u ⟨j, hj⟩ Y ∧ surv G c.kk F ci A u Y)) := by
      rintro ⟨_, _, h2, _⟩
      have := h2.2.2.2.2; have := hB.2.1.2.2.2.2; omega
    simp [hyx, this]

theorem lay_FO_stepN (i : ℕ) {m : ℕ → ℤ} (hf : lay_FO c G F A u ci m0 i j jj m)
    (hA : ¬ (layv G c.kk F ci A u ⟨j, hj⟩ + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u ⟨j, hj⟩ Y ∧ surv G c.kk F ci A u Y))
    (hB : ¬ (layv G c.kk F ci A u Y + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u Y ⟨j, hj⟩ ∧ surv G c.kk F ci A u ⟨j, hj⟩)) :
    lay_FO c G F A u ci m0 i j (jj + 1) m := by
  intro y
  rw [lay_flagP_step c G F A u ci m0 hj hY hx, hf y]
  simp [hA, hB]

end lay_step

end lay_prune_math

/-! ## prune: the program -/

theorem lay_ite3 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {c1 c2 c3 : Cond} {S : Stmt} {T : ℕ}
    {Q : State → Prop} (h1 : c1.Safe lim σ) (h2 : c2.Safe lim σ) (h3 : c3.Safe lim σ)
    (hS : c1.Holds σ → c2.Holds σ → c3.Holds σ → Ends lim P d S σ T Q)
    (hN : ¬ (c1.Holds σ ∧ c2.Holds σ ∧ c3.Holds σ) → Q σ) :
    Ends lim P d (.ite c1 (.ite c2 (.ite c3 S .skip) .skip) .skip) σ
      (c1.cost + 1 + (c2.cost + 1 + (c3.cost + 1 + T))) Q :=
  lay_ite_skip h1 (fun e1 => lay_ite_skip h2 (fun e2 => lay_ite_skip h3 (fun e3 => hS e1 e2 e3)
    (fun e3 => hN (fun h => e3 h.2.2))) (fun e2 => hN (fun h => e2 h.2.1))) (fun e1 => hN (fun h => e1 h.1))

theorem lay_ite2 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {c1 c2 : Cond} {S : Stmt} {T : ℕ}
    {Q : State → Prop} (h1 : c1.Safe lim σ) (h2 : c2.Safe lim σ)
    (hS : c1.Holds σ → c2.Holds σ → Ends lim P d S σ T Q)
    (hN : ¬ (c1.Holds σ ∧ c2.Holds σ) → Q σ) :
    Ends lim P d (.ite c1 (.ite c2 S .skip) .skip) σ (c1.cost + 1 + (c2.cost + 1 + T)) Q :=
  lay_ite_skip h1 (fun e1 => lay_ite_skip h2 (fun e2 => hS e1 e2)
    (fun e2 => hN (fun h => e2 h.2))) (fun e1 => hN (fun h => e1 h.1))

def lay_pIn (kk : ℕ) : Stmt :=
  .set 4 (rdE 0 (V 2 *' nE +' V 3)) ;; .set 6 (rdE 6 (V 4)) ;;
  .ite (V 5 +' V 1 =' C (sC kk - 1))
    (.ite (V 6 +' V 1 =' C (sC kk))
      (.ite (rdE 7 (V 4) =' C 1) (wr 7 (V 2) (C 1)) .skip) .skip) .skip ;;
  .ite (V 6 +' V 1 =' C (sC kk - 1))
    (.ite (V 5 +' V 1 =' C (sC kk))
      (.ite (rdE 7 (V 2) =' C 1) (wr 7 (V 4) (C 1)) .skip) .skip) .skip

def lay_pMid (kk : ℕ) : Stmt :=
  .set 7 (rdE 4 (V 2)) ;;
  .ite (C 0 <' V 7)
    (.ite (V 7 <' C (kk + 1))
      (.set 5 (rdE 6 (V 2)) ;;
       forL 3 (C 0) (rdE 2 (V 2)) (lay_pIn kk))
      .skip)
    .skip

theorem lay_pruneB_eq (kk : ℕ) : pruneB kk = forL 1 (C 0) (C (sC kk - 1)) (forL 2 (C 0) nE (lay_pMid kk)) :=
  rfl

/-- Facts about the start memory of prune. -/
def lay_PPre (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
    (ci : ℕ) (m0 : ℕ → ℤ) : Prop :=
  RoundPre c G F A u m0 ∧ ci < NFof c.kk c.n ∧ ∀ y : Fin c.n,
      ar c.n m0 6 y = layv G c.kk F ci A u y ∧
      ar c.n m0 7 y = if layv G c.kk F ci A u y = sC c.kk then 1 else 0

/-- Inner invariant of prune (pass `i`, vertex `x`, adjacency index `jj`). -/
def lay_PK (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
    (ci : ℕ) (m0 : ℕ → ℤ) (i : ℕ) (x : Fin c.n) (jj : ℕ) (σ : State) : Prop :=
  σ.loc 1 = i ∧ σ.loc 2 = x.val ∧ σ.loc 3 = jj ∧ σ.loc 5 = layv G c.kk F ci A u x ∧
    (∀ z, 0 ≤ σ.loc z ∧ σ.loc z ≤ c.B) ∧ Std c σ.mem ∧ Same c.n [7] m0 σ.mem ∧
    lay_FO c G F A u ci m0 i x.val jj σ.mem

theorem lay_flagP_top (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (m0 : ℕ → ℤ) {i j jj : ℕ} {y : Fin c.n}
    (h : layv G c.kk F ci A u y + i = sC c.kk) :
    lay_flagP c G F A u ci m0 i j jj y ↔ surv G c.kk F ci A u y := by
  unfold lay_flagP
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
    · exact h1
    · omega
  · intro h1; exact Or.inl ⟨h1, by omega⟩

theorem lay_prune_inner (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (m0 : ℕ → ℤ) (hpre : lay_PPre c G F A u ci m0) {d : ℕ}
    (i : ℕ) (hi : i < sC c.kk - 1) (x : Fin c.n) (hx : x ∈ ball G A u (c.kk - 1))
    (jj : ℕ) (hjj : jj < (ar c.n m0 2 x).toNat) (σ : State)
    (hI : lay_PK c G F A u ci m0 i x jj σ) :
    Ends c.lim (prog c.kk) d (lay_pIn c.kk) σ 400 (fun σ'' => σ''.loc 3 = jj ∧
      lay_PK c G F A u ci m0 i x (jj + 1) { σ'' with loc := Function.update σ''.loc 3 ((jj : ℤ) + 1) }) := by
  obtain ⟨⟨hinp, hadj, huA, hbfs, hfam, hFs, _⟩, hci, hpre67⟩ := hpre
  obtain ⟨h1, h2, h3, h5, hl, hst, hs, hfo⟩ := hI
  have hs3 := lay_s_ge c.kk c.hk
  have hsB := lay_sC_le c
  have hnB := c.n_le
  have hB0 := c.B_nonneg
  have hxA : x ∈ A := lay_ball_sub G A u _ hx
  obtain ⟨Y, hYv, hYn⟩ := lay_adj_entry G A m0 hadj hxA hjj
  have hPB : PB c.B σ := ⟨hl, hst.1⟩
  have hv4 : (rdE 0 (V 2 *' nE +' V 3)).val σ = (Y.val : ℤ) := by
    rw [val_rdE hst.2 0 _ (x.val * c.n + jj) (by simp [V, h2, h3, hst.2]), arr_eq_ar]
    exact (hs.2 0 (by norm_num) (by simp) _).trans hYv
  have hlx := layv G c.kk F ci A u x
  have hlvx := lay_layv_le G c.kk F ci A u hFs x
  have hlvY := lay_layv_le G c.kk F ci A u hFs Y
  unfold lay_pIn
  refine Ends.seq' 30 370 (lay_set hPB rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by rw [hv4]; positivity)
    (by rw [hv4]; have := Y.isLt; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  intro σ1 hm1 e4 eo1 hPB1
  rw [hv4] at e4
  have hv6 : (rdE 6 (V 4)).val σ1 = (layv G c.kk F ci A u Y : ℤ) := by
    rw [val_rdE (hm1 ▸ hst.2) 6 _ Y.val (by simp [e4]), arr_eq_ar, hm1]
    exact (hs.2 6 (by norm_num) (by simp) _).trans (hpre67 Y).1
  refine Ends.seq' 30 340 (lay_set hPB1 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by rw [hv6]; positivity)
    (by rw [hv6]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  intro σ2 hm2 e6 eo2 hPB2
  rw [hv6] at e6
  have g1 : σ2.loc 1 = i := by rw [eo2 1 (by norm_num), eo1 1 (by norm_num), h1]
  have g2 : σ2.loc 2 = x.val := by rw [eo2 2 (by norm_num), eo1 2 (by norm_num), h2]
  have g3 : σ2.loc 3 = jj := by rw [eo2 3 (by norm_num), eo1 3 (by norm_num), h3]
  have g4 : σ2.loc 4 = Y.val := by rw [eo2 4 (by norm_num), e4]
  have g5 : σ2.loc 5 = layv G c.kk F ci A u x := by rw [eo2 5 (by norm_num), eo1 5 (by norm_num), h5]
  have gm : σ2.mem = σ.mem := by rw [hm2, hm1]
  have hst2 : Std c σ2.mem := gm ▸ hst
  have hfo2 : lay_FO c G F A u ci m0 i x.val jj σ2.mem := gm ▸ hfo
  have hs2 : Same c.n [7] m0 σ2.mem := gm ▸ hs
  -- the final step: all that remains is the memory
  have fin : ∀ σ3 : State, σ3.loc = σ2.loc → Std c σ3.mem → Same c.n [7] σ2.mem σ3.mem →
      lay_FO c G F A u ci m0 i x.val (jj + 1) σ3.mem →
      σ3.loc 3 = jj ∧ lay_PK c G F A u ci m0 i x (jj + 1)
        { σ3 with loc := Function.update σ3.loc 3 ((jj : ℤ) + 1) } := by
    intro σ3 hl3 hst3 hs3' hfo3
    refine ⟨by rw [hl3, g3], by simp [Function.update_of_ne, hl3, g1], by simp [Function.update_of_ne, hl3, g2],
      by simp, by simp [Function.update_of_ne, hl3, g5],
      locs_update (hl3 ▸ hPB2.1) 3 (by positivity) ?_, hst3, hs2.trans hs3', hfo3⟩
    have := (lay_len G A m0 hadj hxA).symm ▸ hjj
    have hc : (neighbors G A x).card ≤ c.n := by
      calc (neighbors G A x).card ≤ (Finset.univ : Finset (Fin c.n)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = c.n := by simp
    push_cast; omega
  have hfwd := lay_ledge_fwd c G F A u ci hx hYn
  have hbwd := lay_ledge_bwd c G F A u ci hx hYn
  have hrY : (rdE 7 (V 4)).val σ2 = ar c.n σ2.mem 7 Y := by
    rw [val_rdE hst2.2 7 _ Y.val (by simp [g4]), arr_eq_ar]
  have hrx : ∀ σ' : State, σ'.loc 2 = x.val → σ'.mem 0 = c.n →
      (rdE 7 (V 2)).val σ' = ar c.n σ'.mem 7 x := by
    intro σ' e2 e0
    rw [val_rdE e0 7 _ x.val (by simp [e2]), arr_eq_ar]
  refine Ends.seq' 160 160 (Ends.mono' (lay_ite3 (T := 80) ⟨Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ⟨Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
    ⟨Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)) (by omega)
  · -- case A: x gets its flag
    intro c1 c2 c3
    simp only [Cond.Holds, val_V, val_C, g1, g5, e6, Expr.val, Op.eval] at c1 c2 c3
    rw [hrY, hfo2 Y] at c3
    have hsY : surv G c.kk F ci A u Y := by
      by_contra hn
      rw [if_neg (fun h => hn ((lay_flagP_top c G F A u ci m0 (by push_cast at c2; omega)).mp h))] at c3
      norm_num at c3
    have hA : layv G c.kk F ci A u x + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u x Y ∧ surv G c.kk F ci A u Y := by
      refine ⟨by omega, hfwd.mpr ⟨by omega, by omega⟩, hsY⟩
    refine lay_store (i := x.val) (by norm_num) hPB2 hst2.2 (by simp [g2]) (by push_cast; omega) rfl
      (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
    intro σ3 hl3 hm3 hPB3 h03
    -- the second test fails
    refine Ends.mono' (lay_ite_skip (T := 120) ⟨Expr.safe hPB3 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))),
      Expr.safe hPB3 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ (fun c1' => ?_) (fun _ => ?_)) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)
    · exfalso
      simp only [Cond.Holds, val_V, val_C, hl3, g1, e6, Expr.val, Op.eval] at c1'
      omega
    · simp only [val_C, Nat.cast_one] at hm3
      refine fin σ3 hl3 (by rw [hm3]; exact hst2.store (by norm_num) (by have := c.B_ge; omega))
        (by rw [hm3]; exact Same.store (by simp) (by norm_num) _ _) ?_
      rw [hm3]
      exact lay_FO_stepA c G F A u ci m0 x.isLt hYv hx i hfo2 hA
  · intro hnA
    have hnA' : ¬ (layv G c.kk F ci A u x + i + 1 = sC c.kk ∧
        ledge G c.kk F ci A u x Y ∧ surv G c.kk F ci A u Y) := by
      rintro ⟨a1, a2, a3⟩
      apply hnA
      have a4 := hfwd.mp a2
      simp only [Cond.Holds, val_V, val_C, g1, g5, e6, Expr.val, Op.eval]
      refine ⟨by push_cast; omega, by push_cast; omega, ?_⟩
      rw [hrY, hfo2 Y, if_pos ((lay_flagP_top c G F A u ci m0 (by omega)).mpr a3)]; rfl
    refine Ends.mono' (lay_ite3 (T := 80) ⟨Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ⟨Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
      ⟨Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)
    · intro c1 c2 c3
      simp only [Cond.Holds, val_V, val_C, g1, g5, e6, Expr.val, Op.eval] at c1 c2 c3
      rw [hrx σ2 g2 hst2.2, hfo2 x] at c3
      have hsx : surv G c.kk F ci A u x := by
        by_contra hn
        rw [if_neg (fun h => hn ((lay_flagP_top c G F A u ci m0 (by push_cast at c2; omega)).mp h))] at c3
        norm_num at c3
      have hB : layv G c.kk F ci A u Y + i + 1 = sC c.kk ∧
          ledge G c.kk F ci A u Y x ∧ surv G c.kk F ci A u x := by
        refine ⟨by omega, hbwd.mpr ⟨by omega, by omega⟩, hsx⟩
      refine lay_store (i := Y.val) (by norm_num) hPB2 hst2.2 (by simp [g4])
        (by have := Y.isLt; push_cast; omega) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by simp) (by simp; omega)
        (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
      intro σ3 hl3 hm3 hPB3 h03
      simp only [val_C, Nat.cast_one] at hm3
      refine fin σ3 hl3 (by rw [hm3]; exact hst2.store (by norm_num) (by have := c.B_ge; omega))
        (by rw [hm3]; exact Same.store (by simp) (by norm_num) _ _) ?_
      rw [hm3]
      exact lay_FO_stepB c G F A u ci m0 x.isLt hYv hx i hfo2 hB
    · intro hnB
      have hnB' : ¬ (layv G c.kk F ci A u Y + i + 1 = sC c.kk ∧
          ledge G c.kk F ci A u Y x ∧ surv G c.kk F ci A u x) := by
        rintro ⟨a1, a2, a3⟩
        apply hnB
        have a4 := hbwd.mp a2
        simp only [Cond.Holds, val_V, val_C, g1, g5, e6, Expr.val, Op.eval]
        refine ⟨by push_cast; omega, by push_cast; omega, ?_⟩
        rw [hrx σ2 g2 hst2.2, hfo2 x, if_pos ((lay_flagP_top c G F A u ci m0 (by omega)).mpr a3)]; rfl
      exact fin σ2 rfl hst2 (Same.refl _ _ _) (lay_FO_stepN c G F A u ci m0 x.isLt hYv hx i hfo2 hnA' hnB')

noncomputable def lay_g (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n)
    (j : ℕ) : ℕ :=
  if h : j < c.n then
    (if (⟨j, h⟩ : Fin c.n) ∈ ball G A u (c.kk - 1) then (neighbors G A ⟨j, h⟩).card else 0)
  else 0

theorem lay_sum_g (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n) :
    ∑ j ∈ Finset.Ico 0 c.n, lay_g c G A u j = Xr G c.kk A u := by
  rw [← Finset.range_eq_Ico, Finset.sum_range]
  simp only [lay_g, Fin.is_lt, dif_pos, Fin.eta]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

theorem lay_card_le (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (x : Fin c.n) :
    (neighbors G A x).card ≤ c.n := by
  calc (neighbors G A x).card ≤ (Finset.univ : Finset (Fin c.n)).card :=
        Finset.card_le_card (Finset.subset_univ _)
    _ = c.n := by simp

/-- Middle invariant of prune (pass `i`, before vertex `j`). -/
def lay_PJ (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
    (ci : ℕ) (m0 : ℕ → ℤ) (i j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = i ∧ σ.loc 2 = j ∧ (∀ z, 0 ≤ σ.loc z ∧ σ.loc z ≤ c.B) ∧ Std c σ.mem ∧
    Same c.n [7] m0 σ.mem ∧ lay_FO c G F A u ci m0 i j 0 σ.mem

theorem lay_prune_mid (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (m0 : ℕ → ℤ) (hpre : lay_PPre c G F A u ci m0) {d : ℕ}
    (i : ℕ) (hi : i < sC c.kk - 1) (j : ℕ) (hj : j < c.n) (σ : State)
    (hI : lay_PJ c G F A u ci m0 i j σ) :
    Ends c.lim (prog c.kk) d (lay_pMid c.kk) σ (300 + 500 * lay_g c G A u j) (fun σ'' => σ''.loc 2 = j ∧
      lay_PJ c G F A u ci m0 i (j + 1) { σ'' with loc := Function.update σ''.loc 2 ((j : ℤ) + 1) }) := by
  have hpre' := hpre
  obtain ⟨⟨hinp, hadj, huA, hbfs, hfam, hFs, _⟩, hci, hpre67⟩ := hpre
  obtain ⟨h1, h2, hl, hst, hs, hfo⟩ := hI
  have hk := c.hk
  have hnB := c.n_le
  have hB0 := c.B_nonneg
  have hPB : PB c.B σ := ⟨hl, hst.1⟩
  set x : Fin c.n := ⟨j, hj⟩ with hxdef
  have hv7 : (rdE 4 (V 2)).val σ = ar c.n m0 4 x := by
    rw [val_rdE hst.2 4 _ j (by simp [h2]), arr_eq_ar]
    exact hs.2 4 (by norm_num) (by simp) _
  have hm0 := (hst.1 (cell c.n 4 j)).1
  have hmB := (hst.1 (cell c.n 4 j)).2
  unfold lay_pMid
  refine Ends.seq' 20 (280 + 500 * lay_g c G A u j) (lay_set hPB rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
    (by rw [hv7]; show 0 ≤ m0 (cell c.n 4 j); rw [← hs.2 4 (by norm_num) (by simp) j]; exact hm0)
    (by rw [hv7]; show m0 (cell c.n 4 j) ≤ c.B; rw [← hs.2 4 (by norm_num) (by simp) j]; exact hmB)
    (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  intro σ1 hm1 e7 eo1 hPB1
  rw [hv7] at e7
  have g1 : σ1.loc 1 = i := by rw [eo1 1 (by norm_num), h1]
  have g2 : σ1.loc 2 = j := by rw [eo1 2 (by norm_num), h2]
  have hst1 : Std c σ1.mem := hm1 ▸ hst
  have hs1 : Same c.n [7] m0 σ1.mem := hm1 ▸ hs
  have hfo1 : lay_FO c G F A u ci m0 i j 0 σ1.mem := hm1 ▸ hfo
  have hinner := lay_mark_inner G A u m0 c.kk hbfs (by omega) x
  by_cases hxb : x ∈ ball G A u (c.kk - 1)
  · have hxA : x ∈ A := lay_ball_sub G A u _ hxb
    have hgj : lay_g c G A u j = (ar c.n m0 2 x).toNat := by
      rw [lay_len G A m0 hadj hxA]; simp only [lay_g, dif_pos hj]; rw [if_pos hxb]
    rw [hgj]
    have hlen0 := ((hadj x).2 hxA).1
    have hlenle : (ar c.n m0 2 x).toNat ≤ c.n := by
      rw [lay_len G A m0 hadj hxA]; exact lay_card_le c G A x
    refine Ends.mono' (lay_ite2 (T := 40 + 430 * (ar c.n m0 2 x).toNat)
      ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
      ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_)
      (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)
    · intro _ _
      have hv5 : (rdE 6 (V 2)).val σ1 = (layv G c.kk F ci A u x : ℤ) := by
        rw [val_rdE hst1.2 6 _ j (by simp [g2]), arr_eq_ar]
        exact (hs1.2 6 (by norm_num) (by simp) _).trans (hpre67 x).1
      have hlvx := lay_layv_le G c.kk F ci A u hFs x
      have hsB := lay_sC_le c
      refine Ends.seq' 20 (20 + 430 * (ar c.n m0 2 x).toNat) (lay_set hPB1 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
        (by rw [hv5]; positivity) (by rw [hv5]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
      intro σ2 hm2 e5 eo2 hPB2
      rw [hv5] at e5
      have g1' : σ2.loc 1 = i := by rw [eo2 1 (by norm_num), g1]
      have g2' : σ2.loc 2 = j := by rw [eo2 2 (by norm_num), g2]
      refine Ends.forL' 0 (ar c.n m0 2 x).toNat (Nat.zero_le _) (lay_PK c G F A u ci m0 i x)
        (fun _ => 400) (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨by simp [Function.update_of_ne, g1'], by simp [Function.update_of_ne, g2', hxdef], by simp,
          by simp [Function.update_of_ne, e5], locs_update hPB2.1 3 le_rfl hB0, hm2 ▸ hst1,
          hm2 ▸ hs1, hm2 ▸ hfo1⟩
      · intro jj σ' _ _ hK
        obtain ⟨k1, k2, k3, k5, kl, kst, ks, _⟩ := hK
        refine ⟨k3, Expr.safe ⟨kl, kst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), ?_⟩
        rw [val_rdE kst.2 2 _ j (by simp [k2, hxdef]), arr_eq_ar, Int.toNat_of_nonneg hlen0]
        exact ks.2 2 (by norm_num) (by simp) _
      · intro jj σ' _ hjj _; exact c.small_word (by push_cast; omega)
      · intro jj σ' _ hjj hK
        exact lay_prune_inner c G F A u ci m0 hpre' i hi x hxb jj hjj σ' hK
      · intro σ' hK
        obtain ⟨k1, k2, k3, k5, kl, kst, ks, kfo⟩ := hK
        refine ⟨k2, by simp [Function.update_of_ne, k1], by simp,
          locs_update kl 2 (by positivity) (by push_cast; omega), kst, ks, ?_⟩
        refine lay_FO_congr c G F A u ci m0 (fun a b hab => ?_) kfo
        have hn := lay_ledge_nbr c G F A u ci hab
        rw [lay_scn_done c G A u m0 hadj hj hxb a b hn.1, lay_scn_done c G A u m0 hadj hj hxb b a hn.2]
      · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
        (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)
    · intro hn
      exfalso; apply hn
      simp only [Cond.Holds, val_C, val_V, Expr.val, Op.eval, e7]
      push_cast
      exact hinner.mpr hxb
  · have hgj : lay_g c G A u j = 0 := by simp only [lay_g, dif_pos hj]; rw [if_neg hxb]
    rw [hgj]
    refine Ends.mono' (lay_ite2 (T := 0)
      ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
      ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_)
      (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)
    · intro c1 c2
      exfalso; apply hxb; apply hinner.mp
      simp only [Cond.Holds, val_C, val_V, Expr.val, Op.eval, e7] at c1 c2
      push_cast at c1 c2
      exact ⟨c1, c2⟩
    · intro _
      refine ⟨g2, by simp [Function.update_of_ne, g1], by simp,
        locs_update hPB1.1 2 (by positivity) (by push_cast; omega), hst1, hs1, ?_⟩
      refine lay_FO_congr c G F A u ci m0 (fun a b hab => ?_) hfo1
      rw [lay_scn_skip c G A u m0 hj hxb a b, lay_scn_skip c G A u m0 hj hxb b a]

/-- Outer invariant of prune (before pass `i`). -/
def lay_PI (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
    (ci : ℕ) (m0 : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ.loc 1 = i ∧ (∀ z, 0 ≤ σ.loc z ∧ σ.loc z ≤ c.B) ∧ Std c σ.mem ∧ Same c.n [7] m0 σ.mem ∧
    ∀ y : Fin c.n, ar c.n σ.mem 7 y =
      if surv G c.kk F ci A u y ∧ sC c.kk ≤ layv G c.kk F ci A u y + i then 1 else 0

theorem lay_ite_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    (if p then (1 : ℤ) else 0) = if q then 1 else 0 := if_congr h rfl rfl

theorem lay_prune_cost (s X n : ℕ) :
    1 + 1 + (s - 1) * (1 + 3 + (400 * n + 500 * X + 100 + 4)) + (1 + 3) ≤ K * (s + 1) * (n + 1 + X) := by
  have h1 : 400 * n + 500 * X + 108 + 6 ≤ 10000 * (n + 1 + X) := by omega
  have h2 : (s - 1) * (400 * n + 500 * X + 108) + 6 ≤ (s + 1) * (400 * n + 500 * X + 108 + 6) := by
    have : (s - 1) * (400 * n + 500 * X + 108) ≤ s * (400 * n + 500 * X + 108) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    nlinarith
  have h3 : (s + 1) * (400 * n + 500 * X + 108 + 6) ≤ (s + 1) * (10000 * (n + 1 + X)) :=
    Nat.mul_le_mul_left _ h1
  have h4 : K * (s + 1) * (n + 1 + X) = (s + 1) * (10000 * (n + 1 + X)) := by unfold K; ring
  rw [h4]
  have : (s - 1) * (1 + 3 + (400 * n + 500 * X + 100 + 4)) = (s - 1) * (400 * n + 500 * X + 108) := by
    ring_nf
  omega

theorem prune_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) : S_prune c G F A u ci := by
  intro _ d m _ hstd hpre
  have hpre' : lay_PPre c G F A u ci m := hpre
  obtain ⟨⟨hinp, hadj, huA, hbfs, hfam, hFs, _⟩, hci, hpre67⟩ := hpre
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hs3 := lay_s_ge c.kk c.hk
  have hsB := lay_sC_le c
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [frame_zero, hB0], hstd.1⟩
  rw [lay_pruneB_eq]
  refine Ends.forL' 0 (sC c.kk - 1) (Nat.zero_le _) (lay_PI c G F A u ci m)
    (fun _ => 400 * c.n + 500 * Xr G c.kk A u + 100)
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, locs_update hPB0.1 1 le_rfl hB0, hstd, Same.refl _ _ _, fun y => ?_⟩
    show ar c.n m 7 y = _
    rw [(hpre67 y).2]
    refine lay_ite_iff ⟨fun h => ⟨⟨0, h⟩, by omega⟩, fun ⟨h1, h2⟩ => ?_⟩
    have := lay_layv_le G c.kk F ci A u hFs y
    omega
  · intro i σ' _ _ hI
    exact ⟨hI.1, Expr.safe ⟨hI.2.1, hI.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [C]⟩
  · intro i σ' _ hi _; exact c.small_word (by push_cast; omega)
  · intro i σ' _ hi hI
    obtain ⟨h1, hl, hst, hs, hfl⟩ := hI
    have hPB : PB c.B σ' := ⟨hl, hst.1⟩
    refine Ends.forL' 0 c.n (Nat.zero_le _) (lay_PJ c G F A u ci m i)
      (fun j => 300 + 500 * lay_g c G A u j)
      (Expr.safe hPB c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨by simp [Function.update_of_ne, h1], by simp, locs_update hl 2 le_rfl hB0, hst, hs,
        fun y => ?_⟩
      show ar c.n σ'.mem 7 y = _
      rw [hfl y]
      exact lay_ite_iff (lay_flagP_init c G F A u ci m i y).symm
    · intro j σ'' _ _ hJ
      exact ⟨hJ.2.1, Expr.safe ⟨hJ.2.2.1, hJ.2.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))),
        by simp [nE, hJ.2.2.2.1.2]⟩
    · intro j σ'' _ hj _; exact c.small_word (by push_cast; omega)
    · intro j σ'' _ hj hJ
      exact lay_prune_mid c G F A u ci m hpre' i hi j hj σ'' hJ
    · intro σ'' hJ
      obtain ⟨k1, k2, kl, kst, ks, kfo⟩ := hJ
      refine ⟨k1, by simp, locs_update kl 1 (by positivity) (by push_cast; omega), kst, ks, fun y => ?_⟩
      show ar c.n σ''.mem 7 y = _
      rw [kfo y]
      refine lay_ite_iff ?_
      rw [lay_flagP_fin]
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩
    · rw [Finset.sum_congr rfl (g := fun j => 309 + 500 * lay_g c G A u j)
        (fun j _ => by simp only [nE, C, Expr.cost]; ring)]
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, lay_sum_g]
      simp only [Nat.card_Ico, smul_eq_mul, nE, C, Expr.cost]
      omega
  · intro σ' hI
    obtain ⟨_, hl, hst, hs, hfl⟩ := hI
    refine ⟨hst, (hl 0).1, (hl 0).2, hs, fun y => ?_⟩
    rw [hfl y]
    refine lay_ite_iff ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := lay_surv_pos G c.kk F ci A u (by omega) h
    omega
  · have := lay_prune_cost (sC c.kk) (Xr G c.kk A u) c.n
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, Expr.cost, Nat.sub_zero]
    omega

/-! ## buildOut: out-list bookkeeping -/

theorem lay_mul_add_inj {n a b i j : ℕ} (hi : i < n) (hj : j < n) (h : a * n + i = b * n + j) :
    a = b ∧ i = j := by
  have hab : a = b := by
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exfalso
      have : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right n hlt
      nlinarith
    · exact heq
    · exfalso
      have : (b + 1) * n ≤ a * n := Nat.mul_le_mul_right n hgt
      nlinarith
  subst hab
  exact ⟨rfl, by omega⟩

/-- Out-lists of memory `m` represent the relation `R`. -/
def lay_OL (n : ℕ) (m : ℕ → ℤ) (R : Fin n → Fin n → Prop) : Prop :=
  ∀ x : Fin n, ∃ l : List (Fin n), outList n m x = l.map (fun y => (y.val : ℤ)) ∧ 0 ≤ ar n m 9 x ∧
    l.Nodup ∧ ∀ y, y ∈ l ↔ R x y

theorem lay_OL_congr {n : ℕ} {m : ℕ → ℤ} {R R' : Fin n → Fin n → Prop} (h : ∀ a b, R a b ↔ R' a b)
    (hO : lay_OL n m R) : lay_OL n m R' := by
  intro x
  obtain ⟨l, h1, h2, h3, h4⟩ := hO x
  exact ⟨l, h1, h2, h3, fun y => (h4 y).trans (h x y)⟩

theorem lay_OL_len {n : ℕ} {m : ℕ → ℤ} {R : Fin n → Fin n → Prop} (hO : lay_OL n m R) {x y : Fin n}
    (hn : ¬ R x y) : (ar n m 9 x).toNat < n := by
  obtain ⟨l, h1, h2, h3, h4⟩ := hO x
  have hlen : l.length = (ar n m 9 x).toNat := by
    have := congrArg List.length h1
    simp [outList] at this; omega
  have hnd : (y :: l).Nodup := List.nodup_cons.mpr ⟨fun h => hn ((h4 y).mp h), h3⟩
  have := hnd.length_le_card
  simp at this
  omega

theorem lay_OL_append {n : ℕ} {m : ℕ → ℤ} {R : Fin n → Fin n → Prop} (hO : lay_OL n m R) {x y : Fin n}
    (hn : ¬ R x y) :
    lay_OL n (Function.update (Function.update m (cell n 8 (x.val * n + (ar n m 9 x).toNat)) y.val)
      (cell n 9 x.val) ((ar n m 9 x) + 1)) (fun a b => R a b ∨ (a = x ∧ b = y)) := by
  have ht := lay_OL_len hO hn
  set t := (ar n m 9 x).toNat with htdef
  set m' := Function.update (Function.update m (cell n 8 (x.val * n + t)) y.val)
      (cell n 9 x.val) ((ar n m 9 x) + 1) with hm'
  have h8 : ∀ k, ar n m' 8 k = if k = x.val * n + t then (y.val : ℤ) else ar n m 8 k := by
    intro k
    rw [hm', ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num))]
    split_ifs with hk
    · rw [hk, ar_update_same]
    · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hk)]
  have h9 : ∀ k, ar n m' 9 k = if k = x.val then ar n m 9 x + 1 else ar n m 9 k := by
    intro k
    rw [hm']
    split_ifs with hk
    · rw [hk, ar_update_same]
    · rw [ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inr hk),
        ar_update_ne (by norm_num) (by norm_num) _ _ (Or.inl (by norm_num))]
  intro x'
  obtain ⟨l, h1, h2, h3, h4⟩ := hO x'
  by_cases hx : x' = x
  · subst hx
    refine ⟨l ++ [y], ?_, by rw [h9]; simp; omega, ?_, fun z => ?_⟩
    · have hlen : l.length = t := by
        have := congrArg List.length h1
        simp [outList] at this; omega
      have e9 : (ar n m' 9 x').toNat = t + 1 := by rw [h9]; simp; omega
      unfold outList
      rw [e9, List.range_succ, List.map_append, List.map_append]
      congr 1
      · unfold outList at h1
        rw [← htdef] at h1
        rw [← h1]
        apply List.map_congr_left
        intro i hi
        rw [h8, if_neg]
        have := List.mem_range.mp hi
        omega
      · simp [h8]
    · exact List.nodup_append.mpr ⟨h3, List.nodup_singleton _, by
        intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; intro he; subst he
        exact hn ((h4 a).mp ha)⟩
    · simp only [List.mem_append, List.mem_singleton, h4]
      tauto
  · have hxv : x'.val ≠ x.val := fun h => hx (Fin.ext h)
    have hlen : l.length = (ar n m 9 x').toNat := by
      have := congrArg List.length h1
      simp [outList] at this; omega
    have hl' : l.length ≤ n := by
      have := h3.length_le_card; simpa using this
    refine ⟨l, ?_, by rw [h9, if_neg hxv]; exact h2, h3, fun z => ?_⟩
    · rw [← h1]
      unfold outList
      rw [h9, if_neg hxv]
      apply List.map_congr_left
      intro i hi
      have hi' := List.mem_range.mp hi
      rw [h8, if_neg]
      intro he
      exact hxv (lay_mul_add_inj (by omega) ht he).1
    · rw [h4]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨h, _⟩)
        · exact h
        · exact absurd h hx

section lay_bo_math
variable (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
  (ci : ℕ) (m0 : ℕ → ℤ)

/-- The pair `(a, b)` was handled by its responsible scanner before position `(j, jj)`. -/
def lay_resp (j jj : ℕ) (a b : Fin c.n) : Prop :=
  if a ∈ ball G A u (c.kk - 1) then lay_scn c G A u m0 j jj a b else lay_scn c G A u m0 j jj b a

def lay_memb (j jj : ℕ) (a b : Fin c.n) : Prop :=
  surv G c.kk F ci A u a ∧ ledge G c.kk F ci A u a b ∧ surv G c.kk F ci A u b ∧
    lay_resp c G A u m0 j jj a b

theorem lay_memb_congr {j jj j' jj' : ℕ}
    (h : ∀ a b, surv G c.kk F ci A u a → ledge G c.kk F ci A u a b → surv G c.kk F ci A u b →
      (lay_resp c G A u m0 j jj a b ↔ lay_resp c G A u m0 j' jj' a b)) (a b : Fin c.n) :
    lay_memb c G F A u ci m0 j jj a b ↔ lay_memb c G F A u ci m0 j' jj' a b := by
  unfold lay_memb
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, (h a b h1 h2 h3).mp h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, (h a b h1 h2 h3).mpr h4⟩

theorem lay_OL_init (hm : ∀ v < c.n, ar c.n m0 9 v = 0) (m : ℕ → ℤ) (h9 : ∀ v < c.n, ar c.n m 9 v = 0) :
    lay_OL c.n m (lay_memb c G F A u ci m0 0 0) := by
  intro x
  refine ⟨[], by simp [outList, h9 x.val x.isLt], by rw [h9 x.val x.isLt], List.nodup_nil, fun y => ?_⟩
  simp only [List.not_mem_nil, false_iff]
  rintro ⟨_, _, _, h⟩
  unfold lay_resp lay_scn at h
  split_ifs at h with hh
  · rcases h with ⟨_, h | ⟨_, i, hi, _⟩⟩ <;> omega
  · rcases h with ⟨_, h | ⟨_, i, hi, _⟩⟩ <;> omega

theorem lay_memb_fin (a b : Fin c.n) :
    lay_memb c G F A u ci m0 c.n 0 a b ↔
      surv G c.kk F ci A u a ∧ ledge G c.kk F ci A u a b ∧ surv G c.kk F ci A u b := by
  unfold lay_memb lay_resp lay_scn
  constructor
  · rintro ⟨h1, h2, h3, _⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, h3, ?_⟩
    split_ifs with hh
    · exact ⟨hh, Or.inl a.isLt⟩
    · exact ⟨h2.2.2.1.resolve_left hh, Or.inl b.isLt⟩

theorem lay_memb_skip {j : ℕ} (hj : j < c.n) (hx : (⟨j, hj⟩ : Fin c.n) ∉ ball G A u (c.kk - 1))
    (a b : Fin c.n) :
    lay_memb c G F A u ci m0 j 0 a b ↔ lay_memb c G F A u ci m0 (j + 1) 0 a b := by
  refine lay_memb_congr c G F A u ci m0 (fun a b _ _ _ => ?_) a b
  unfold lay_resp
  split_ifs
  · exact lay_scn_skip c G A u m0 hj hx a b
  · exact lay_scn_skip c G A u m0 hj hx b a

theorem lay_scn_ne {j : ℕ} (hj : j < c.n) {a : Fin c.n} (ha : a ≠ ⟨j, hj⟩) (b : Fin c.n) :
    lay_scn c G A u m0 j 0 a b ↔ lay_scn c G A u m0 (j + 1) 0 a b := by
  unfold lay_scn
  constructor
  · rintro ⟨h1, h | ⟨_, i', hi', _⟩⟩
    · exact ⟨h1, Or.inl (by omega)⟩
    · omega
  · rintro ⟨h1, h | ⟨_, i', hi', _⟩⟩
    · refine ⟨h1, Or.inl ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
      · exact h
      · exact absurd (Fin.ext h) ha
    · omega

theorem lay_memb_nsurv {j : ℕ} (hj : j < c.n) (hx : ¬ surv G c.kk F ci A u ⟨j, hj⟩) (a b : Fin c.n) :
    lay_memb c G F A u ci m0 j 0 a b ↔ lay_memb c G F A u ci m0 (j + 1) 0 a b := by
  refine lay_memb_congr c G F A u ci m0 (fun a b ha _ hb => ?_) a b
  have ha' : a ≠ ⟨j, hj⟩ := fun e => hx (e ▸ ha)
  have hb' : b ≠ ⟨j, hj⟩ := fun e => hx (e ▸ hb)
  unfold lay_resp
  split_ifs
  · exact lay_scn_ne c G A u m0 hj ha' b
  · exact lay_scn_ne c G A u m0 hj hb' a

theorem lay_memb_done (hadj : AdjOK G m0 A) {j : ℕ} (hj : j < c.n)
    (hx : (⟨j, hj⟩ : Fin c.n) ∈ ball G A u (c.kk - 1)) (a b : Fin c.n) :
    lay_memb c G F A u ci m0 j (ar c.n m0 2 j).toNat a b ↔ lay_memb c G F A u ci m0 (j + 1) 0 a b := by
  refine lay_memb_congr c G F A u ci m0 (fun a b _ hab _ => ?_) a b
  have hn := lay_ledge_nbr c G F A u ci hab
  unfold lay_resp
  split_ifs
  · exact lay_scn_done c G A u m0 hadj hj hx a b hn.1
  · exact lay_scn_done c G A u m0 hadj hj hx b a hn.2

theorem lay_memb_step (hadj : AdjOK G m0 A) {j jj : ℕ} (hj : j < c.n) {Y : Fin c.n}
    (hjj : jj < (ar c.n m0 2 j).toNat)
    (hY : ar c.n m0 0 (j * c.n + jj) = Y.val) (hYn : Y ∈ neighbors G A ⟨j, hj⟩)
    (hx : (⟨j, hj⟩ : Fin c.n) ∈ ball G A u (c.kk - 1)) (hsx : surv G c.kk F ci A u ⟨j, hj⟩)
    (hs1 : 1 ≤ sC c.kk) (a b : Fin c.n) :
    lay_memb c G F A u ci m0 j (jj + 1) a b ↔ lay_memb c G F A u ci m0 j jj a b ∨
      (a = ⟨j, hj⟩ ∧ b = Y ∧ surv G c.kk F ci A u Y ∧
        layv G c.kk F ci A u Y = layv G c.kk F ci A u ⟨j, hj⟩ + 1) ∨
      (a = Y ∧ b = ⟨j, hj⟩ ∧ Y ∉ ball G A u (c.kk - 1) ∧ surv G c.kk F ci A u Y ∧
        layv G c.kk F ci A u ⟨j, hj⟩ = layv G c.kk F ci A u Y + 1) := by
  have hst := lay_scn_step c G A u m0 hj hY hx
  have hfwd := lay_ledge_fwd c G F A u ci hx hYn
  have hbwd := lay_ledge_bwd c G F A u ci hx hYn
  have hpx := lay_surv_pos G c.kk F ci A u hs1 hsx
  unfold lay_memb lay_resp
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    split_ifs at h4 with ha
    · rcases (hst a b).mp h4 with h4 | ⟨rfl, rfl⟩
      · exact Or.inl ⟨h1, h2, h3, by rw [if_pos ha]; exact h4⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, h3, (hfwd.mp h2).2⟩)
    · rcases (hst b a).mp h4 with h4 | ⟨rfl, rfl⟩
      · exact Or.inl ⟨h1, h2, h3, by rw [if_neg ha]; exact h4⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl, ha, h1, (hbwd.mp h2).2⟩)
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨rfl, rfl, h3, h5⟩ | ⟨rfl, rfl, h3, h5, h6⟩)
    · refine ⟨h1, h2, h3, ?_⟩
      split_ifs at h4 ⊢ with ha
      · exact (hst a b).mpr (Or.inl h4)
      · exact (hst b a).mpr (Or.inl h4)
    · refine ⟨hsx, hfwd.mpr ⟨hpx, h5⟩, h3, ?_⟩
      rw [if_pos hx]; exact (hst _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    · refine ⟨h5, hbwd.mpr ⟨lay_surv_pos G c.kk F ci A u hs1 h5, h6⟩, hsx, ?_⟩
      rw [if_neg h3]; exact (hst _ _).mpr (Or.inr ⟨rfl, rfl⟩)

end lay_bo_math

/-! ## buildOut: the program -/

theorem lay_append_run (c : Ctx) {d : ℕ} (p q : ℕ) (hp : p ≠ 6) (hq : q ≠ 6) (σ : State)
    (P Qv : Fin c.n) (hPv : σ.loc p = P.val) (hQv : σ.loc q = Qv.val)
    (hl : ∀ z, 0 ≤ σ.loc z ∧ σ.loc z ≤ c.B) (hst : Std c σ.mem)
    {R : Fin c.n → Fin c.n → Prop} (hO : lay_OL c.n σ.mem R) (hn : ¬ R P Qv) :
    Ends c.lim (prog c.kk) d
      (.set 6 (rdE 9 (V p)) ;; wr 8 (V p *' nE +' V 6) (V q) ;; wr 9 (V p) (V 6 +' C 1)) σ 100
      (fun σ' => (∀ z, z ≠ 6 → σ'.loc z = σ.loc z) ∧ (∀ z, 0 ≤ σ'.loc z ∧ σ'.loc z ≤ c.B) ∧
        Std c σ'.mem ∧ Same c.n [8, 9] σ.mem σ'.mem ∧
        lay_OL c.n σ'.mem (fun a b => R a b ∨ (a = P ∧ b = Qv))) := by
  have hPB : PB c.B σ := ⟨hl, hst.1⟩
  have ht := lay_OL_len hO hn
  obtain ⟨_, _, h9pos, _, _⟩ := hO P
  have hnB := c.n_le
  have hnn := c.nn_le
  set t := (ar c.n σ.mem 9 P).toNat with htdef
  have h9t : ar c.n σ.mem 9 P = (t : ℤ) := by rw [htdef, Int.toNat_of_nonneg h9pos]
  have hv6 : (rdE 9 (V p)).val σ = (t : ℤ) := by
    rw [val_rdE hst.2 9 _ P.val (by simp [hPv]), arr_eq_ar, h9t]
  refine Ends.seq' 20 80 (lay_set hPB rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by rw [hv6]; positivity)
    (by rw [hv6]; push_cast; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  intro σ1 hm1 e6 eo1 hPB1
  rw [hv6] at e6
  have g0 : σ1.mem 0 = c.n := hm1 ▸ hst.2
  have gp : σ1.loc p = P.val := by rw [eo1 p hp, hPv]
  have gq : σ1.loc q = Qv.val := by rw [eo1 q hq, hQv]
  have hidx := lay_nn_lt P.isLt ht
  refine Ends.seq' 40 40 (lay_store (i := P.val * c.n + t) (by norm_num) hPB1 g0
    (by simp [V, gp, e6, g0]) (by push_cast; omega) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
    (by simp [gq]) (by simp [gq]; have := Qv.isLt; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  intro σ2 hl2 hm2 hPB2 g02
  refine lay_store (i := P.val) (by norm_num) hPB2 g02 (by simp [V, hl2, gp])
    (by have := P.isLt; push_cast; omega) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
    (by simp [hl2, e6]; positivity) (by simp [hl2, e6]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_
  intro σ3 hl3 hm3 hPB3 g03
  have hmem : σ3.mem = Function.update (Function.update σ.mem (cell c.n 8 (P.val * c.n + t)) Qv.val)
      (cell c.n 9 P.val) (ar c.n σ.mem 9 P + 1) := by
    rw [hm3, hm2, hm1]; simp [hl2, e6, gq, h9t]
  refine ⟨fun z hz => by rw [hl3, hl2, eo1 z hz], hPB3.1, ⟨hPB3.2, g03⟩, ?_, ?_⟩
  · rw [hmem]
    exact (Same.store (by simp) (by norm_num) _ _).trans (Same.store (by simp) (by norm_num) _ _)
  · rw [hmem]; exact lay_OL_append hO hn

def lay_bIn (kk : ℕ) : Stmt :=
  .set 3 (rdE 0 (V 1 *' nE +' V 2)) ;;
  .ite (rdE 7 (V 3) =' C 1)
    (.set 5 (rdE 6 (V 3)) ;;
     .ite (V 5 =' V 4 +' C 1)
       (.set 6 (rdE 9 (V 1)) ;; wr 8 (V 1 *' nE +' V 6) (V 3) ;; wr 9 (V 1) (V 6 +' C 1))
       .skip ;;
     .ite (V 4 =' V 5 +' C 1)
       (.ite (rdE 4 (V 3) =' C (kk + 1))
         (.set 6 (rdE 9 (V 3)) ;; wr 8 (V 3 *' nE +' V 6) (V 1) ;; wr 9 (V 3) (V 6 +' C 1))
         .skip)
       .skip)
    .skip

def lay_bMid (kk : ℕ) : Stmt :=
  .set 7 (rdE 4 (V 1)) ;;
  .ite (C 0 <' V 7)
    (.ite (V 7 <' C (kk + 1))
      (.ite (rdE 7 (V 1) =' C 1)
        (.set 4 (rdE 6 (V 1)) ;;
         forL 2 (C 0) (rdE 2 (V 1)) (lay_bIn kk))
        .skip)
      .skip)
    .skip

theorem lay_buildOutB_eq (kk : ℕ) : buildOutB kk = forL 1 (C 0) nE (lay_bMid kk) := rfl

def lay_BPre (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
    (ci : ℕ) (m0 : ℕ → ℤ) : Prop :=
  RoundPre c G F A u m0 ∧ ci < NFof c.kk c.n ∧ (∀ v < c.n, ar c.n m0 9 v = 0) ∧ ∀ y : Fin c.n,
    ar c.n m0 6 y = layv G c.kk F ci A u y ∧ ar c.n m0 7 y = if surv G c.kk F ci A u y then 1 else 0

def lay_BK (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
    (ci : ℕ) (m0 : ℕ → ℤ) (x : Fin c.n) (jj : ℕ) (σ : State) : Prop :=
  σ.loc 1 = x.val ∧ σ.loc 2 = jj ∧ σ.loc 4 = layv G c.kk F ci A u x ∧
    (∀ z, 0 ≤ σ.loc z ∧ σ.loc z ≤ c.B) ∧ Std c σ.mem ∧ Same c.n [8, 9] m0 σ.mem ∧
    lay_OL c.n σ.mem (lay_memb c G F A u ci m0 x.val jj)

theorem lay_scn_fresh (c : Ctx) (G : SimpleGraph (Fin c.n)) (A : Finset (Fin c.n)) (u : Fin c.n)
    (m0 : ℕ → ℤ) (hadj : AdjOK G m0 A) {x Y : Fin c.n} (hxA : x ∈ A) {jj : ℕ}
    (hjj : jj < (ar c.n m0 2 x).toNat) (hY : ar c.n m0 0 (x.val * c.n + jj) = Y.val) :
    ¬ lay_scn c G A u m0 x.val jj x Y := by
  rintro ⟨_, h | ⟨_, i, hi, he⟩⟩
  · omega
  · have := lay_adj_inj G A m0 hadj hxA (by omega) hjj (he.trans hY.symm)
    omega

theorem lay_bo_inner (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (m0 : ℕ → ℤ) (hpre : lay_BPre c G F A u ci m0) {d : ℕ}
    (x : Fin c.n) (hx : x ∈ ball G A u (c.kk - 1)) (hsx : surv G c.kk F ci A u x)
    (jj : ℕ) (hjj : jj < (ar c.n m0 2 x).toNat) (σ : State)
    (hI : lay_BK c G F A u ci m0 x jj σ) :
    Ends c.lim (prog c.kk) d (lay_bIn c.kk) σ 500 (fun σ'' => σ''.loc 2 = jj ∧
      lay_BK c G F A u ci m0 x (jj + 1) { σ'' with loc := Function.update σ''.loc 2 ((jj : ℤ) + 1) }) := by
  obtain ⟨⟨hinp, hadj, huA, hbfs, hfam, hFs, _⟩, hci, h90, hpre67⟩ := hpre
  obtain ⟨h1, h2, h4, hl, hst, hs, hO⟩ := hI
  have hs3 := lay_s_ge c.kk c.hk
  have hsB := lay_sC_le c
  have hnB := c.n_le
  have hB0 := c.B_nonneg
  have hk := c.hk
  have hxA : x ∈ A := lay_ball_sub G A u _ hx
  obtain ⟨Y, hYv, hYn⟩ := lay_adj_entry G A m0 hadj hxA hjj
  have hYk := (lay_ball_k1 c G A u hx hYn).2
  have hPB : PB c.B σ := ⟨hl, hst.1⟩
  have hstep := lay_memb_step c G F A u ci m0 hadj x.isLt hjj hYv hYn hx hsx (by omega)
  simp only [Fin.eta] at hstep
  have hfresh := lay_scn_fresh c G A u m0 hadj hxA hjj hYv
  have hv3 : (rdE 0 (V 1 *' nE +' V 2)).val σ = (Y.val : ℤ) := by
    rw [val_rdE hst.2 0 _ (x.val * c.n + jj) (by simp [V, h1, h2, hst.2]), arr_eq_ar]
    exact (hs.2 0 (by norm_num) (by simp) _).trans hYv
  have fin : ∀ σ3 : State, σ3.loc 1 = x.val → σ3.loc 2 = jj → σ3.loc 4 = layv G c.kk F ci A u x →
      (∀ z, 0 ≤ σ3.loc z ∧ σ3.loc z ≤ c.B) → Std c σ3.mem → Same c.n [8, 9] σ.mem σ3.mem →
      ∀ R : Fin c.n → Fin c.n → Prop, lay_OL c.n σ3.mem R →
      (∀ a b, R a b ↔ lay_memb c G F A u ci m0 x.val (jj + 1) a b) →
      σ3.loc 2 = jj ∧ lay_BK c G F A u ci m0 x (jj + 1)
        { σ3 with loc := Function.update σ3.loc 2 ((jj : ℤ) + 1) } := by
    intro σ3 e1 e2 e4 hl3 hst3 hs3' R hO3 hR
    have hlenle : (ar c.n m0 2 x).toNat ≤ c.n := by
      rw [lay_len G A m0 hadj hxA]; exact lay_card_le c G A x
    refine ⟨e2, by simp [Function.update_of_ne, e1], by simp, by simp [Function.update_of_ne, e4],
      locs_update hl3 2 (by positivity) (by push_cast; omega), hst3, hs.trans hs3',
      lay_OL_congr hR hO3⟩
  unfold lay_bIn
  refine Ends.seq' 30 470 (lay_set hPB rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by rw [hv3]; positivity)
    (by rw [hv3]; have := Y.isLt; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  intro σ1 hm1 e3 eo1 hPB1
  rw [hv3] at e3
  have g1 : σ1.loc 1 = x.val := by rw [eo1 1 (by norm_num), h1]
  have g2 : σ1.loc 2 = jj := by rw [eo1 2 (by norm_num), h2]
  have g4 : σ1.loc 4 = layv G c.kk F ci A u x := by rw [eo1 4 (by norm_num), h4]
  have hst1 : Std c σ1.mem := hm1 ▸ hst
  have hO1 : lay_OL c.n σ1.mem (lay_memb c G F A u ci m0 x.val jj) := hm1 ▸ hO
  have hrd : ∀ (σ' : State) (r : ℕ), r < 20 → r ≠ 8 → r ≠ 9 → σ'.mem 0 = c.n →
      Same c.n [8, 9] m0 σ'.mem → σ'.loc 3 = Y.val → (rdE r (V 3)).val σ' = ar c.n m0 r Y := by
    intro σ' r hr h8 h9 e0 hs' e3'
    rw [val_rdE e0 r _ Y.val (by simp [e3']), arr_eq_ar]
    exact hs'.2 r hr (by simp [h8, h9]) _
  refine Ends.ite' 440 ⟨Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB1 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
    ?_ ?_ (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
  · intro hc
    simp only [Cond.Holds] at hc
    rw [hrd σ1 7 (by norm_num) (by norm_num) (by norm_num) hst1.2 (hm1 ▸ hs) e3, (hpre67 Y).2] at hc
    have hsY : surv G c.kk F ci A u Y := by
      by_contra hn; rw [if_neg hn] at hc; simp [C] at hc
    have hlvY := lay_layv_le G c.kk F ci A u hFs Y
    have hv5 : (rdE 6 (V 3)).val σ1 = (layv G c.kk F ci A u Y : ℤ) := by
      rw [hrd σ1 6 (by norm_num) (by norm_num) (by norm_num) hst1.2 (hm1 ▸ hs) e3]
      exact (hpre67 Y).1
    refine Ends.seq' 20 420 (lay_set hPB1 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by rw [hv5]; positivity)
      (by rw [hv5]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
    intro σ2 hm2 e5 eo2 hPB2
    rw [hv5] at e5
    have k1 : σ2.loc 1 = x.val := by rw [eo2 1 (by norm_num), g1]
    have k2 : σ2.loc 2 = jj := by rw [eo2 2 (by norm_num), g2]
    have k3 : σ2.loc 3 = Y.val := by rw [eo2 3 (by norm_num), e3]
    have k4 : σ2.loc 4 = layv G c.kk F ci A u x := by rw [eo2 4 (by norm_num), g4]
    have hst2 : Std c σ2.mem := hm2 ▸ hst1
    have hO2 : lay_OL c.n σ2.mem (lay_memb c G F A u ci m0 x.val jj) := hm2 ▸ hO1
    have hsm2 : σ2.mem = σ.mem := by rw [hm2, hm1]
    by_cases hc1 : layv G c.kk F ci A u Y = layv G c.kk F ci A u x + 1
    · -- append Y to out[x]
      have hnm : ¬ lay_memb c G F A u ci m0 x.val jj x Y := by
        rintro ⟨_, _, _, h⟩
        unfold lay_resp at h; rw [if_pos hx] at h; exact hfresh h
      refine Ends.seq' 200 200 (Ends.mono' (Ends.ite' 140 ⟨trivial,
        Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ (fun _ => Ends.mono' (lay_append_run c 1 3 (by norm_num) (by norm_num)
          σ2 x Y k1 k3 hPB2.1 hst2 hO2 hnm) (by omega) (fun σ3 h3 => ?_)) (fun hn => ?_) le_rfl)
        (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)) (by omega)
      rotate_left
      · exfalso; apply hn; simp only [Cond.Holds, val_V, val_C, Expr.val, Op.eval, e5, k4]
        push_cast; omega
      obtain ⟨eo3, hl3, hst3, hs3', hO3⟩ := h3
      refine Ends.mono' (lay_ite_skip (T := 120) ⟨trivial,
        Expr.safe ⟨hl3, hst3.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ (fun hc2 => ?_) (fun _ => ?_)) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega))
        (fun _ h => h)
      · exfalso
        simp only [Cond.Holds, val_V, val_C, Expr.val, Op.eval, eo3 4 (by norm_num),
          eo3 5 (by norm_num), e5, k4] at hc2
        push_cast at hc2; omega
      · refine fin σ3 (by rw [eo3 1 (by norm_num), k1]) (by rw [eo3 2 (by norm_num), k2])
          (by rw [eo3 4 (by norm_num), k4]) hl3 hst3 (hsm2 ▸ hs3') _ hO3 (fun a b => ?_)
        rw [hstep]
        constructor
        · rintro (h | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, rfl, hsY, hc1⟩)
        · rintro (h | ⟨rfl, rfl, _⟩ | ⟨_, _, _, _, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨rfl, rfl⟩
          · omega
    · refine Ends.seq' 20 400 (Ends.mono' (lay_ite_skip (T := 0) ⟨trivial,
        Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ (fun hc => ?_) (fun _ => ?_)) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h))
        (by omega)
      · exfalso; apply hc1
        simp only [Cond.Holds, val_V, val_C, Expr.val, Op.eval, e5, k4] at hc
        push_cast at hc; omega
      have hmk : (rdE 4 (V 3)).val σ2 = ar c.n m0 4 Y :=
        hrd σ2 4 (by norm_num) (by norm_num) (by norm_num) hst2.2 (hsm2 ▸ hs) k3
      refine Ends.mono' (lay_ite2 (T := 120) ⟨trivial, Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩
        ⟨Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))⟩ ?_ ?_)
        (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)
      · intro hc2 hc3
        simp only [Cond.Holds, val_V, val_C, Expr.val, Op.eval, e5, k4] at hc2 hc3
        rw [hmk] at hc3
        have hYB : Y ∉ ball G A u (c.kk - 1) :=
          (lay_mark_last G A u m0 c.kk hbfs (by omega) hYk).mp (by push_cast at hc3; exact hc3)
        have hc2' : layv G c.kk F ci A u x = layv G c.kk F ci A u Y + 1 := by push_cast at hc2; omega
        have hnm : ¬ lay_memb c G F A u ci m0 x.val jj Y x := by
          rintro ⟨_, _, _, h⟩
          unfold lay_resp at h; rw [if_neg hYB] at h; exact hfresh h
        refine Ends.mono' (lay_append_run c 3 1 (by norm_num) (by norm_num) σ2 Y x k3 k1 hPB2.1 hst2
          hO2 hnm) (by omega) ?_
        rintro σ3 ⟨eo3, hl3, hst3, hs3', hO3⟩
        refine fin σ3 (by rw [eo3 1 (by norm_num), k1]) (by rw [eo3 2 (by norm_num), k2])
          (by rw [eo3 4 (by norm_num), k4]) hl3 hst3 (hsm2 ▸ hs3') _ hO3 (fun a b => ?_)
        rw [hstep]
        constructor
        · rintro (h | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨rfl, rfl, hYB, hsY, hc2'⟩)
        · rintro (h | ⟨_, _, _, h⟩ | ⟨rfl, rfl, _⟩)
          · exact Or.inl h
          · exact absurd h hc1
          · exact Or.inr ⟨rfl, rfl⟩
      · intro hn
        refine fin σ2 k1 k2 k4 hPB2.1 hst2 (hsm2 ▸ Same.refl _ _ _) _ hO2 (fun a b => ?_)
        rw [hstep]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | ⟨_, _, _, h⟩ | ⟨_, _, hYB, _, h⟩)
          · exact h
          · exact absurd h hc1
          · exfalso; apply hn
            simp only [Cond.Holds, val_V, val_C, Expr.val, Op.eval, e5, k4]
            rw [hmk]
            refine ⟨by push_cast; omega, ?_⟩
            push_cast
            exact (lay_mark_last G A u m0 c.kk hbfs (by omega) hYk).mpr hYB
  · intro hc
    have hsY : ¬ surv G c.kk F ci A u Y := by
      intro h; apply hc
      simp only [Cond.Holds]
      rw [hrd σ1 7 (by norm_num) (by norm_num) (by norm_num) hst1.2 (hm1 ▸ hs) e3, (hpre67 Y).2,
        if_pos h]; rfl
    refine Ends.skip' (fin σ1 g1 g2 g4 hPB1.1 hst1 (hm1 ▸ Same.refl _ _ _) _ hO1 (fun a b => ?_))
    rw [hstep]
    constructor
    · intro h; exact Or.inl h
    · rintro (h | ⟨_, _, h, _⟩ | ⟨_, _, _, h, _⟩)
      · exact h
      · exact absurd h hsY
      · exact absurd h hsY

def lay_BJ (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n)) (u : Fin c.n)
    (ci : ℕ) (m0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ (∀ z, 0 ≤ σ.loc z ∧ σ.loc z ≤ c.B) ∧ Std c σ.mem ∧ Same c.n [8, 9] m0 σ.mem ∧
    lay_OL c.n σ.mem (lay_memb c G F A u ci m0 j 0)

theorem lay_bo_mid (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) (m0 : ℕ → ℤ) (hpre : lay_BPre c G F A u ci m0) {d : ℕ}
    (j : ℕ) (hj : j < c.n) (σ : State) (hI : lay_BJ c G F A u ci m0 j σ) :
    Ends c.lim (prog c.kk) d (lay_bMid c.kk) σ (300 + 600 * lay_g c G A u j) (fun σ'' => σ''.loc 1 = j ∧
      lay_BJ c G F A u ci m0 (j + 1) { σ'' with loc := Function.update σ''.loc 1 ((j : ℤ) + 1) }) := by
  have hpre' := hpre
  obtain ⟨⟨hinp, hadj, huA, hbfs, hfam, hFs, _⟩, hci, h90, hpre67⟩ := hpre
  obtain ⟨h1, hl, hst, hs, hO⟩ := hI
  have hk := c.hk
  have hnB := c.n_le
  have hB0 := c.B_nonneg
  have hs3 := lay_s_ge c.kk c.hk
  have hsB := lay_sC_le c
  have hPB : PB c.B σ := ⟨hl, hst.1⟩
  set x : Fin c.n := ⟨j, hj⟩ with hxdef
  have hv7 : (rdE 4 (V 1)).val σ = ar c.n m0 4 x := by
    rw [val_rdE hst.2 4 _ j (by simp [h1]), arr_eq_ar]
    exact hs.2 4 (by norm_num) (by simp) _
  have hm0 := (hst.1 (cell c.n 4 j)).1
  have hmB := (hst.1 (cell c.n 4 j)).2
  unfold lay_bMid
  refine Ends.seq' 20 (280 + 600 * lay_g c G A u j) (lay_set hPB rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
    (by rw [hv7]; show 0 ≤ m0 (cell c.n 4 j); rw [← hs.2 4 (by norm_num) (by simp) j]; exact hm0)
    (by rw [hv7]; show m0 (cell c.n 4 j) ≤ c.B; rw [← hs.2 4 (by norm_num) (by simp) j]; exact hmB)
    (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
  intro σ1 hm1 e7 eo1 hPB1
  rw [hv7] at e7
  have g1 : σ1.loc 1 = j := by rw [eo1 1 (by norm_num), h1]
  have hst1 : Std c σ1.mem := hm1 ▸ hst
  have hs1 : Same c.n [8, 9] m0 σ1.mem := hm1 ▸ hs
  have hO1 : lay_OL c.n σ1.mem (lay_memb c G F A u ci m0 j 0) := hm1 ▸ hO
  have hinner := lay_mark_inner G A u m0 c.kk hbfs (by omega) x
  have hsv : (rdE 7 (V 1)).val σ1 = if surv G c.kk F ci A u x then 1 else 0 := by
    rw [val_rdE hst1.2 7 _ j (by simp [g1]), arr_eq_ar]
    exact (hs1.2 7 (by norm_num) (by simp) _).trans (hpre67 x).2
  have skipQ : (∀ a b, lay_memb c G F A u ci m0 j 0 a b ↔ lay_memb c G F A u ci m0 (j + 1) 0 a b) →
      σ1.loc 1 = j ∧ lay_BJ c G F A u ci m0 (j + 1)
        { σ1 with loc := Function.update σ1.loc 1 ((j : ℤ) + 1) } := by
    intro hiff
    exact ⟨g1, by simp, locs_update hPB1.1 1 (by positivity) (by push_cast; omega), hst1, hs1,
      lay_OL_congr hiff hO1⟩
  have SF := fun (a b : Expr) (ha : a.eclOK = true) (hb : b.eclOK = true) (hca : a.eclCLe c.B)
      (hcb : b.eclCLe c.B) => (⟨Expr.safe hPB1 c.hl a ha hca, Expr.safe hPB1 c.hl b hb hcb⟩ :
        Expr.Safe c.lim σ1 a ∧ Expr.Safe c.lim σ1 b)
  by_cases hxb : x ∈ ball G A u (c.kk - 1)
  · have hxA : x ∈ A := lay_ball_sub G A u _ hxb
    have hgj : lay_g c G A u j = (ar c.n m0 2 x).toNat := by
      rw [lay_len G A m0 hadj hxA]; simp only [lay_g, dif_pos hj]; rw [if_pos hxb]
    rw [hgj]
    have hlen0 := ((hadj x).2 hxA).1
    have hlenle : (ar c.n m0 2 x).toNat ≤ c.n := by
      rw [lay_len G A m0 hadj hxA]; exact lay_card_le c G A x
    by_cases hsx : surv G c.kk F ci A u x
    · refine Ends.mono' (lay_ite3 (T := 40 + 530 * (ar c.n m0 2 x).toNat)
        (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
        (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) ?_ ?_) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)
      · intro _ _ _
        have hv4 : (rdE 6 (V 1)).val σ1 = (layv G c.kk F ci A u x : ℤ) := by
          rw [val_rdE hst1.2 6 _ j (by simp [g1]), arr_eq_ar]
          exact (hs1.2 6 (by norm_num) (by simp) _).trans (hpre67 x).1
        have hlvx := lay_layv_le G c.kk F ci A u hFs x
        refine Ends.seq' 20 (20 + 530 * (ar c.n m0 2 x).toNat) (lay_set hPB1 rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))
          (by rw [hv4]; positivity) (by rw [hv4]; omega) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) ?_) (by omega)
        intro σ2 hm2 e4 eo2 hPB2
        rw [hv4] at e4
        have g1' : σ2.loc 1 = j := by rw [eo2 1 (by norm_num), g1]
        refine Ends.forL' 0 (ar c.n m0 2 x).toNat (Nat.zero_le _) (lay_BK c G F A u ci m0 x)
          (fun _ => 500) (Expr.safe hPB2 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
        · refine ⟨by simp [Function.update_of_ne, g1', hxdef], by simp,
            by simp [Function.update_of_ne, e4], locs_update hPB2.1 2 le_rfl hB0, hm2 ▸ hst1,
            hm2 ▸ hs1, hm2 ▸ hO1⟩
        · intro jj σ' _ _ hK
          obtain ⟨k1, k2, k4, kl, kst, ks, _⟩ := hK
          refine ⟨k2, Expr.safe ⟨kl, kst.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), ?_⟩
          rw [val_rdE kst.2 2 _ j (by simp [k1, hxdef]), arr_eq_ar, Int.toNat_of_nonneg hlen0]
          exact ks.2 2 (by norm_num) (by simp) _
        · intro jj σ' _ hjj _; exact c.small_word (by push_cast; omega)
        · intro jj σ' _ hjj hK
          exact lay_bo_inner c G F A u ci m0 hpre' x hxb hsx jj hjj σ' hK
        · intro σ' hK
          obtain ⟨k1, k2, k4, kl, kst, ks, kO⟩ := hK
          refine ⟨k1, by simp, locs_update kl 1 (by positivity) (by push_cast; omega), kst, ks, ?_⟩
          exact lay_OL_congr (lay_memb_done c G F A u ci m0 hadj hj hxb) kO
        · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
          (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)
      · intro hn
        exfalso; apply hn
        simp only [Cond.Holds, val_C, val_V, Expr.val, Op.eval, e7, hsv, if_pos hsx]
        push_cast
        have hh := hinner.mpr hxb
        first | exact ⟨hh.1, hh.2, rfl⟩ | exact ⟨hh.1, hh.2⟩ | exact ⟨hh.1, hh.2, by simp [C]⟩
    · refine Ends.mono' (lay_ite3 (T := 0)
        (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
        (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) ?_ ?_) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)
      · intro _ _ c3
        exfalso
        simp only [Cond.Holds, hsv, if_neg hsx] at c3
        simp [C] at c3
      · intro _
        exact skipQ (lay_memb_nsurv c G F A u ci m0 hj hsx)
  · have hgj : lay_g c G A u j = 0 := by simp only [lay_g, dif_pos hj]; rw [if_neg hxb]
    rw [hgj]
    refine Ends.mono' (lay_ite3 (T := 0)
      (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))))
      (SF _ _ rfl rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))) (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) ?_ ?_) (by (simp only [Light.Expr.cost, Light.Cond.cost, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE]; try omega)) (fun _ h => h)
    · intro c1 c2 _
      exfalso; apply hxb; apply hinner.mp
      simp only [Cond.Holds, val_C, val_V, Expr.val, Op.eval, e7] at c1 c2
      push_cast at c1 c2
      exact ⟨c1, c2⟩
    · intro _
      exact skipQ (lay_memb_skip c G F A u ci m0 hj hxb)

theorem buildOut_ok (c : Ctx) (G : SimpleGraph (Fin c.n)) (F : ℕ → ℕ → ℕ) (A : Finset (Fin c.n))
    (u : Fin c.n) (ci : ℕ) : S_buildOut c G F A u ci := by
  intro _ d m _ hstd hpre
  have hpre' : lay_BPre c G F A u ci m := hpre
  obtain ⟨⟨hinp, hadj, huA, hbfs, hfam, hFs, _⟩, hci, h90, hpre67⟩ := hpre
  have hB0 := c.B_nonneg
  have hnB := c.n_le
  have hPB0 : PB c.B ⟨frame [0], m⟩ := ⟨fun x => by simp [frame_zero, hB0], hstd.1⟩
  rw [lay_buildOutB_eq]
  refine Ends.forL' 0 c.n (Nat.zero_le _) (lay_BJ c G F A u ci m)
    (fun j => 300 + 600 * lay_g c G A u j)
    (Expr.safe hPB0 c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega)))) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨by simp, locs_update hPB0.1 1 le_rfl hB0, hstd, Same.refl _ _ _,
      lay_OL_init c G F A u ci m h90 m h90⟩
  · intro j σ' _ _ hJ
    exact ⟨hJ.1, Expr.safe ⟨hJ.2.1, hJ.2.2.1.1⟩ c.hl _ rfl (by (have hKC' := (c).hKC; have hpow' : (0:ℤ) ≤ (2:ℤ) ^ (2 * (c).kk - 1 - 1) := (by positivity); simp only [ECL.KC, ECL.nDig, ECL.sC] at hKC'; simp only [Light.Expr.eclCLe, ECL.A, ECL.rdE, ECL.adjE, ECL.C, ECL.V, ECL.nE, ECL.addE, ECL.subE, ECL.mulE, ECL.nDig, ECL.sC, and_true, true_and]; all_goals (repeat' constructor); all_goals (push_cast at *; omega))), by simp [nE, hJ.2.2.1.2]⟩
  · intro j σ' _ hj _; exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hJ
    exact lay_bo_mid c G F A u ci m hpre' j hj σ' hJ
  · intro σ' hJ
    obtain ⟨_, hl, hst, hs, hO⟩ := hJ
    refine ⟨hst, (hl 0).1, (hl 0).2, hs, fun x => ?_⟩
    obtain ⟨l, h1, h2, h3, h4⟩ := hO x
    have hinj : Function.Injective (fun y : Fin c.n => (y.val : ℤ)) := by
      intro a b hab; simp only at hab; exact Fin.ext (by exact_mod_cast hab)
    refine ⟨h2, by rw [h1]; exact h3.map hinj, fun z hz => ?_, fun y => ?_⟩
    · rw [h1] at hz
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
      exact ⟨by positivity, by exact_mod_cast y.isLt⟩
    · rw [h1, List.mem_map_of_injective hinj, h4, lay_memb_fin]
      unfold outSet
      simp [Finset.mem_filter]
  · rw [Finset.sum_congr rfl (g := fun j => 309 + 600 * lay_g c G A u j)
      (fun j _ => by simp only [nE, C, Expr.cost]; omega)]
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, lay_sum_g]
    simp only [Nat.card_Ico, smul_eq_mul, nE, C, Expr.cost, K]
    omega

end ECL


