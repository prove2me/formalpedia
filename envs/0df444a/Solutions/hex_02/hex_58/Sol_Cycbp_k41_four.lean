-- Prove2me | solution 1 for Cycbp.k41_four
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:33:47.191349+00:00
-- url     : https://prove2.me/submissions/3c240d85-2b2a-4e27-ac59-6c08f0dbcd93

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_d4.hex_3a.Thm_Cycbp_adj_of_odd_path_four
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem adj_succ_of_hasKPath {k r : ℕ} {G : SimpleGraph V} {x y : V}
    (h : HasKPath (proc k G r) k x y) (hxy : x ≠ y) : (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, h⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

theorem FoldWalk.sub {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) {s e : ℕ} (hs : s ≤ c)
    (he : e ≤ L) : FoldWalk G (fun t => u (s + t)) (e - s) (c - s) := by
  refine ⟨fun t ht => ?_, fun p q hpq hq heq => ?_⟩
  · have := h.walk (s + t) (by omega)
    rwa [show s + t + 1 = s + (t + 1) by omega] at this
  · have := h.sym (s + p) (s + q) (by omega) (by omega) heq
    omega

theorem FoldWalk.rev {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) (hcL : c < L) :
    FoldWalk G (fun t => u (L - t)) L (L - 1 - c) := by
  refine ⟨fun t ht => ?_, fun p q hpq hq heq => ?_⟩
  · have := (h.walk (L - (t + 1)) (by omega)).symm
    rwa [show L - (t + 1) + 1 = L - t by omega] at this
  · have := h.sym (L - q) (L - p) (by omega) (by omega) heq.symm
    omega

theorem FoldWalk.pathFn {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) (hcL : c < L) {s e : ℕ}
    (hse : s ≤ e) (he : e ≤ L) (hsc : c ≤ s ∨ e ≤ c + 1) :
    IsPathFn G (e - s + 1) (fun t => u (s + t)) (u s) (u e) := by
  have hc : u c ≠ u (c + 1) := G.ne_of_adj (h.walk c hcL)
  refine ⟨by omega, by simp, show u (s + (e - s + 1 - 1)) = u e by congr 1; omega, fun t ht => ?_, fun p q hp hq heq => ?_⟩
  · have := h.walk (s + t) (by omega)
    rwa [show s + t + 1 = s + (t + 1) by omega] at this
  · have heq' : u (s + p) = u (s + q) := heq
    by_contra hpq
    rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
    · have := h.sym (s + p) (s + q) (by omega) (by omega) heq
      have e1 : s + p = c := by omega
      have e2 : s + q = c + 1 := by omega
      rw [e1, e2] at heq'
      exact hc heq'
    · have := h.sym (s + q) (s + p) (by omega) (by omega) heq.symm
      have e1 : s + q = c := by omega
      have e2 : s + p = c + 1 := by omega
      rw [e1, e2] at heq'
      exact hc heq'.symm

/-- A path segment of a fold walk with an odd number `≤ 3^i` of edges: its ends are adjacent in
`G_i` (Lemma P4). -/
theorem FoldWalk.segP {u : ℕ → V} {L c : ℕ} (h : FoldWalk G u L c) (hcL : c < L) {s e i : ℕ}
    (hse : s ≤ e) (he : e ≤ L) (hsc : c ≤ s ∨ e ≤ c + 1) (hodd : (e - s) % 2 = 1)
    (hd : e - s ≤ 3 ^ i) : (proc 4 G i).Adj (u s) (u e) :=
  adj_of_odd_path_four (h.pathFn hcL hse he hsc) hodd hd

/-- The witness of one round: four vertices `x, p, q, y`, consecutive ones adjacent in `G_i`. -/
theorem adj_succ_of_four {i : ℕ} {x p q y : V} (h1 : (proc 4 G i).Adj x p)
    (h2 : (proc 4 G i).Adj p q) (h3 : (proc 4 G i).Adj q y) (hxq : x ≠ q) (hpy : p ≠ y)
    (hxy : x ≠ y) : (proc 4 G (i + 1)).Adj x y := by
  have hxp := (proc 4 G i).ne_of_adj h1
  have hpq := (proc 4 G i).ne_of_adj h2
  have hqy := (proc 4 G i).ne_of_adj h3
  let f : ℕ → V := fun t => if t = 0 then x else if t = 1 then p else if t = 2 then q else y
  have hf : IsPathFn (proc 4 G i) 4 f x y := by
    refine ⟨by norm_num, by simp [f], by simp [f], fun t ht => ?_, fun a b ha hb heq => ?_⟩
    · have ht3 : t < 3 := by omega
      interval_cases t <;> simpa [f]
    · interval_cases a <;> interval_cases b <;> simp_all [f, eq_comm]
  exact adj_succ_of_hasKPath hf.hasKPath hxy

/-- The witness `u 0, u p, u q, u L` on a fold walk; distinctness from the positions. -/
theorem FoldWalk.witness {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {i p q : ℕ} (hpq : p < q)
    (hqL : q < L) (h1 : (proc 4 G i).Adj (u 0) (u p)) (h2 : (proc 4 G i).Adj (u p) (u q))
    (h3 : (proc 4 G i).Adj (u q) (u L)) (hq : q ≠ 2 * c + 1) (hp : p + L ≠ 2 * c + 1)
    (hne : u 0 ≠ u L) : (proc 4 G (i + 1)).Adj (u 0) (u L) := by
  refine adj_succ_of_four h1 h2 h3 (fun e => ?_) (fun e => ?_) hne
  · have := hf.sym 0 q (by omega) (by omega) e
    omega
  · have := hf.sym p L (by omega) le_rfl e
    omega

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

namespace K41

variable {V : Type u} {G : SimpleGraph V}

/-- S(i). -/
def SF (G : SimpleGraph V) (i : ℕ) : Prop :=
  ∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L → L % 2 = 1 → u 0 ≠ u L → L + 2 ≤ 3 ^ i →
    (proc 4 G i).Adj (u 0) (u L)

/-- T(i). -/
def TF (G : SimpleGraph V) (i : ℕ) : Prop :=
  ∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L → (L - 1 - c + 2 = c ∨ c + 2 = L - 1 - c) →
    L ≤ 3 ^ i → (proc 4 G i).Adj (u 0) (u L)

theorem SF.seg {i : ℕ} (hS : SF G i) {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {s e : ℕ}
    (hs : s ≤ c) (hce : c < e) (he : e ≤ L) (hodd : (e - s) % 2 = 1) (hne : u s ≠ u e)
    (hl : e - s + 2 ≤ 3 ^ i) : (proc 4 G i).Adj (u s) (u e) := by
  have hse : s + (e - s) = e := by omega
  have key := hS (fun t => u (s + t)) (e - s) (c - s) (hf.sub hs he) (by omega) hodd
    (by simp only [Nat.add_zero, hse]; exact hne) hl
  simp only [Nat.add_zero, hse] at key
  exact key

theorem TF.seg {i : ℕ} (hT : TF G i) {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) {s e : ℕ}
    (hs : s ≤ c) (hce : c < e) (he : e ≤ L) (hd : e - 1 - c + 2 = c - s ∨ c - s + 2 = e - 1 - c)
    (hl : e - s ≤ 3 ^ i) : (proc 4 G i).Adj (u s) (u e) := by
  have hse : s + (e - s) = e := by omega
  have key := hT (fun t => u (s + t)) (e - s) (c - s) (hf.sub hs he) (by omega) (by omega) hl
  simp only [Nat.add_zero, hse] at key
  exact key

theorem three_le_pow {i : ℕ} (hi : 1 ≤ i) : 3 ≤ 3 ^ i :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hi)

theorem pow_odd (i : ℕ) : 3 ^ i % 2 = 1 := by
  rw [Nat.pow_mod]; norm_num

/-- **(G) Generic split** (uses only Lemma P4): `1 ≤ l' ≤ c - 1`, `l ≤ 2c - 1`, `x ≠ y`. -/
theorem generic {i : ℕ} (hi : 1 ≤ i) {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hcL : c < L)
    (hodd : L % 2 = 1) (hne : u 0 ≠ u L) (hm1 : c + 2 ≤ L) (hm : L ≤ c + 3 ^ i)
    (hl : c + 1 ≤ 2 * 3 ^ i) (hlm : L ≤ 2 * c + 1) : (proc 4 G (i + 1)).Adj (u 0) (u L) := by
  have hC3 := three_le_pow hi
  have hCo := pow_odd i
  set C := 3 ^ i with hC
  rcases Nat.even_or_odd c with ⟨c', hc'⟩ | ⟨c', hc'⟩
  · by_cases hcC : c < C
    · -- witness x, v_{l-1}, v_0, y
      refine hf.witness (p := 1) (q := c) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl le_rfl) (by omega) (by omega)
    · -- witness x, v_{l-c}, v_0, y
      refine hf.witness (p := C) (q := c) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl le_rfl) (by omega) (by omega)
  · by_cases hcC : c ≤ C
    · -- witness x, v_0, w_0, y
      refine hf.witness (p := c) (q := c + 1) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega)
        hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
    · -- witness x, v_{l-c}, w_0, y
      refine hf.witness (p := C) (q := c + 1) (by omega) (by omega) ?_ ?_ ?_ (by omega) (by omega)
        hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)

/-- The step for S, assuming `l ≥ l'`. -/
theorem S_step {i : ℕ} (hi : 1 ≤ i) (hS : SF G i) (hT : TF G i) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hodd : L % 2 = 1) (hne : u 0 ≠ u L)
    (hL : L + 2 ≤ 3 ^ (i + 1)) (hlm : L ≤ 2 * c + 1) : (proc 4 G (i + 1)).Adj (u 0) (u L) := by
  have hC3 := three_le_pow hi
  have hCo := pow_odd i
  have h3 : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ]; ring
  set C := 3 ^ i with hC
  by_cases hsmall : L + 2 ≤ C
  · exact proc_mono 4 G (Nat.le_succ i) (hS u L c hf hcL hodd hne hsmall)
  by_cases hm0 : L = c + 1
  · -- `l' = 0`: the walk is a path
    exact hf.segP hcL (s := 0) (e := L) (by omega) le_rfl (Or.inr (by omega)) (by omega)
      (by omega)
  by_cases hm : C + c + 1 ≤ L
  · -- Case 1: `l' ≥ c`
    by_cases heq : u C = u (L - C)
    · have hsym := hf.sym C (L - C) (by omega) (by omega) heq
      refine hf.witness (p := C) (q := L - C + 2) (by omega) (by omega) ?_ ?_ ?_ (by omega)
        (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hT.seg hf (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
    · refine hf.witness (p := C) (q := L - C) (by omega) (by omega) ?_ ?_ ?_ (by omega)
        (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hS.seg hf (by omega) (by omega) (by omega) (by omega) heq (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
  by_cases hc2 : 2 * C ≤ c
  · -- Case 2: `l' ≤ c - 1`, `l ≥ 2c`
    by_cases heq : u (2 * C) = u L
    · have hsym := hf.sym (2 * C) L (by omega) le_rfl heq
      refine hf.witness (p := C) (q := 2 * C - 2) (by omega) (by omega) ?_ ?_ ?_ (by omega)
        (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hT.seg hf (by omega) hcL le_rfl (Or.inl (by omega)) (by omega)
    · refine hf.witness (p := C) (q := 2 * C) (by omega) (by omega) ?_ ?_ ?_ (by omega)
        (by omega) hne
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
      · exact hS.seg hf (by omega) hcL le_rfl (by omega) heq (by omega)
  · -- Case 3
    exact generic hi hf hcL hodd hne (by omega) (by omega) (by omega) hlm

/-- The step for T, assuming `l = l' + 2`. -/
theorem T_step {i : ℕ} (hi : 1 ≤ i) (hT : TF G i) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hd : L - 1 - c + 2 = c) (hL : L ≤ 3 ^ (i + 1)) :
    (proc 4 G (i + 1)).Adj (u 0) (u L) := by
  have hC3 := three_le_pow hi
  have hCo := pow_odd i
  have h3 : 3 ^ (i + 1) = 3 * 3 ^ i := by rw [pow_succ]; ring
  have hne : u 0 ≠ u L := fun e => by
    have := hf.sym 0 L (by omega) le_rfl e
    omega
  set C := 3 ^ i with hC
  by_cases hsmall : L ≤ C
  · exact proc_mono 4 G (Nat.le_succ i) (hT u L c hf hcL (Or.inl hd) hsmall)
  by_cases hm0 : L = 3
  · exact hf.segP hcL (s := 0) (e := L) (by omega) le_rfl (Or.inr (by omega)) (by omega)
      (by omega)
  by_cases hm : C ≤ L - 1 - c
  · refine hf.witness (p := C) (q := L - C) (by omega) (by omega) ?_ ?_ ?_ (by omega)
      (by omega) hne
    · exact hf.segP hcL (by omega) (by omega) (Or.inr (by omega)) (by omega) (by omega)
    · exact hT.seg hf (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
    · exact hf.segP hcL (by omega) (by omega) (Or.inl (by omega)) (by omega) (by omega)
  · exact generic hi hf hcL (by omega) hne (by omega) (by omega) (by omega) (by omega)

theorem S_succ {i : ℕ} (hi : 1 ≤ i) (hS : SF G i) (hT : TF G i) : SF G (i + 1) := by
  intro u L c hf hcL hodd hne hL
  by_cases hlm : L ≤ 2 * c + 1
  · exact S_step hi hS hT hf hcL hodd hne hL hlm
  · have key := S_step hi hS hT (hf.rev hcL) (by omega) hodd
      (by simp only [Nat.sub_zero, Nat.sub_self]; exact hne.symm) hL (by omega)
    simp only [Nat.sub_zero, Nat.sub_self] at key
    exact key.symm

theorem T_succ {i : ℕ} (hi : 1 ≤ i) (hT : TF G i) : TF G (i + 1) := by
  intro u L c hf hcL hd hL
  rcases hd with hd | hd
  · exact T_step hi hT hf hcL hd hL
  · have key := T_step hi hT (hf.rev hcL) (by omega) (by omega) hL
    simp only [Nat.sub_zero, Nat.sub_self] at key
    exact key.symm

theorem S_one : SF G 1 := by
  intro u L c hf hcL hodd hne hL
  have hL1 : L = 1 := by norm_num at hL; omega
  subst hL1
  exact le_proc 4 G 1 (hf.walk 0 (by omega))

theorem T_one : TF G 1 := by
  intro u L c hf hcL hd hL
  have hL3 : L = 3 := by norm_num at hL; omega
  subst hL3
  exact hf.segP hcL (s := 0) (e := 3) (i := 1) (by omega) le_rfl (by omega) (by omega)
    (by norm_num)

theorem ST_all {i : ℕ} (hi : 1 ≤ i) : SF G i ∧ TF G i := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨S_one, T_one⟩
  | succ i hi ih => exact ⟨S_succ hi ih.1 ih.2, T_succ hi ih.2⟩

end K41

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **Theorem K4.1** (CT-EVEN R1.12, `k = 4`). Let `u` be a two-path structure, i.e. a fold walk
`FoldWalk G u L c` with `c < L`: two paths `u c, u (c-1), …, u 0` and `u (c+1), …, u L` joined by
the edge `u c u (c+1)`, whose only repeated vertices sit at mirror positions `p + q = 2c + 1`. Its
arms have `l = c` and `l' = L - 1 - c` edges.

* S(i): if `L` is odd, `u 0 ≠ u L` and `L + 2 ≤ 3^i`, then `u 0 u L` is an edge of `G_i`;
* T(i): if the arms differ by exactly 2 edges and `L ≤ 3^i`, then `u 0 u L` is an edge of `G_i`. -/
theorem solution {V : Type u} (G : SimpleGraph V) (i : ℕ) :
    (∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L → Odd L → u 0 ≠ u L → L + 2 ≤ 3 ^ i →
      (proc 4 G i).Adj (u 0) (u L)) ∧
    (∀ (u : ℕ → V) (L c : ℕ), FoldWalk G u L c → c < L →
      (L - 1 - c + 2 = c ∨ c + 2 = L - 1 - c) → L ≤ 3 ^ i → (proc 4 G i).Adj (u 0) (u L)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine ⟨fun u L c _ _ hodd _ hL => ?_, fun u L c _ hcL hd hL => ?_⟩
    · obtain ⟨m, hm⟩ := hodd
      norm_num at hL
      omega
    · norm_num at hL
      omega
  · obtain ⟨hS, hT⟩ := K41.ST_all (G := G) hi
    exact ⟨fun u L c hf hcL hodd hne hL => hS u L c hf hcL (Nat.odd_iff.mp hodd) hne hL, hT⟩
