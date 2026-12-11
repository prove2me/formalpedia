-- Prove2me | solution 1 for Cycbp.k6_dist3
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:17:54.125469+00:00
-- url     : https://prove2.me/submissions/cd7d75f3-171e-4df2-9137-dd15a7798327

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Theorems.hex_2f.hex_3f.Thm_Cycbp_exists_walk_fn
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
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

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Reversal. -/
theorem IsPathFn.reverse {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) :
    IsPathFn G k (fun i => f (k - 1 - i)) y x where
  pos := h.pos
  start := by simpa using h.stop
  stop := by simpa [Nat.sub_self] using h.start
  adj i hi := by
    have := h.adj (k - 1 - (i + 1)) (by omega)
    rw [show k - 1 - (i + 1) + 1 = k - 1 - i by omega] at this
    exact this.symm
  inj i j hi hj e := by
    have := h.inj _ _ (by omega) (by omega) e
    omega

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

theorem exists_walk_of_list (G : SimpleGraph V) :
    ∀ (l : List V) (x : V), List.IsChain G.Adj (x :: l) →
      ∃ (y : V) (p : G.Walk x y), p.support = x :: l ∧ (x :: l).getLast? = some y
  | [], x, _ => ⟨x, .nil, rfl, rfl⟩
  | a :: l, x, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨y, p, hp, hy⟩ := exists_walk_of_list G l a h.2
    refine ⟨y, .cons h.1 p, by simp [hp], ?_⟩
    rw [List.getLast?_cons_cons]
    exact hy

/-- A list `x :: l` without repetitions whose consecutive entries are adjacent in `G`, with last
entry `y` and `k` entries in all, is a path on `k` vertices from `x` to `y`. -/
theorem hasKPath_of_list {G : SimpleGraph V} {l : List V} {x y : V} {k : ℕ}
    (hc : List.IsChain G.Adj (x :: l)) (hn : (x :: l).Nodup)
    (hy : (x :: l).getLast? = some y) (hk : l.length + 1 = k) : HasKPath G k x y := by
  obtain ⟨y', p, hp, hy'⟩ := exists_walk_of_list G l x hc
  obtain rfl : y' = y := by
    rw [hy] at hy'
    exact (Option.some.inj hy').symm
  refine ⟨p, ?_, ?_⟩
  · rw [Walk.isPath_def, hp]
    exact hn
  · have := congrArg List.length hp
    simp only [Walk.length_support, List.length_cons] at this
    omega

/-- **Hop principle.** If `x :: l` has `k` distinct entries, consecutive ones adjacent in `G_r`, and
ends at `y ≠ x`, then `xy` is an edge of `G_{r+1}`. -/
theorem adj_succ_of_list {k r : ℕ} {G : SimpleGraph V} {l : List V} {x y : V}
    (hc : List.IsChain (proc k G r).Adj (x :: l)) (hn : (x :: l).Nodup)
    (hy : (x :: l).getLast? = some y) (hk : l.length + 1 = k) (hxy : x ≠ y) :
    (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, hasKPath_of_list hc hn hy hk⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem exists_adj_of_walk {G : SimpleGraph V} (S : Finset V) :
    ∀ {a b : V} (_ : G.Walk a b), a ∈ S → b ∉ S → ∃ u ∈ S, ∃ v, v ∉ S ∧ G.Adj u v := by
  intro a b p
  induction p with
  | nil => intro ha hb; exact absurd ha hb
  | @cons a c b hadj p ih =>
    intro ha hb
    by_cases hc : c ∈ S
    · exact ih hc hb
    · exact ⟨a, ha, c, hc, hadj⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- A walk from `z` to the set `P` of least length; it is a path and meets `P` only at its end. -/
theorem exists_shortest_to {G : SimpleGraph V} (hconn : G.Connected) (P : V → Prop) {v0 : V}
    (hv0 : P v0) (z : V) :
    ∃ (v : V) (Z : G.Walk z v), Z.IsPath ∧ P v ∧ (∀ u ∈ Z.support, P u → u = v) ∧
      ∀ (v' : V) (Z' : G.Walk z v'), P v' → Z.length ≤ Z'.length := by
  classical
  have hex : ∃ n, ∃ (v : V) (Z : G.Walk z v), P v ∧ Z.length = n := by
    obtain ⟨Z, -⟩ := hconn.exists_isPath z v0
    exact ⟨Z.length, v0, Z, hv0, rfl⟩
  obtain ⟨v, Z0, hv, hZ0⟩ := Nat.find_spec hex
  have hmin : ∀ (v' : V) (Z' : G.Walk z v'), P v' → Nat.find hex ≤ Z'.length :=
    fun v' Z' hv' => Nat.find_min' hex ⟨v', Z', hv', rfl⟩
  have hb : Z0.bypass.length ≤ Nat.find hex := le_of_le_of_eq Z0.length_bypass_le_length hZ0
  refine ⟨v, Z0.bypass, Z0.bypass_isPath, hv, fun u hu hPu => ?_,
    fun v' Z' hv' => le_trans hb (hmin v' Z' hv')⟩
  by_contra hne
  have h1 := Walk.length_takeUntil_lt_length hu hne
  have h2 := hmin u (Z0.bypass.takeUntil u hu) hPu
  omega

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

/-- Six distinct vertices consecutively adjacent in `G_r`: the ends are adjacent in `G_{r+1}`. -/
theorem adj6 {G : SimpleGraph V} {r : ℕ} {v0 v1 v2 v3 v4 v5 : V}
    (hn : [v0, v1, v2, v3, v4, v5].Nodup)
    (h01 : (proc 6 G r).Adj v0 v1) (h12 : (proc 6 G r).Adj v1 v2) (h23 : (proc 6 G r).Adj v2 v3)
    (h34 : (proc 6 G r).Adj v3 v4) (h45 : (proc 6 G r).Adj v4 v5) :
    (proc 6 G (r + 1)).Adj v0 v5 := by
  refine adj_succ_of_list (l := [v1, v2, v3, v4, v5]) ?_ hn rfl rfl ?_
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h01, h12, h23, h34, h45⟩
  · intro h
    rw [h] at hn
    simp at hn

section Cert

variable {G : SimpleGraph V}

/-- `P7`: the path `p_0 … p_6`. -/
theorem cert_P7 {p0 p1 p2 p3 p4 p5 p6 : V} (hn : [p0, p1, p2, p3, p4, p5, p6].Nodup)
    (e01 : G.Adj p0 p1) (e12 : G.Adj p1 p2) (e23 : G.Adj p2 p3) (e34 : G.Adj p3 p4)
    (e45 : G.Adj p4 p5) (e56 : G.Adj p5 p6) :
    (proc 6 G 3).Adj p0 p3 ∧ (proc 6 G 3).Adj p3 p6 ∧ (proc 6 G 3).Adj p1 p4 ∧
      (proc 6 G 3).Adj p2 p5 := by
  have E : ∀ (r : ℕ) {u v : V}, G.Adj u v → (proc 6 G r).Adj u v := fun r _ _ h => le_proc 6 G r h
  have M : ∀ {r : ℕ} {u v : V}, (proc 6 G r).Adj u v → (proc 6 G (r + 1)).Adj u v :=
    fun h => proc_mono 6 G (Nat.le_succ _) h
  have a05 : (proc 6 G 1).Adj p0 p5 :=
    adj6 (r := 0) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 0 e01) (E 0 e12) (E 0 e23) (E 0 e34) (E 0 e45)
  have a16 : (proc 6 G 1).Adj p1 p6 :=
    adj6 (r := 0) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 0 e12) (E 0 e23) (E 0 e34) (E 0 e45) (E 0 e56)
  have a03 : (proc 6 G 2).Adj p0 p3 :=
    adj6 (r := 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 1 e01) a16 (E 1 e56.symm) (E 1 e45.symm) (E 1 e34.symm)
  have a36 : (proc 6 G 2).Adj p3 p6 :=
    adj6 (r := 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 1 e23.symm) (E 1 e12.symm) (E 1 e01.symm) a05 (E 1 e56)
  have a14 : (proc 6 G 3).Adj p1 p4 :=
    adj6 (r := 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 2 e12) (E 2 e23) a36 (E 2 e56.symm) (E 2 e45.symm)
  have a25 : (proc 6 G 3).Adj p2 p5 :=
    adj6 (r := 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 2 e12.symm) (E 2 e01.symm) a03 (E 2 e34) (E 2 e45)
  exact ⟨M a03, M a36, a14, a25⟩

/-- `Y1`: the path `q_0 … q_5` and a vertex `l` adjacent to `q_1`. -/
theorem cert_Y1 {l q0 q1 q2 q3 q4 q5 : V} (hn : [l, q0, q1, q2, q3, q4, q5].Nodup)
    (e01 : G.Adj q0 q1) (e12 : G.Adj q1 q2) (e23 : G.Adj q2 q3) (e34 : G.Adj q3 q4)
    (e45 : G.Adj q4 q5) (el : G.Adj l q1) :
    (proc 6 G 3).Adj q0 q3 ∧ (proc 6 G 3).Adj q1 q4 ∧ (proc 6 G 3).Adj q2 q5 := by
  have E : ∀ (r : ℕ) {u v : V}, G.Adj u v → (proc 6 G r).Adj u v := fun r _ _ h => le_proc 6 G r h
  have M : ∀ {r : ℕ} {u v : V}, (proc 6 G r).Adj u v → (proc 6 G (r + 1)).Adj u v :=
    fun h => proc_mono 6 G (Nat.le_succ _) h
  have a05 : (proc 6 G 1).Adj q0 q5 :=
    adj6 (r := 0) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 0 e01) (E 0 e12) (E 0 e23) (E 0 e34) (E 0 e45)
  have a5l : (proc 6 G 1).Adj q5 l :=
    adj6 (r := 0) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 0 e45.symm) (E 0 e34.symm) (E 0 e23.symm) (E 0 e12.symm)
      (E 0 el.symm)
  have a03 : (proc 6 G 2).Adj q0 q3 :=
    adj6 (r := 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 1 e01) (E 1 el.symm) a5l.symm (E 1 e45.symm) (E 1 e34.symm)
  have a14 : (proc 6 G 3).Adj q1 q4 :=
    adj6 (r := 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 2 e12) (E 2 e23) a03.symm (M a05) (E 2 e45.symm)
  have a25 : (proc 6 G 3).Adj q2 q5 :=
    adj6 (r := 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 2 e12.symm) (E 2 e01.symm) a03 (E 2 e34) (E 2 e45)
  exact ⟨M a03, a14, a25⟩

/-- `Y2`: the path `q_0 … q_5` and a vertex `l` adjacent to `q_2`. -/
theorem cert_Y2 {l q0 q1 q2 q3 q4 q5 : V} (hn : [l, q0, q1, q2, q3, q4, q5].Nodup)
    (e01 : G.Adj q0 q1) (e12 : G.Adj q1 q2) (e23 : G.Adj q2 q3) (e34 : G.Adj q3 q4)
    (e45 : G.Adj q4 q5) (el : G.Adj l q2) :
    (proc 6 G 3).Adj q0 q3 ∧ (proc 6 G 3).Adj q1 q4 ∧ (proc 6 G 3).Adj q2 q5 ∧
      (proc 6 G 3).Adj l q0 ∧ (proc 6 G 3).Adj l q4 := by
  have E : ∀ (r : ℕ) {u v : V}, G.Adj u v → (proc 6 G r).Adj u v := fun r _ _ h => le_proc 6 G r h
  have M : ∀ {r : ℕ} {u v : V}, (proc 6 G r).Adj u v → (proc 6 G (r + 1)).Adj u v :=
    fun h => proc_mono 6 G (Nat.le_succ _) h
  have a05 : (proc 6 G 1).Adj q0 q5 :=
    adj6 (r := 0) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 0 e01) (E 0 e12) (E 0 e23) (E 0 e34) (E 0 e45)
  have a0l : (proc 6 G 2).Adj q0 l :=
    adj6 (r := 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) a05 (E 1 e45.symm) (E 1 e34.symm) (E 1 e23.symm) (E 1 el.symm)
  have a4l : (proc 6 G 2).Adj q4 l :=
    adj6 (r := 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 1 e45) a05.symm (E 1 e01) (E 1 e12) (E 1 el.symm)
  have a03 : (proc 6 G 3).Adj q0 q3 :=
    adj6 (r := 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 2 e01) (E 2 e12) (E 2 el.symm) a4l.symm (E 2 e34.symm)
  have a14 : (proc 6 G 3).Adj q1 q4 :=
    adj6 (r := 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 2 e01.symm) a0l (E 2 el) (E 2 e23) (E 2 e34)
  have a25 : (proc 6 G 3).Adj q2 q5 :=
    adj6 (r := 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 2 e12.symm) (E 2 e01.symm) a0l a4l.symm (E 2 e45)
  exact ⟨a03, a14, a25, (M a0l).symm, (M a4l).symm⟩

/-- `H8`: the path `x s t y` with a path `s d_1 d_2` and a path `t e_1 e_2`. -/
theorem cert_H8 {x s t y d1 d2 e1 e2 : V} (hn : [x, s, t, y, d1, d2, e1, e2].Nodup)
    (exs : G.Adj x s) (est : G.Adj s t) (ety : G.Adj t y) (esd : G.Adj s d1) (edd : G.Adj d1 d2)
    (ete : G.Adj t e1) (eee : G.Adj e1 e2) : (proc 6 G 3).Adj x y := by
  have E : ∀ (r : ℕ) {u v : V}, G.Adj u v → (proc 6 G r).Adj u v := fun r _ _ h => le_proc 6 G r h
  have a : (proc 6 G 1).Adj d2 e2 :=
    adj6 (r := 0) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 0 edd.symm) (E 0 esd.symm) (E 0 est) (E 0 ete) (E 0 eee)
  have b : (proc 6 G 2).Adj y e2 :=
    adj6 (r := 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 1 ety.symm) (E 1 est.symm) (E 1 esd) (E 1 edd) a
  exact adj6 (r := 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn ⊢); (tauto))) (E 2 exs) (E 2 est) (E 2 ete) (E 2 eee) b.symm

end Cert

/-- A 6-path of a connected graph on at least 7 vertices: the three pairs at distance 3 along the
path are joined by round 3. -/
theorem seven [Fintype V] {T : SimpleGraph V} (hconn : T.Connected) (hcard : 7 ≤ Fintype.card V)
    {q0 q1 q2 q3 q4 q5 : V} (hn : [q0, q1, q2, q3, q4, q5].Nodup)
    (e01 : T.Adj q0 q1) (e12 : T.Adj q1 q2) (e23 : T.Adj q2 q3) (e34 : T.Adj q3 q4)
    (e45 : T.Adj q4 q5) :
    (proc 6 T 3).Adj q0 q3 ∧ (proc 6 T 3).Adj q1 q4 ∧ (proc 6 T 3).Adj q2 q5 := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset V, S = [q0, q1, q2, q3, q4, q5].toFinset := ⟨_, rfl⟩
  have hScard : S.card ≤ 6 := by
    rw [hS]; exact (List.toFinset_card_le _).trans (by simp)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
    by_contra hall
    push Not at hall
    have : Fintype.card V ≤ S.card := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (fun z _ => hall z)
    omega
  obtain ⟨p⟩ := hconn.preconnected q0 w
  obtain ⟨u, hu, v, hv, huv⟩ := exists_adj_of_walk S p (by rw [hS]; simp) hw
  have hv' : v ∉ [q0, q1, q2, q3, q4, q5] := by
    rw [hS, List.mem_toFinset] at hv; exact hv
  have hn7 : [v, q0, q1, q2, q3, q4, q5].Nodup := List.nodup_cons.mpr ⟨hv', hn⟩
  have hn7r : [v, q5, q4, q3, q2, q1, q0].Nodup := by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hn7 ⊢); (tauto))
  rw [hS, List.mem_toFinset] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with h | h | h | h | h | h <;> rw [h] at huv
  · have c := cert_P7 hn7 huv.symm e01 e12 e23 e34 e45
    exact ⟨c.2.2.1, c.2.2.2, c.2.1⟩
  · exact cert_Y1 hn7 e01 e12 e23 e34 e45 huv.symm
  · have c := cert_Y2 hn7 e01 e12 e23 e34 e45 huv.symm
    exact ⟨c.1, c.2.1, c.2.2.1⟩
  · have c := cert_Y2 hn7r e45.symm e34.symm e23.symm e12.symm e01.symm huv.symm
    exact ⟨c.2.2.1.symm, c.2.1.symm, c.1.symm⟩
  · have c := cert_Y1 hn7r e45.symm e34.symm e23.symm e12.symm e01.symm huv.symm
    exact ⟨c.2.2.symm, c.2.1.symm, c.1.symm⟩
  · have c := cert_P7 hn7r huv.symm e45.symm e34.symm e23.symm e12.symm e01.symm
    exact ⟨c.2.1.symm, c.2.2.2.symm, c.2.2.1.symm⟩

/-- `e` is none of `g 0, g 1, g 2, g 3`. -/
structure OffP (g : ℕ → V) (e : V) : Prop where
  h0 : e ≠ g 0
  h1 : e ≠ g 1
  h2 : e ≠ g 2
  h3 : e ≠ g 3

/-- An arm of length `α` at `z`: a path `z = A 0, A 1, …, A α` whose vertices after `z` are off the
path `g 0 … g 3`. -/
structure Arm (T : SimpleGraph V) (g : ℕ → V) (A : ℕ → V) (α : ℕ) (z : V) : Prop where
  zero : A 0 = z
  adj : ∀ t, t < α → T.Adj (A t) (A (t + 1))
  off : ∀ t, 1 ≤ t → t ≤ α → OffP g (A t)
  inj : ∀ t t', t ≤ α → t' ≤ α → A t = A t' → t = t'

section Leaves

variable [Fintype V] {T : SimpleGraph V} (hconn : T.Connected) (hcard : 7 ≤ Fintype.card V)
  {g : ℕ → V} {x y : V} (hg : IsPathFn T 4 g x y)

include hconn hcard hg

/-- An arm of length at least 3 anywhere. -/
theorem arm3 {A : ℕ → V} {α a : ℕ} (ha : a < 4) (hA : Arm T g A α (g a)) (h3 : 3 ≤ α) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  have e1 : T.Adj (g a) (A 1) := by
    have := hA.adj 0 (by omega)
    rw [hA.zero] at this
    exact this
  have e12 : T.Adj (A 1) (A 2) := hA.adj 1 (by omega)
  have e23 : T.Adj (A 2) (A 3) := hA.adj 2 (by omega)
  have g01 : T.Adj (g 0) (g 1) := hg.adj 0 (by omega)
  have g12 : T.Adj (g 1) (g 2) := hg.adj 1 (by omega)
  have g23 : T.Adj (g 2) (g 3) := hg.adj 2 (by omega)
  have hm : [A 1, A 2, A 3, g 0, g 1, g 2, g 3].Nodup := by ((simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true]); (repeat' apply And.intro); (all_goals first | exact fun e => absurd ((hA).inj _ _ (by omega) (by omega) e) (by omega) | exact ((hA).off _ (by omega) (by omega)).h0 | exact ((hA).off _ (by omega) (by omega)).h1 | exact ((hA).off _ (by omega) (by omega)).h2 | exact ((hA).off _ (by omega) (by omega)).h3 | exact fun e => absurd ((hg).inj _ _ (by omega) (by omega) e) (by omega)))
  interval_cases a
  · exact (seven hconn hcard (q0 := A 2) (q1 := A 1) (q2 := g 0) (q3 := g 1) (q4 := g 2)
      (q5 := g 3) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) e12.symm e1.symm g01 g12 g23).2.2
  · exact (cert_Y2 (l := g 0) (q0 := g 3) (q1 := g 2) (q2 := g 1) (q3 := A 1) (q4 := A 2)
      (q5 := A 3) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) g23.symm g12.symm e1 e12 e23 g01).2.2.2.1
  · exact ((cert_Y2 (l := g 3) (q0 := g 0) (q1 := g 1) (q2 := g 2) (q3 := A 1) (q4 := A 2)
      (q5 := A 3) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) g01 g12 e1 e12 e23 g23.symm).2.2.2.1).symm
  · exact (seven hconn hcard (q0 := g 0) (q1 := g 1) (q2 := g 2) (q3 := g 3) (q4 := A 1)
      (q5 := A 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) g01 g12 g23 e1 e12).1

/-- An arm of length at least 2 at `g 0`. -/
theorem arm2x {A : ℕ → V} {α : ℕ} (hA : Arm T g A α (g 0)) (h2 : 2 ≤ α) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  have e1 : T.Adj (g 0) (A 1) := by
    have := hA.adj 0 (by omega)
    rw [hA.zero] at this
    exact this
  have e12 : T.Adj (A 1) (A 2) := hA.adj 1 (by omega)
  have hm : [A 1, A 2, g 0, g 1, g 2, g 3].Nodup := by ((simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true]); (repeat' apply And.intro); (all_goals first | exact fun e => absurd ((hA).inj _ _ (by omega) (by omega) e) (by omega) | exact ((hA).off _ (by omega) (by omega)).h0 | exact ((hA).off _ (by omega) (by omega)).h1 | exact ((hA).off _ (by omega) (by omega)).h2 | exact ((hA).off _ (by omega) (by omega)).h3 | exact fun e => absurd ((hg).inj _ _ (by omega) (by omega) e) (by omega)))
  exact (seven hconn hcard (q0 := A 2) (q1 := A 1) (q2 := g 0) (q3 := g 1) (q4 := g 2)
    (q5 := g 3) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) e12.symm e1.symm (hg.adj 0 (by omega)) (hg.adj 1 (by omega))
    (hg.adj 2 (by omega))).2.2

/-- An arm of length at least 2 at `g 3`. -/
theorem arm2y {A : ℕ → V} {α : ℕ} (hA : Arm T g A α (g 3)) (h2 : 2 ≤ α) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  have e1 : T.Adj (g 3) (A 1) := by
    have := hA.adj 0 (by omega)
    rw [hA.zero] at this
    exact this
  have e12 : T.Adj (A 1) (A 2) := hA.adj 1 (by omega)
  have hm : [A 1, A 2, g 0, g 1, g 2, g 3].Nodup := by ((simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true]); (repeat' apply And.intro); (all_goals first | exact fun e => absurd ((hA).inj _ _ (by omega) (by omega) e) (by omega) | exact ((hA).off _ (by omega) (by omega)).h0 | exact ((hA).off _ (by omega) (by omega)).h1 | exact ((hA).off _ (by omega) (by omega)).h2 | exact ((hA).off _ (by omega) (by omega)).h3 | exact fun e => absurd ((hg).inj _ _ (by omega) (by omega) e) (by omega)))
  exact (seven hconn hcard (q0 := g 0) (q1 := g 1) (q2 := g 2) (q3 := g 3) (q4 := A 1)
    (q5 := A 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) (hg.adj 0 (by omega)) (hg.adj 1 (by omega))
    (hg.adj 2 (by omega)) e1 e12).1

/-- One arm at each end. -/
theorem arm11 {A B : ℕ → V} {α β : ℕ} (hA : Arm T g A α (g 0)) (hB : Arm T g B β (g 3))
    (hAB : ∀ t t', 1 ≤ t → t ≤ α → 1 ≤ t' → t' ≤ β → A t ≠ B t') (h1 : 1 ≤ α) (h1' : 1 ≤ β) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  have eA : T.Adj (g 0) (A 1) := by
    have := hA.adj 0 (by omega)
    rw [hA.zero] at this
    exact this
  have eB : T.Adj (g 3) (B 1) := by
    have := hB.adj 0 (by omega)
    rw [hB.zero] at this
    exact this
  have hm : [A 1, B 1, g 0, g 1, g 2, g 3].Nodup := by ((simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true]); (repeat' apply And.intro); (all_goals first | exact fun e => absurd ((hA).inj _ _ (by omega) (by omega) e) (by omega) | exact fun e => absurd ((hB).inj _ _ (by omega) (by omega) e) (by omega) | exact hAB _ _ (by omega) (by omega) (by omega) (by omega) | exact ((hA).off _ (by omega) (by omega)).h0 | exact ((hA).off _ (by omega) (by omega)).h1 | exact ((hA).off _ (by omega) (by omega)).h2 | exact ((hA).off _ (by omega) (by omega)).h3 | exact ((hB).off _ (by omega) (by omega)).h0 | exact ((hB).off _ (by omega) (by omega)).h1 | exact ((hB).off _ (by omega) (by omega)).h2 | exact ((hB).off _ (by omega) (by omega)).h3 | exact fun e => absurd ((hg).inj _ _ (by omega) (by omega) e) (by omega)))
  exact (seven hconn hcard (q0 := A 1) (q1 := g 0) (q2 := g 1) (q3 := g 2) (q4 := g 3)
    (q5 := B 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) eA.symm (hg.adj 0 (by omega)) (hg.adj 1 (by omega))
    (hg.adj 2 (by omega)) eB).2.1

omit [Fintype V] hconn hcard in
/-- An arm at `g 0` and an arm of length at least 2 at `g 2`. -/
theorem arm12 {A B : ℕ → V} {α β : ℕ} (hA : Arm T g A α (g 0)) (hB : Arm T g B β (g 2))
    (hAB : ∀ t t', 1 ≤ t → t ≤ α → 1 ≤ t' → t' ≤ β → A t ≠ B t') (h1 : 1 ≤ α) (h2 : 2 ≤ β) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  have eA : T.Adj (g 0) (A 1) := by
    have := hA.adj 0 (by omega)
    rw [hA.zero] at this
    exact this
  have eB : T.Adj (g 2) (B 1) := by
    have := hB.adj 0 (by omega)
    rw [hB.zero] at this
    exact this
  have eB2 : T.Adj (B 1) (B 2) := hB.adj 1 (by omega)
  have hm : [A 1, B 1, B 2, g 0, g 1, g 2, g 3].Nodup := by ((simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true]); (repeat' apply And.intro); (all_goals first | exact fun e => absurd ((hA).inj _ _ (by omega) (by omega) e) (by omega) | exact fun e => absurd ((hB).inj _ _ (by omega) (by omega) e) (by omega) | exact hAB _ _ (by omega) (by omega) (by omega) (by omega) | exact ((hA).off _ (by omega) (by omega)).h0 | exact ((hA).off _ (by omega) (by omega)).h1 | exact ((hA).off _ (by omega) (by omega)).h2 | exact ((hA).off _ (by omega) (by omega)).h3 | exact ((hB).off _ (by omega) (by omega)).h0 | exact ((hB).off _ (by omega) (by omega)).h1 | exact ((hB).off _ (by omega) (by omega)).h2 | exact ((hB).off _ (by omega) (by omega)).h3 | exact fun e => absurd ((hg).inj _ _ (by omega) (by omega) e) (by omega)))
  exact ((cert_Y2 (l := g 3) (q0 := B 2) (q1 := B 1) (q2 := g 2) (q3 := g 1) (q4 := g 0)
    (q5 := A 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) eB2.symm eB.symm (hg.adj 1 (by omega)).symm
    (hg.adj 0 (by omega)).symm eA (hg.adj 2 (by omega)).symm).2.2.2.2).symm

omit [Fintype V] hconn hcard in
/-- An arm at `g 3` and an arm of length at least 2 at `g 1`. -/
theorem arm12' {A B : ℕ → V} {α β : ℕ} (hA : Arm T g A α (g 3)) (hB : Arm T g B β (g 1))
    (hAB : ∀ t t', 1 ≤ t → t ≤ α → 1 ≤ t' → t' ≤ β → A t ≠ B t') (h1 : 1 ≤ α) (h2 : 2 ≤ β) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  have eA : T.Adj (g 3) (A 1) := by
    have := hA.adj 0 (by omega)
    rw [hA.zero] at this
    exact this
  have eB : T.Adj (g 1) (B 1) := by
    have := hB.adj 0 (by omega)
    rw [hB.zero] at this
    exact this
  have eB2 : T.Adj (B 1) (B 2) := hB.adj 1 (by omega)
  have hm : [A 1, B 1, B 2, g 0, g 1, g 2, g 3].Nodup := by ((simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true]); (repeat' apply And.intro); (all_goals first | exact fun e => absurd ((hA).inj _ _ (by omega) (by omega) e) (by omega) | exact fun e => absurd ((hB).inj _ _ (by omega) (by omega) e) (by omega) | exact hAB _ _ (by omega) (by omega) (by omega) (by omega) | exact ((hA).off _ (by omega) (by omega)).h0 | exact ((hA).off _ (by omega) (by omega)).h1 | exact ((hA).off _ (by omega) (by omega)).h2 | exact ((hA).off _ (by omega) (by omega)).h3 | exact ((hB).off _ (by omega) (by omega)).h0 | exact ((hB).off _ (by omega) (by omega)).h1 | exact ((hB).off _ (by omega) (by omega)).h2 | exact ((hB).off _ (by omega) (by omega)).h3 | exact fun e => absurd ((hg).inj _ _ (by omega) (by omega) e) (by omega)))
  exact (cert_Y2 (l := g 0) (q0 := B 2) (q1 := B 1) (q2 := g 1) (q3 := g 2) (q4 := g 3)
    (q5 := A 1) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) eB2.symm eB.symm (hg.adj 1 (by omega))
    (hg.adj 2 (by omega)) eA (hg.adj 0 (by omega))).2.2.2.2

omit [Fintype V] hconn hcard in
/-- Arms of length at least 2 at `g 1` and at `g 2`. -/
theorem arm22 {A B : ℕ → V} {α β : ℕ} (hA : Arm T g A α (g 1)) (hB : Arm T g B β (g 2))
    (hAB : ∀ t t', 1 ≤ t → t ≤ α → 1 ≤ t' → t' ≤ β → A t ≠ B t') (h2 : 2 ≤ α) (h2' : 2 ≤ β) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  have eA : T.Adj (g 1) (A 1) := by
    have := hA.adj 0 (by omega)
    rw [hA.zero] at this
    exact this
  have eB : T.Adj (g 2) (B 1) := by
    have := hB.adj 0 (by omega)
    rw [hB.zero] at this
    exact this
  have hm : [A 1, A 2, B 1, B 2, g 0, g 1, g 2, g 3].Nodup := by ((simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true]); (repeat' apply And.intro); (all_goals first | exact fun e => absurd ((hA).inj _ _ (by omega) (by omega) e) (by omega) | exact fun e => absurd ((hB).inj _ _ (by omega) (by omega) e) (by omega) | exact hAB _ _ (by omega) (by omega) (by omega) (by omega) | exact ((hA).off _ (by omega) (by omega)).h0 | exact ((hA).off _ (by omega) (by omega)).h1 | exact ((hA).off _ (by omega) (by omega)).h2 | exact ((hA).off _ (by omega) (by omega)).h3 | exact ((hB).off _ (by omega) (by omega)).h0 | exact ((hB).off _ (by omega) (by omega)).h1 | exact ((hB).off _ (by omega) (by omega)).h2 | exact ((hB).off _ (by omega) (by omega)).h3 | exact fun e => absurd ((hg).inj _ _ (by omega) (by omega) e) (by omega)))
  exact cert_H8 (x := g 0) (s := g 1) (t := g 2) (y := g 3) (d1 := A 1) (d2 := A 2) (e1 := B 1)
    (e2 := B 2) (by ((simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false, List.nodup_nil, and_true, not_false_eq_true, eq_comm] at hm ⊢); (tauto))) (hg.adj 0 (by omega)) (hg.adj 1 (by omega))
    (hg.adj 2 (by omega)) eA (hA.adj 1 (by omega)) eB (hB.adj 1 (by omega))

/-- **The case analysis on two arms.** -/
theorem arms_adj {A B : ℕ → V} {α β a b : ℕ} (ha : a < 4) (hb : b < 4)
    (hA : Arm T g A α (g a)) (hB : Arm T g B β (g b))
    (hAB : ∀ t t', 1 ≤ t → t ≤ α → 1 ≤ t' → t' ≤ β → A t ≠ B t')
    (hsum : 3 ≤ α ∨ (a ≤ b ∧ α + β + (b - a) = 5) ∨ (b ≤ a ∧ α + β + (a - b) = 5)) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  have hBA : ∀ t t', 1 ≤ t → t ≤ β → 1 ≤ t' → t' ≤ α → B t ≠ A t' :=
    fun t t' h1 h2 h3 h4 e => hAB t' t h3 h4 h1 h2 e.symm
  by_cases h3 : 3 ≤ α
  · exact arm3 hconn hcard hg ha hA h3
  by_cases h3' : 3 ≤ β
  · exact arm3 hconn hcard hg hb hB h3'
  by_cases c1 : a = 0 ∧ 2 ≤ α
  · obtain ⟨rfl, h2⟩ := c1
    exact arm2x hconn hcard hg hA h2
  by_cases c2 : b = 0 ∧ 2 ≤ β
  · obtain ⟨rfl, h2⟩ := c2
    exact arm2x hconn hcard hg hB h2
  by_cases c3 : a = 3 ∧ 2 ≤ α
  · obtain ⟨rfl, h2⟩ := c3
    exact arm2y hconn hcard hg hA h2
  by_cases c4 : b = 3 ∧ 2 ≤ β
  · obtain ⟨rfl, h2⟩ := c4
    exact arm2y hconn hcard hg hB h2
  have hs : (a ≤ b ∧ α + β + (b - a) = 5) ∨ (b ≤ a ∧ α + β + (a - b) = 5) := by omega
  interval_cases a <;> interval_cases b <;> first
    | (exfalso; omega)
    | exact arm11 hconn hcard hg hA hB hAB (by omega) (by omega)
    | exact arm11 hconn hcard hg hB hA hBA (by omega) (by omega)
    | exact arm12 hg hA hB hAB (by omega) (by omega)
    | exact arm12 hg hB hA hBA (by omega) (by omega)
    | exact arm12' hg hA hB hAB (by omega) (by omega)
    | exact arm12' hg hB hA hBA (by omega) (by omega)
    | exact arm22 hg hA hB hAB (by omega) (by omega)
    | exact arm22 hg hB hA hBA (by omega) (by omega)

end Leaves

theorem exists_first {Q : ℕ → Prop} {i : ℕ} (h : Q i) :
    ∃ i0, i0 ≤ i ∧ Q i0 ∧ ∀ j, j < i0 → ¬ Q j := by
  classical
  exact ⟨Nat.find ⟨i, h⟩, Nat.find_min' _ h, Nat.find_spec _, fun j hj => Nat.find_min _ hj⟩

theorem exists_last {Q : ℕ → Prop} {n i : ℕ} (hi : i < n) (h : Q i) :
    ∃ i1, i ≤ i1 ∧ i1 < n ∧ Q i1 ∧ ∀ j, i1 < j → j < n → ¬ Q j := by
  obtain ⟨m, hm, hQ, hmin⟩ := exists_first (Q := fun m => Q (n - 1 - m)) (i := n - 1 - i)
    (by show Q (n - 1 - (n - 1 - i)); rw [show n - 1 - (n - 1 - i) = i by omega]; exact h)
  refine ⟨n - 1 - m, by omega, by omega, hQ, fun j hj hjn hq => ?_⟩
  refine hmin (n - 1 - j) (by omega) ?_
  show Q (n - 1 - (n - 1 - j))
  rw [show n - 1 - (n - 1 - j) = j by omega]
  exact hq

/-- A segment of a path, as a walk. -/
theorem seg_walk {G : SimpleGraph V} {k : ℕ} {f : ℕ → V} {x y : V} (hf : IsPathFn G k f x y)
    {i n : ℕ} (h : i + n < k) : ∃ w : G.Walk (f i) (f (i + n)), w.IsPath ∧ w.length = n := by
  obtain ⟨w, hw⟩ := exists_walk_fn (G := G) f n i (fun t ht => hf.adj (i + t) (by omega))
  refine ⟨w, ?_, ?_⟩
  · rw [Walk.isPath_def, hw]
    exact List.Nodup.map_on (fun s hs t ht e => by
      rw [List.mem_range] at hs ht
      have := hf.inj _ _ (by omega) (by omega) e
      omega) List.nodup_range
  · have := w.length_support
    rw [hw, List.length_map, List.length_range] at this
    omega

/-- In a forest two paths with the same ends have the same length. -/
theorem tree_len_eq {T : SimpleGraph V} (hT : T.IsAcyclic) {u v : V} (p q : T.Walk u v)
    (hp : p.IsPath) (hq : q.IsPath) : p.length = q.length := by
  have := (hT.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq⟩
  rw [show p = q from congrArg Subtype.val this]

/-- Two paths of a forest: if `R i₀` and `R i₁` lie on `g`, at positions `a'` and `b'`, then
`i₁ - i₀ = |a' - b'|`. -/
theorem idx_dist {T : SimpleGraph V} (hT : T.IsAcyclic) {k m : ℕ} {R g : ℕ → V} {a b x y : V}
    (hR : IsPathFn T k R a b) (hg : IsPathFn T m g x y) {i0 i1 a' b' : ℕ} (h01 : i0 ≤ i1)
    (hi1 : i1 < k) (ha : a' < m) (hb : b' < m) (e0 : R i0 = g a') (e1 : R i1 = g b') :
    (a' ≤ b' ∧ i1 - i0 = b' - a') ∨ (b' ≤ a' ∧ i1 - i0 = a' - b') := by
  obtain ⟨w, hw, hwl⟩ := seg_walk hR (i := i0) (n := i1 - i0) (by omega)
  have ei : i0 + (i1 - i0) = i1 := by omega
  rcases le_total a' b' with hab | hab
  · left
    refine ⟨hab, ?_⟩
    obtain ⟨q, hq, hql⟩ := seg_walk hg (i := a') (n := b' - a') (by omega)
    have eb : a' + (b' - a') = b' := by omega
    have := tree_len_eq hT (w.copy e0 (by rw [ei, e1])) (q.copy rfl (by rw [eb]))
      (by simpa using hw) (by simpa using hq)
    simpa [hwl, hql] using this
  · right
    refine ⟨hab, ?_⟩
    obtain ⟨q, hq, hql⟩ := seg_walk hg (i := b') (n := a' - b') (by omega)
    have eb : b' + (a' - b') = a' := by omega
    have := tree_len_eq hT (w.copy e0 (by rw [ei, e1])) ((q.copy rfl (by rw [eb])).reverse)
      (by simpa using hw) (by simpa using hq)
    simpa [hwl, hql] using this

section Reduction

variable [Fintype V] {T : SimpleGraph V} (hconn : T.Connected) (hcard : 7 ≤ Fintype.card V)
  {g : ℕ → V} {x y : V} (hg : IsPathFn T 4 g x y) {R : ℕ → V} {a b : V} (hR : IsPathFn T 6 R a b)

include hconn hcard hg hR

/-- The 6-path meets the path `g`. -/
theorem k6_meet (hT : T.IsAcyclic) {i c : ℕ} (hi : i < 6) (hc : c < 4) (e : R i = g c) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  obtain ⟨i0, hi0, ⟨a0, ha0, e0⟩, hmin⟩ :=
    exists_first (Q := fun j => ∃ c, c < 4 ∧ R j = g c) (i := i) ⟨c, hc, e⟩
  obtain ⟨i1, hi1, hi1n, ⟨b0, hb0, e1⟩, hmax⟩ :=
    exists_last (Q := fun j => ∃ c, c < 4 ∧ R j = g c) (n := 6) hi ⟨c, hc, e⟩
  have hoff : ∀ j, ¬ (∃ c, c < 4 ∧ R j = g c) → OffP g (R j) := fun j hj =>
    ⟨fun h => hj ⟨0, by omega, h⟩, fun h => hj ⟨1, by omega, h⟩, fun h => hj ⟨2, by omega, h⟩,
      fun h => hj ⟨3, by omega, h⟩⟩
  have hd := idx_dist hT hR hg (show i0 ≤ i1 by omega) hi1n ha0 hb0 e0 e1
  refine arms_adj hconn hcard hg (A := fun t => R (i0 - t)) (B := fun t => R (i1 + t)) (α := i0)
    (β := 5 - i1) ha0 hb0 ?_ ?_ ?_ (Or.inr (by omega))
  · refine ⟨e0, fun t ht => ?_, fun t h1 h2 => hoff _ (hmin _ (by omega)),
      fun t t' ht ht' h => ?_⟩
    · have := hR.adj (i0 - (t + 1)) (by omega)
      rw [show i0 - (t + 1) + 1 = i0 - t by omega] at this
      exact this.symm
    · have := hR.inj _ _ (by omega) (by omega) h
      omega
  · refine ⟨e1, fun t ht => hR.adj (i1 + t) (by omega),
      fun t h1 h2 => hoff _ (hmax _ (by omega) (by omega)), fun t t' ht ht' h => ?_⟩
    have := hR.inj _ _ (by omega) (by omega) h
    omega
  · intro t t' h1 h2 h3 h4 h
    have := hR.inj _ _ (by omega) (by omega) h
    omega

/-- The 6-path misses the path `g`; a shortest walk from `g 0` to it ends at `R i`, `i ≤ 2`. -/
theorem k6_disj_core (hdis : ∀ j, j < 6 → OffP g (R j)) {v : V} (Z : T.Walk (g 0) v)
    (hZ : Z.IsPath) {i : ℕ} (hi : i ≤ 2) (hv : R i = v)
    (honly : ∀ u ∈ Z.support, (∃ j, j < 6 ∧ R j = u) → u = v) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  obtain ⟨m, -, hmn, ⟨c, hc, ec⟩, hmax⟩ :=
    exists_last (Q := fun m => ∃ c, c < 4 ∧ Z.getVert m = g c) (n := Z.length + 1) (i := 0)
      (by omega) ⟨0, by omega, Z.getVert_zero⟩
  have hml : m < Z.length := by
    by_contra hge
    have hmeq : m = Z.length := by omega
    have e2 : g c = v := by rw [← ec, hmeq]; exact Z.getVert_length
    have ho := hdis i (by omega)
    rw [hv, ← e2] at ho
    interval_cases c
    · exact ho.h0 rfl
    · exact ho.h1 rfl
    · exact ho.h2 rfl
    · exact ho.h3 rfl
  obtain ⟨n, hn⟩ : ∃ n, n = Z.length - m := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → V,
      A = fun t => if t ≤ n then Z.getVert (m + t) else R (i + (t - n)) := ⟨_, rfl⟩
  have hA1 : ∀ t, t ≤ n → A t = Z.getVert (m + t) := fun t ht => by
    rw [hAdef]; exact if_pos ht
  have hA2 : ∀ t, n < t → A t = R (i + (t - n)) := fun t ht => by
    rw [hAdef]; exact if_neg (by omega)
  have hend : Z.getVert (m + n) = R i := by
    rw [show m + n = Z.length by omega, Z.getVert_length, hv]
  have hinj := hZ.getVert_injOn
  have hoffZ : ∀ t, 1 ≤ t → t ≤ n → OffP g (Z.getVert (m + t)) := fun t h1 h2 =>
    have hq := hmax (m + t) (by omega) (by omega)
    ⟨fun h => hq ⟨0, by omega, h⟩, fun h => hq ⟨1, by omega, h⟩, fun h => hq ⟨2, by omega, h⟩,
      fun h => hq ⟨3, by omega, h⟩⟩
  have hcross : ∀ t t', t ≤ n → n < t' → t' ≤ n + 3 → A t ≠ A t' := by
    intro t t' ht ht' ht'' h
    rw [hA1 t ht, hA2 t' ht'] at h
    have h' := honly _ (Z.getVert_mem_support (m + t)) ⟨i + (t' - n), by omega, h.symm⟩
    have e2 : R (i + (t' - n)) = R i := by rw [← h, h', hv]
    have := hR.inj _ _ (by omega) (by omega) e2
    omega
  refine arms_adj hconn hcard hg (A := A) (B := fun _ => g c) (α := n + 3) (β := 0) hc hc ?_
    ⟨rfl, fun t ht => absurd ht (by omega), fun t h1 h2 => absurd h1 (by omega),
      fun t t' ht ht' _ => by omega⟩
    (fun t t' _ _ h3 h4 => absurd h3 (by omega)) (Or.inl (by omega))
  refine ⟨by rw [hA1 0 (by omega)]; exact ec, fun t ht => ?_, fun t h1 h2 => ?_,
    fun t t' ht ht' h => ?_⟩
  · rcases lt_trichotomy t n with h | h | h
    · rw [hA1 t (by omega), hA1 (t + 1) (by omega)]
      exact Z.adj_getVert_succ (by omega)
    · rw [hA1 t (by omega), hA2 (t + 1) (by omega), h, hend, show n + 1 - n = 1 by omega]
      exact hR.adj i (by omega)
    · rw [hA2 t h, hA2 (t + 1) (by omega), show t + 1 - n = t - n + 1 by omega]
      exact hR.adj (i + (t - n)) (by omega)
  · rcases Nat.lt_or_ge n t with h | h
    · rw [hA2 t h]; exact hdis _ (by omega)
    · rw [hA1 t h]; exact hoffZ t h1 h
  · rcases Nat.lt_or_ge n t with h1 | h1 <;> rcases Nat.lt_or_ge n t' with h2 | h2
    · rw [hA2 t h1, hA2 t' h2] at h
      have := hR.inj _ _ (by omega) (by omega) h
      omega
    · exact absurd h.symm (hcross t' t h2 h1 ht)
    · exact absurd h (hcross t t' h1 h2 ht')
    · rw [hA1 t h1, hA1 t' h2] at h
      have := hinj (show m + t ≤ Z.length by omega) (show m + t' ≤ Z.length by omega) h
      omega

end Reduction

/-- The 6-path misses the path `g`. -/
theorem k6_disj [Fintype V] {T : SimpleGraph V} (hconn : T.Connected) (hcard : 7 ≤ Fintype.card V)
    {g : ℕ → V} {x y : V} (hg : IsPathFn T 4 g x y) {R : ℕ → V} {a b : V}
    (hR : IsPathFn T 6 R a b) (hdis : ∀ j, j < 6 → OffP g (R j)) :
    (proc 6 T 3).Adj (g 0) (g 3) := by
  obtain ⟨v, Z, hZ, ⟨i, hi, hiv⟩, honly, -⟩ :=
    exists_shortest_to hconn (fun v => ∃ i, i < 6 ∧ R i = v) ⟨0, by omega, rfl⟩ (g 0)
  rcases Nat.lt_or_ge i 3 with h | h
  · exact k6_disj_core hconn hcard hg hR hdis Z hZ (by omega) hiv honly
  · refine k6_disj_core hconn hcard hg hR.reverse (fun j hj => hdis _ (by omega)) Z hZ
      (i := 5 - i) (by omega) ?_ (fun u hu ⟨j, hj, e⟩ => honly u hu ⟨6 - 1 - j, by omega, e⟩)
    show R (6 - 1 - (5 - i)) = v
    rw [show 6 - 1 - (5 - i) = i by omega]
    exact hiv

end Cycbp

open Cycbp
open SimpleGraph
universe u
variable {V : Type u}

/-- **Lemma K6.** In a tree with at least 7 vertices and a 6-path, the ends of a path with 4
vertices are adjacent after 3 rounds. -/
theorem solution [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (hcard : 7 ≤ Fintype.card V)
    {R : ℕ → V} {a b : V} (hR : IsPathFn T 6 R a b) {g : ℕ → V} {x y : V}
    (hg : IsPathFn T 4 g x y) : (proc 6 T 3).Adj (g 0) (g 3) := by
  by_cases h : ∃ i c, i < 6 ∧ c < 4 ∧ R i = g c
  · obtain ⟨i, c, hi, hc, e⟩ := h
    exact k6_meet hT.connected hcard hg hR hT.isAcyclic hi hc e
  · push Not at h
    exact k6_disj hT.connected hcard hg hR (fun j hj =>
      ⟨h j 0 hj (by omega), h j 1 hj (by omega), h j 2 hj (by omega), h j 3 hj (by omega)⟩)
