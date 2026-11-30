-- Prove2me | Definitions.hex_0e.hex_a1.Def_MAH_D_L53Dfs
-- name    : MAH_D_L53Dfs
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T12:38:51.521263+00:00
-- url     : https://prove2.me/theorems/0ea1a514-f210-4d46-91a7-c317ea4d4fbc
-- title:
--   Supporting development: L53Dfs
-- statement:
--   Supporting development `L53Dfs` for the formalization of Hoza, *Multi-Access Randomness Saves Space, Even for Halting Algorithms* (STOC 2027 submission #92): definitions together with their verified lemmas, packaged as one sorry-free module so that the main proofs stay within the verification time limit.
--
--   Lemma 5.3, part 1: stackless depth-first search of a finite in-tree
--
--   A partial parent map `par` with a root `ρ` (`par ρ = none`) defines the tree of nodes from which
--   `ρ` is reached by following `par`. Children of a node are ordered by a key; `nx u k` is the child
--   of `u` of least key `≥ k`. The stackless DFS (Sipser) walks this tree keeping only the current
--   node and a mode bit (`false` = going down, `true` = going up). On a finite set of nodes it returns
--   to `(ρ, true)` (a fixed point) after visiting every tree node in down-mode, and it only visits tree
--   nodes.
--
--   **Formalization Note** This module is infrastructure (register and tree programs, their compilation to the three-tape machine of Definition 2.1, and the probabilistic analysis of the random-tape stack of §5.2); it contains no unproved statements.
-- source:
--   Hoza, STOC 2027 submission #92, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf

import Mathlib

/-!
# Lemma 5.3, part 1: stackless depth-first search of a finite in-tree

A partial parent map `par` with a root `ρ` (`par ρ = none`) defines the tree of nodes from which
`ρ` is reached by following `par`. Children of a node are ordered by a key; `nx u k` is the child
of `u` of least key `≥ k`. The stackless DFS (Sipser) walks this tree keeping only the current
node and a mode bit (`false` = going down, `true` = going up). On a finite set of nodes it returns
to `(ρ, true)` (a fixed point) after visiting every tree node in down-mode, and it only visits tree
nodes.
-/

namespace MultiAccessLogspace.Halting.Prog.L53

section DFS

variable {V : Type*} (par : V → Option V)

/-- The ancestor `n` levels up. -/
def parIter : ℕ → V → Option V
  | 0, v => some v
  | n + 1, v => (par v).bind (parIter n)

/-- `v` lies in the tree of `ρ`. -/
def InTree (ρ v : V) : Prop := ∃ n, parIter par n v = some ρ

/-- `w` is a descendant of `c` (or `c` itself). -/
def Desc (w c : V) : Prop := ∃ n, parIter par n w = some c

theorem parIter_add (a b : ℕ) (v : V) :
    parIter par (a + b) v = (parIter par a v).bind (parIter par b) := by
  induction a generalizing v with
  | zero => simp [parIter]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [parIter]
    cases par v with
    | none => rfl
    | some p => simp [ih]

theorem parIter_one (v : V) : parIter par 1 v = par v := by
  simp [parIter]

theorem parIter_root_succ {ρ : V} (hρ : par ρ = none) (n : ℕ) : parIter par (n + 1) ρ = none := by
  simp [parIter, hρ]

theorem InTree.of_child {ρ c u : V} (hc : par c = some u) (hu : InTree par ρ u) : InTree par ρ c := by
  obtain ⟨n, hn⟩ := hu
  exact ⟨n + 1, by simp [parIter, hc, hn]⟩

theorem InTree.parent {ρ u p : V} (hρ : par ρ = none) (hu : InTree par ρ u) (hp : par u = some p) :
    InTree par ρ p := by
  obtain ⟨n, hn⟩ := hu
  cases n with
  | zero =>
    simp [parIter] at hn; subst hn; rw [hρ] at hp; cases hp
  | succ n => exact ⟨n, by simpa [parIter, hp] using hn⟩

theorem iter_cycle {u : V} {q : ℕ} (hq : parIter par q u = some u) (t : ℕ) :
    parIter par (q * t) u = some u := by
  induction t with
  | zero => simp [parIter]
  | succ t ih => rw [Nat.mul_succ, parIter_add, ih]; simpa using hq

theorem no_cycle {ρ u : V} (hρ : par ρ = none) (hu : InTree par ρ u) {q : ℕ} (hq1 : 1 ≤ q)
    (hq : parIter par q u = some u) : False := by
  obtain ⟨n, hn⟩ := hu
  have h1 := iter_cycle par hq (n + 1)
  have hle : n + 1 ≤ q * (n + 1) := Nat.le_mul_of_pos_left _ hq1
  obtain ⟨s, hs⟩ : ∃ s, q * (n + 1) = n + (s + 1) := ⟨q * (n + 1) - n - 1, by omega⟩
  rw [hs, parIter_add, hn] at h1
  simp [parIter_root_succ par hρ] at h1

/-- A proper descendant of `c` lies below some child of `c`. -/
theorem desc_child {w c : V} {n : ℕ} (hn : parIter par (n + 1) w = some c) :
    ∃ c', par c' = some c ∧ Desc par w c' := by
  induction n generalizing w with
  | zero => exact ⟨w, by simpa [parIter] using hn, 0, rfl⟩
  | succ n ih =>
    cases hp : par w with
    | none => simp [parIter, hp] at hn
    | some p =>
      have : parIter par (n + 1) p = some c := by simpa [parIter, hp] using hn
      obtain ⟨c', hc', k, hk⟩ := ih this
      exact ⟨c', hc', k + 1, by simp [parIter, hp, hk]⟩

variable (key : V → ℕ) (nx : V → ℕ → Option V)

/-- The state reached by searching the children of `u` from key `k`. -/
def pos (u : V) (k : ℕ) : V × Bool :=
  match nx u k with
  | some c => (c, false)
  | none => (u, true)

/-- One step of the stackless DFS. -/
def dstep : V × Bool → V × Bool
  | (u, false) => pos nx u 0
  | (u, true) => match par u with
    | none => (u, true)
    | some p => pos nx p (key u + 1)

/-- The hypotheses of the DFS theorem. -/
structure DfsOK (ρ : V) (S : Finset V) (KB : ℕ) : Prop where
  root : par ρ = none
  nx_some : ∀ u k c, nx u k = some c → par c = some u ∧ k ≤ key c ∧
    ∀ c', par c' = some u → k ≤ key c' → key c ≤ key c'
  nx_none : ∀ u k, nx u k = none → ∀ c', par c' = some u → key c' < k
  inj : ∀ u c c', par c = some u → par c' = some u → key c = key c' → c = c'
  memS : ∀ c u, par c = some u → c ∈ S
  rootS : ρ ∈ S
  keyB : ∀ c u, par c = some u → key c < KB

/-- Reachability under `dstep`. -/
def Reach (s t : V × Bool) : Prop := ∃ i, (dstep par key nx)^[i] s = t

variable {par key nx}

theorem Reach.refl (s : V × Bool) : Reach par key nx s s := ⟨0, rfl⟩

theorem Reach.trans {s t r : V × Bool} (h1 : Reach par key nx s t) (h2 : Reach par key nx t r) :
    Reach par key nx s r := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  exact ⟨j + i, by rw [Function.iterate_add_apply, hi, hj]⟩

theorem Reach.step {s t : V × Bool} (h : Reach par key nx (dstep par key nx s) t) :
    Reach par key nx s t := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i + 1, by rw [Function.iterate_succ_apply, hi]⟩

theorem InTree.memS {ρ : V} {S : Finset V} {KB : ℕ} (H : DfsOK par key nx ρ S KB) {u : V}
    (hu : InTree par ρ u) : u ∈ S := by
  obtain ⟨n, hn⟩ := hu
  cases n with
  | zero => simp [parIter] at hn; rw [hn]; exact H.rootS
  | succ n =>
    cases hp : par u with
    | none => simp [parIter, hp] at hn
    | some p => exact H.memS u p hp

open Classical in
/-- The size of the subtree of `u`. -/
noncomputable def subSize (q : V → Option V) (S : Finset V) (u : V) : ℕ :=
  (S.filter fun w => Desc q w u).card

theorem subSize_lt {ρ : V} {S : Finset V} {KB : ℕ} (H : DfsOK par key nx ρ S KB) {u c : V}
    (hu : InTree par ρ u) (hc : par c = some u) : subSize par S c < subSize par S u := by
  classical
  unfold subSize
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨u, ?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_filter] at hw ⊢
    obtain ⟨hwS, k, hk⟩ := hw
    exact ⟨hwS, k + 1, by rw [parIter_add, hk]; simpa [parIter] using hc⟩
  · simp only [Finset.mem_filter]
    exact ⟨hu.memS H, 0, rfl⟩
  · simp only [Finset.mem_filter, not_and]
    rintro - ⟨k, hk⟩
    exact no_cycle par H.root hu (q := k + 1) (by omega)
      (by rw [parIter_add, hk]; simpa [parIter] using hc)

theorem claim {ρ : V} {S : Finset V} {KB : ℕ} (H : DfsOK par key nx ρ S KB) :
    ∀ u, InTree par ρ u → ∀ k0, Reach par key nx (pos nx u k0) (u, true) ∧
      ∀ c w, par c = some u → k0 ≤ key c → Desc par w c → Reach par key nx (pos nx u k0) (w, false) := by
  intro u
  induction hμ : subSize par S u using Nat.strong_induction_on generalizing u with
  | _ μ ihO =>
  intro hu k0
  induction hk : KB - k0 using Nat.strong_induction_on generalizing k0 with
  | _ κ ihI =>
  cases hnx : nx u k0 with
  | none =>
    refine ⟨by simp [pos, hnx]; exact Reach.refl _, fun c w hc hkc _ => ?_⟩
    have := H.nx_none u k0 hnx c hc; omega
  | some c =>
    obtain ⟨hc, hkc, hmin⟩ := H.nx_some u k0 c hnx
    have hpos : pos nx u k0 = (c, false) := by simp [pos, hnx]
    rw [hpos]
    have hcT : InTree par ρ c := hu.of_child par hc
    have hlt : subSize par S c < μ := hμ ▸ subSize_lt H hu hc
    obtain ⟨hOc, hOv⟩ := ihO _ hlt c rfl hcT 0
    have hkB := H.keyB c u hc
    obtain ⟨hI1, hI2⟩ := ihI (KB - (key c + 1)) (by omega) (key c + 1) rfl
    have hdown : dstep par key nx (c, false) = pos nx c 0 := rfl
    have hup : dstep par key nx (c, true) = pos nx u (key c + 1) := by simp [dstep, hc]
    have hcu : Reach par key nx (c, false) (pos nx u (key c + 1)) :=
      Reach.step (by rw [hdown]; exact hOc.trans (Reach.step (by rw [hup]; exact Reach.refl _)))
    refine ⟨hcu.trans hI1, fun c' w hc' hkc' hw => ?_⟩
    have hle := hmin c' hc' hkc'
    rcases Nat.lt_or_ge (key c) (key c') with hgt | hge
    · exact hcu.trans (hI2 c' w hc' (by omega) hw)
    · have hcc : c' = c := H.inj u c' c hc' hc (by omega)
      subst hcc
      obtain ⟨n, hn⟩ := hw
      cases n with
      | zero => simp [parIter] at hn; rw [hn]; exact Reach.refl _
      | succ n =>
        obtain ⟨c'', hc'', hw''⟩ := desc_child par hn
        exact Reach.step (by rw [hdown]; exact hOv c'' w hc'' (Nat.zero_le _) hw'')

theorem dfs_main {ρ : V} {S : Finset V} {KB : ℕ} (H : DfsOK par key nx ρ S KB) :
    (∃ N, (dstep par key nx)^[N] (ρ, false) = (ρ, true)) ∧
    (∀ w, InTree par ρ w → ∃ i, (dstep par key nx)^[i] (ρ, false) = (w, false)) ∧
    (∀ i, InTree par ρ ((dstep par key nx)^[i] (ρ, false)).1) := by
  have hρT : InTree par ρ ρ := ⟨0, rfl⟩
  obtain ⟨hC1, hC2⟩ := claim H ρ hρT 0
  have hdown : dstep par key nx (ρ, false) = pos nx ρ 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · exact Reach.step (by rw [hdown]; exact hC1)
  · intro w hw
    obtain ⟨n, hn⟩ := hw
    cases n with
    | zero => simp [parIter] at hn; subst hn; exact ⟨0, rfl⟩
    | succ n =>
      obtain ⟨c, hc, hwc⟩ := desc_child par hn
      exact Reach.step (by rw [hdown]; exact hC2 c w hc (Nat.zero_le _) hwc)
  · intro i
    induction i with
    | zero => exact hρT
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      generalize (dstep par key nx)^[i] (ρ, false) = s at ih
      obtain ⟨u, b⟩ := s
      have pos_in : ∀ p k, InTree par ρ p → InTree par ρ (pos nx p k).1 := by
        intro p k hp
        unfold pos
        cases h : nx p k with
        | none => exact hp
        | some c => exact hp.of_child par (H.nx_some p k c h).1
      cases b with
      | false => exact pos_in u 0 ih
      | true =>
        simp only [dstep]
        cases hp : par u with
        | none => exact ih
        | some p => exact pos_in p _ (ih.parent par H.root hp)

theorem dstep_root {ρ : V} (hρ : par ρ = none) : dstep par key nx (ρ, true) = (ρ, true) := by
  simp [dstep, hρ]

theorem iterate_root {ρ : V} (hρ : par ρ = none) (k : ℕ) :
    (dstep par key nx)^[k] (ρ, true) = (ρ, true) :=
  Function.iterate_fixed (dstep_root hρ) k

end DFS

end MultiAccessLogspace.Halting.Prog.L53


