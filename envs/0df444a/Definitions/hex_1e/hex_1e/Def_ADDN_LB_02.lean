-- Prove2me | Definitions.hex_1e.hex_1e.Def_ADDN_LB_02
-- name    : ADDN_LB_02
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:54:14.244712+00:00
-- url     : https://prove2.me/theorems/1e1efc45-a087-5fcc-9d99-199a8a4c2c16
-- title:
--   ADDN library part LB-2
-- statement:
--   Part 2 of the linear chain `LB` of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.LowerSeveralCycles`, `Counting.LowerSeveralInitialGraph`, `Counting.LowerAllLeaders`, `Counting.LowerOneLeader`, `Counting.FixedLeaders`, `Counting.LowerSeveralTimeline`, `Counting.LowerSeveralFinal`, `Counting.LowerSeveralSchedule`, `Counting.LowerSeveralInitialSteps`, `Counting.LowerSeveralInitial`, `Counting.LowerSeveral` in dependency order, each wrapped in its own section. Each part imports only the previous part.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_98.hex_32.Def_ADDN_LB_01

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralCycles
open DirectedCounting
open scoped BigOperators
def edge (n : Nat) (u v : Fin n) : Nat := if finRotate n u = v then 1 else 0
theorem degree (n : Nat) (u : Fin n) : (∑v, edge n u v) = 1 := by
  simp [edge]
theorem incoming_eq {A : Type} (n : Nat) (state : Fin n → A) (v : Fin n) :
    incoming (edge n) state v = {state ((finRotate n).symm v)} := by
  classical
  unfold incoming
  simp only [edge, Equiv.apply_eq_iff_eq_symm_apply]
  calc
    _ = ∑u : Fin n, if u = (finRotate n).symm v then ({state u} : Multiset A) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      split_ifs <;> simp
    _ = _ := by simp
theorem rotate_castSucc (n : Nat) (i : Fin n) :
    finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
theorem connected (n : Nat) : StronglyConnected (fun u v ↦ 0 < edge n u v) := by
  cases n with
  | zero => intro u; exact Fin.elim0 u
  | succ n =>
      have fromZero : ∀v : Fin (n + 1), Relation.ReflTransGen (fun u v ↦ 0 < edge (n + 1) u v) 0 v := by
        intro v
        induction v using Fin.induction with
        | zero => exact .refl
        | succ i ih => exact ih.tail (by simp [edge])
      have toZero : ∀v : Fin (n + 1), Relation.ReflTransGen (fun u v ↦ 0 < edge (n + 1) u v) v 0 := by
        intro v
        induction v using Fin.reverseInduction with
        | last => exact .single (by simp [edge])
        | cast i ih => exact ih.head (by simp [edge])
      exact fun u v ↦ (toZero u).trans (fromZero v)
theorem loopless (n : Nat) (atLeastTwo : 2 ≤ n) (u : Fin n) : edge n u u = 0 := by
  have hne : finRotate n u ≠ u := by
    cases n with
    | zero => omega
    | succ n =>
        by_cases hu : u.val < n
        · have heq := finRotate_of_lt hu
          intro hfix
          have hv := congrArg Fin.val (heq.symm.trans hfix)
          change u.val + 1 = u.val at hv
          omega
        · have hlast : u = Fin.last n := by apply Fin.ext; simp; omega
          rw [hlast, finRotate_last]
          intro hfix
          have hv := congrArg Fin.val hfix
          simp only [Fin.val_zero, Fin.val_last] at hv
          omega
  exact if_neg hne
theorem multiplicity (n : Nat) (u v : Fin n) : edge n u v ≤ 1 := by
  simp only [edge]
  split_ifs <;> omega
theorem rotate_of_next (n : Nat) (u v : Fin n) (consecutive : u.val + 1 = v.val) :
    finRotate n u = v := by
  cases n with
  | zero => exact Fin.elim0 u
  | succ n =>
      have hu : u.val < n := by omega
      have h := finRotate_of_lt hu
      exact h.trans (Fin.ext consecutive)
end Counting.LowerSeveralCycles
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralInitial
open DirectedCounting LowerSeveralPhases
def cycleStar (ell q : Nat) : (Fin ell ⊕ Fin q) → (Fin ell ⊕ Fin q) → Nat
  | .inl _, .inl _ => 0
  | .inl _, .inr v => if v.val = 0 then 1 else 0
  | .inr u, .inl _ => if u.val = 0 then 1 else 0
  | .inr u, .inr v => LowerSeveralCycles.edge q u v
theorem sum_at_zero {A : Type} [AddCommMonoid A] (q : Nat) (hq : 0 < q) (a : Fin q → A) :
    (∑ v : Fin q, if v.val = 0 then a v else 0) = a ⟨0, hq⟩ := by
  have eq : ∀ v : Fin q, v.val = 0 ↔ v = ⟨0, hq⟩ := by intro v; simp [Fin.ext_iff]
  simp only [eq]
  simp
theorem cycleStar_leader_degree (ell q : Nat) (hq : 0 < q) (l : Fin ell) :
    (∑ v, cycleStar ell q (.inl l) v) = 1 := by
  rw [Fintype.sum_sum_type]
  simpa only [cycleStar, Finset.sum_const_zero, zero_add] using sum_at_zero q hq (fun _ => (1 : Nat))
theorem cycleStar_nonleader_degree (ell q : Nat) (u : Fin q) :
    (∑ v, cycleStar ell q (.inr u) v) = (if u.val = 0 then ell else 0) + 1 := by
  rw [Fintype.sum_sum_type]
  simp [cycleStar, LowerSeveralCycles.degree]
theorem cycleStar_leader_incoming {A : Type} (ell q : Nat) (hq : 0 < q)
    (state : Fin ell ⊕ Fin q → A) (l : Fin ell) :
    incoming (cycleStar ell q) state (.inl l) = {state (.inr ⟨0, hq⟩)} := by
  unfold incoming
  rw [Fintype.sum_sum_type]
  simp only [cycleStar, Multiset.replicate_zero, Finset.sum_const_zero, zero_add]
  calc
    _ = ∑ v : Fin q, if v.val = 0 then ({state (.inr v)} : Multiset A) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp
    _ = _ := sum_at_zero q hq _
theorem cycleStar_nonleader_incoming {A : Type} (ell q : Nat)
    (state : Fin ell ⊕ Fin q → A) (v : Fin q) :
    incoming (cycleStar ell q) state (.inr v) =
      (if v.val = 0 then ∑ l : Fin ell, ({state (.inl l)} : Multiset A) else 0) +
      {state (.inr ((finRotate q).symm v))} := by
  unfold incoming
  rw [Fintype.sum_sum_type]
  have hcycle := LowerSeveralCycles.incoming_eq q (fun u => state (.inr u)) v
  unfold incoming at hcycle
  dsimp only [cycleStar]
  rw [hcycle]
  by_cases hv : v.val = 0 <;> simp [hv]
theorem cycleStar_connected (ell q : Nat) (hq : 0 < q) :
    StronglyConnected (fun u v => 0 < cycleStar ell q u v) := by
  let z : Fin q := ⟨0, hq⟩
  have cycle : ∀ u v : Fin q, Relation.ReflTransGen
      (fun a b => 0 < cycleStar ell q a b) (.inr u) (.inr v) := by
    intro u v
    induction LowerSeveralCycles.connected q u v with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail edge
  have toZero : ∀ u, Relation.ReflTransGen
      (fun a b => 0 < cycleStar ell q a b) u (.inr z) := by
    intro u
    cases u with
    | inl l => exact .single (by simp [cycleStar, z])
    | inr u => exact cycle u z
  have fromZero : ∀ v, Relation.ReflTransGen
      (fun a b => 0 < cycleStar ell q a b) (.inr z) v := by
    intro v
    cases v with
    | inl l => exact .single (by simp [cycleStar, z])
    | inr v => exact cycle z v
  exact fun u v => (toZero u).trans (fromZero v)
theorem cycleStar_valid (k q : Nat) (hq : 2 ≤ q) : RoundValid (cycleStar (k + 2) q) (k + 2) where
  connected := cycleStar_connected _ _ (by omega)
  loopless := by
    intro u
    cases u with
    | inl _ => rfl
    | inr u => exact LowerSeveralCycles.loopless q hq u
  multiplicity := by
    intro u v
    cases u <;> cases v <;> simp only [cycleStar]
    · omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · exact (LowerSeveralCycles.multiplicity _ _ _).trans (by omega)
  degree := by
    intro u
    have hone : 1 ≤ (k + 2) ^ 2 := by
      simpa using Nat.pow_le_pow_left (show 1 ≤ k + 2 by omega) 2
    cases u with
    | inl l => rw [cycleStar_leader_degree _ _ (by omega)]; exact hone
    | inr u => rw [cycleStar_nonleader_degree]; split_ifs <;> nlinarith
variable {n : Nat}
def ringEquiv {N : Type} (e : N ≃ Fin n) (k g : Nat) :
    LowerSeveralRelay.Vertex (Leaders k) N g ≃ (Leaders k ⊕ Fin (g + n)) :=
  (Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumComm _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) e).trans finSumFinEquiv)))
@[simp] theorem ringEquiv_leader {N : Type} (e : N ≃ Fin n) (k g : Nat) (l : Leaders k) :
    ringEquiv e k g (.inl (.inl l)) = .inl l := rfl
@[simp] theorem ringEquiv_nonleader {N : Type} (e : N ≃ Fin n) (k g : Nat) (v : N) :
    ringEquiv e k g (.inl (.inr v)) = .inr (Fin.natAdd g (e v)) := rfl
@[simp] theorem ringEquiv_relay {N : Type} (e : N ≃ Fin n) (k g : Nat) (j : Fin g) :
    ringEquiv e k g (.inr j) = .inr (j.castAdd n) := rfl
@[simp] theorem ringEquiv_symm_leader {N : Type} (e : N ≃ Fin n) (k g : Nat) (l : Leaders k) :
    (ringEquiv e k g).symm (.inl l) = .inl (.inl l) := by
  exact (ringEquiv e k g).symm_apply_apply (.inl (.inl l))
def unitFin : Unit ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ()
  left_inv u := by cases u; rfl
  right_inv _ := Subsingleton.elim _ _
def delayGraph {N : Type} (e : N ≃ Fin n) (k g : Nat) :=
  relabel (ringEquiv e k g) (cycleStar (k + 2) (g + n))
theorem delayGraph_valid {N : Type} [Fintype N] (e : N ≃ Fin n) (k g : Nat)
    (hg : 0 < g) (hn : 0 < n) : RoundValid (delayGraph e k g) (k + 2) :=
  relabel_valid _ _ _ (cycleStar_valid k (g + n) (by omega))
def initialSmall (k g : Nat) : Small k g → Small k g → Nat :=
  if 0 < g then delayGraph unitFin k g else firstSmall k g
def initialLarge (k g : Nat) : Large k g → Large k g → Nat :=
  if 0 < g then delayGraph (Equiv.refl (Leaders k)) k g else firstLarge k g 0
theorem initialSmall_valid (k g : Nat) : RoundValid (initialSmall k g) (k + 2) := by
  unfold initialSmall
  split_ifs with hg
  · exact delayGraph_valid _ _ _ hg (by omega)
  · exact firstSmall_valid k g
theorem initialLarge_valid (k g : Nat) : RoundValid (initialLarge k g) (k + 2) := by
  unfold initialLarge
  split_ifs with hg
  · exact delayGraph_valid _ _ _ hg (by omega)
  · exact firstLarge_valid k g 0
end Counting.LowerSeveralInitial
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerAllLeaders
open DirectedCounting
open scoped BigOperators
def edge (n : Nat) (u v : Fin n) : Nat :=
  if u.val + 1 = v.val ∨ v.val + 1 = u.val then 1 else 0
def network (n : Nat) : Nat → Fin n → Fin n → Nat := fun _ ↦ edge n
def allLeaders (k : Nat) : Fin (k + 1) → Bool := fun _ ↦ true
def extendedLeaders (k : Nat) (v : Fin (k + 1 + 1)) : Bool :=
  decide (v.val < k + 1)
@[simp] theorem edge_castSucc (n : Nat) (u v : Fin n) :
    edge (n + 1) u.castSucc v.castSucc = edge n u v := rfl
@[simp] theorem extendedLeaders_castSucc (k : Nat) (v : Fin (k + 1)) :
    extendedLeaders k v.castSucc = true := by
  simp [extendedLeaders, v.isLt]
theorem path_stronglyConnected (k : Nat) :
    StronglyConnected (fun u v : Fin (k + 1) ↦ 0 < edge (k + 1) u v) := by
  have fromZero : ∀ v : Fin (k + 1),
      Relation.ReflTransGen (fun u v ↦ 0 < edge (k + 1) u v) 0 v := by
    intro v
    induction v using Fin.induction with
    | zero => exact .refl
    | succ i ih =>
        exact ih.tail (by simp [edge])
  have toZero : ∀ v : Fin (k + 1),
      Relation.ReflTransGen (fun u v ↦ 0 < edge (k + 1) u v) v 0 := by
    intro v
    induction v using Fin.induction with
    | zero => exact .refl
    | succ i ih =>
        exact ih.head (by simp [edge])
  exact fun u v ↦ (toZero u).trans (fromZero v)
theorem edge_last_zero (k : Nat) (v : Fin (k + 1)) (hv : v.val < k) :
    edge (k + 1 + 1) (Fin.last (k + 1)) v.castSucc = 0 ∧
    edge (k + 1 + 1) v.castSucc (Fin.last (k + 1)) = 0 := by
  simp only [edge, Fin.val_last, Fin.val_castSucc]
  constructor <;> split_ifs <;> omega
theorem same_degree (k : Nat) (v : Fin (k + 1)) (hv : v.val < k) :
    (∑ u, edge (k + 1) v u) =
      ∑ u, edge (k + 1 + 1) v.castSucc u := by
  symm
  rw [Fin.sum_univ_castSucc]
  simp [edge_last_zero k v hv]
theorem same_incoming {A : Type} (k : Nat) (v : Fin (k + 1)) (hv : v.val < k)
    (left : Fin (k + 1) → A) (right : Fin (k + 1 + 1) → A)
    (equalNeighbors : ∀ u : Fin (k + 1), 0 < edge (k + 1) u v →
      left u = right u.castSucc) :
    incoming (edge (k + 1)) left v =
      incoming (edge (k + 1 + 1)) right v.castSucc := by
  classical
  unfold incoming
  symm
  rw [Fin.sum_univ_castSucc]
  rw [(edge_last_zero k v hv).1]
  simp only [Multiset.replicate_zero, add_zero, edge_castSucc]
  apply Finset.sum_congr rfl
  intro u _
  by_cases he : 0 < edge (k + 1) u v
  · rw [equalNeighbors u he]
  · have hz : edge (k + 1) u v = 0 := by omega
    simp [hz]
theorem common_prefix (k time : Nat) (v : Fin (k + 1)) (hcone : v.val + time ≤ k) :
    history (network (k + 1)) (allLeaders k) time v =
      history (network (k + 1 + 1)) (extendedLeaders k) time v.castSucc := by
  induction time generalizing v with
  | zero => simp [history, allLeaders]
  | succ time ih =>
      have hv : v.val < k := by omega
      apply Prod.ext (ih v (by omega))
      apply Prod.ext (same_degree k v hv)
      apply same_incoming k v hv
      intro u hedge
      have hunear : u.val ≤ v.val + 1 := by
        unfold edge at hedge
        split_ifs at hedge with h
        · rcases h with h | h <;> omega
        · omega
      exact ih u (by omega)
theorem endpoint_common_prefix (k : Nat) :
    history (network (k + 1)) (allLeaders k) k 0 =
      history (network (k + 1 + 1)) (extendedLeaders k) k 0 := by
  exact common_prefix k k 0 (by simp)
theorem endpoint_active_at_n_sub_one {State : Type} (P : Protocol State) (k : Nat)
    (safeSmall : ∀ s m,
      P.trace (k + 1) (network (k + 1)) (allLeaders k) k 0 = .halted s m → m = k + 1)
    (safeLarge : ∀ s m,
      P.trace (k + 1) (network (k + 1 + 1)) (extendedLeaders k) k 0 = .halted s m →
      m = k + 1 + 1) :
    ∃ s, P.trace (k + 1) (network (k + 1)) (allLeaders k) k 0 = .active s := by
  apply P.common_history_prevents_halting (k + 1)
    (network (k + 1)) (network (k + 1 + 1)) (allLeaders k) (extendedLeaders k) k 0 0
    (endpoint_common_prefix k)
  · simp
  · simpa using safeSmall
  · simpa using safeLarge
@[simp] theorem small_leaderCount (k : Nat) :
    Counting.leaderCount (allLeaders k) = k + 1 := by
  simp [Counting.leaderCount, allLeaders]
@[simp] theorem large_leaderCount (k : Nat) :
    Counting.leaderCount (extendedLeaders k) = k + 1 := by
  classical
  unfold Counting.leaderCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_castSucc]
  have hbound : ∀ v : Fin (k + 1), v.val ≤ k := fun v ↦ by omega
  simp [extendedLeaders, hbound]
theorem small_admissible (k : Nat) :
    Admissible (k + 1) (network (k + 1)) (allLeaders k) where
  positive := by omega
  leaders := small_leaderCount k
  connected := fun _ _ ↦ path_stronglyConnected k
theorem large_admissible (k : Nat) :
    Admissible (k + 1) (network (k + 1 + 1)) (extendedLeaders k) where
  positive := by omega
  leaders := large_leaderCount k
  connected := fun _ _ ↦ path_stronglyConnected (k + 1)
theorem all_leaders_lower_bound {State : Type} (P : Protocol State)
    (correct : P.SolvesCounting) (k : Nat) :
    ∃ s, P.trace (k + 1) (network (k + 1)) (allLeaders k) k 0 = .active s := by
  apply universal_lower_bound P correct (k + 1)
    (network (k + 1)) (network (k + 1 + 1)) (allLeaders k) (extendedLeaders k)
    (small_admissible k) (large_admissible k) k 0 0
  · simp
  · exact endpoint_common_prefix k
theorem endpoint_halt_round_ge_order {State : Type} (P : Protocol State)
    (correct : P.SolvesCounting) (k time : Nat) (state : State) (output : Nat)
    (halted : P.trace (k + 1) (network (k + 1)) (allLeaders k) time 0 =
      .halted state output) : k + 1 ≤ time := by
  by_contra h
  have ht : time ≤ k := by omega
  obtain ⟨activeState, hactive⟩ := all_leaders_lower_bound P correct k
  have hlate := P.halted_forever (k + 1) (network (k + 1)) (allLeaders k)
    time 0 state output halted (k - time)
  have heq : time + (k - time) = k := by omega
  rw [heq, hactive] at hlate
  cases hlate
end Counting.LowerAllLeaders
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerOneLeader
open DirectedCounting
open scoped BigOperators
def edge (k : Nat) (u v : Fin (k + 2)) : Nat :=
  (if u.val + 1 = v.val then 1 else 0) +
  (if v.val + 1 = u.val then 1 else 0) +
  (if u.val = k + 1 ∧ v.val = k + 1 then 1 else 0)
def network (k : Nat) : Nat → Fin (k + 2) → Fin (k + 2) → Nat := fun _ ↦ edge k
def leader (k : Nat) (v : Fin (k + 2)) : Bool := decide (v.val = 0)
def previous (k : Nat) (v : Fin (k + 2)) : Fin (k + 2) :=
  ⟨v.val - 1, by omega⟩
def next (k : Nat) (v : Fin (k + 2)) : Fin (k + 2) :=
  ⟨min (v.val + 1) (k + 1), by omega⟩
theorem edge_symm (k : Nat) (u v : Fin (k + 2)) : edge k u v = edge k v u := by
  simp [edge, and_comm, Nat.add_comm]
theorem edge_leader (k : Nat) (u : Fin (k + 2)) :
    edge k 0 u = if u = 1 then 1 else 0 := by
  simp only [edge, Fin.val_zero, Nat.zero_add, Fin.ext_iff, Fin.val_one]
  split_ifs <;> first | omega | tauto
theorem edge_nonleader (k : Nat) (v u : Fin (k + 2)) (hv : 0 < v.val) :
    edge k v u = (if u = previous k v then 1 else 0) +
      (if u = next k v then 1 else 0) := by
  simp only [edge, previous, next, Fin.ext_iff]
  split_ifs <;> omega
theorem degree_leader (k : Nat) : (∑ u, edge k 0 u) = 1 := by
  simp [edge_leader]
theorem degree_nonleader (k : Nat) (v : Fin (k + 2)) (hv : 0 < v.val) :
    (∑ u, edge k v u) = 2 := by
  simp [edge_nonleader k v _ hv, Finset.sum_add_distrib]
theorem incoming_leader {A : Type} (k : Nat) (state : Fin (k + 2) → A) :
    incoming (edge k) state 0 = {state 1} := by
  classical
  unfold incoming
  calc
    _ = ∑ u : Fin (k + 2), if u = 1 then ({state u} : Multiset A) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      rw [edge_symm k u 0, edge_leader]
      split_ifs <;> simp
    _ = {state 1} := by simp
theorem incoming_nonleader {A : Type} (k : Nat) (state : Fin (k + 2) → A)
    (v : Fin (k + 2)) (hv : 0 < v.val) :
    incoming (edge k) state v = {state (previous k v)} + {state (next k v)} := by
  classical
  unfold incoming
  calc
    _ = ∑ u : Fin (k + 2),
        ((if u = previous k v then ({state u} : Multiset A) else 0) +
         (if u = next k v then ({state u} : Multiset A) else 0)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [edge_symm k u v, edge_nonleader k v u hv]
      split_ifs <;> simp
    _ = _ := by rw [Finset.sum_add_distrib]; simp
theorem stronglyConnected (k : Nat) :
    StronglyConnected (fun u v ↦ 0 < edge k u v) := by
  intro u v
  have path := LowerAllLeaders.path_stronglyConnected (k + 1) u v
  apply Relation.ReflTransGen.mono (r := fun u v ↦ 0 < LowerAllLeaders.edge (k + 2) u v)
      (fun a b h ↦ ?_) u v path
  have adj : a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    by_contra hnone
    simp [LowerAllLeaders.edge, hnone] at h
  rcases adj with hadj | hadj
  · unfold edge
    rw [if_pos hadj]
    omega
  · unfold edge
    rw [if_pos hadj]
    omega
def ordinaryHistory : (time : Nat) → FullHistory time
  | 0 => false
  | time + 1 => (ordinaryHistory time, 2, {ordinaryHistory time} + {ordinaryHistory time})
theorem ordinary_history (k time : Nat) (v : Fin (k + 2)) (hfar : time < v.val) :
    history (network k) (leader k) time v = ordinaryHistory time := by
  induction time generalizing v with
  | zero =>
      simp only [history, leader, ordinaryHistory]
      simp [show v.val ≠ 0 by omega]
  | succ time ih =>
      have hv : 0 < v.val := by omega
      change (_, _, _) = (_, _, _)
      apply Prod.ext (ih v (by omega))
      apply Prod.ext (degree_nonleader k v hv)
      change incoming (edge k) _ v = _
      rw [incoming_nonleader k _ v hv]
      rw [ih (previous k v) (by dsimp [previous]; omega),
        ih (next k v) (by dsimp [next]; omega)]
@[simp] theorem previous_castSucc (k : Nat) (v : Fin (k + 2)) :
    previous (k + 1) v.castSucc = (previous k v).castSucc := rfl
theorem next_castSucc (k : Nat) (v : Fin (k + 2)) (hv : v.val < k + 1) :
    next (k + 1) v.castSucc = (next k v).castSucc := by
  apply Fin.ext
  simp only [next, Fin.val_castSucc]
  omega
@[simp] theorem leader_castSucc (k : Nat) (v : Fin (k + 2)) :
    leader (k + 1) v.castSucc = leader k v := rfl
theorem common_prefix (k time : Nat) (v : Fin (k + 2))
    (hcone : v.val + time ≤ 2 * (k + 1)) :
    history (network k) (leader k) time v =
      history (network (k + 1)) (leader (k + 1)) time v.castSucc := by
  induction time generalizing v with
  | zero => rfl
  | succ time ih =>
      apply Prod.ext (ih v (by omega))
      have hdegree : (∑ u, edge k v u) = ∑ u, edge (k + 1) v.castSucc u := by
        by_cases hz : v = 0
        · subst v
          rw [degree_leader, show (0 : Fin (k + 2)).castSucc = 0 from rfl, degree_leader]
        · have hv : 0 < v.val := by
            have hval : v.val ≠ 0 := fun h ↦ hz (Fin.ext h)
            omega
          rw [degree_nonleader k v hv, degree_nonleader (k + 1) v.castSucc hv]
      apply Prod.ext hdegree
      by_cases hz : v = 0
      · subst v
        change incoming (edge k) _ 0 = incoming (edge (k + 1)) _ 0
        rw [incoming_leader, incoming_leader]
        have hone := ih (1 : Fin (k + 2)) (by simp only [Fin.val_one]; omega)
        exact congrArg (fun h ↦ ({h} : Multiset (FullHistory time))) hone
      · have hv : 0 < v.val := by
          have hval : v.val ≠ 0 := fun h ↦ hz (Fin.ext h)
          omega
        change incoming (edge k) _ v = incoming (edge (k + 1)) _ v.castSucc
        rw [incoming_nonleader k _ v hv, incoming_nonleader (k + 1) _ v.castSucc hv]
        rw [previous_castSucc]
        have hprevious := ih (previous k v) (by dsimp [previous]; omega)
        rw [hprevious]
        by_cases hlast : v.val = k + 1
        · have htime : time < v.val := by omega
          have hnextSmall : next k v = v := by
            apply Fin.ext
            simp [next, hlast]
          rw [hnextSmall, ordinary_history k time v htime,
            ordinary_history (k + 1) time (next (k + 1) v.castSucc)
              (by dsimp [next]; omega)]
        · have hbefore : v.val < k + 1 := by omega
          rw [next_castSucc k v hbefore]
          have hnext := ih (next k v) (by dsimp [next]; omega)
          rw [hnext]
theorem endpoint_common_prefix (k : Nat) :
    history (network k) (leader k) (2 * (k + 1)) 0 =
      history (network (k + 1)) (leader (k + 1)) (2 * (k + 1)) 0 := by
  exact common_prefix k (2 * (k + 1)) 0 (by simp)
@[simp] theorem one_leader (k : Nat) : Counting.leaderCount (leader k) = 1 := by
  unfold Counting.leaderCount
  have hset : Finset.univ.filter (fun v : Fin (k + 2) ↦ leader k v = true) = {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, leader,
      decide_eq_true_eq, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
  rw [hset]
  simp
theorem admissible (k : Nat) : Admissible 1 (network k) (leader k) where
  positive := by omega
  leaders := one_leader k
  connected := fun _ _ ↦ stronglyConnected k
theorem one_leader_lower_bound {State : Type} (P : Protocol State)
    (correct : P.SolvesCounting) (k : Nat) :
    ∃ s, P.trace 1 (network k) (leader k) (2 * (k + 1)) 0 = .active s := by
  apply universal_lower_bound P correct 1 (network k) (network (k + 1))
    (leader k) (leader (k + 1)) (admissible k) (admissible (k + 1))
    (2 * (k + 1)) 0 0
  · simp
  · exact endpoint_common_prefix k
theorem endpoint_halt_round_ge_two_mul_sub_one {State : Type} (P : Protocol State)
    (correct : P.SolvesCounting) (k time : Nat) (state : State) (output : Nat)
    (halted : P.trace 1 (network k) (leader k) time 0 = .halted state output) :
    2 * (k + 2) - 1 ≤ time := by
  by_contra h
  have ht : time ≤ 2 * (k + 1) := by omega
  obtain ⟨activeState, hactive⟩ := one_leader_lower_bound P correct k
  have hlate := P.halted_forever 1 (network k) (leader k)
    time 0 state output halted (2 * (k + 1) - time)
  have heq : time + (2 * (k + 1) - time) = 2 * (k + 1) := by omega
  rw [heq, hactive] at hlate
  cases hlate
end Counting.LowerOneLeader
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting
def Protocol.SolvesCountingFor {State : Type} (P : Protocol State) (ell : Nat) : Prop :=
  ∀ (V : Type) [Fintype V] (G : Nat → V → V → Nat)
    (leader : V → Bool), Admissible ell G leader →
    (∀ t x s k, P.trace ell G leader t x = .halted s k → k = Fintype.card V) ∧
    (∃ t, ∀ x, ∃ s, P.trace ell G leader t x = .halted s (Fintype.card V))
theorem Protocol.solvesCounting_iff_forall_leaders {State : Type} (P : Protocol State) :
    P.SolvesCounting ↔ ∀ ell, P.SolvesCountingFor ell := by
  constructor
  · intro correct ell V _ G leader valid
    exact correct V ell G leader valid
  · intro correct V _ ell G leader valid
    exact correct ell V G leader valid
theorem universal_lower_bound_for {State V W : Type} [Fintype V] [Fintype W]
    (P : Protocol State) (ell : Nat) (correct : P.SolvesCountingFor ell)
    (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (leaderV : V → Bool) (leaderW : W → Bool)
    (validV : Admissible ell G leaderV) (validW : Admissible ell H leaderW)
    (t : Nat) (x : V) (y : W)
    (different : Fintype.card V ≠ Fintype.card W)
    (common : history G leaderV t x = history H leaderW t y) :
    ∃ s, P.trace ell G leaderV t x = .active s := by
  exact P.common_history_prevents_halting ell G H leaderV leaderW t x y common different
    (fun s k hk => (correct V G leaderV validV).1 t x s k hk)
    (fun s k hk => (correct W H leaderW validW).1 t y s k hk)
namespace LowerAllLeaders
theorem all_leaders_lower_bound_for {State : Type} (P : Protocol State) (k : Nat)
    (correct : P.SolvesCountingFor (k + 1)) :
    ∃ s, P.trace (k + 1) (network (k + 1)) (allLeaders k) k 0 = .active s := by
  apply universal_lower_bound_for P (k + 1) correct
    (network (k + 1)) (network (k + 1 + 1)) (allLeaders k) (extendedLeaders k)
    (small_admissible k) (large_admissible k) k 0 0
  · simp
  · exact endpoint_common_prefix k
theorem endpoint_halt_round_ge_order_for {State : Type} (P : Protocol State)
    (k time : Nat) (correct : P.SolvesCountingFor (k + 1))
    (state : State) (output : Nat)
    (halted : P.trace (k + 1) (network (k + 1)) (allLeaders k) time 0 =
      .halted state output) : k + 1 ≤ time := by
  by_contra h
  have ht : time ≤ k := by omega
  obtain ⟨activeState, hactive⟩ := all_leaders_lower_bound_for P k correct
  have hlate := P.halted_forever (k + 1) (network (k + 1)) (allLeaders k)
    time 0 state output halted (k - time)
  have heq : time + (k - time) = k := by omega
  rw [heq, hactive] at hlate
  cases hlate
end LowerAllLeaders
namespace LowerOneLeader
theorem one_leader_lower_bound_for {State : Type} (P : Protocol State)
    (correct : P.SolvesCountingFor 1) (k : Nat) :
    ∃ s, P.trace 1 (network k) (leader k) (2 * (k + 1)) 0 = .active s := by
  apply universal_lower_bound_for P 1 correct (network k) (network (k + 1))
    (leader k) (leader (k + 1)) (admissible k) (admissible (k + 1))
    (2 * (k + 1)) 0 0
  · simp
  · exact endpoint_common_prefix k
theorem endpoint_halt_round_ge_two_mul_sub_one_for {State : Type} (P : Protocol State)
    (correct : P.SolvesCountingFor 1) (k time : Nat) (state : State) (output : Nat)
    (halted : P.trace 1 (network k) (leader k) time 0 = .halted state output) :
    2 * (k + 2) - 1 ≤ time := by
  by_contra h
  have ht : time ≤ 2 * (k + 1) := by omega
  obtain ⟨activeState, hactive⟩ := one_leader_lower_bound_for P correct k
  have hlate := P.halted_forever 1 (network k) (leader k)
    time 0 state output halted (2 * (k + 1) - time)
  have heq : time + (2 * (k + 1) - time) = 2 * (k + 1) := by omega
  rw [heq, hactive] at hlate
  cases hlate
end LowerOneLeader
end Counting
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralPhases
theorem first_phase_histories (k g offset : Nat)
    (G : Nat → Small k g → Small k g → Nat) (H : Nat → Large k g → Large k g → Nat)
    (labels : Small k g → Bool) (labels' : Large k g → Bool)
    (initial : FirstMatched k g 0 (history G labels offset) (history H labels' offset))
    (smallRounds : ∀ t, t < k + 1 → G (offset + t + 1) = firstSmall k g)
    (largeRounds : ∀ t (ht : t < k + 1), H (offset + t + 1) =
      firstLarge k g ⟨t, by omega⟩) :
    ∀ t, t ≤ k + 1 → FirstMatched k g t
      (history G labels (offset + t)) (history H labels' (offset + t)) := by
  intro t
  induction t with
  | zero => intro _; simpa using initial
  | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := first_step_preserves k g ⟨t, by omega⟩ _ _ hprev
      simp only [Nat.add_succ]
      change FirstMatched k g (t + 1)
        (step (G (offset + t + 1)) (history G labels (offset + t)))
        (step (H (offset + t + 1)) (history H labels' (offset + t)))
      rw [smallRounds t (by omega), largeRounds t (by omega)]
      exact hstep
theorem second_phase_histories (k g offset : Nat)
    (G : Nat → Small k g → Small k g → Nat) (H : Nat → Large k g → Large k g → Nat)
    (labels : Small k g → Bool) (labels' : Large k g → Bool)
    (initial : SecondMatched k g 0 (history G labels offset) (history H labels' offset))
    (smallRounds : ∀ t (ht : t < k + 1), G (offset + t + 1) =
      secondSmall k g ⟨t, by omega⟩)
    (largeRounds : ∀ t (ht : t < k + 1), H (offset + t + 1) =
      secondLarge k g ⟨t, by omega⟩) :
    ∀ t, t ≤ k + 1 → SecondMatched k g t
      (history G labels (offset + t)) (history H labels' (offset + t)) := by
  intro t
  induction t with
  | zero => intro _; simpa using initial
  | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := second_step_preserves k g ⟨t, by omega⟩ _ _ hprev
      simp only [Nat.add_succ]
      change SecondMatched k g (t + 1)
        (step (G (offset + t + 1)) (history G labels (offset + t)))
        (step (H (offset + t + 1)) (history H labels' (offset + t)))
      rw [smallRounds t (by omega), largeRounds t (by omega)]
      exact hstep
end Counting.LowerSeveralPhases
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralFinal
open DirectedCounting LowerSeveralPhases
open scoped BigOperators
abbrev Vertices (k q g : Nat) := LowerSeveralRelay.Vertex (Leaders k) (Fin (q + 1)) g
def rank (k q g : Nat) : Vertices k q g → Fin (k + 2 + (q + 1) + g)
  | .inl (.inl l) => if l.val < k + 1 then ⟨l.val, by omega⟩
      else ⟨k + 1 + (q + 1) + g, by omega⟩
  | .inl (.inr n) => ⟨k + 1 + n.val, by omega⟩
  | .inr j => ⟨k + 1 + (q + 1) + j.val, by omega⟩
def unrank (k q g : Nat) (i : Fin (k + 2 + (q + 1) + g)) : Vertices k q g :=
  if hL : i.val < k + 1 then .inl (.inl ⟨i.val, by omega⟩)
  else if hN : i.val < k + 1 + (q + 1) then .inl (.inr ⟨i.val - (k + 1), by omega⟩)
  else if hR : i.val < k + 1 + (q + 1) + g then .inr ⟨i.val - (k + 1 + (q + 1)), by omega⟩
  else .inl (.inl (observer k))
theorem unrank_rank (k q g : Nat) (v : Vertices k q g) : unrank k q g (rank k q g v) = v := by
  cases v with
  | inl v =>
      cases v with
      | inl l =>
          by_cases hl : l.val < k + 1
          · simp [rank, hl, unrank]
          · have hval : l.val = k + 1 := by omega
            simp only [rank, if_neg hl, unrank, Fin.val_mk]
            rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
            congr 2
            apply Fin.ext
            simpa [observer] using hval.symm
      | inr n =>
          have hnot : ¬ k + 1 + n.val < k + 1 := by omega
          have hbound : k + 1 + n.val < k + 1 + (q + 1) := by omega
          simp [rank, unrank, hnot, hbound]
  | inr j =>
      have hnotL : ¬ k + 1 + (q + 1) + j.val < k + 1 := by omega
      have hnotN : ¬ k + 1 + (q + 1) + j.val < k + 1 + (q + 1) := by omega
      have hbound : k + 1 + (q + 1) + j.val < k + 1 + (q + 1) + g := by omega
      simp [rank, unrank, hnotL, hnotN, hbound]
theorem rank_unrank (k q g : Nat) (i : Fin (k + 2 + (q + 1) + g)) :
    rank k q g (unrank k q g i) = i := by
  unfold unrank
  split_ifs <;> apply Fin.ext <;> simp_all [rank, observer] <;> omega
def rankEquiv (k q g : Nat) : Vertices k q g ≃ Fin (k + 2 + (q + 1) + g) where
  toFun := rank k q g
  invFun := unrank k q g
  left_inv := unrank_rank k q g
  right_inv := rank_unrank k q g
def graph (k q g : Nat) := relabel (rankEquiv k q g) (LowerSeveralCycles.edge (k + 2 + (q + 1) + g))
theorem graph_valid (k q g : Nat) : RoundValid (graph k q g) (k + 2) := by
  apply relabel_valid
  constructor
  · exact LowerSeveralCycles.connected _
  · exact LowerSeveralCycles.loopless _ (by omega)
  · intro u v
    exact (LowerSeveralCycles.multiplicity _ u v).trans (by omega)
  · intro u
    rw [LowerSeveralCycles.degree]
    simpa using Nat.pow_le_pow_left (show 1 ≤ k + 2 by omega) 2
theorem graph_degree (k q g : Nat) (v : Vertices k q g) : (∑w, graph k q g v w) = 1 := by
  unfold graph
  rw [relabel_degree, LowerSeveralCycles.degree]
theorem graph_incoming_of_consecutive {A : Type} (k q g : Nat) (state : Vertices k q g → A)
    (source target : Vertices k q g)
    (adjacent : (rank k q g source).val + 1 = (rank k q g target).val) :
    incoming (graph k q g) state target = {state source} := by
  unfold graph
  rw [relabel_incoming, LowerSeveralCycles.incoming_eq]
  have h := LowerSeveralCycles.rotate_of_next _ (rank k q g source) (rank k q g target) adjacent
  have hpred : (finRotate _).symm (rank k q g target) = rank k q g source :=
    (Equiv.symm_apply_eq _).mpr h.symm
  change {state ((rankEquiv k q g).symm ((finRotate _).symm (rank k q g target)))} = _
  rw [hpred]
  exact congrArg (fun v ↦ ({state v} : Multiset A)) (unrank_rank k q g source)
def unitFin : Unit ≃ Fin 1 where
  toFun := fun _ ↦ 0
  invFun := fun _ ↦ ()
  left_inv := fun u ↦ by cases u; rfl
  right_inv := fun i ↦ Subsingleton.elim _ _
def smallEquiv (k g : Nat) : Small k g ≃ Vertices k 0 g :=
  Equiv.sumCongr (Equiv.sumCongr (Equiv.refl _) unitFin) (Equiv.refl _)
def smallGraph (k g : Nat) := relabel (smallEquiv k g) (graph k 0 g)
def largeGraph (k g : Nat) := graph k (k + 1) g
theorem smallGraph_valid (k g : Nat) : RoundValid (smallGraph k g) (k + 2) :=
  relabel_valid (smallEquiv k g) _ _ (graph_valid k 0 g)
theorem largeGraph_valid (k g : Nat) : RoundValid (largeGraph k g) (k + 2) := graph_valid k (k + 1) g
theorem smallGraph_degree (k g : Nat) (v : Small k g) : (∑w, smallGraph k g v w) = 1 := by
  unfold smallGraph
  rw [relabel_degree, graph_degree]
theorem largeGraph_degree (k g : Nat) (v : Large k g) : (∑w, largeGraph k g v w) = 1 := graph_degree k (k + 1) g v
def tailVertex (k q g : Nat) (j : Fin (g + 2)) : Vertices k q g :=
  if hzero : j.val = 0 then .inl (.inr (Fin.last q))
  else if hj : j.val ≤ g then .inr ⟨j.val - 1, by omega⟩
  else .inl (.inl (observer k))
theorem rank_tailVertex (k q g : Nat) (j : Fin (g + 2)) :
    (rank k q g (tailVertex k q g j)).val = k + 1 + q + j.val := by
  unfold tailVertex
  split_ifs with hzero hrelay
  · simp only [rank, Fin.val_last, Fin.val_mk, hzero, Nat.add_zero]
  · simp only [rank, Fin.val_mk]
    omega
  · simp only [rank, observer, Fin.val_last, lt_self_iff_false, if_false, Fin.val_mk]
    omega
@[simp] theorem tailVertex_zero (k q g : Nat) : tailVertex k q g 0 = .inl (.inr (Fin.last q)) := by
  simp [tailVertex]
@[simp] theorem tailVertex_last (k q g : Nat) : tailVertex k q g (Fin.last (g + 1)) = .inl (.inl (observer k)) := by
  simp [tailVertex]
def previousTail (g : Nat) (j : Fin (g + 2)) : Fin (g + 2) := ⟨j.val - 1, by omega⟩
theorem tail_incoming {A : Type} (k q g : Nat) (state : Vertices k q g → A)
    (j : Fin (g + 2)) (positive : 0 < j.val) :
    incoming (graph k q g) state (tailVertex k q g j) =
      {state (tailVertex k q g (previousTail g j))} := by
  apply graph_incoming_of_consecutive
  rw [rank_tailVertex, rank_tailVertex]
  dsimp [previousTail]
  omega
def smallTail (k g : Nat) (j : Fin (g + 2)) : Small k g := (smallEquiv k g).symm (tailVertex k 0 g j)
def largeTail (k g : Nat) (j : Fin (g + 2)) : Large k g := tailVertex k (k + 1) g j
@[simp] theorem smallTail_zero (k g : Nat) : smallTail k g 0 = smallNonleader k g := by
  simp [smallTail, smallEquiv, unitFin, smallNonleader]
@[simp] theorem largeTail_zero (k g : Nat) : largeTail k g 0 = largeNonleader k g (observer k) := by
  simp [largeTail, largeNonleader, observer]
@[simp] theorem smallTail_last (k g : Nat) : smallTail k g (Fin.last (g + 1)) = smallLeader k g (observer k) := by
  simp [smallTail, smallEquiv, smallLeader]
@[simp] theorem largeTail_last (k g : Nat) : largeTail k g (Fin.last (g + 1)) = largeLeader k g (observer k) := by
  simp [largeTail, largeLeader]
theorem smallTail_step {A : Type} (k g : Nat) (state : Small k g → A)
    (j : Fin (g + 2)) (positive : 0 < j.val) :
    step (smallGraph k g) state (smallTail k g j) =
      (state (smallTail k g j), 1, {state (smallTail k g (previousTail g j))}) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (smallGraph_degree k g _)
  unfold smallGraph smallTail
  rw [relabel_incoming]
  simp only [Equiv.apply_symm_apply]
  exact tail_incoming k 0 g _ j positive
theorem largeTail_step {A : Type} (k g : Nat) (state : Large k g → A)
    (j : Fin (g + 2)) (positive : 0 < j.val) :
    step (largeGraph k g) state (largeTail k g j) =
      (state (largeTail k g j), 1, {state (largeTail k g (previousTail g j))}) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (largeGraph_degree k g _)
  exact tail_incoming k (k + 1) g state j positive
theorem tail_matches_of_middle {A : Type} (k g : Nat) (a : Small k g → A) (b : Large k g → A)
    (observers : a (smallLeader k g (observer k)) = b (largeLeader k g (observer k)))
    (nonleaders : a (smallNonleader k g) = b (largeNonleader k g (observer k)))
    (relays : ∀ j, a (.inr j) = b (.inr j)) :
    ∀ j, a (smallTail k g j) = b (largeTail k g j) := by
  intro j
  by_cases hj0 : j.val = 0
  · have hj : j = 0 := Fin.ext hj0
    simpa only [hj, smallTail_zero, largeTail_zero] using nonleaders
  · by_cases hjg : j.val ≤ g
    · simpa [smallTail, largeTail, tailVertex, hj0, hjg, smallEquiv] using
        relays (⟨j.val - 1, by omega⟩ : Fin g)
    · have hj : j = Fin.last (g + 1) := Fin.ext (by simp; omega)
      simpa only [hj, smallTail_last, largeTail_last] using observers
theorem tail_step_preserves {A : Type} (k g t : Nat) (a : Small k g → A) (b : Large k g → A)
    (matched : ∀ j : Fin (g + 2), t ≤ j.val → a (smallTail k g j) = b (largeTail k g j)) :
    ∀ j : Fin (g + 2), t + 1 ≤ j.val →
      step (smallGraph k g) a (smallTail k g j) = step (largeGraph k g) b (largeTail k g j) := by
  intro j hj
  have hpos : 0 < j.val := by omega
  rw [smallTail_step k g a j hpos, largeTail_step k g b j hpos,
    matched j (by omega), matched (previousTail g j) (by dsimp [previousTail]; omega)]
theorem final_histories (k g offset : Nat)
    (G : Nat → Small k g → Small k g → Nat) (H : Nat → Large k g → Large k g → Nat)
    (labels : Small k g → Bool) (labels' : Large k g → Bool)
    (initial : ∀ j, history G labels offset (smallTail k g j) = history H labels' offset (largeTail k g j))
    (smallRounds : ∀ t, t < g + 1 → G (offset + t + 1) = smallGraph k g)
    (largeRounds : ∀ t, t < g + 1 → H (offset + t + 1) = largeGraph k g) :
    ∀ t, t ≤ g + 1 → history G labels (offset + t) (smallLeader k g (observer k)) =
      history H labels' (offset + t) (largeLeader k g (observer k)) := by
  have matched : ∀ t, t ≤ g + 1 → ∀ j : Fin (g + 2), t ≤ j.val →
      history G labels (offset + t) (smallTail k g j) =
        history H labels' (offset + t) (largeTail k g j) := by
    intro t
    induction t with
    | zero => intro _ j _; simpa using initial j
    | succ t ih =>
        intro ht j hj
        have hprev := ih (by omega)
        have hstep := tail_step_preserves k g t _ _ hprev j hj
        simp only [Nat.add_succ]
        change step (G (offset + t + 1)) (history G labels (offset + t)) (smallTail k g j) =
          step (H (offset + t + 1)) (history H labels' (offset + t)) (largeTail k g j)
        rw [smallRounds t (by omega), largeRounds t (by omega)]
        exact hstep
  intro t ht
  simpa only [smallTail_last, largeTail_last] using matched t ht (Fin.last (g + 1)) ht
end Counting.LowerSeveralFinal
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveral
open LowerSeveralPhases
def smallNetwork (k g round : Nat) : Small k g → Small k g → Nat :=
  if round ≤ g then LowerSeveralInitial.initialSmall k g
  else if round ≤ g + (k + 1) then firstSmall k g
  else if hs : round ≤ g + (k + 1) + (k + 1) then
    secondSmall k g ⟨round - (g + (k + 1)) - 1, by omega⟩
  else LowerSeveralFinal.smallGraph k g
def largeNetwork (k g round : Nat) : Large k g → Large k g → Nat :=
  if round ≤ g then LowerSeveralInitial.initialLarge k g
  else if hf : round ≤ g + (k + 1) then
    firstLarge k g ⟨round - g - 1, by omega⟩
  else if hs : round ≤ g + (k + 1) + (k + 1) then
    secondLarge k g ⟨round - (g + (k + 1)) - 1, by omega⟩
  else LowerSeveralFinal.largeGraph k g
theorem small_initial_round (k g t : Nat) (ht : t ≤ g) :
    smallNetwork k g t = LowerSeveralInitial.initialSmall k g := by
  simp only [smallNetwork, if_pos ht]
theorem large_initial_round (k g t : Nat) (ht : t ≤ g) :
    largeNetwork k g t = LowerSeveralInitial.initialLarge k g := by
  simp only [largeNetwork, if_pos ht]
theorem small_first_round (k g t : Nat) (ht : t < k + 1) :
    smallNetwork k g (g + t + 1) = firstSmall k g := by
  simp only [smallNetwork, if_neg (show ¬g + t + 1 ≤ g by omega),
    if_pos (show g + t + 1 ≤ g + (k + 1) by omega)]
theorem large_first_round (k g t : Nat) (ht : t < k + 1) :
    largeNetwork k g (g + t + 1) = firstLarge k g ⟨t, by omega⟩ := by
  simp only [largeNetwork, if_neg (show ¬g + t + 1 ≤ g by omega),
    dif_pos (show g + t + 1 ≤ g + (k + 1) by omega)]
  congr 1
  apply Fin.ext
  change g + t + 1 - g - 1 = t
  omega
theorem small_second_round (k g t : Nat) (ht : t < k + 1) :
    smallNetwork k g (g + (k + 1) + t + 1) = secondSmall k g ⟨t, by omega⟩ := by
  simp only [smallNetwork, if_neg (show ¬g + (k + 1) + t + 1 ≤ g by omega),
    if_neg (show ¬g + (k + 1) + t + 1 ≤ g + (k + 1) by omega),
    dif_pos (show g + (k + 1) + t + 1 ≤ g + (k + 1) + (k + 1) by omega)]
  congr 1
  apply Fin.ext
  change g + (k + 1) + t + 1 - (g + (k + 1)) - 1 = t
  omega
theorem large_second_round (k g t : Nat) (ht : t < k + 1) :
    largeNetwork k g (g + (k + 1) + t + 1) = secondLarge k g ⟨t, by omega⟩ := by
  simp only [largeNetwork, if_neg (show ¬g + (k + 1) + t + 1 ≤ g by omega),
    dif_neg (show ¬g + (k + 1) + t + 1 ≤ g + (k + 1) by omega),
    dif_pos (show g + (k + 1) + t + 1 ≤ g + (k + 1) + (k + 1) by omega)]
  congr 1
  apply Fin.ext
  change g + (k + 1) + t + 1 - (g + (k + 1)) - 1 = t
  omega
theorem small_final_round (k g t : Nat) :
    smallNetwork k g (g + (k + 1) + (k + 1) + t + 1) =
      LowerSeveralFinal.smallGraph k g := by
  simp only [smallNetwork,
    if_neg (show ¬g + (k + 1) + (k + 1) + t + 1 ≤ g by omega),
    if_neg (show ¬g + (k + 1) + (k + 1) + t + 1 ≤ g + (k + 1) by omega),
    dif_neg (show ¬g + (k + 1) + (k + 1) + t + 1 ≤ g + (k + 1) + (k + 1) by omega)]
theorem large_final_round (k g t : Nat) :
    largeNetwork k g (g + (k + 1) + (k + 1) + t + 1) =
      LowerSeveralFinal.largeGraph k g := by
  simp only [largeNetwork,
    if_neg (show ¬g + (k + 1) + (k + 1) + t + 1 ≤ g by omega),
    dif_neg (show ¬g + (k + 1) + (k + 1) + t + 1 ≤ g + (k + 1) by omega),
    dif_neg (show ¬g + (k + 1) + (k + 1) + t + 1 ≤ g + (k + 1) + (k + 1) by omega)]
theorem small_valid (k g t : Nat) : RoundValid (smallNetwork k g t) (k + 2) := by
  unfold smallNetwork
  split_ifs
  · exact LowerSeveralInitial.initialSmall_valid k g
  · exact firstSmall_valid k g
  · exact secondSmall_valid k g _
  · exact LowerSeveralFinal.smallGraph_valid k g
theorem large_valid (k g t : Nat) : RoundValid (largeNetwork k g t) (k + 2) := by
  unfold largeNetwork
  split_ifs
  · exact LowerSeveralInitial.initialLarge_valid k g
  · exact firstLarge_valid k g _
  · exact secondLarge_valid k g _
  · exact LowerSeveralFinal.largeGraph_valid k g
@[simp] theorem small_order (k g : Nat) : Fintype.card (Small k g) = k + g + 3 := by
  simp [LowerSeveralPhases.Small, LowerSeveralRelay.Vertex, LowerSeveralRelay.Core, Leaders]
  omega
@[simp] theorem large_order (k g : Nat) : Fintype.card (Large k g) = 2 * (k + 2) + g := by
  simp [Large, LowerSeveralRelay.Vertex, LowerSeveralRelay.Core, Leaders]
  omega
theorem different_orders (k g : Nat) : Fintype.card (Small k g) ≠ Fintype.card (Large k g) := by
  rw [small_order, large_order]
  omega
theorem small_admissible (k g : Nat) :
    Admissible (k + 2) (smallNetwork k g) LowerSeveralRelay.leader where
  positive := by omega
  leaders := by simpa only [Leaders, Fintype.card_fin] using
    (LowerSeveralRelay.leader_count (L := Leaders k) (N := Unit) g)
  connected := fun t _ => (small_valid k g t).connected
theorem large_admissible (k g : Nat) :
    Admissible (k + 2) (largeNetwork k g) LowerSeveralRelay.leader where
  positive := by omega
  leaders := by simpa only [Leaders, Fintype.card_fin] using
    (LowerSeveralRelay.leader_count (L := Leaders k) (N := Leaders k) g)
  connected := fun t _ => (large_valid k g t).connected
end Counting.LowerSeveral
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralInitial
open DirectedCounting LowerSeveralPhases
theorem rotate_last_to_zero (q : Nat) (u v : Fin q)
    (last : u.val + 1 = q) (zero : v.val = 0) : finRotate q u = v := by
  cases q with
  | zero => exact Fin.elim0 u
  | succ q =>
    have hu : u = Fin.last q := Fin.ext (by simp; omega)
    have hv : v = 0 := Fin.ext zero
    rw [hu, hv, finRotate_last]
variable {n : Nat}
theorem delay_cycle_step {N A : Type} [Fintype N] (e : N ≃ Fin n) (k g : Nat)
    (state : LowerSeveralRelay.Vertex (Leaders k) N g → A)
    (u v : LowerSeveralRelay.Vertex (Leaders k) N g) (a b : Fin (g + n))
    (hu : ringEquiv e k g u = .inr a) (hv : ringEquiv e k g v = .inr b)
    (adjacent : finRotate (g + n) a = b) :
    step (delayGraph e k g) state v =
      (state v, (if b.val = 0 then k + 2 else 0) + 1,
        (if b.val = 0 then ∑ l : Leaders k, ({state (.inl (.inl l))} : Multiset A) else 0) +
        {state u}) := by
  have inverse : (ringEquiv e k g).symm (.inr ((finRotate (g + n)).symm b)) = u := by
    rw [← adjacent, Equiv.symm_apply_apply, ← hu, Equiv.symm_apply_apply]
  unfold step delayGraph
  rw [relabel_degree, relabel_incoming, hv, cycleStar_nonleader_degree,
    cycleStar_nonleader_incoming, inverse]
  simp
theorem delay_leader_step {N A : Type} [Fintype N] (e : N ≃ Fin n) (k g : Nat)
    (hg : 0 < g) (state : LowerSeveralRelay.Vertex (Leaders k) N g → A) (l : Leaders k) :
    step (delayGraph e k g) state (.inl (.inl l)) =
      (state (.inl (.inl l)), 1, {state (.inr ⟨0, hg⟩)}) := by
  have hq : 0 < g + n := by omega
  have hz : ringEquiv e k g (.inr ⟨0, hg⟩) = .inr ⟨0, hq⟩ := rfl
  unfold step delayGraph
  rw [relabel_degree, relabel_incoming, ringEquiv_leader,
    cycleStar_leader_degree _ _ hq, cycleStar_leader_incoming _ _ hq,
    ← hz, Equiv.symm_apply_apply]
theorem delay_original_first_step {N A : Type} [Fintype N] (e : N ≃ Fin n) (k g : Nat)
    (hg : 0 < g) (state : LowerSeveralRelay.Vertex (Leaders k) N g → A)
    (v : N) (first : (e v).val = 0) :
    step (delayGraph e k g) state (.inl (.inr v)) =
      (state (.inl (.inr v)), 1, {state (.inr ⟨g - 1, by omega⟩)}) := by
  have h := delay_cycle_step e k g state (.inr ⟨g - 1, by omega⟩) (.inl (.inr v))
    ((⟨g - 1, by omega⟩ : Fin g).castAdd n) (Fin.natAdd g (e v)) rfl rfl
    (LowerSeveralCycles.rotate_of_next _ _ _ (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega))
  simpa only [Fin.val_natAdd, first, Nat.add_zero, if_neg (by omega : g ≠ 0),
    zero_add] using h
theorem delay_original_next_step {N A : Type} [Fintype N] (e : N ≃ Fin n) (k g : Nat)
    (hg : 0 < g) (state : LowerSeveralRelay.Vertex (Leaders k) N g → A)
    (u v : N) (next : (e u).val + 1 = (e v).val) :
    step (delayGraph e k g) state (.inl (.inr v)) =
      (state (.inl (.inr v)), 1, {state (.inl (.inr u))}) := by
  have h := delay_cycle_step e k g state (.inl (.inr u)) (.inl (.inr v))
    (Fin.natAdd g (e u)) (Fin.natAdd g (e v)) rfl rfl
    (LowerSeveralCycles.rotate_of_next _ _ _ (by simp only [Fin.val_natAdd]; omega))
  simpa only [Fin.val_natAdd, if_neg (by omega : g + (e v).val ≠ 0), zero_add] using h
theorem delay_relay_first_step {N A : Type} [Fintype N] (e : N ≃ Fin n) (k g : Nat)
    (hg : 0 < g) (state : LowerSeveralRelay.Vertex (Leaders k) N g → A)
    (last : N) (hlast : (e last).val + 1 = n) :
    step (delayGraph e k g) state (.inr ⟨0, hg⟩) =
      (state (.inr ⟨0, hg⟩), k + 3,
        (∑ l : Leaders k, ({state (.inl (.inl l))} : Multiset A)) + {state (.inl (.inr last))}) := by
  have h := delay_cycle_step e k g state (.inl (.inr last)) (.inr ⟨0, hg⟩)
    (Fin.natAdd g (e last)) ((⟨0, hg⟩ : Fin g).castAdd n) rfl rfl
    (rotate_last_to_zero _ _ _ (by simp only [Fin.val_natAdd]; omega) rfl)
  simpa using h
theorem delay_relay_next_step {N A : Type} [Fintype N] (e : N ≃ Fin n) (k g : Nat)
    (state : LowerSeveralRelay.Vertex (Leaders k) N g → A)
    (i j : Fin g) (next : i.val + 1 = j.val) :
    step (delayGraph e k g) state (.inr j) = (state (.inr j), 1, {state (.inr i)}) := by
  have h := delay_cycle_step e k g state (.inr i) (.inr j) (i.castAdd n) (j.castAdd n) rfl rfl
    (LowerSeveralCycles.rotate_of_next _ _ _ next)
  simpa only [Fin.val_castAdd, if_neg (by omega : j.val ≠ 0), zero_add] using h
end Counting.LowerSeveralInitial
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralInitial
open DirectedCounting LowerSeveralPhases
structure InitialMatched {A : Type} (k g t : Nat) (a : Small k g → A) (b : Large k g → A) : Prop
    extends FirstMatched k g 0 a b where
  tail_ordinary : ∀ j : Fin g, t ≤ j.val → a (.inr j) = a (smallNonleader k g)
theorem initial_step_preserves {A : Type} (k g t : Nat) (before : t < g)
    (a : Small k g → A) (b : Large k g → A) (h : InitialMatched k g t a b) :
    InitialMatched k g (t + 1) (step (initialSmall k g) a) (step (initialLarge k g) b) := by
  have hg : 0 < g := by omega
  simp only [initialSmall, initialLarge, if_pos hg]
  let last : Fin g := ⟨g - 1, by omega⟩
  have nonleaders : ∀ v, a (.inl (.inr ())) = b (.inl (.inr v)) := h.nonleaders
  have lastOrd : a (.inr last) = a (smallNonleader k g) := h.tail_ordinary last (by dsimp [last]; omega)
  have smallStep : step (delayGraph unitFin k g) a (smallNonleader k g) =
      (a (smallNonleader k g), 1, {a (smallNonleader k g)}) := by
    rw [show smallNonleader k g = .inl (.inr ()) from rfl,
      delay_original_first_step unitFin k g hg a () rfl]
    exact congrArg (fun s => (a (smallNonleader k g), 1, ({s} : Multiset A))) lastOrd
  have leadersSum : (∑ l : Leaders k, ({a (.inl (.inl l))} : Multiset A)) =
      ∑ l : Leaders k, ({b (.inl (.inl l))} : Multiset A) := by
    apply Finset.sum_congr rfl
    intro l _
    exact congrArg (fun s => ({s} : Multiset A))
      ((h.small_leaders l).trans (h.leaders l (Nat.zero_le _)))
  refine {
    small_leaders := ?_
    leaders := ?_
    nonleaders := ?_
    relays := ?_
    tail_ordinary := ?_
  }
  · intro l
    change step _ a (.inl (.inl l)) = step _ a (.inl (.inl (observer k)))
    rw [delay_leader_step _ _ _ hg, delay_leader_step _ _ _ hg]
    exact congrArg (fun s => (s, 1, ({a (.inr ⟨0, hg⟩)} : Multiset A))) (h.small_leaders l)
  · intro l _
    change step _ a (.inl (.inl (observer k))) = step _ b (.inl (.inl l))
    rw [delay_leader_step _ _ _ hg, delay_leader_step _ _ _ hg,
      h.relays ⟨0, hg⟩]
    exact congrArg (fun s => (s, 1, ({b (.inr ⟨0, hg⟩)} : Multiset A)))
      (h.leaders l (Nat.zero_le _))
  · intro v
    rw [smallStep]
    change _ = step (delayGraph (Equiv.refl (Leaders k)) k g) b (.inl (.inr v))
    by_cases hv : v.val = 0
    · rw [delay_original_first_step _ _ _ hg b v hv]
      rw [← nonleaders v, ← h.relays last, lastOrd]
      rfl
    · let u : Leaders k := ⟨v.val - 1, by have := v.isLt; omega⟩
      have next : u.val + 1 = v.val := by dsimp [u]; omega
      rw [delay_original_next_step _ _ _ hg b u v next,
        ← nonleaders v, ← nonleaders u]
      rfl
  · intro j
    by_cases hj : j.val = 0
    · have heq : j = ⟨0, hg⟩ := Fin.ext hj
      rw [heq, delay_relay_first_step unitFin k g hg a () rfl,
        delay_relay_first_step (Equiv.refl (Leaders k)) k g hg b (observer k)
          (by simp [observer]), h.relays ⟨0, hg⟩, leadersSum, nonleaders (observer k)]
    · let i : Fin g := ⟨j.val - 1, by have := j.isLt; omega⟩
      have next : i.val + 1 = j.val := by dsimp [i]; omega
      rw [delay_relay_next_step _ _ _ a i j next, delay_relay_next_step _ _ _ b i j next,
        h.relays j, h.relays i]
  · intro j hj
    let i : Fin g := ⟨j.val - 1, by have := j.isLt; omega⟩
    have next : i.val + 1 = j.val := by dsimp [i]; omega
    rw [delay_relay_next_step _ _ _ a i j next, smallStep,
      h.tail_ordinary j (by omega), h.tail_ordinary i (by dsimp [i]; omega)]
theorem initial_invariant_histories (k g : Nat)
    (G : Nat → Small k g → Small k g → Nat) (H : Nat → Large k g → Large k g → Nat)
    (smallRounds : ∀ t, 0 < t → t ≤ g → G t = initialSmall k g)
    (largeRounds : ∀ t, 0 < t → t ≤ g → H t = initialLarge k g) :
    ∀ t, t ≤ g → InitialMatched k g t
      (history G LowerSeveralRelay.leader t) (history H LowerSeveralRelay.leader t) := by
  intro t
  induction t with
  | zero =>
      intro _
      exact {
        small_leaders := fun _ => rfl
        leaders := fun _ _ => rfl
        nonleaders := fun _ => rfl
        relays := fun _ => rfl
        tail_ordinary := fun _ _ => rfl
      }
  | succ t ih =>
      intro ht
      have prior := ih (by omega)
      have next := initial_step_preserves k g t (by omega)
        (history G LowerSeveralRelay.leader t) (history H LowerSeveralRelay.leader t) prior
      change InitialMatched k g (t + 1)
        (step (G (t + 1)) (history G LowerSeveralRelay.leader t))
        (step (H (t + 1)) (history H LowerSeveralRelay.leader t))
      rw [smallRounds (t + 1) (by omega) ht, largeRounds (t + 1) (by omega) ht]
      exact next
theorem initial_histories (k g : Nat)
    (G : Nat → Small k g → Small k g → Nat) (H : Nat → Large k g → Large k g → Nat)
    (smallRounds : ∀ t, 0 < t → t ≤ g → G t = initialSmall k g)
    (largeRounds : ∀ t, 0 < t → t ≤ g → H t = initialLarge k g) :
    FirstMatched k g 0 (history G LowerSeveralRelay.leader g) (history H LowerSeveralRelay.leader g) :=
  (initial_invariant_histories k g G H smallRounds largeRounds g le_rfl).toFirstMatched
end Counting.LowerSeveralInitial
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveral
open LowerSeveralPhases
theorem history_eq_of_le {V W : Type} [Fintype V] [Fintype W]
    (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (labels : V → Bool) (labels' : W → Bool) (x : V) (y : W)
    (s t : Nat) (hst : s ≤ t)
    (common : history G labels t x = history H labels' t y) :
    history G labels s x = history H labels' s y := by
  induction t with
  | zero =>
      have hs : s = 0 := by omega
      subst s
      exact common
  | succ t ih =>
      by_cases hs : s = t + 1
      · subst s
        exact common
      · apply ih (by omega)
        exact congrArg Prod.fst common
theorem end_initial_matched (k g : Nat) :
    FirstMatched k g 0
      (history (smallNetwork k g) LowerSeveralRelay.leader g)
      (history (largeNetwork k g) LowerSeveralRelay.leader g) := by
  apply LowerSeveralInitial.initial_histories
  · intro t _ ht
    exact small_initial_round k g t ht
  · intro t _ ht
    exact large_initial_round k g t ht
theorem end_first_matched (k g : Nat) :
    FirstMatched k g (k + 1)
      (history (smallNetwork k g) LowerSeveralRelay.leader (g + (k + 1)))
      (history (largeNetwork k g) LowerSeveralRelay.leader (g + (k + 1))) := by
  exact first_phase_histories k g g (smallNetwork k g) (largeNetwork k g)
    LowerSeveralRelay.leader LowerSeveralRelay.leader (end_initial_matched k g)
    (small_first_round k g) (large_first_round k g) (k + 1) le_rfl
theorem end_second_matched (k g : Nat) :
    SecondMatched k g (k + 1)
      (history (smallNetwork k g) LowerSeveralRelay.leader (g + (k + 1) + (k + 1)))
      (history (largeNetwork k g) LowerSeveralRelay.leader (g + (k + 1) + (k + 1))) := by
  exact second_phase_histories k g (g + (k + 1)) (smallNetwork k g) (largeNetwork k g)
    LowerSeveralRelay.leader LowerSeveralRelay.leader
    (first_to_second k g _ _ (end_first_matched k g))
    (small_second_round k g) (large_second_round k g) (k + 1) le_rfl
theorem endpoint_common_history (k g : Nat) :
    history (smallNetwork k g) LowerSeveralRelay.leader (2 * (k + g + 3) - 3)
      (smallLeader k g (observer k)) =
    history (largeNetwork k g) LowerSeveralRelay.leader (2 * (k + g + 3) - 3)
      (largeLeader k g (observer k)) := by
  obtain ⟨hobservers, hnonleaders, hrelays⟩ :=
    second_final_matches k g _ _ (end_second_matched k g)
  have h := LowerSeveralFinal.final_histories k g (g + (k + 1) + (k + 1))
    (smallNetwork k g) (largeNetwork k g) LowerSeveralRelay.leader LowerSeveralRelay.leader
    (LowerSeveralFinal.tail_matches_of_middle k g _ _ hobservers hnonleaders hrelays)
    (fun t _ => small_final_round k g t) (fun t _ => large_final_round k g t)
    (g + 1) le_rfl
  have heq : g + (k + 1) + (k + 1) + (g + 1) = 2 * (k + g + 3) - 3 := by omega
  exact heq ▸ h
theorem endpoint_common_prefix (k g t : Nat) (ht : t ≤ 2 * (k + g + 3) - 3) :
    history (smallNetwork k g) LowerSeveralRelay.leader t (smallLeader k g (observer k)) =
      history (largeNetwork k g) LowerSeveralRelay.leader t (largeLeader k g (observer k)) :=
  history_eq_of_le _ _ _ _ _ _ t _ ht (endpoint_common_history k g)
theorem several_leader_common_vista (n ell : Nat) (hell : 2 ≤ ell) (hn : ell < n) :
    let k := ell - 2
    let g := n - ell - 1
    Fintype.card (Small k g) = n ∧ Fintype.card (Large k g) = n + ell - 1 ∧
    Admissible ell (smallNetwork k g) LowerSeveralRelay.leader ∧
    Admissible ell (largeNetwork k g) LowerSeveralRelay.leader ∧
    (∀ t, RoundValid (smallNetwork k g t) ell ∧ RoundValid (largeNetwork k g t) ell) ∧
    (∀ t, t ≤ 2 * n - 3 →
      history (smallNetwork k g) LowerSeveralRelay.leader t (smallLeader k g (observer k)) =
        history (largeNetwork k g) LowerSeveralRelay.leader t (largeLeader k g (observer k))) := by
  dsimp only
  have hell' : ell - 2 + 2 = ell := by omega
  have hn' : ell - 2 + (n - ell - 1) + 3 = n := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [small_order, hn']
  · rw [large_order]
    omega
  · simpa only [hell'] using small_admissible (ell - 2) (n - ell - 1)
  · simpa only [hell'] using large_admissible (ell - 2) (n - ell - 1)
  · intro t
    constructor
    · simpa only [hell'] using small_valid (ell - 2) (n - ell - 1) t
    · simpa only [hell'] using large_valid (ell - 2) (n - ell - 1) t
  · intro t ht
    exact endpoint_common_prefix _ _ t (by simpa only [hn'] using ht)
theorem several_leaders_lower_bound_for {State : Type} (P : Protocol State) (k g : Nat)
    (correct : P.SolvesCountingFor (k + 2)) :
    ∃ s, P.trace (k + 2) (smallNetwork k g) LowerSeveralRelay.leader
      (2 * (k + g + 3) - 3) (smallLeader k g (observer k)) = .active s := by
  exact universal_lower_bound_for P (k + 2) correct
    (smallNetwork k g) (largeNetwork k g) LowerSeveralRelay.leader LowerSeveralRelay.leader
    (small_admissible k g) (large_admissible k g)
    (2 * (k + g + 3) - 3) (smallLeader k g (observer k)) (largeLeader k g (observer k))
    (different_orders k g) (endpoint_common_history k g)
theorem endpoint_halt_round_ge_two_mul_sub_two_for {State : Type} (P : Protocol State)
    (k g time : Nat) (correct : P.SolvesCountingFor (k + 2))
    (state : State) (output : Nat)
    (halted : P.trace (k + 2) (smallNetwork k g) LowerSeveralRelay.leader time
      (smallLeader k g (observer k)) = .halted state output) :
    2 * (k + g + 3) - 2 ≤ time := by
  by_contra h
  have ht : time ≤ 2 * (k + g + 3) - 3 := by omega
  obtain ⟨activeState, hactive⟩ := several_leaders_lower_bound_for P k g correct
  have hlate := P.halted_forever (k + 2) (smallNetwork k g) LowerSeveralRelay.leader
    time (smallLeader k g (observer k)) state output halted (2 * (k + g + 3) - 3 - time)
  have heq : time + (2 * (k + g + 3) - 3 - time) = 2 * (k + g + 3) - 3 := by omega
  rw [heq, hactive] at hlate
  cases hlate
theorem several_leaders_lower_bound {State : Type} (P : Protocol State)
    (n ell : Nat) (hell : 2 ≤ ell) (hn : ell < n) (correct : P.SolvesCountingFor ell)
    (time : Nat) (state : State) (output : Nat)
    (halted : P.trace ell (smallNetwork (ell - 2) (n - ell - 1)) LowerSeveralRelay.leader time
      (smallLeader (ell - 2) (n - ell - 1) (observer (ell - 2))) = .halted state output) :
    2 * n - 2 ≤ time := by
  have hell' : ell - 2 + 2 = ell := by omega
  have hn' : ell - 2 + (n - ell - 1) + 3 = n := by omega
  have h := endpoint_halt_round_ge_two_mul_sub_two_for P (ell - 2) (n - ell - 1) time
    (by simpa only [hell'] using correct) state output (by simpa only [hell'] using halted)
  simpa only [hn'] using h
end Counting.LowerSeveral
end


