-- Prove2me | Definitions.hex_98.hex_32.Def_ADDN_LB_01
-- name    : ADDN_LB_01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:47:38.771211+00:00
-- url     : https://prove2.me/theorems/9832b5e1-dd0a-53a9-b2fd-a106ca6a0367
-- title:
--   ADDN library part LB-1
-- statement:
--   Part 1 of the linear chain `LB` of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.Protocol`, `DirectedCountingFormalization.Connectivity`, `DirectedCountingFormalization.Flooding`, `DirectedCountingFormalization.HistoryModel`, `DirectedCountingFormalization.PairedHistory`, `Counting.CausalSupport`, `DirectedCountingFormalization.MultigraphHistoryModel`, `DirectedCountingFormalization.MultigraphPairedHistory`, `DirectedCountingFormalization.WeightedEdgeCounting`, `DirectedCountingFormalization.PaperHistory`, `Counting.HistoryBridge`, `Counting.Network`, `Counting.TwoCenter`, `Counting.LowerSeveralRelay`, `Counting.LowerSeveralPhases`, `Counting.LowerSeveralBounds` in dependency order, each wrapped in its own section. Each part imports only the previous part.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Mathlib

section
namespace Counting
open scoped BigOperators
inductive Status (State : Type) where
  | active (state : State)
  | halted (state : State) (output : Nat)
deriving DecidableEq, Repr
def Status.message {State : Type} : Status State → Option State
  | .active s => some s
  | .halted _ _ => none
structure Protocol (State : Type) where
  init : Nat → Bool → State
  update : State → Multiset State → Nat → State
  out : State → Nat → Option Nat
def Protocol.advance {State : Type} (P : Protocol State) (leaders : Nat)
    (old : Status State) (incoming : Multiset State) (outdegree : Nat) : Status State :=
  match old with
  | .halted s k => .halted s k
  | .active s =>
    let s' := P.update s incoming outdegree
    match P.out s' leaders with
    | none => .active s'
    | some k => .halted s' k
@[simp] theorem Protocol.advance_halted {State : Type} (P : Protocol State)
    (leaders : Nat) (s : State) (k d : Nat) (incoming : Multiset State) :
    P.advance leaders (.halted s k) incoming d = .halted s k := rfl
def FullHistory : Nat → Type
  | 0 => Bool
  | t + 1 => FullHistory t × Nat × Multiset (FullHistory t)
noncomputable def incoming {V A : Type} [Fintype V]
    (edge : V → V → Nat) (state : V → A) (x : V) : Multiset A :=
  ∑ y, Multiset.replicate (edge y x) (state y)
theorem incoming_map {V A B : Type} [Fintype V]
    (edge : V → V → Nat) (state : V → A) (x : V) (f : A → B) :
    (incoming edge state x).map f = incoming edge (fun y => f (state y)) x := by
  classical
  unfold incoming
  have aux : ∀ (s : Finset V),
      (∑ y ∈ s, Multiset.replicate (edge y x) (state y)).map f =
        ∑ y ∈ s, Multiset.replicate (edge y x) (f (state y)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert, ha, Multiset.map_add,
        Multiset.map_replicate, ih]
  simpa using aux Finset.univ
noncomputable def history {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) :
    (t : Nat) → V → FullHistory t
  | 0, x => leader x
  | t + 1, x =>
      (history G leader t x, ∑ y, G (t + 1) x y,
        incoming (G (t + 1)) (history G leader t) x)
def Protocol.decode {State : Type} (P : Protocol State) (leaders : Nat) :
    (t : Nat) → FullHistory t → Status State
  | 0, h => .active (P.init leaders h)
  | t + 1, h => P.advance leaders (P.decode leaders t h.1)
      (h.2.2.filterMap (fun old => (P.decode leaders t old).message)) h.2.1
noncomputable def Protocol.trace {State V : Type} [Fintype V]
    (P : Protocol State) (leaders : Nat) (G : Nat → V → V → Nat)
    (leader : V → Bool) : Nat → V → Status State
  | 0, x => .active (P.init leaders (leader x))
  | t + 1, x => P.advance leaders (P.trace leaders G leader t x)
      ((incoming (G (t + 1)) (P.trace leaders G leader t) x).filterMap Status.message)
      (∑ y, G (t + 1) x y)
theorem Protocol.trace_eq_decode {State V : Type} [Fintype V]
    (P : Protocol State) (leaders : Nat) (G : Nat → V → V → Nat)
    (leader : V → Bool) (t : Nat) (x : V) :
    P.trace leaders G leader t x = P.decode leaders t (history G leader t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
      simp only [trace, history, decode]
      have hstates : P.trace leaders G leader t =
          fun y => P.decode leaders t (history G leader t y) := by
        funext y
        exact ih y
      rw [hstates, ← incoming_map]
      rw [Multiset.filterMap_map]
      rfl
theorem Protocol.same_history_same_status {State V W : Type} [Fintype V] [Fintype W]
    (P : Protocol State) (leaders : Nat) (G : Nat → V → V → Nat)
    (H : Nat → W → W → Nat) (leaderV : V → Bool) (leaderW : W → Bool)
    (t : Nat) (x : V) (y : W)
    (h : history G leaderV t x = history H leaderW t y) :
    P.trace leaders G leaderV t x = P.trace leaders H leaderW t y := by
  rw [P.trace_eq_decode, P.trace_eq_decode, h]
theorem Protocol.halted_forever {State V : Type} [Fintype V]
    (P : Protocol State) (leaders : Nat) (G : Nat → V → V → Nat)
    (leader : V → Bool) (t : Nat) (x : V) (s : State) (k : Nat)
    (h : P.trace leaders G leader t x = .halted s k) (d : Nat) :
    P.trace leaders G leader (t + d) x = .halted s k := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
      rw [Nat.add_succ, trace, ih]
      rfl
theorem Protocol.common_history_prevents_halting
    {State V W : Type} [Fintype V] [Fintype W]
    (P : Protocol State) (leaders : Nat) (G : Nat → V → V → Nat)
    (H : Nat → W → W → Nat) (leaderV : V → Bool) (leaderW : W → Bool)
    (t : Nat) (x : V) (y : W)
    (common : history G leaderV t x = history H leaderW t y)
    (different : Fintype.card V ≠ Fintype.card W)
    (safeV : ∀ s k, P.trace leaders G leaderV t x = .halted s k → k = Fintype.card V)
    (safeW : ∀ s k, P.trace leaders H leaderW t y = .halted s k → k = Fintype.card W) :
    ∃ s, P.trace leaders G leaderV t x = .active s := by
  cases hs : P.trace leaders G leaderV t x with
  | active s => exact ⟨s, rfl⟩
  | halted s k =>
      have hw := (P.same_history_same_status leaders G H leaderV leaderW t x y common).symm.trans hs
      exact False.elim (different ((safeV s k hs).symm.trans (safeW s k hw)))
end Counting
end
section
namespace DirectedCounting
def StronglyConnected {ι : Type*} (r : ι → ι → Prop) : Prop :=
  ∀ i j, Relation.ReflTransGen r i j
theorem mem_of_reachable_of_closed {ι : Type*} {r : ι → ι → Prop}
    {Q : Set ι} (hclosed : ∀ ⦃i j⦄, i ∈ Q → r i j → j ∈ Q)
    {i j : ι} (p : Relation.ReflTransGen r i j) (hi : i ∈ Q) : j ∈ Q := by
  induction p with
  | refl => exact hi
  | tail _ hij ih => exact hclosed ih hij
theorem exists_edge_leaving {ι : Type*} {r : ι → ι → Prop}
    (hsc : StronglyConnected r) {Q : Set ι}
    (hQ : ∃ i, i ∈ Q) (hproper : ∃ j, j ∉ Q) :
    ∃ i j, i ∈ Q ∧ j ∉ Q ∧ r i j := by
  classical
  by_contra hex
  have hclosed : ∀ ⦃i j⦄, i ∈ Q → r i j → j ∈ Q := by
    intro i j hi hij
    by_contra hj
    exact hex ⟨i, j, hi, hj, hij⟩
  obtain ⟨i, hi⟩ := hQ
  obtain ⟨j, hj⟩ := hproper
  exact hj (mem_of_reachable_of_closed hclosed (hsc i j) hi)
theorem support_has_outgoing_cut
    {q : ℕ} {M : ℕ → ℕ → ℕ}
    (hsc : StronglyConnected (fun i j : Fin q ↦ 0 < M i j))
    {Q : Fin q → Prop} (hQ : ∃ i, Q i) (hproper : ∃ j, ¬ Q j) :
    ∃ i j, Q i ∧ ¬ Q j ∧ 0 < M i j :=
  exists_edge_leaving hsc hQ hproper
end DirectedCounting
end
section
namespace DirectedCounting
theorem closed_eq_univ_of_stronglyConnected
    {V : Type*} {edge : V → V → Prop}
    (hsc : StronglyConnected edge) {S : Set V}
    (hne : S.Nonempty)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ S → edge u v → v ∈ S) :
    S = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨u, hu⟩ := hne
  exact mem_of_reachable_of_closed hclosed (hsc u v) hu
lemma informed_mono_trans
    {V : Type*} [Fintype V]
    (informed : ℕ → Finset V)
    (hmono : ∀ t, informed t ⊆ informed (t + 1))
    {s t : ℕ} (hst : s ≤ t) :
    informed s ⊆ informed t := by
  induction t, hst using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ t hst ih =>
      exact ih.trans (by simpa [Nat.add_comm] using hmono t)
lemma informed_card_strictly_grows
    {V : Type*} [Fintype V]
    (edge : ℕ → V → V → Prop)
    (informed : ℕ → Finset V)
    (hsc : ∀ t, StronglyConnected (edge t))
    (hmono : ∀ t, informed t ⊆ informed (t + 1))
    (hdeliver : ∀ t ⦃u v : V⦄, u ∈ informed t → edge t u v →
      v ∈ informed (t + 1))
    {t : ℕ} (hne : (informed t).Nonempty)
    (hproper : informed t ≠ Finset.univ) :
    (informed t).card < (informed (t + 1)).card := by
  have hmissing : ∃ v, v ∉ informed t := by
    by_contra h
    push Not at h
    exact hproper (Finset.eq_univ_of_forall h)
  obtain ⟨u, v, hu, hv, huv⟩ := exists_edge_leaving (hsc t)
    (⟨hne.choose, hne.choose_spec⟩ : ∃ x, x ∈ (informed t : Set V))
    (hmissing : ∃ x, x ∉ (informed t : Set V))
  have hvnext : v ∈ informed (t + 1) := hdeliver t hu huv
  have hne_sets : informed t ≠ informed (t + 1) := by
    intro heq
    exact hv (heq.symm ▸ hvnext)
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hmono t, hne_sets⟩)
theorem directed_flooding
    {V : Type*} [Fintype V] [Nonempty V]
    (edge : ℕ → V → V → Prop)
    (informed : ℕ → Finset V)
    (hsc : ∀ t, StronglyConnected (edge t))
    (hinitial : (informed 0).Nonempty)
    (hmono : ∀ t, informed t ⊆ informed (t + 1))
    (hdeliver : ∀ t ⦃u v : V⦄, u ∈ informed t → edge t u v →
      v ∈ informed (t + 1)) :
    informed (Nat.card V - 1) = Finset.univ := by
  rw [Nat.card_eq_fintype_card]
  let last := Fintype.card V - 1
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos
  by_contra hlast
  have hmono_trans {s t : ℕ} (hst : s ≤ t) : informed s ⊆ informed t :=
    informed_mono_trans informed hmono hst
  have hproper : ∀ t, t ≤ last → informed t ≠ Finset.univ := by
    intro t ht heq
    have hsub : informed t ⊆ informed last := hmono_trans ht
    have hall : Finset.univ ⊆ informed last := by simpa [heq] using hsub
    exact hlast (Finset.Subset.antisymm (Finset.subset_univ _) hall)
  have hnonempty : ∀ t, (informed t).Nonempty := by
    intro t
    exact hinitial.mono (hmono_trans (Nat.zero_le t))
  have hgrowth : ∀ t, t ≤ last → (informed 0).card + t ≤ (informed t).card := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have ht_le : t ≤ last := Nat.le_trans (Nat.le_succ t) ht
        have hstrict : (informed t).card < (informed (t + 1)).card :=
          informed_card_strictly_grows edge informed hsc hmono hdeliver
            (hnonempty t) (hproper t ht_le)
        have ih' := ih ht_le
        omega
  have hlarge := hgrowth last (Nat.le_refl last)
  have hinitial_card : 1 ≤ (informed 0).card :=
    Finset.one_le_card.mpr hinitial
  have hfull_card : Fintype.card V ≤ (informed last).card := by
    dsimp [last] at hlarge ⊢
    omega
  have hupper : (informed last).card ≤ Fintype.card V := by
    simpa using Finset.card_le_univ (informed last)
  have heqcard : (informed last).card = Fintype.card V :=
    Nat.le_antisymm hupper hfull_card
  exact hlast (Finset.eq_univ_of_card (informed last) heqcard)
end DirectedCounting
end
section
namespace DirectedCounting
noncomputable def outdegree {V : Type*} (G : Nat → V → V → Prop)
    (t : Nat) (v : V) : Nat :=
  Set.ncard {w | G t v w}
noncomputable def sameHistory {V Input : Type*} (G : Nat → V → V → Prop)
    (input : V → Input) : Nat → V → V → Prop
  | 0, u, v => input u = input v
  | t + 1, u, v =>
      sameHistory G input t u v ∧
      outdegree G (t + 1) u = outdegree G (t + 1) v ∧
      ∀ w,
        Set.ncard {x | G (t + 1) x u ∧ sameHistory G input t x w} =
        Set.ncard {x | G (t + 1) x v ∧ sameHistory G input t x w}
@[simp] theorem sameHistory_zero {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) (u v : V) :
    sameHistory G input 0 u v ↔ input u = input v :=
  Iff.rfl
@[simp] theorem sameHistory_succ {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) (t : Nat) (u v : V) :
    sameHistory G input (t + 1) u v ↔
      sameHistory G input t u v ∧
      outdegree G (t + 1) u = outdegree G (t + 1) v ∧
      ∀ w,
        Set.ncard {x | G (t + 1) x u ∧ sameHistory G input t x w} =
        Set.ncard {x | G (t + 1) x v ∧ sameHistory G input t x w} :=
  Iff.rfl
theorem sameHistory_of_succ {V Input : Type*}
    {G : Nat → V → V → Prop} {input : V → Input} {t : Nat} {u v : V}
    (h : sameHistory G input (t + 1) u v) :
    sameHistory G input t u v :=
  h.1
theorem sameHistory_refl {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) :
    ∀ t v, sameHistory G input t v v := by
  intro t
  induction t with
  | zero => intro v; simp
  | succ t ih =>
      intro v
      exact ⟨ih v, rfl, fun _ ↦ rfl⟩
theorem sameHistory_symm {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) :
    ∀ t u v, sameHistory G input t u v → sameHistory G input t v u := by
  intro t
  induction t with
  | zero => intro u v h; exact h.symm
  | succ t ih =>
      intro u v h
      exact ⟨ih u v h.1, h.2.1.symm, fun w ↦ (h.2.2 w).symm⟩
theorem sameHistory_trans {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) :
    ∀ t u v w,
      sameHistory G input t u v →
      sameHistory G input t v w →
      sameHistory G input t u w := by
  intro t
  induction t with
  | zero => intro u v w huv hvw; exact huv.trans hvw
  | succ t ih =>
      intro u v w huv hvw
      exact ⟨ih u v w huv.1 hvw.1, huv.2.1.trans hvw.2.1,
        fun x ↦ (huv.2.2 x).trans (hvw.2.2 x)⟩
noncomputable def historySetoid {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) (t : Nat) : Setoid V where
  r := sameHistory G input t
  iseqv :=
    ⟨sameHistory_refl G input t,
      fun h ↦ sameHistory_symm G input t _ _ h,
      fun h₁ h₂ ↦ sameHistory_trans G input t _ _ _ h₁ h₂⟩
abbrev HistoryClass {V Input : Type*} (G : Nat → V → V → Prop)
    (input : V → Input) (t : Nat) :=
  Quotient (historySetoid G input t)
noncomputable def forgetHistoryClass {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) (t : Nat) :
    HistoryClass G input (t + 1) → HistoryClass G input t :=
  Quotient.map id (fun _ _ h ↦ sameHistory_of_succ h)
theorem forgetHistoryClass_surjective {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) (t : Nat) :
    Function.Surjective (forgetHistoryClass G input t) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro v
  exact ⟨Quotient.mk'' v, rfl⟩
def HistoryBranches {V Input : Type*} (G : Nat → V → V → Prop)
    (input : V → Input) (t : Nat) : Prop :=
  ∃ u v, sameHistory G input t u v ∧
    ¬sameHistory G input (t + 1) u v
theorem forgetHistoryClass_not_injective_of_branches {V Input : Type*}
    (G : Nat → V → V → Prop) (input : V → Input) (t : Nat)
    (hbranch : HistoryBranches G input t) :
    ¬Function.Injective (forgetHistoryClass G input t) := by
  rintro hinj
  obtain ⟨u, v, hold, hnew⟩ := hbranch
  have hparents :
      forgetHistoryClass G input t (Quotient.mk'' u) =
        forgetHistoryClass G input t (Quotient.mk'' v) :=
    Quotient.sound hold
  have hchildren := hinj hparents
  exact hnew (Quotient.exact hchildren)
theorem historyClass_card_lt_of_branches {V Input : Type*} [Finite V]
    (G : Nat → V → V → Prop) (input : V → Input) (t : Nat)
    (hbranch : HistoryBranches G input t) :
    Nat.card (HistoryClass G input t) <
      Nat.card (HistoryClass G input (t + 1)) := by
  letI : Fintype (HistoryClass G input t) := Fintype.ofFinite _
  letI : Fintype (HistoryClass G input (t + 1)) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective
      (forgetHistoryClass G input t)
      (forgetHistoryClass_surjective G input t)
      (forgetHistoryClass_not_injective_of_branches G input t hbranch)
end DirectedCounting
end
section
namespace DirectedCounting
def pairedGraph {V W : Type*}
    (G : ℕ → V → V → Prop) (H : ℕ → W → W → Prop) :
    ℕ → Sum V W → Sum V W → Prop
  | t, Sum.inl u, Sum.inl v => G t u v
  | t, Sum.inr u, Sum.inr v => H t u v
  | _, _, _ => False
def pairedInput {V W Input : Type*}
    (inputV : V → Input) (inputW : W → Input) : Sum V W → Input
  | Sum.inl v => inputV v
  | Sum.inr w => inputW w
noncomputable def crossSameHistory {V W Input : Type*}
    (G : ℕ → V → V → Prop) (H : ℕ → W → W → Prop)
    (inputV : V → Input) (inputW : W → Input)
    (t : ℕ) (v : V) (w : W) : Prop :=
  sameHistory (pairedGraph G H) (pairedInput inputV inputW) t
    (Sum.inl v) (Sum.inr w)
theorem outdegree_pairedGraph_inl
    {V W : Type*} [Fintype V] [Fintype W]
    (G : ℕ → V → V → Prop) (H : ℕ → W → W → Prop)
    (t : ℕ) (v : V) :
    outdegree (pairedGraph G H) t (Sum.inl v) = outdegree G t v := by
  classical
  unfold outdegree
  symm
  apply Set.ncard_congr
    (s := {w : V | G t v w})
    (t := {a : Sum V W | pairedGraph G H t (Sum.inl v) a})
    (fun w _ ↦ Sum.inl w)
  · intro w hw
    simpa [pairedGraph] using hw
  · intro a b ha hb hab
    exact Sum.inl_injective hab
  · intro a ha
    cases a with
    | inl w => exact ⟨w, by simpa [pairedGraph] using ha, rfl⟩
    | inr w => simp [pairedGraph] at ha
theorem outdegree_pairedGraph_inr
    {V W : Type*} [Fintype V] [Fintype W]
    (G : ℕ → V → V → Prop) (H : ℕ → W → W → Prop)
    (t : ℕ) (w : W) :
    outdegree (pairedGraph G H) t (Sum.inr w) = outdegree H t w := by
  classical
  unfold outdegree
  symm
  apply Set.ncard_congr
    (s := {x : W | H t w x})
    (t := {a : Sum V W | pairedGraph G H t (Sum.inr w) a})
    (fun x _ ↦ Sum.inr x)
  · intro x hx
    simpa [pairedGraph] using hx
  · intro a b ha hb hab
    exact Sum.inr_injective hab
  · intro a ha
    cases a with
    | inl v => simp [pairedGraph] at ha
    | inr x => exact ⟨x, by simpa [pairedGraph] using ha, rfl⟩
theorem crossSameHistory_outdegree
    {V W Input : Type*} [Fintype V] [Fintype W]
    {G : ℕ → V → V → Prop} {H : ℕ → W → W → Prop}
    {inputV : V → Input} {inputW : W → Input}
    {t : ℕ} {v : V} {w : W}
    (hcross : crossSameHistory G H inputV inputW (t + 1) v w) :
    outdegree G (t + 1) v = outdegree H (t + 1) w := by
  have hdegree := hcross.2.1
  simpa [outdegree_pairedGraph_inl, outdegree_pairedGraph_inr] using hdegree
theorem sameHistory_of_le {A Input : Type*}
    {K : ℕ → A → A → Prop} {input : A → Input}
    {s t : ℕ} {u v : A} (hst : s ≤ t)
    (h : sameHistory K input t u v) :
    sameHistory K input s u v := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
      exact ih (sameHistory_of_succ h)
inductive TemporalReach {V : Type*}
    (G : ℕ → V → V → Prop) (start : ℕ) (source : V) : ℕ → V → Prop
  | zero : TemporalReach G start source 0 source
  | stay {k : ℕ} {v : V} :
      TemporalReach G start source k v →
      TemporalReach G start source (k + 1) v
  | send {k : ℕ} {u v : V} :
      TemporalReach G start source k u →
      G (start + k + 1) u v →
      TemporalReach G start source (k + 1) v
noncomputable def temporalInformed {V : Type*} [Fintype V]
    (G : ℕ → V → V → Prop) (start : ℕ) (source : V) (k : ℕ) : Finset V :=
  by
    classical
    exact Finset.univ.filter fun v ↦ TemporalReach G start source k v
@[simp] theorem mem_temporalInformed {V : Type*} [Fintype V]
    (G : ℕ → V → V → Prop) (start : ℕ) (source : V) (k : ℕ) (v : V) :
    v ∈ temporalInformed G start source k ↔
      TemporalReach G start source k v := by
  classical
  simp [temporalInformed]
theorem temporalReach_card_sub_one {V : Type*} [Fintype V]
    (G : ℕ → V → V → Prop)
    (hsc : ∀ t, StronglyConnected (G t))
    (start : ℕ) (source target : V) :
    TemporalReach G start source (Nat.card V - 1) target := by
  classical
  letI : Nonempty V := ⟨source⟩
  let informed : ℕ → Finset V := temporalInformed G start source
  let edge : ℕ → V → V → Prop := fun k ↦ G (start + k + 1)
  have hinitial : (informed 0).Nonempty := by
    refine ⟨source, ?_⟩
    simp [informed, TemporalReach.zero]
  have hmono : ∀ k, informed k ⊆ informed (k + 1) := by
    intro k v hv
    have hreach : TemporalReach G start source k v := by
      simpa [informed] using hv
    simpa [informed] using TemporalReach.stay hreach
  have hdeliver : ∀ k ⦃u v : V⦄, u ∈ informed k → edge k u v →
      v ∈ informed (k + 1) := by
    intro k u v hu huv
    have hreach : TemporalReach G start source k u := by
      simpa [informed] using hu
    simpa [informed, edge, Nat.add_assoc] using TemporalReach.send hreach huv
  have hall : informed (Nat.card V - 1) = Finset.univ :=
    directed_flooding edge informed
      (fun k ↦ by simpa [edge, Nat.add_assoc] using hsc (start + k + 1))
      hinitial hmono hdeliver
  have htarget : target ∈ informed (Nat.card V - 1) := by
    rw [hall]
    exact Finset.mem_univ target
  simpa [informed] using htarget
theorem exists_cross_origin_of_temporalReach
    {V W Input : Type*} [Fintype V] [Fintype W]
    {G : ℕ → V → V → Prop} {H : ℕ → W → W → Prop}
    {inputV : V → Input} {inputW : W → Input}
    {start k : ℕ} {source target : V} {matchingTarget : W}
    (hreach : TemporalReach G start source k target)
    (hcross : crossSameHistory G H inputV inputW
      (start + k) target matchingTarget) :
    ∃ matchingSource : W,
      crossSameHistory G H inputV inputW start source matchingSource := by
  induction hreach generalizing matchingTarget with
  | zero =>
      simpa using ⟨matchingTarget, hcross⟩
  | @stay k target hreach ih =>
      have hcrossSucc :
          sameHistory (pairedGraph G H) (pairedInput inputV inputW)
            ((start + k) + 1) (Sum.inl target) (Sum.inr matchingTarget) := by
        simpa [crossSameHistory, Nat.add_assoc] using hcross
      have hprevious := sameHistory_of_succ hcrossSucc
      exact ih (by simpa [crossSameHistory] using hprevious)
  | @send k previous target hreach hedge ih =>
      let K := pairedGraph G H
      let input := pairedInput inputV inputW
      have hcrossSucc : sameHistory K input ((start + k) + 1)
          (Sum.inl target) (Sum.inr matchingTarget) := by
        simpa [K, input, crossSameHistory, Nat.add_assoc] using hcross
      have hcounts := hcrossSucc.2.2 (Sum.inl previous)
      let leftSources : Set (Sum V W) :=
        {a | K (start + k + 1) a (Sum.inl target) ∧
          sameHistory K input (start + k) a (Sum.inl previous)}
      let rightSources : Set (Sum V W) :=
        {a | K (start + k + 1) a (Sum.inr matchingTarget) ∧
          sameHistory K input (start + k) a (Sum.inl previous)}
      have hleftNonempty : leftSources.Nonempty := by
        refine ⟨Sum.inl previous, ?_⟩
        exact ⟨by simpa [K, pairedGraph, Nat.add_assoc] using hedge,
          sameHistory_refl K input (start + k) (Sum.inl previous)⟩
      have hleftPos : 0 < leftSources.ncard :=
        (Set.ncard_pos).2 hleftNonempty
      have hcountEq : leftSources.ncard = rightSources.ncard := by
        simpa [leftSources, rightSources, K, input, Nat.add_assoc] using hcounts
      have hrightPos : 0 < rightSources.ncard := by
        rw [← hcountEq]
        exact hleftPos
      obtain ⟨a, haEdge, haHistory⟩ :=
        ((Set.ncard_pos).1 hrightPos : rightSources.Nonempty)
      cases a with
      | inl a =>
          simp [K, pairedGraph] at haEdge
      | inr a =>
          have hsourceCross : crossSameHistory G H inputV inputW
              (start + k) previous a := by
            exact sameHistory_symm K input (start + k) _ _ haHistory
          exact ih hsourceCross
theorem exists_cross_match_of_equal_leaders
    {V W Input : Type*} [Fintype V] [Fintype W]
    (G : ℕ → V → V → Prop) (H : ℕ → W → W → Prop)
    (inputV : V → Input) (inputW : W → Input)
    (leaderV : V) (leaderW : W)
    (hscG : ∀ t, StronglyConnected (G t))
    {start T : ℕ}
    (hvisible : start + (Nat.card V - 1) ≤ T)
    (hleaders : crossSameHistory G H inputV inputW T leaderV leaderW)
    (source : V) :
    ∃ matchingSource : W,
      crossSameHistory G H inputV inputW start source matchingSource := by
  let delay := Nat.card V - 1
  have hreach : TemporalReach G start source delay leaderV :=
    temporalReach_card_sub_one G hscG start source leaderV
  have hleaderEarlier : crossSameHistory G H inputV inputW
      (start + delay) leaderV leaderW := by
    exact sameHistory_of_le hvisible hleaders
  exact exists_cross_origin_of_temporalReach hreach hleaderEarlier
end DirectedCounting
end
section
namespace Counting
open DirectedCounting
open scoped BigOperators
theorem mem_incoming {V A : Type} [Fintype V] (edge : V → V → Nat)
    (state : V → A) (x : V) (a : A) :
    a ∈ incoming edge state x ↔ ∃ y, 0 < edge y x ∧ state y = a := by
  classical
  unfold incoming
  have aux : ∀ (s : Finset V),
      a ∈ ∑ y ∈ s, Multiset.replicate (edge y x) (state y) ↔
        ∃ y ∈ s, 0 < edge y x ∧ state y = a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
        simp [Finset.sum_insert, hb, ih, Multiset.mem_replicate, eq_comm, Nat.pos_iff_ne_zero]
  simpa using aux Finset.univ
def Sees {r : Nat} (h : FullHistory r) : (d : Nat) → FullHistory (r + d) → Prop
  | 0, v => h = v
  | d + 1, v => Sees h d v.1 ∨ ∃ z ∈ v.2.2, Sees h d z
theorem temporalReach_succ_iff {V : Type} (G : Nat → V → V → Prop)
    (r : Nat) (source x : V) (d : Nat) :
    TemporalReach G r source (d + 1) x ↔
      TemporalReach G r source d x ∨
        ∃ y, TemporalReach G r source d y ∧ G (r + d + 1) y x := by
  constructor
  · intro h
    cases h with
    | stay h => exact Or.inl h
    | send h edge => exact Or.inr ⟨_, h, edge⟩
  · rintro (h | ⟨y, h, hedge⟩)
    · exact TemporalReach.stay h
    · exact TemporalReach.send h hedge
theorem sees_iff_causal_support {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat)
    (x : V) (h : FullHistory r) :
    Sees h d (history G leader (r + d) x) ↔
      ∃ y, h = history G leader r y ∧
        TemporalReach (fun t u v => 0 < G t u v) r y d x := by
  induction d generalizing x with
  | zero =>
      constructor
      · intro hh
        exact ⟨x, hh, TemporalReach.zero⟩
      · rintro ⟨y, hh, hr⟩
        cases hr
        exact hh
  | succ d ih =>
      change (Sees h d (history G leader (r + d) x) ∨
        ∃ z ∈ incoming (G (r + d + 1)) (history G leader (r + d)) x,
          Sees h d z) ↔ _
      constructor
      · rintro (hold | ⟨z, hz, hseen⟩)
        · obtain ⟨y, hy, hp⟩ := (ih x).mp hold
          exact ⟨y, hy, TemporalReach.stay hp⟩
        · obtain ⟨v, hedge, hv⟩ := (mem_incoming _ _ _ _).mp hz
          rw [← hv] at hseen
          obtain ⟨y, hy, hp⟩ := (ih v).mp hseen
          exact ⟨y, hy, TemporalReach.send hp hedge⟩
      · rintro ⟨y, hy, hp⟩
        rcases (temporalReach_succ_iff _ _ _ _ _).mp hp with hold | ⟨v, hpv, hedge⟩
        · exact Or.inl ((ih x).mpr ⟨y, hy, hold⟩)
        · exact Or.inr ⟨history G leader (r + d) v,
            (mem_incoming _ _ _ _).mpr ⟨v, hedge, rfl⟩,
            (ih v).mpr ⟨y, hy, hpv⟩⟩
theorem temporalReach_after_card_sub_one {V : Type} [Fintype V]
    (G : Nat → V → V → Prop)
    (hsc : ∀ t, 0 < t → StronglyConnected (G t))
    (start : Nat) (source target : V) :
    TemporalReach G start source (Fintype.card V - 1) target := by
  classical
  letI : Nonempty V := ⟨source⟩
  let informed := temporalInformed G start source
  let edge := fun k => G (start + k + 1)
  have initial : (informed 0).Nonempty := by
    exact ⟨source, (mem_temporalInformed _ _ _ _ _).mpr TemporalReach.zero⟩
  have mono : ∀ k, informed k ⊆ informed (k + 1) := by
    intro k v hv
    exact (mem_temporalInformed _ _ _ _ _).mpr
      (TemporalReach.stay ((mem_temporalInformed _ _ _ _ _).mp hv))
  have deliver : ∀ k ⦃u v⦄, u ∈ informed k → edge k u v → v ∈ informed (k + 1) := by
    intro k u v hu huv
    exact (mem_temporalInformed _ _ _ _ _).mpr
      (TemporalReach.send ((mem_temporalInformed _ _ _ _ _).mp hu) huv)
  have full := directed_flooding edge informed
    (fun k => hsc (start + k + 1) (by omega)) initial mono deliver
  have ht : target ∈ informed (Nat.card V - 1) := by
    rw [full]
    exact Finset.mem_univ target
  simpa [informed, Nat.card_eq_fintype_card] using ht
theorem exhaustive_after_delay {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool)
    (hsc : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (r d : Nat) (hd : Fintype.card V - 1 ≤ d) (source observer : V) :
    Sees (history G leader r source) d (history G leader (r + d) observer) := by
  apply (sees_iff_causal_support G leader r d observer _).mpr
  refine ⟨source, rfl, ?_⟩
  have h := temporalReach_after_card_sub_one (fun t u v => 0 < G t u v) hsc r source observer
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ d hd ih => exact TemporalReach.stay ih
end Counting
end
section
namespace DirectedCounting
open scoped BigOperators
noncomputable def multigraphOutdegree {V : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (t : Nat) (v : V) : Nat :=
  ∑ w, G t v w
noncomputable def weightedIncomingFromClass {V : Type*} [Fintype V]
    (edge : V → V → Nat) (same : V → V → Prop)
    (target representative : V) : Nat := by
  classical
  exact ∑ source, if same source representative then edge source target else 0
theorem weightedIncomingFromClass_pos_iff
    {V : Type*} [Fintype V]
    (edge : V → V → Nat) (same : V → V → Prop)
    (target representative : V) :
    0 < weightedIncomingFromClass edge same target representative ↔
      ∃ source, same source representative ∧ 0 < edge source target := by
  classical
  unfold weightedIncomingFromClass
  rw [Finset.sum_pos_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · rintro ⟨source, hpositive⟩
    by_cases hsame : same source representative
    · exact ⟨source, hsame, by simpa [hsame] using hpositive⟩
    · simp [hsame] at hpositive
  · rintro ⟨source, hsame, hedge⟩
    exact ⟨source, by simpa [hsame] using hedge⟩
noncomputable def sameMultigraphHistory {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) : Nat → V → V → Prop
  | 0, u, v => input u = input v
  | t + 1, u, v =>
      sameMultigraphHistory G input t u v ∧
      multigraphOutdegree G (t + 1) u =
        multigraphOutdegree G (t + 1) v ∧
      ∀ representative,
        weightedIncomingFromClass (G (t + 1))
            (sameMultigraphHistory G input t) u representative =
          weightedIncomingFromClass (G (t + 1))
            (sameMultigraphHistory G input t) v representative
@[simp] theorem sameMultigraphHistory_zero
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) (u v : V) :
    sameMultigraphHistory G input 0 u v ↔ input u = input v :=
  Iff.rfl
@[simp] theorem sameMultigraphHistory_succ
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input)
    (t : Nat) (u v : V) :
    sameMultigraphHistory G input (t + 1) u v ↔
      sameMultigraphHistory G input t u v ∧
      multigraphOutdegree G (t + 1) u =
        multigraphOutdegree G (t + 1) v ∧
      ∀ representative,
        weightedIncomingFromClass (G (t + 1))
            (sameMultigraphHistory G input t) u representative =
          weightedIncomingFromClass (G (t + 1))
            (sameMultigraphHistory G input t) v representative :=
  Iff.rfl
theorem sameMultigraphHistory_of_succ
    {V Input : Type*} [Fintype V]
    {G : Nat → V → V → Nat} {input : V → Input}
    {t : Nat} {u v : V}
    (h : sameMultigraphHistory G input (t + 1) u v) :
    sameMultigraphHistory G input t u v :=
  h.1
theorem sameMultigraphHistory_refl
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) :
    ∀ t v, sameMultigraphHistory G input t v v := by
  intro t
  induction t with
  | zero => intro v; simp
  | succ t ih =>
      intro v
      exact ⟨ih v, rfl, fun _ ↦ rfl⟩
theorem sameMultigraphHistory_symm
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) :
    ∀ t u v,
      sameMultigraphHistory G input t u v →
        sameMultigraphHistory G input t v u := by
  intro t
  induction t with
  | zero => intro u v h; exact h.symm
  | succ t ih =>
      intro u v h
      exact ⟨ih u v h.1, h.2.1.symm, fun w ↦ (h.2.2 w).symm⟩
theorem sameMultigraphHistory_trans
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) :
    ∀ t u v w,
      sameMultigraphHistory G input t u v →
      sameMultigraphHistory G input t v w →
        sameMultigraphHistory G input t u w := by
  intro t
  induction t with
  | zero => intro u v w huv hvw; exact huv.trans hvw
  | succ t ih =>
      intro u v w huv hvw
      exact ⟨ih u v w huv.1 hvw.1, huv.2.1.trans hvw.2.1,
        fun x ↦ (huv.2.2 x).trans (hvw.2.2 x)⟩
noncomputable def multigraphHistorySetoid
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) (t : Nat) : Setoid V where
  r := sameMultigraphHistory G input t
  iseqv :=
    ⟨sameMultigraphHistory_refl G input t,
      fun h ↦ sameMultigraphHistory_symm G input t _ _ h,
      fun h₁ h₂ ↦ sameMultigraphHistory_trans G input t _ _ _ h₁ h₂⟩
abbrev MultigraphHistoryClass
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) (t : Nat) :=
  Quotient (multigraphHistorySetoid G input t)
noncomputable def forgetMultigraphHistoryClass
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) (t : Nat) :
    MultigraphHistoryClass G input (t + 1) →
      MultigraphHistoryClass G input t :=
  Quotient.map id (fun _ _ h ↦ sameMultigraphHistory_of_succ h)
theorem forgetMultigraphHistoryClass_surjective
    {V Input : Type*} [Fintype V]
    (G : Nat → V → V → Nat) (input : V → Input) (t : Nat) :
    Function.Surjective (forgetMultigraphHistoryClass G input t) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro v
  exact ⟨Quotient.mk'' v, rfl⟩
def IsUndirectedMultigraph {V : Type*}
    (G : Nat → V → V → Nat) : Prop :=
  ∀ t u v, G t u v = G t v u
def MultigraphRoundConnected {V : Type*}
    (G : Nat → V → V → Nat) (t : Nat) : Prop :=
  StronglyConnected (fun u v ↦ 0 < G t u v)
def pairedMultigraph {V W : Type*}
    (G : Nat → V → V → Nat) (H : Nat → W → W → Nat) :
    Nat → Sum V W → Sum V W → Nat
  | t, Sum.inl u, Sum.inl v => G t u v
  | t, Sum.inr u, Sum.inr v => H t u v
  | _, _, _ => 0
def pairedMultigraphInput {V W Input : Type*}
    (inputV : V → Input) (inputW : W → Input) : Sum V W → Input
  | Sum.inl v => inputV v
  | Sum.inr w => inputW w
noncomputable def crossSameMultigraphHistory
    {V W Input : Type*} [Fintype V] [Fintype W]
    (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (inputV : V → Input) (inputW : W → Input)
    (t : Nat) (v : V) (w : W) : Prop :=
  sameMultigraphHistory (pairedMultigraph G H)
    (pairedMultigraphInput inputV inputW) t (Sum.inl v) (Sum.inr w)
theorem crossSameMultigraphHistory_of_succ
    {V W Input : Type*} [Fintype V] [Fintype W]
    {G : Nat → V → V → Nat} {H : Nat → W → W → Nat}
    {inputV : V → Input} {inputW : W → Input}
    {t : Nat} {v : V} {w : W}
    (h : crossSameMultigraphHistory G H inputV inputW (t + 1) v w) :
    crossSameMultigraphHistory G H inputV inputW t v w :=
  h.1
end DirectedCounting
end
section
namespace DirectedCounting
theorem multigraphOutdegree_paired_inl
    {V W : Type*} [Fintype V] [Fintype W]
    (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (t : Nat) (v : V) :
    multigraphOutdegree (pairedMultigraph G H) t (Sum.inl v) =
      multigraphOutdegree G t v := by
  classical
  unfold multigraphOutdegree
  rw [Fintype.sum_sum_type]
  simp [pairedMultigraph]
theorem multigraphOutdegree_paired_inr
    {V W : Type*} [Fintype V] [Fintype W]
    (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (t : Nat) (w : W) :
    multigraphOutdegree (pairedMultigraph G H) t (Sum.inr w) =
      multigraphOutdegree H t w := by
  classical
  unfold multigraphOutdegree
  rw [Fintype.sum_sum_type]
  simp [pairedMultigraph]
theorem sameMultigraphHistory_of_le
    {A Input : Type*} [Fintype A]
    {K : Nat → A → A → Nat} {input : A → Input}
    {s t : Nat} {u v : A} (hst : s ≤ t)
    (h : sameMultigraphHistory K input t u v) :
    sameMultigraphHistory K input s u v := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact ih (sameMultigraphHistory_of_succ h)
theorem exists_cross_multigraph_origin_of_temporalReach
    {V W Input : Type*} [Fintype V] [Fintype W]
    {G : Nat → V → V → Nat} {H : Nat → W → W → Nat}
    {inputV : V → Input} {inputW : W → Input}
    {start k : Nat} {source target : V} {matchingTarget : W}
    (hreach : TemporalReach (fun t u v ↦ 0 < G t u v)
      start source k target)
    (hcross : crossSameMultigraphHistory G H inputV inputW
      (start + k) target matchingTarget) :
    ∃ matchingSource : W,
      crossSameMultigraphHistory G H inputV inputW
        start source matchingSource := by
  induction hreach generalizing matchingTarget with
  | zero => simpa using ⟨matchingTarget, hcross⟩
  | @stay k target hreach ih =>
      have hcrossSucc :
          sameMultigraphHistory (pairedMultigraph G H)
            (pairedMultigraphInput inputV inputW) ((start + k) + 1)
            (Sum.inl target) (Sum.inr matchingTarget) := by
        simpa [crossSameMultigraphHistory, Nat.add_assoc] using hcross
      have hprevious := sameMultigraphHistory_of_succ hcrossSucc
      exact ih (by simpa [crossSameMultigraphHistory] using hprevious)
  | @send k previous target hreach hedge ih =>
      let K := pairedMultigraph G H
      let input := pairedMultigraphInput inputV inputW
      have hcrossSucc : sameMultigraphHistory K input ((start + k) + 1)
          (Sum.inl target) (Sum.inr matchingTarget) := by
        simpa [K, input, crossSameMultigraphHistory, Nat.add_assoc] using hcross
      have hcounts := hcrossSucc.2.2 (Sum.inl previous)
      have hleftPos :
          0 < weightedIncomingFromClass (K (start + k + 1))
            (sameMultigraphHistory K input (start + k))
            (Sum.inl target) (Sum.inl previous) := by
        apply (weightedIncomingFromClass_pos_iff _ _ _ _).2
        refine ⟨Sum.inl previous,
          sameMultigraphHistory_refl K input (start + k) _, ?_⟩
        simpa [K, pairedMultigraph, Nat.add_assoc] using hedge
      have hrightPos :
          0 < weightedIncomingFromClass (K (start + k + 1))
            (sameMultigraphHistory K input (start + k))
            (Sum.inr matchingTarget) (Sum.inl previous) := by
        rw [← hcounts]
        simpa [Nat.add_assoc] using hleftPos
      obtain ⟨a, haHistory, haEdge⟩ :=
        (weightedIncomingFromClass_pos_iff
          (K (start + k + 1))
          (sameMultigraphHistory K input (start + k))
          (Sum.inr matchingTarget) (Sum.inl previous)).1 hrightPos
      cases a with
      | inl a => simp [K, pairedMultigraph] at haEdge
      | inr a =>
          have hsourceCross : crossSameMultigraphHistory G H inputV inputW
              (start + k) previous a := by
            exact sameMultigraphHistory_symm K input (start + k) _ _ haHistory
          exact ih hsourceCross
theorem exists_cross_multigraph_match_of_equal_roots
    {V W Input : Type*} [Fintype V] [Fintype W]
    (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (inputV : V → Input) (inputW : W → Input)
    (rootV : V) (rootW : W)
    (hscG : ∀ t, MultigraphRoundConnected G t)
    {start T : Nat}
    (hvisible : start + (Nat.card V - 1) ≤ T)
    (hroots : crossSameMultigraphHistory G H inputV inputW
      T rootV rootW)
    (source : V) :
    ∃ matchingSource : W,
      crossSameMultigraphHistory G H inputV inputW
        start source matchingSource := by
  let support : Nat → V → V → Prop := fun t u v ↦ 0 < G t u v
  let delay := Nat.card V - 1
  have hreach : TemporalReach support start source delay rootV :=
    temporalReach_card_sub_one support hscG start source rootV
  have hrootEarlier : crossSameMultigraphHistory G H inputV inputW
      (start + delay) rootV rootW :=
    sameMultigraphHistory_of_le hvisible hroots
  exact exists_cross_multigraph_origin_of_temporalReach hreach hrootEarlier
end DirectedCounting
end
section
namespace DirectedCounting
open scoped BigOperators
def weightedIncomingCount {A B : Type*}
    (edge : A → B → Nat) (sources : Finset A) (target : B) : Nat :=
  ∑ source ∈ sources, edge source target
def weightedEdgeCount {A B : Type*}
    (edge : A → B → Nat) (sources : Finset A) (targets : Finset B) : Nat :=
  ∑ target ∈ targets, weightedIncomingCount edge sources target
theorem weightedEdgeCount_transpose {A B : Type*}
    (edge : A → B → Nat) (sources : Finset A) (targets : Finset B) :
    weightedEdgeCount edge sources targets =
      weightedEdgeCount (fun v u ↦ edge u v) targets sources := by
  classical
  unfold weightedEdgeCount weightedIncomingCount
  rw [Finset.sum_comm]
theorem weightedEdgeCount_symm {A : Type*}
    (edge : A → A → Nat) (hsymm : ∀ u v, edge u v = edge v u)
    (left right : Finset A) :
    weightedEdgeCount edge left right = weightedEdgeCount edge right left := by
  rw [weightedEdgeCount_transpose]
  apply Finset.sum_congr rfl
  intro u hu
  unfold weightedIncomingCount
  apply Finset.sum_congr rfl
  intro v hv
  exact hsymm u v
theorem weightedEdgeCount_eq_mul_card_of_constant_incoming
    {A B : Type*} (edge : A → B → Nat)
    (sources : Finset A) (targets : Finset B) (multiplicity : Nat)
    (hconstant : ∀ v ∈ targets,
      weightedIncomingCount edge sources v = multiplicity) :
    weightedEdgeCount edge sources targets = multiplicity * targets.card := by
  classical
  unfold weightedEdgeCount
  calc
    (∑ v ∈ targets, weightedIncomingCount edge sources v) =
        ∑ _v ∈ targets, multiplicity := Finset.sum_congr rfl hconstant
    _ = targets.card * multiplicity :=
      Finset.sum_const_nat (fun _ _ ↦ rfl)
    _ = multiplicity * targets.card := Nat.mul_comm _ _
theorem weightedEdgeCount_biUnion {A B I : Type*} [DecidableEq B]
    (edge : A → B → Nat) (sources : Finset A)
    (indices : Finset I) (targets : I → Finset B)
    (hdisjoint : (indices : Set I).PairwiseDisjoint targets) :
    weightedEdgeCount edge sources (indices.biUnion targets) =
      ∑ i ∈ indices, weightedEdgeCount edge sources (targets i) := by
  classical
  unfold weightedEdgeCount
  exact Finset.sum_biUnion hdisjoint
theorem weightedIncomingCount_mono_sources {A B : Type*}
    (edge : A → B → Nat) {small large : Finset A} (target : B)
    (hsubset : small ⊆ large) :
    weightedIncomingCount edge small target ≤
      weightedIncomingCount edge large target := by
  unfold weightedIncomingCount
  exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun _ _ _ ↦ Nat.zero_le _)
theorem weightedEdgeCount_mono_targets {A B : Type*}
    (edge : A → B → Nat) (sources : Finset A)
    {small large : Finset B} (hsubset : small ⊆ large) :
    weightedEdgeCount edge sources small ≤
      weightedEdgeCount edge sources large := by
  unfold weightedEdgeCount
  exact Finset.sum_le_sum_of_subset_of_nonneg hsubset
    (fun _ _ _ ↦ Nat.zero_le _)
theorem weightedEdgeCount_mono {A B : Type*}
    (edge : A → B → Nat)
    {smallSources largeSources : Finset A}
    {smallTargets largeTargets : Finset B}
    (hsources : smallSources ⊆ largeSources)
    (htargets : smallTargets ⊆ largeTargets) :
    weightedEdgeCount edge smallSources smallTargets ≤
      weightedEdgeCount edge largeSources largeTargets := by
  calc
    weightedEdgeCount edge smallSources smallTargets ≤
        weightedEdgeCount edge largeSources smallTargets := by
      unfold weightedEdgeCount
      apply Finset.sum_le_sum
      intro target htarget
      exact weightedIncomingCount_mono_sources edge target hsources
    _ ≤ weightedEdgeCount edge largeSources largeTargets :=
      weightedEdgeCount_mono_targets edge largeSources htargets
end DirectedCounting
end
section
namespace DirectedCounting.PaperHistory
open scoped BigOperators
variable {V Input : Type*} [Fintype V]
variable (G : Nat → V → V → Nat) (input : V → Input)
abbrev Node (t : Nat) := MultigraphHistoryClass G input t
noncomputable instance nodeFintype (t : Nat) : Fintype (Node G input t) :=
  Fintype.ofFinite _
noncomputable instance nodeDecidableEq (t : Nat) : DecidableEq (Node G input t) :=
  Classical.decEq _
noncomputable def classOf (t : Nat) (v : V) : Node G input t := Quotient.mk'' v
noncomputable def fiber (t : Nat) (c : Node G input t) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ classOf G input t v = c)
noncomputable def anonymity (t : Nat) (c : Node G input t) : Nat :=
  (fiber G input t c).card
@[simp] theorem mem_fiber (t : Nat) (c : Node G input t) (v : V) :
    v ∈ fiber G input t c ↔ classOf G input t v = c := by
  classical
  simp [fiber]
@[simp] theorem classOf_out (t : Nat) (c : Node G input t) :
    classOf G input t c.out = c := Quotient.out_eq' c
theorem anonymity_pos (t : Nat) (c : Node G input t) :
    0 < anonymity G input t c := by
  apply Finset.card_pos.mpr
  exact ⟨c.out, (mem_fiber G input t c c.out).mpr (classOf_out G input t c)⟩
theorem classOf_eq_iff (t : Nat) (u v : V) :
    classOf G input t u = classOf G input t v ↔
      sameMultigraphHistory G input t u v := Quotient.eq
theorem sameHistory_of_mem_fiber (t : Nat) (c : Node G input t)
    {u v : V} (hu : u ∈ fiber G input t c) (hv : v ∈ fiber G input t c) :
    sameMultigraphHistory G input t u v := by
  apply (classOf_eq_iff G input t u v).mp
  exact (mem_fiber G input t c u).mp hu |>.trans
    ((mem_fiber G input t c v).mp hv).symm
theorem fibers_pairwiseDisjoint (t : Nat) (visible : Finset (Node G input t)) :
    (visible : Set (Node G input t)).PairwiseDisjoint (fiber G input t) := by
  intro a _ b _ hab
  apply Finset.disjoint_left.mpr
  intro v hva hvb
  exact hab (((mem_fiber G input t a v).mp hva).symm.trans
    ((mem_fiber G input t b v).mp hvb))
theorem sum_anonymity_eq_card_filter (t : Nat)
    (visible : Finset (Node G input t)) :
    (∑ c ∈ visible, anonymity G input t c) =
      (Finset.univ.filter (fun v ↦ classOf G input t v ∈ visible)).card := by
  classical
  exact Finset.sum_card_fiberwise_eq_card_filter Finset.univ visible
    (classOf G input t)
theorem visible_mass_le (t : Nat) (visible : Finset (Node G input t)) :
    (∑ c ∈ visible, anonymity G input t c) ≤ Fintype.card V := by
  classical
  rw [sum_anonymity_eq_card_filter]
  exact Finset.card_le_univ _
theorem visible_mass_eq_iff_exhaustive (t : Nat)
    (visible : Finset (Node G input t)) :
    (∑ c ∈ visible, anonymity G input t c) = Fintype.card V ↔
      visible = Finset.univ := by
  classical
  rw [sum_anonymity_eq_card_filter]
  constructor
  · intro hmass
    have hall := Finset.eq_univ_of_card _ hmass
    apply Finset.eq_univ_of_forall
    intro c
    have hmem : c.out ∈ Finset.univ.filter
        (fun v ↦ classOf G input t v ∈ visible) := by rw [hall]; simp
    simpa using hmem
  · intro h
    simp [h]
@[simp] theorem total_anonymity (t : Nat) :
    (∑ c : Node G input t, anonymity G input t c) = Fintype.card V :=
  (visible_mass_eq_iff_exhaustive G input t Finset.univ).mpr rfl
noncomputable def parent (t : Nat) : Node G input (t + 1) → Node G input t :=
  forgetMultigraphHistoryClass G input t
@[simp] theorem parent_classOf (t : Nat) (v : V) :
    parent G input t (classOf G input (t + 1) v) = classOf G input t v := rfl
theorem fiber_subset_parent (t : Nat) (c : Node G input (t + 1)) :
    fiber G input (t + 1) c ⊆ fiber G input t (parent G input t c) := by
  intro v hv
  apply (mem_fiber G input t _ v).mpr
  have h := congrArg (parent G input t) ((mem_fiber G input (t + 1) c v).mp hv)
  exact h
theorem children_mass_eq_card_filter (t : Nat)
    (visible : Finset (Node G input (t + 1))) (p : Node G input t) :
    (∑ c ∈ visible.filter (fun c ↦ parent G input t c = p),
      anonymity G input (t + 1) c) =
    ((fiber G input t p).filter
      (fun v ↦ classOf G input (t + 1) v ∈ visible)).card := by
  classical
  rw [sum_anonymity_eq_card_filter]
  congr 1
  ext v
  simp [fiber, and_comm]
theorem children_mass_le (t : Nat)
    (visible : Finset (Node G input (t + 1))) (p : Node G input t) :
    (∑ c ∈ visible.filter (fun c ↦ parent G input t c = p),
      anonymity G input (t + 1) c) ≤ anonymity G input t p := by
  classical
  rw [children_mass_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset _ _)
theorem children_mass_eq_iff (t : Nat)
    (visible : Finset (Node G input (t + 1))) (p : Node G input t) :
    (∑ c ∈ visible.filter (fun c ↦ parent G input t c = p),
      anonymity G input (t + 1) c) = anonymity G input t p ↔
    ∀ c, parent G input t c = p → c ∈ visible := by
  classical
  rw [children_mass_eq_card_filter]
  change _ = (fiber G input t p).card ↔ _
  constructor
  · intro heq c hc
    have hsets := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset (fun v ↦ classOf G input (t + 1) v ∈ visible)
        (fiber G input t p)) (Nat.le_of_eq heq.symm)
    have hparent : c.out ∈ fiber G input t p := by
      apply (mem_fiber G input t p c.out).mpr
      rw [← parent_classOf G input t c.out, classOf_out, hc]
    have hselected : c.out ∈ (fiber G input t p).filter
        (fun v ↦ classOf G input (t + 1) v ∈ visible) := by
      rw [hsets]; exact hparent
    simpa using (Finset.mem_filter.mp hselected).2
  · intro hall
    congr 1
    apply Finset.filter_eq_self.mpr
    intro v hv
    apply hall
    simpa using (mem_fiber G input t p v).mp hv
theorem input_eq_of_mem_fiber (t : Nat) (c : Node G input t)
    {u v : V} (hu : u ∈ fiber G input t c) (hv : v ∈ fiber G input t c) :
    input u = input v := by
  exact sameMultigraphHistory_of_le (Nat.zero_le t)
    (sameHistory_of_mem_fiber G input t c hu hv)
noncomputable def label (t : Nat) (c : Node G input t) : Input := input c.out
@[simp] theorem label_classOf (t : Nat) (v : V) :
    label G input t (classOf G input t v) = input v := by
  apply input_eq_of_mem_fiber G input t (classOf G input t v)
  · exact (mem_fiber G input t _ _).mpr (classOf_out G input t _)
  · simp
theorem label_parent (t : Nat) (c : Node G input (t + 1)) :
    label G input t (parent G input t c) = label G input (t + 1) c := by
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective c
  exact (label_classOf G input t v).trans (label_classOf G input (t + 1) v).symm
theorem label_mass_le [DecidableEq Input] (t : Nat)
    (visible : Finset (Node G input t)) (value : Input) :
    (∑ c ∈ visible.filter (fun c ↦ label G input t c = value),
      anonymity G input t c) ≤
    (Finset.univ.filter (fun v ↦ input v = value)).card := by
  classical
  rw [sum_anonymity_eq_card_filter]
  apply Finset.card_le_card
  intro v hv
  simpa using (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
theorem label_mass_eq [DecidableEq Input] (t : Nat) (value : Input) :
    (∑ c ∈ Finset.univ.filter (fun c : Node G input t ↦ label G input t c = value),
      anonymity G input t c) =
    (Finset.univ.filter (fun v ↦ input v = value)).card := by
  classical
  rw [sum_anonymity_eq_card_filter]
  simp
noncomputable def outdegreeLabel (t : Nat) (c : Node G input (t + 1)) : Nat :=
  multigraphOutdegree G (t + 1) c.out
noncomputable def redMultiplicity (t : Nat)
    (p : Node G input t) (c : Node G input (t + 1)) : Nat :=
  weightedIncomingCount (G (t + 1)) (fiber G input t p) c.out
theorem outdegree_eq_label (t : Nat) (c : Node G input (t + 1))
    {v : V} (hv : v ∈ fiber G input (t + 1) c) :
    multigraphOutdegree G (t + 1) v = outdegreeLabel G input t c := by
  exact (sameHistory_of_mem_fiber G input (t + 1) c hv
    ((mem_fiber G input (t + 1) c c.out).mpr (classOf_out G input _ c))).2.1
theorem incoming_fiber_eq_history (t : Nat) (p : Node G input t) (v : V) :
    weightedIncomingCount (G (t + 1)) (fiber G input t p) v =
      weightedIncomingFromClass (G (t + 1)) (sameMultigraphHistory G input t) v p.out := by
  classical
  unfold weightedIncomingCount weightedIncomingFromClass fiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  have hequiv : classOf G input t u = p ↔ sameMultigraphHistory G input t u p.out := by
    constructor
    · intro h
      exact (classOf_eq_iff G input t u p.out).mp
        (h.trans (classOf_out G input t p).symm)
    · intro h
      exact ((classOf_eq_iff G input t u p.out).mpr h).trans
        (classOf_out G input t p)
  simp only [hequiv]
theorem incoming_eq_redMultiplicity (t : Nat)
    (p : Node G input t) (c : Node G input (t + 1))
    {v : V} (hv : v ∈ fiber G input (t + 1) c) :
    weightedIncomingCount (G (t + 1)) (fiber G input t p) v =
      redMultiplicity G input t p c := by
  unfold redMultiplicity
  rw [incoming_fiber_eq_history, incoming_fiber_eq_history]
  exact (sameHistory_of_mem_fiber G input (t + 1) c hv
    ((mem_fiber G input (t + 1) c c.out).mpr (classOf_out G input _ c))).2.2 p.out
theorem flow_incoming (t : Nat)
    (p : Node G input t) (c : Node G input (t + 1)) :
    weightedEdgeCount (G (t + 1)) (fiber G input t p) (fiber G input (t + 1) c) =
      redMultiplicity G input t p c * anonymity G input (t + 1) c := by
  exact weightedEdgeCount_eq_mul_card_of_constant_incoming _ _ _ _
    (fun _ hv ↦ incoming_eq_redMultiplicity G input t p c hv)
theorem flow_outgoing (t : Nat) (c : Node G input (t + 1)) :
    weightedEdgeCount (G (t + 1)) (fiber G input (t + 1) c) Finset.univ =
      outdegreeLabel G input t c * anonymity G input (t + 1) c := by
  rw [weightedEdgeCount_transpose]
  apply weightedEdgeCount_eq_mul_card_of_constant_incoming
  intro v hv
  exact outdegree_eq_label G input t c hv
theorem all_fibers_union [DecidableEq V] (t : Nat) :
    Finset.univ.biUnion (fiber G input t) = (Finset.univ : Finset V) := by
  classical
  apply Finset.eq_univ_of_forall
  intro v
  apply Finset.mem_biUnion.mpr
  exact ⟨classOf G input t v, Finset.mem_univ _, by simp⟩
theorem children_fibers_union [DecidableEq V] (t : Nat) (p : Node G input t) :
    (Finset.univ.filter (fun c : Node G input (t + 1) ↦ parent G input t c = p)).biUnion
      (fiber G input (t + 1)) = fiber G input t p := by
  classical
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_fiber]
  constructor
  · rintro ⟨c, hc, hvc⟩
    rw [← hvc, parent_classOf] at hc
    exact hc
  · intro hv
    exact ⟨classOf G input (t + 1) v, by simpa using hv, rfl⟩
theorem flow_balance (t : Nat) (p : Node G input t) :
    (∑ c : Node G input (t + 1),
      redMultiplicity G input t p c * anonymity G input (t + 1) c) =
    ∑ c ∈ Finset.univ.filter (fun c : Node G input (t + 1) ↦ parent G input t c = p),
      outdegreeLabel G input t c * anonymity G input (t + 1) c := by
  classical
  calc
    _ = ∑ c : Node G input (t + 1),
        weightedEdgeCount (G (t + 1)) (fiber G input t p)
          (fiber G input (t + 1) c) := by
      apply Finset.sum_congr rfl
      intro c _
      exact (flow_incoming G input t p c).symm
    _ = weightedEdgeCount (G (t + 1)) (fiber G input t p) Finset.univ := by
      rw [← weightedEdgeCount_biUnion _ _ _ _ (fibers_pairwiseDisjoint G input _ _),
        all_fibers_union]
    _ = weightedEdgeCount (fun v u ↦ G (t + 1) u v) Finset.univ
        (fiber G input t p) := weightedEdgeCount_transpose _ _ _
    _ = ∑ c ∈ Finset.univ.filter
        (fun c : Node G input (t + 1) ↦ parent G input t c = p),
        weightedEdgeCount (fun v u ↦ G (t + 1) u v) Finset.univ
          (fiber G input (t + 1) c) := by
      rw [← children_fibers_union G input t p]
      exact weightedEdgeCount_biUnion _ _ _ _ (fibers_pairwiseDisjoint G input _ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c _
      rw [← weightedEdgeCount_transpose (G (t + 1))]
      exact flow_outgoing G input t c
end DirectedCounting.PaperHistory
end
section
namespace Counting
open DirectedCounting
open scoped BigOperators
theorem count_incoming {V A : Type} [Fintype V] [DecidableEq A]
    (edge : V → V → Nat) (state : V → A) (x : V) (a : A) :
    (incoming edge state x).count a = ∑ y, if state y = a then edge y x else 0 := by
  classical
  unfold incoming
  have aux : ∀ (s : Finset V),
      (∑ y ∈ s, Multiset.replicate (edge y x) (state y)).count a =
        ∑ y ∈ s, if state y = a then edge y x else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih => simp [Finset.sum_insert, hb, ih, Multiset.count_replicate]
  simpa using aux Finset.univ
theorem history_eq_iff_sameMultigraphHistory {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t : Nat) (x y : V) :
    history G leader t x = history G leader t y ↔
      sameMultigraphHistory G leader t x y := by
  classical
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
      change (_ = _) ↔ (_ ∧ _ ∧ _)
      constructor
      · intro heq
        have hp := congrArg Prod.fst heq
        have hd := congrArg (fun h : FullHistory (t + 1) => h.2.1) heq
        have hm := congrArg (fun h : FullHistory (t + 1) => h.2.2) heq
        refine ⟨(ih x y).mp hp, hd, ?_⟩
        intro z
        have hc := congrArg (Multiset.count (history G leader t z)) hm
        simp only [history, count_incoming] at hc
        simpa only [weightedIncomingFromClass, ← ih] using hc
      · rintro ⟨hp, hd, hm⟩
        apply Prod.ext ((ih x y).mpr hp)
        apply Prod.ext hd
        apply Multiset.ext.mpr
        intro a
        simp only [history, count_incoming]
        by_cases ha : ∃ z, history G leader t z = a
        · obtain ⟨z, rfl⟩ := ha
          simpa only [weightedIncomingFromClass, ← ih] using hm z
        · have hnone : ∀ z, history G leader t z ≠ a := by simpa using ha
          simp [hnone]
theorem Protocol.same_class_same_status {State V : Type} [Fintype V]
    (P : Protocol State) (ell : Nat) (G : Nat → V → V → Nat)
    (leader : V → Bool) (t : Nat) (x y : V)
    (h : sameMultigraphHistory G leader t x y) :
    P.trace ell G leader t x = P.trace ell G leader t y :=
  P.same_history_same_status ell G G leader leader t x y
    ((history_eq_iff_sameMultigraphHistory G leader t x y).mpr h)
end Counting
end
section
namespace Counting
open DirectedCounting
def CutConnected {V : Type} [Fintype V] (edge : V → V → Nat) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
    ∃ u ∈ S, ∃ v, v ∉ S ∧ 0 < edge u v
theorem cutConnected_iff {V : Type} [Fintype V] (edge : V → V → Nat) :
    CutConnected edge ↔ StronglyConnected (fun u v => 0 < edge u v) := by
  classical
  constructor
  · intro hc x y
    let S := Finset.univ.filter (fun z => Relation.ReflTransGen (fun u v => 0 < edge u v) x z)
    have hmem (z : V) : z ∈ S ↔ Relation.ReflTransGen (fun u v => 0 < edge u v) x z := by
      simp [S]
    by_contra hxy
    have hproper : S ≠ Finset.univ := by
      intro hs
      have hy : y ∈ S := by rw [hs]; exact Finset.mem_univ y
      exact hxy ((hmem y).mp hy)
    obtain ⟨u, hu, v, hv, huv⟩ := hc S ⟨x, (hmem x).mpr .refl⟩ hproper
    exact hv ((hmem v).mpr ((hmem u).mp hu |>.tail huv))
  · intro hc S hne hproper
    have hmissing : ∃ v, v ∉ S := by
      by_contra h
      push Not at h
      exact hproper (Finset.eq_univ_of_forall h)
    obtain ⟨u, v, hu, hv, huv⟩ := exists_edge_leaving hc
      (show ∃ u, u ∈ (S : Set V) from hne) hmissing
    exact ⟨u, hu, v, hv, huv⟩
noncomputable def leaderCount {V : Type} [Fintype V] (leader : V → Bool) : Nat := by
  classical
  exact (Finset.univ.filter (fun v => leader v = true)).card
structure Admissible {V : Type} [Fintype V] (ell : Nat)
    (G : Nat → V → V → Nat) (leader : V → Bool) : Prop where
  positive : 0 < ell
  leaders : leaderCount leader = ell
  connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)
theorem Admissible.leaderCount_le_card {V : Type} [Fintype V] {ell : Nat}
    {G : Nat → V → V → Nat} {leader : V → Bool} (h : Admissible ell G leader) :
    ell ≤ Fintype.card V := by
  rw [← h.leaders]
  exact Finset.card_le_univ _
def Protocol.SolvesCounting {State : Type} (P : Protocol State) : Prop :=
  ∀ (V : Type) [Fintype V] (ell : Nat) (G : Nat → V → V → Nat)
    (leader : V → Bool), Admissible ell G leader →
    (∀ t x s k, P.trace ell G leader t x = .halted s k → k = Fintype.card V) ∧
    (∃ t, ∀ x, ∃ s, P.trace ell G leader t x = .halted s (Fintype.card V))
theorem universal_lower_bound {State V W : Type} [Fintype V] [Fintype W]
    (P : Protocol State) (correct : P.SolvesCounting)
    (ell : Nat) (G : Nat → V → V → Nat) (H : Nat → W → W → Nat)
    (leaderV : V → Bool) (leaderW : W → Bool)
    (validV : Admissible ell G leaderV) (validW : Admissible ell H leaderW)
    (t : Nat) (x : V) (y : W)
    (different : Fintype.card V ≠ Fintype.card W)
    (common : history G leaderV t x = history H leaderW t y) :
    ∃ s, P.trace ell G leaderV t x = .active s := by
  exact P.common_history_prevents_halting ell G H leaderV leaderW t x y common different
    (fun s k hk => (correct V ell G leaderV validV).1 t x s k hk)
    (fun s k hk => (correct W ell H leaderW validW).1 t y s k hk)
end Counting
end
section
namespace Counting.TwoCenter
open DirectedCounting
open scoped BigOperators
variable {U W : Type} [Fintype U] [DecidableEq U] [DecidableEq W]
def edge (z : U) (z' : W) (c : Nat) : Sum U W → Sum U W → Nat
  | .inl u, .inl v => if u ≠ z ∧ v = z then Fintype.card U / c else 0
  | .inl u, .inr _ => if u = z then c else 0
  | .inr w, .inl u => if w = z' then 1 else if u = z then Fintype.card U else 0
  | .inr _, .inr _ => 0
def network (z : U) (z' : W) (c : Nat) : Nat → Sum U W → Sum U W → Nat :=
  fun _ ↦ edge z z' c
def leader : Sum U W → Bool
  | .inl _ => true
  | .inr _ => false
omit [DecidableEq U] in
lemma left_card_pos (z : U) : 0 < Fintype.card U :=
  Fintype.card_pos_iff.mpr ⟨z⟩
omit [DecidableEq U] in
lemma forward_bundle_pos (z : U) (c : Nat) (hc : c = 1 ∨ c = Fintype.card U) :
    0 < c := by
  rcases hc with rfl | rfl
  · omega
  · exact left_card_pos z
omit [DecidableEq U] in
lemma return_bundle_pos (z : U) (c : Nat) (hc : c = 1 ∨ c = Fintype.card U) :
    0 < Fintype.card U / c := by
  rcases hc with rfl | rfl
  · simpa using left_card_pos z
  · simp [left_card_pos z]
theorem loopless (z : U) (z' : W) (c : Nat) (v : Sum U W) :
    edge z z' c v v = 0 := by
  cases v with
  | inl u => simp [edge]
  | inr w => rfl
theorem direct_to_center (z : U) (z' : W) (c : Nat)
    (hc : c = 1 ∨ c = Fintype.card U)
    (v : Sum U W) (hv : v ≠ .inl z) :
    0 < edge z z' c v (.inl z) := by
  cases v with
  | inl u =>
      have hu : u ≠ z := fun h ↦ hv (congrArg Sum.inl h)
      simpa [edge, hu] using return_bundle_pos z c hc
  | inr w =>
      by_cases hw : w = z'
      · simp [edge, hw]
      · simpa [edge, hw] using left_card_pos z
theorem center_reaches (z : U) (z' : W) (c : Nat)
    (hc : c = 1 ∨ c = Fintype.card U) (v : Sum U W) :
    Relation.ReflTransGen (fun u v ↦ 0 < edge z z' c u v) (.inl z) v := by
  have first : 0 < edge z z' c (.inl z) (.inr z') := by
    simpa [edge] using forward_bundle_pos z c hc
  cases v with
  | inl u =>
      have hp : Relation.ReflTransGen (fun u v ↦ 0 < edge z z' c u v)
          (.inl z) (.inr z') := .single first
      exact hp.tail (by simp [edge])
  | inr w =>
      exact Relation.ReflTransGen.single (by simpa [edge] using forward_bundle_pos z c hc)
theorem stronglyConnected (z : U) (z' : W) (c : Nat)
    (hc : c = 1 ∨ c = Fintype.card U) :
    StronglyConnected (fun u v ↦ 0 < edge z z' c u v) := by
  intro u v
  have first : Relation.ReflTransGen (fun u v ↦ 0 < edge z z' c u v) u (.inl z) := by
    by_cases hu : u = .inl z
    · subst u
      exact .refl
    · exact .single (direct_to_center z z' c hc u hu)
  exact first.trans (center_reaches z z' c hc v)
variable [Fintype W]
theorem left_outdegree (z : U) (z' : W) (c : Nat) (u : U) (hu : u ≠ z) :
    (∑ v, edge z z' c (.inl u) v) = Fintype.card U / c := by
  rw [Fintype.sum_sum_type]
  simp [edge, hu]
theorem right_outdegree (z : U) (z' : W) (c : Nat) (w : W) :
    (∑ v, edge z z' c (.inr w) v) = Fintype.card U := by
  rw [Fintype.sum_sum_type]
  by_cases hw : w = z'
  · simp [edge, hw]
  · simp [edge, hw]
theorem center_outdegree (z : U) (z' : W) (c : Nat) :
    (∑ v, edge z z' c (.inl z) v) = c * Fintype.card W := by
  rw [Fintype.sum_sum_type]
  simp [edge, Nat.mul_comm]
theorem left_incoming {State : Type} (z : U) (z' : W) (c : Nat)
    (state : Sum U W → State) (u : U) (hu : u ≠ z) :
    incoming (edge z z' c) state (.inl u) = {state (.inr z')} := by
  classical
  unfold incoming
  rw [Fintype.sum_sum_type]
  simp only [edge, hu, and_false, if_false, Multiset.replicate_zero,
    Finset.sum_const_zero, zero_add]
  calc
    _ = ∑ w : W, if w = z' then ({state (.inr w)} : Multiset State) else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp
    _ = _ := by simp
theorem right_incoming {State : Type} (z : U) (z' : W) (c : Nat)
    (state : Sum U W → State) (w : W) :
    incoming (edge z z' c) state (.inr w) =
      Multiset.replicate c (state (.inl z)) := by
  classical
  unfold incoming
  rw [Fintype.sum_sum_type]
  simp only [edge, Multiset.replicate_zero, Finset.sum_const_zero, add_zero]
  calc
    _ = ∑ u : U, if u = z then Multiset.replicate c (state (.inl u)) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      split_ifs <;> simp
    _ = _ := by simp
omit [DecidableEq U] [DecidableEq W] in
theorem leader_count : Counting.leaderCount (leader (U := U) (W := W)) = Fintype.card U := by
  classical
  unfold Counting.leaderCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sum_type]
  simp [leader]
theorem admissible (z : U) (z' : W) (c : Nat)
    (hc : c = 1 ∨ c = Fintype.card U) :
    Admissible (Fintype.card U) (network z z' c) leader where
  positive := left_card_pos z
  leaders := leader_count
  connected := fun _ _ ↦ stronglyConnected z z' c hc
omit [Fintype W] in
theorem multiplicity_le_leaders (z : U) (z' : W) (c : Nat)
    (hc : c = 1 ∨ c = Fintype.card U) (u v : Sum U W) :
    edge z z' c u v ≤ Fintype.card U := by
  have hc_le : c ≤ Fintype.card U := by
    rcases hc with rfl | rfl
    · exact left_card_pos z
    · exact le_rfl
  have hdiv := Nat.div_le_self (Fintype.card U) c
  have hpos := left_card_pos z
  cases u <;> cases v <;> dsimp only [edge] <;> (try split_ifs) <;> omega
end Counting.TwoCenter
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralRelay
open DirectedCounting
open scoped BigOperators
abbrev Core (L N : Type) := L ⊕ N
abbrev Vertex (L N : Type) (g : Nat) := Core L N ⊕ Fin g
variable {L N : Type} [Fintype L] [Fintype N] [DecidableEq L] [DecidableEq N]
def retained (core : Core L N → Core L N → Nat) (center : N) (g : Nat) :
    Core L N → Core L N → Nat
  | .inr n, .inl l => if n = center ∧ 0 < g then 0 else core (.inr n) (.inl l)
  | u, v => core u v
def edge (core : Core L N → Core L N → Nat) (center : N) (g : Nat) :
    Vertex L N g → Vertex L N g → Nat
  | .inl u, .inl v => retained core center g u v
  | .inl u, .inr j => if u = .inr center ∧ j.val = 0 then Fintype.card L else 0
  | .inr i, .inl (.inl _) => if i.val + 1 = g then 1 else 0
  | .inr _, .inl (.inr _) => 0
  | .inr i, .inr j => if i.val + 1 = j.val then Fintype.card L else 0
def leader {g : Nat} : Vertex L N g → Bool
  | .inl (.inl _) => true
  | _ => false
omit [Fintype L] [Fintype N] [DecidableEq L] in
@[simp] theorem retained_zero (core : Core L N → Core L N → Nat) (center : N)
    (u v : Core L N) : retained core center 0 u v = core u v := by
  cases u <;> cases v <;> simp [retained]
omit [Fintype L] [Fintype N] [DecidableEq L] in
@[simp] theorem retained_nonleader (core : Core L N → Core L N → Nat) (center : N)
    (g : Nat) (u : Core L N) (v : N) :
    retained core center g u (.inr v) = core u (.inr v) := by
  cases u <;> rfl
omit [Fintype N] in
theorem loopless (core : Core L N → Core L N → Nat) (center : N) (g : Nat)
    (hcore : ∀ u, core u u = 0) (u : Vertex L N g) : edge core center g u u = 0 := by
  cases u with
  | inl u => cases u <;> simpa [edge, retained] using hcore _
  | inr i => simp [edge]
omit [Fintype N] in
theorem multiplicity_le (core : Core L N → Core L N → Nat) (center : N) (g : Nat)
    (positive : 0 < Fintype.card L) (hcore : ∀ u v, core u v ≤ Fintype.card L)
    (u v : Vertex L N g) : edge core center g u v ≤ Fintype.card L := by
  cases u with
  | inl u =>
      cases v with
      | inl v =>
          cases u <;> cases v <;> dsimp only [edge, retained] <;>
            (try split_ifs) <;> first | exact hcore _ _ | omega
      | inr j => simp only [edge]; split_ifs <;> omega
  | inr i =>
      cases v with
      | inl v => cases v <;> simp only [edge] <;> (try split_ifs) <;> omega
      | inr j => simp only [edge]; split_ifs <;> omega
theorem sum_first (g : Nat) (A : Nat) :
    (∑ j : Fin g, if j.val = 0 then A else 0) = if 0 < g then A else 0 := by
  by_cases hg : 0 < g
  · let first : Fin g := ⟨0, hg⟩
    have heq : ∀ j : Fin g, j.val = 0 ↔ j = first := fun j ↦ by simp [Fin.ext_iff, first]
    simp only [heq]
    simp [hg]
  · have hg0 : g = 0 := by omega
    subst g
    simp
theorem core_outdegree (core : Core L N → Core L N → Nat) (center : N) (g : Nat)
    (fanout : ∀ l, core (.inr center) (.inl l) = 1) (u : Core L N) :
    (∑ v, edge core center g (.inl u) v) = ∑ v, core u v := by
  rw [Fintype.sum_sum_type]
  cases u with
  | inl l =>
      simp only [edge, retained, Sum.inl_ne_inr, false_and, if_false,
        Finset.sum_const_zero, add_zero]
  | inr n =>
      by_cases hn : n = center
      · subst n
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp only [edge, retained, true_and, fanout]
        rw [sum_first]
        by_cases hg : 0 < g <;> simp [hg, Nat.add_comm]
      · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        simp [edge, retained, hn]
theorem relay_outdegree (core : Core L N → Core L N → Nat) (center : N)
    (g : Nat) (i : Fin g) :
    (∑ v, edge core center g (.inr i) v) = Fintype.card L := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [edge, Finset.sum_const_zero, add_zero]
  by_cases hlast : i.val + 1 = g
  · have hnone : ∀ j : Fin g, ¬ i.val + 1 = j.val := fun j ↦ by omega
    simp only [hnone, if_false, Finset.sum_const_zero, add_zero]
    simp [hlast]
  · have hnext : i.val + 1 < g := by omega
    let next : Fin g := ⟨i.val + 1, hnext⟩
    have heq : ∀ j : Fin g, i.val + 1 = j.val ↔ j = next := fun j ↦ by
      simp only [Fin.ext_iff, next]
      omega
    simp [hlast, heq]
theorem nonleader_incoming {A : Type} (core : Core L N → Core L N → Nat)
    (center : N) (g : Nat) (state : Vertex L N g → A) (n : N) :
    incoming (edge core center g) state (.inl (.inr n)) =
      incoming core (fun u ↦ state (.inl u)) (.inr n) := by
  unfold incoming
  rw [Fintype.sum_sum_type]
  simp only [edge, retained_nonleader, Multiset.replicate_zero,
    Finset.sum_const_zero, add_zero]
def leaderSource (center : N) (g : Nat) : Vertex L N g :=
  if hg : 0 < g then .inr ⟨g - 1, by omega⟩ else .inl (.inr center)
theorem leader_incoming {A : Type} (core : Core L N → Core L N → Nat)
    (center : N) (g : Nat) (state : Vertex L N g → A) (l : L)
    (singleSource : ∀ u, core u (.inl l) = if u = .inr center then 1 else 0) :
    incoming (edge core center g) state (.inl (.inl l)) = {state (leaderSource center g)} := by
  classical
  unfold incoming
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [edge, retained, singleSource, Sum.inl_ne_inr, if_false,
    Multiset.replicate_zero, Finset.sum_const_zero, zero_add, Sum.inr.injEq]
  by_cases hg : 0 < g
  · have hretained : ∀ n : N, (if n = center ∧ 0 < g then 0 else if n = center then 1 else 0) = 0 := by
      intro n
      by_cases hn : n = center <;> simp [hn, hg]
    simp only [hretained, Multiset.replicate_zero, Finset.sum_const_zero, zero_add]
    let last : Fin g := ⟨g - 1, by omega⟩
    have heq : ∀ i : Fin g, i.val + 1 = g ↔ i = last := fun i ↦ by
      simp only [Fin.ext_iff, last]
      omega
    simp only [heq]
    calc
      _ = ∑ i : Fin g, if i = last then ({state (.inr i)} : Multiset A) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      _ = _ := by simp [leaderSource, hg, last]
  · have hz : g = 0 := by omega
    subst g
    simp only [show ¬ 0 < 0 by omega, and_false, if_false]
    calc
      _ = ∑ n : N, if n = center then ({state (.inl (.inr n))} : Multiset A) else 0 := by
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
        apply Finset.sum_congr rfl
        intro n _
        split_ifs <;> simp
      _ = _ := by simp [leaderSource]
def relaySource (center : N) (g : Nat) (i : Fin g) : Vertex L N g :=
  if hi : i.val = 0 then .inl (.inr center)
  else .inr ⟨i.val - 1, by omega⟩
theorem relay_incoming {A : Type} (core : Core L N → Core L N → Nat)
    (center : N) (g : Nat) (state : Vertex L N g → A) (i : Fin g) :
    incoming (edge core center g) state (.inr i) =
      Multiset.replicate (Fintype.card L) (state (relaySource center g i)) := by
  classical
  unfold incoming
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [edge, Sum.inl_ne_inr, false_and, if_false,
    Multiset.replicate_zero, Finset.sum_const_zero, zero_add, Sum.inr.injEq]
  by_cases hi : i.val = 0
  · have hnone : ∀ j : Fin g, ¬ j.val + 1 = i.val := fun j ↦ by omega
    simp only [hnone, if_false, Multiset.replicate_zero, Finset.sum_const_zero, add_zero]
    simp only [hi, and_true]
    calc
      _ = ∑ n : N, if n = center then Multiset.replicate (Fintype.card L) (state (.inl (.inr n))) else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        split_ifs <;> simp
      _ = _ := by simp [relaySource, hi]
  · have hpositive : 0 < i.val := by omega
    let previous : Fin g := ⟨i.val - 1, by omega⟩
    have heq : ∀ j : Fin g, j.val + 1 = i.val ↔ j = previous := fun j ↦ by
      simp only [Fin.ext_iff, previous]
      omega
    simp only [hi, and_false, if_false, Multiset.replicate_zero,
      Finset.sum_const_zero, zero_add, heq]
    calc
      _ = ∑ j : Fin g, if j = previous then Multiset.replicate (Fintype.card L) (state (.inr j)) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = _ := by simp [relaySource, hi, previous]
omit [DecidableEq L] [DecidableEq N] in
@[simp] theorem leader_count (g : Nat) : Counting.leaderCount (leader (L := L) (N := N) (g := g)) = Fintype.card L := by
  classical
  unfold Counting.leaderCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [leader]
omit [Fintype N] in
theorem center_reaches_relay (core : Core L N → Core L N → Nat) (center : N)
    (g : Nat) (positive : 0 < Fintype.card L) (i : Fin g) :
    Relation.ReflTransGen (fun u v ↦ 0 < edge core center g u v)
      (.inl (.inr center)) (.inr i) := by
  cases g with
  | zero => exact Fin.elim0 i
  | succ g =>
      induction i using Fin.induction with
      | zero => exact .single (by simpa [edge] using positive)
      | succ i ih => exact ih.tail (by simpa [edge] using positive)
omit [Fintype N] in
theorem relay_reaches_leader (core : Core L N → Core L N → Nat) (center : N)
    (g : Nat) (positive : 0 < Fintype.card L) (i : Fin g) (l : L) :
    Relation.ReflTransGen (fun u v ↦ 0 < edge core center g u v)
      (.inr i) (.inl (.inl l)) := by
  cases g with
  | zero => exact Fin.elim0 i
  | succ g =>
      induction i using Fin.reverseInduction with
      | last => exact .single (by simp [edge])
      | cast i ih => exact ih.head (by simpa [edge] using positive)
omit [Fintype N] in
theorem core_arc_path (core : Core L N → Core L N → Nat) (center : N)
    (g : Nat) (positive : 0 < Fintype.card L) (u v : Core L N)
    (arc : 0 < core u v) :
    Relation.ReflTransGen (fun u v ↦ 0 < edge core center g u v) (.inl u) (.inl v) := by
  cases u with
  | inl l =>
      cases v <;> exact .single arc
  | inr n =>
      cases v with
      | inr n' => exact .single arc
      | inl l =>
          by_cases hremoved : n = center ∧ 0 < g
          · obtain ⟨hn, hg⟩ := hremoved
            subst n
            let first : Fin g := ⟨0, hg⟩
            exact (center_reaches_relay core center g positive first).trans
              (relay_reaches_leader core center g positive first l)
          · exact .single (by simpa [edge, retained, hremoved] using arc)
omit [Fintype N] in
theorem core_path (core : Core L N → Core L N → Nat) (center : N)
    (g : Nat) (positive : 0 < Fintype.card L) (u v : Core L N)
    (path : Relation.ReflTransGen (fun u v ↦ 0 < core u v) u v) :
    Relation.ReflTransGen (fun u v ↦ 0 < edge core center g u v) (.inl u) (.inl v) := by
  induction path with
  | refl => exact .refl
  | tail path arc ih => exact ih.trans (core_arc_path core center g positive _ _ arc)
omit [Fintype N] in
theorem stronglyConnected (core : Core L N → Core L N → Nat) (center : N)
    (g : Nat) (positive : 0 < Fintype.card L)
    (connected : StronglyConnected (fun u v ↦ 0 < core u v)) :
    StronglyConnected (fun u v ↦ 0 < edge core center g u v) := by
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp positive
  intro u v
  have toCenter : Relation.ReflTransGen (fun u v ↦ 0 < edge core center g u v)
      u (.inl (.inr center)) := by
    cases u with
    | inl u => exact core_path core center g positive u (.inr center) (connected _ _)
    | inr i =>
        exact (relay_reaches_leader core center g positive i l).trans
          (core_path core center g positive (.inl l) (.inr center) (connected _ _))
  have fromCenter : Relation.ReflTransGen (fun u v ↦ 0 < edge core center g u v)
      (.inl (.inr center)) v := by
    cases v with
    | inl v => exact core_path core center g positive (.inr center) v (connected _ _)
    | inr i => exact center_reaches_relay core center g positive i
  exact toCenter.trans fromCenter
theorem outdegree_le (core : Core L N → Core L N → Nat) (center : N)
    (g D : Nat) (fanout : ∀ l, core (.inr center) (.inl l) = 1)
    (coreBound : ∀ u, (∑ v, core u v) ≤ D) (relayBound : Fintype.card L ≤ D)
    (u : Vertex L N g) : (∑ v, edge core center g u v) ≤ D := by
  cases u with
  | inl u => simpa only [core_outdegree core center g fanout] using coreBound u
  | inr i => simpa only [relay_outdegree core center g i] using relayBound
end Counting.LowerSeveralRelay
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralPhases
open DirectedCounting
open scoped BigOperators
abbrev Leaders (k : Nat) := Fin (k + 2)
abbrev Small (k g : Nat) := LowerSeveralRelay.Vertex (Leaders k) Unit g
abbrev Large (k g : Nat) := LowerSeveralRelay.Vertex (Leaders k) (Leaders k) g
def observer (k : Nat) : Leaders k := Fin.last (k + 1)
def smallLeader (k g : Nat) (l : Leaders k) : Small k g := .inl (.inl l)
def smallNonleader (k g : Nat) : Small k g := .inl (.inr ())
def largeLeader (k g : Nat) (l : Leaders k) : Large k g := .inl (.inl l)
def largeNonleader (k g : Nat) (n : Leaders k) : Large k g := .inl (.inr n)
noncomputable def step {V A : Type} [Fintype V]
    (edge : V → V → Nat) (state : V → A) (v : V) : A × Nat × Multiset A :=
  (state v, ∑ w, edge v w, incoming edge state v)
def relabel {V W : Type} (e : V ≃ W) (edge : W → W → Nat) (u v : V) : Nat :=
  edge (e u) (e v)
theorem relabel_degree {V W : Type} [Fintype V] [Fintype W]
    (e : V ≃ W) (edge : W → W → Nat) (u : V) :
    (∑ v, relabel e edge u v) = ∑ w, edge (e u) w :=
  Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
theorem relabel_incoming {V W A : Type} [Fintype V] [Fintype W]
    (e : V ≃ W) (edge : W → W → Nat) (state : V → A) (v : V) :
    incoming (relabel e edge) state v = incoming edge (fun w ↦ state (e.symm w)) (e v) := by
  unfold incoming
  exact Fintype.sum_equiv e _ _ (fun u ↦ by simp [relabel])
theorem relabel_connected {V W : Type} (e : V ≃ W) (edge : W → W → Nat)
    (connected : StronglyConnected (fun u v ↦ 0 < edge u v)) :
    StronglyConnected (fun u v ↦ 0 < relabel e edge u v) := by
  intro u v
  have h := Relation.ReflTransGen.lift e.symm
    (show (fun u v ↦ 0 < edge u v) ≤
      Function.onFun (fun u v ↦ 0 < relabel e edge u v) e.symm by
      intro u v h
      simpa [relabel, Function.onFun] using h) _ _ (connected (e u) (e v))
  simpa [Function.onFun] using h
def star (k : Nat) : (Leaders k ⊕ Unit) → (Leaders k ⊕ Unit) → Nat
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => 1
  | _, _ => 0
theorem star_connected (k : Nat) : StronglyConnected (fun u v ↦ 0 < star k u v) := by
  intro u v
  have hy (u : Leaders k ⊕ Unit) : Relation.ReflTransGen (fun u v ↦ 0 < star k u v) u (.inr ()) := by
    cases u with
    | inl _ => exact .single (by simp [star])
    | inr n => cases n; exact .refl
  have hx (v : Leaders k ⊕ Unit) : Relation.ReflTransGen (fun u v ↦ 0 < star k u v) (.inr ()) v := by
    cases v with
    | inl _ => exact .single (by simp [star])
    | inr n => cases n; exact .refl
  exact (hy u).trans (hx v)
theorem star_leader_degree (k : Nat) (l : Leaders k) : (∑v, star k (.inl l) v) = 1 := by
  rw [Fintype.sum_sum_type]
  simp [star]
theorem star_nonleader_degree (k : Nat) : (∑v, star k (.inr ()) v) = k + 2 := by
  rw [Fintype.sum_sum_type]
  simp [star]
theorem star_nonleader_incoming {A : Type} (k : Nat) (state : Leaders k ⊕ Unit → A)
    (common : A) (uniform : ∀ l, state (.inl l) = common) :
    incoming (star k) state (.inr ()) = Multiset.replicate (k + 2) common := by
  unfold incoming
  rw [Fintype.sum_sum_type]
  simp [star, uniform, Multiset.nsmul_singleton]
def firstSmallCore (k : Nat) := star k
def firstLargeCore (k : Nat) (i : Leaders k) := TwoCenter.edge i (observer k) (k + 2)
def secondSmallCore (k : Nat) (i : Leaders k) := TwoCenter.edge i () 1
def secondLargeCore (k : Nat) (i : Leaders k) :=
  relabel (Equiv.sumComm (Leaders k) (Leaders k)) (TwoCenter.edge i (observer k) 1)
def firstSmall (k g : Nat) := LowerSeveralRelay.edge (firstSmallCore k) () g
def firstLarge (k g : Nat) (i : Leaders k) :=
  LowerSeveralRelay.edge (firstLargeCore k i) (observer k) g
def secondSmall (k g : Nat) (i : Leaders k) := LowerSeveralRelay.edge (secondSmallCore k i) () g
def secondLarge (k g : Nat) (i : Leaders k) := LowerSeveralRelay.edge (secondLargeCore k i) i g
@[simp] theorem firstSmall_fanout (k : Nat) (l : Leaders k) : firstSmallCore k (.inr ()) (.inl l) = 1 := rfl
@[simp] theorem firstLarge_fanout (k : Nat) (i l : Leaders k) :
    firstLargeCore k i (.inr (observer k)) (.inl l) = 1 := by simp [firstLargeCore, TwoCenter.edge]
@[simp] theorem secondSmall_fanout (k : Nat) (i l : Leaders k) :
    secondSmallCore k i (.inr ()) (.inl l) = 1 := by simp [secondSmallCore, TwoCenter.edge]
@[simp] theorem secondLarge_fanout (k : Nat) (i l : Leaders k) :
    secondLargeCore k i (.inr i) (.inl l) = 1 := by simp [secondLargeCore, relabel, TwoCenter.edge]
theorem firstSmall_degree (k g : Nat) (l : Leaders k) :
    (∑v, firstSmall k g (smallLeader k g l) v) = 1 := by
  dsimp only [firstSmall, smallLeader]
  rw [LowerSeveralRelay.core_outdegree _ _ _ (firstSmall_fanout k)]
  exact star_leader_degree k l
theorem firstLarge_degree (k g : Nat) (i l : Leaders k) (different : l ≠ i) :
    (∑v, firstLarge k g i (largeLeader k g l) v) = 1 := by
  dsimp only [firstLarge, largeLeader]
  rw [LowerSeveralRelay.core_outdegree _ _ _ (firstLarge_fanout k i)]
  simpa [firstLargeCore] using TwoCenter.left_outdegree i (observer k) (k + 2) l different
theorem firstSmall_nonleader_degree (k g : Nat) :
    (∑v, firstSmall k g (smallNonleader k g) v) = k + 2 := by
  dsimp only [firstSmall, smallNonleader]
  rw [LowerSeveralRelay.core_outdegree _ _ _ (firstSmall_fanout k)]
  exact star_nonleader_degree k
theorem firstLarge_nonleader_degree (k g : Nat) (i n : Leaders k) :
    (∑v, firstLarge k g i (largeNonleader k g n) v) = k + 2 := by
  dsimp only [firstLarge, largeNonleader]
  rw [LowerSeveralRelay.core_outdegree _ _ _ (firstLarge_fanout k i)]
  simpa [firstLargeCore, Leaders] using TwoCenter.right_outdegree i (observer k) (k + 2) n
theorem secondSmall_degree (k g : Nat) (i l : Leaders k) (different : l ≠ i) :
    (∑v, secondSmall k g i (smallLeader k g l) v) = k + 2 := by
  dsimp only [secondSmall, smallLeader]
  rw [LowerSeveralRelay.core_outdegree _ _ _ (secondSmall_fanout k i)]
  simpa [secondSmallCore] using TwoCenter.left_outdegree i () 1 l different
theorem secondLarge_degree (k g : Nat) (i l : Leaders k) :
    (∑v, secondLarge k g i (largeLeader k g l) v) = k + 2 := by
  dsimp only [secondLarge, largeLeader]
  rw [LowerSeveralRelay.core_outdegree _ _ _ (secondLarge_fanout k i), secondLargeCore, relabel_degree]
  simpa [Leaders] using TwoCenter.right_outdegree i (observer k) 1 l
theorem secondSmall_nonleader_degree (k g : Nat) (i : Leaders k) :
    (∑v, secondSmall k g i (smallNonleader k g) v) = k + 2 := by
  dsimp only [secondSmall, smallNonleader]
  rw [LowerSeveralRelay.core_outdegree _ _ _ (secondSmall_fanout k i)]
  simpa [secondSmallCore, Leaders] using TwoCenter.right_outdegree i () 1 ()
theorem secondLarge_nonleader_degree (k g : Nat) (i n : Leaders k) (different : n ≠ i) :
    (∑v, secondLarge k g i (largeNonleader k g n) v) = k + 2 := by
  dsimp only [secondLarge, largeNonleader]
  rw [LowerSeveralRelay.core_outdegree _ _ _ (secondLarge_fanout k i), secondLargeCore, relabel_degree]
  simpa using TwoCenter.left_outdegree i (observer k) 1 n different
theorem leaderSource_match {N N' A : Type} (k g : Nat)
    (a : LowerSeveralRelay.Vertex (Leaders k) N g → A)
    (b : LowerSeveralRelay.Vertex (Leaders k) N' g → A) (n : N) (n' : N')
    (centers : a (.inl (.inr n)) = b (.inl (.inr n')))
    (relays : ∀ j, a (.inr j) = b (.inr j)) :
    a (LowerSeveralRelay.leaderSource n g) = b (LowerSeveralRelay.leaderSource n' g) := by
  unfold LowerSeveralRelay.leaderSource
  split_ifs
  · exact relays _
  · exact centers
theorem relaySource_match {N N' A : Type} (k g : Nat)
    (a : LowerSeveralRelay.Vertex (Leaders k) N g → A)
    (b : LowerSeveralRelay.Vertex (Leaders k) N' g → A) (n : N) (n' : N')
    (centers : a (.inl (.inr n)) = b (.inl (.inr n')))
    (relays : ∀ j, a (.inr j) = b (.inr j)) (j : Fin g) :
    a (LowerSeveralRelay.relaySource n g j) = b (LowerSeveralRelay.relaySource n' g j) := by
  unfold LowerSeveralRelay.relaySource
  split_ifs
  · exact centers
  · exact relays _
theorem firstSmall_leader_step {A : Type} (k g : Nat) (state : Small k g → A) (l : Leaders k) :
    step (firstSmall k g) state (smallLeader k g l) =
      (state (smallLeader k g l), 1, {state (LowerSeveralRelay.leaderSource () g)}) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (firstSmall_degree k g l)
  dsimp only [firstSmall, smallLeader]
  apply LowerSeveralRelay.leader_incoming
  intro u
  cases u with
  | inl u => simp [firstSmallCore, star]
  | inr u => cases u; simp [firstSmallCore, star]
theorem firstLarge_leader_step {A : Type} (k g : Nat) (state : Large k g → A)
    (i l : Leaders k) (different : l ≠ i) :
    step (firstLarge k g i) state (largeLeader k g l) =
      (state (largeLeader k g l), 1, {state (LowerSeveralRelay.leaderSource (observer k) g)}) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (firstLarge_degree k g i l different)
  dsimp only [firstLarge, largeLeader]
  apply LowerSeveralRelay.leader_incoming
  intro u
  cases u <;> simp [firstLargeCore, TwoCenter.edge, different]
theorem firstLarge_nonleader_step {A : Type} (k g : Nat) (state : Large k g → A)
    (i n : Leaders k) :
    step (firstLarge k g i) state (largeNonleader k g n) =
      (state (largeNonleader k g n), k + 2,
        Multiset.replicate (k + 2) (state (largeLeader k g i))) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (firstLarge_nonleader_degree k g i n)
  dsimp only [firstLarge, largeNonleader]
  rw [LowerSeveralRelay.nonleader_incoming]
  exact TwoCenter.right_incoming i (observer k) (k + 2) _ n
theorem firstSmall_nonleader_step {A : Type} (k g : Nat) (state : Small k g → A)
    (common : A) (uniform : ∀ l, state (smallLeader k g l) = common) :
    step (firstSmall k g) state (smallNonleader k g) =
      (state (smallNonleader k g), k + 2, Multiset.replicate (k + 2) common) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (firstSmall_nonleader_degree k g)
  dsimp only [firstSmall, smallNonleader]
  rw [LowerSeveralRelay.nonleader_incoming]
  exact star_nonleader_incoming k _ common uniform
theorem secondSmall_leader_step {A : Type} (k g : Nat) (state : Small k g → A)
    (i l : Leaders k) (different : l ≠ i) :
    step (secondSmall k g i) state (smallLeader k g l) =
      (state (smallLeader k g l), k + 2, {state (LowerSeveralRelay.leaderSource () g)}) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (secondSmall_degree k g i l different)
  dsimp only [secondSmall, smallLeader]
  apply LowerSeveralRelay.leader_incoming
  intro u
  cases u with
  | inl u => simp [secondSmallCore, TwoCenter.edge, different]
  | inr u => cases u; simp [secondSmallCore, TwoCenter.edge]
theorem secondLarge_leader_step {A : Type} (k g : Nat) (state : Large k g → A)
    (i l : Leaders k) :
    step (secondLarge k g i) state (largeLeader k g l) =
      (state (largeLeader k g l), k + 2, {state (LowerSeveralRelay.leaderSource i g)}) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (secondLarge_degree k g i l)
  dsimp only [secondLarge, largeLeader]
  apply LowerSeveralRelay.leader_incoming
  intro u
  cases u <;> simp [secondLargeCore, relabel, TwoCenter.edge]
theorem secondSmall_nonleader_step {A : Type} (k g : Nat) (state : Small k g → A)
    (i : Leaders k) :
    step (secondSmall k g i) state (smallNonleader k g) =
      (state (smallNonleader k g), k + 2, {state (smallLeader k g i)}) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (secondSmall_nonleader_degree k g i)
  dsimp only [secondSmall, smallNonleader]
  rw [LowerSeveralRelay.nonleader_incoming]
  simpa [secondSmallCore, smallLeader] using TwoCenter.right_incoming i () 1 (fun u ↦ state (.inl u)) ()
theorem secondLarge_nonleader_step {A : Type} (k g : Nat) (state : Large k g → A)
    (i n : Leaders k) (different : n ≠ i) :
    step (secondLarge k g i) state (largeNonleader k g n) =
      (state (largeNonleader k g n), k + 2, {state (largeLeader k g (observer k))}) := by
  dsimp only [step]
  refine Prod.ext rfl ?_
  apply Prod.ext (secondLarge_nonleader_degree k g i n different)
  dsimp only [secondLarge, largeNonleader]
  rw [LowerSeveralRelay.nonleader_incoming]
  unfold secondLargeCore
  rw [relabel_incoming]
  exact TwoCenter.left_incoming i (observer k) 1 _ n different
theorem relay_step_match {N N' A : Type} [Fintype N] [Fintype N'] [DecidableEq N] [DecidableEq N']
    (k g : Nat) (core : (Leaders k ⊕ N) → (Leaders k ⊕ N) → Nat)
    (core' : (Leaders k ⊕ N') → (Leaders k ⊕ N') → Nat)
    (center : N) (center' : N')
    (a : LowerSeveralRelay.Vertex (Leaders k) N g → A)
    (b : LowerSeveralRelay.Vertex (Leaders k) N' g → A)
    (centers : a (.inl (.inr center)) = b (.inl (.inr center')))
    (relays : ∀ j, a (.inr j) = b (.inr j)) (j : Fin g) :
    step (LowerSeveralRelay.edge core center g) a (.inr j) =
      step (LowerSeveralRelay.edge core' center' g) b (.inr j) := by
  dsimp only [step]
  apply Prod.ext (relays j)
  apply Prod.ext
  · rw [LowerSeveralRelay.relay_outdegree, LowerSeveralRelay.relay_outdegree]
  · rw [LowerSeveralRelay.relay_incoming, LowerSeveralRelay.relay_incoming,
      relaySource_match k g a b center center' centers relays j]
structure FirstMatched {A : Type} (k g t : Nat) (a : Small k g → A) (b : Large k g → A) : Prop where
  small_leaders : ∀ l, a (smallLeader k g l) = a (smallLeader k g (observer k))
  leaders : ∀ l, t ≤ l.val → a (smallLeader k g (observer k)) = b (largeLeader k g l)
  nonleaders : ∀ n, a (smallNonleader k g) = b (largeNonleader k g n)
  relays : ∀ j, a (.inr j) = b (.inr j)
structure SecondMatched {A : Type} (k g t : Nat) (a : Small k g → A) (b : Large k g → A) : Prop where
  leaders : ∀ l, t ≤ l.val → a (smallLeader k g l) = b (largeLeader k g (observer k))
  nonleaders : ∀ n, t ≤ n.val → a (smallNonleader k g) = b (largeNonleader k g n)
  relays : ∀ j, a (.inr j) = b (.inr j)
theorem first_step_preserves {A : Type} (k g : Nat) (i : Leaders k)
    (a : Small k g → A) (b : Large k g → A) (h : FirstMatched k g i.val a b) :
    FirstMatched k g (i.val + 1) (step (firstSmall k g) a) (step (firstLarge k g i) b) := by
  have hsource := leaderSource_match k g a b () (observer k) (h.nonleaders (observer k)) h.relays
  constructor
  · intro l
    rw [firstSmall_leader_step, firstSmall_leader_step, h.small_leaders l]
  · intro l hl
    have hne : l ≠ i := by intro heq; subst l; omega
    rw [firstSmall_leader_step, firstLarge_leader_step k g b i l hne,
      h.leaders l (by omega), hsource]
  · intro n
    rw [firstSmall_nonleader_step k g a _ h.small_leaders, firstLarge_nonleader_step,
      h.nonleaders n, h.leaders i le_rfl]
  · intro j
    exact relay_step_match k g _ _ () (observer k) a b (h.nonleaders (observer k)) h.relays j
theorem first_to_second {A : Type} (k g : Nat) (a : Small k g → A) (b : Large k g → A)
    (h : FirstMatched k g (k + 1) a b) : SecondMatched k g 0 a b := by
  constructor
  · intro l _
    exact (h.small_leaders l).trans (h.leaders (observer k) (by simp [observer]))
  · intro n _
    exact h.nonleaders n
  · exact h.relays
theorem second_step_preserves {A : Type} (k g : Nat) (i : Leaders k)
    (a : Small k g → A) (b : Large k g → A) (h : SecondMatched k g i.val a b) :
    SecondMatched k g (i.val + 1) (step (secondSmall k g i) a) (step (secondLarge k g i) b) := by
  have hsource := leaderSource_match k g a b () i (h.nonleaders i le_rfl) h.relays
  constructor
  · intro l hl
    have hne : l ≠ i := by intro heq; subst l; omega
    rw [secondSmall_leader_step k g a i l hne, secondLarge_leader_step,
      h.leaders l (by omega), hsource]
  · intro n hn
    have hne : n ≠ i := by intro heq; subst n; omega
    rw [secondSmall_nonleader_step, secondLarge_nonleader_step k g b i n hne,
      h.nonleaders n (by omega), h.leaders i le_rfl]
  · intro j
    exact relay_step_match k g _ _ () i a b (h.nonleaders i le_rfl) h.relays j
theorem second_final_matches {A : Type} (k g : Nat) (a : Small k g → A) (b : Large k g → A)
    (h : SecondMatched k g (k + 1) a b) :
    a (smallLeader k g (observer k)) = b (largeLeader k g (observer k)) ∧
      a (smallNonleader k g) = b (largeNonleader k g (observer k)) ∧
      ∀ j, a (.inr j) = b (.inr j) :=
  ⟨h.leaders _ (by simp [observer]), h.nonleaders _ (by simp [observer]), h.relays⟩
theorem initial_matches (k g : Nat) :
    FirstMatched k g 0 (LowerSeveralRelay.leader (L := Leaders k) (N := Unit))
      (LowerSeveralRelay.leader (L := Leaders k) (N := Leaders k)) where
  small_leaders := fun _ ↦ rfl
  leaders := fun _ _ ↦ rfl
  nonleaders := fun _ ↦ rfl
  relays := fun _ ↦ rfl
end Counting.LowerSeveralPhases
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.LowerSeveralPhases
open DirectedCounting
open scoped BigOperators
structure RoundValid {V : Type} [Fintype V] (edge : V → V → Nat) (ell : Nat) : Prop where
  connected : StronglyConnected (fun u v ↦ 0 < edge u v)
  loopless : ∀ u, edge u u = 0
  multiplicity : ∀ u v, edge u v ≤ ell
  degree : ∀ u, (∑ v, edge u v) ≤ ell ^ 2
theorem twoCenter_degree_le_square {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (z : U) (z' : W) (c : Nat)
    (choice : c = 1 ∨ c = Fintype.card U) (rightSize : Fintype.card W ≤ Fintype.card U)
    (u : U ⊕ W) : (∑v, TwoCenter.edge z z' c u v) ≤ Fintype.card U ^ 2 := by
  have hpos := TwoCenter.left_card_pos z
  have hsquare : Fintype.card U ≤ Fintype.card U ^ 2 := by nlinarith
  cases u with
  | inl u =>
      by_cases hu : u = z
      · subst u
        rw [TwoCenter.center_outdegree]
        have hc : c ≤ Fintype.card U := by rcases choice with rfl | rfl <;> omega
        nlinarith [Nat.mul_le_mul hc rightSize]
      · rw [TwoCenter.left_outdegree z z' c u hu]
        exact (Nat.div_le_self _ _).trans hsquare
  | inr w => simpa only [TwoCenter.right_outdegree] using hsquare
theorem twoCenter_valid {U W : Type} [Fintype U] [Fintype W]
    [DecidableEq U] [DecidableEq W] (z : U) (z' : W) (c : Nat)
    (choice : c = 1 ∨ c = Fintype.card U) (rightSize : Fintype.card W ≤ Fintype.card U) :
    RoundValid (TwoCenter.edge z z' c) (Fintype.card U) where
  connected := TwoCenter.stronglyConnected z z' c choice
  loopless := TwoCenter.loopless z z' c
  multiplicity := TwoCenter.multiplicity_le_leaders z z' c choice
  degree := twoCenter_degree_le_square z z' c choice rightSize
theorem relabel_valid {V W : Type} [Fintype V] [Fintype W] (e : V ≃ W)
    (edge : W → W → Nat) (ell : Nat) (h : RoundValid edge ell) :
    RoundValid (relabel e edge) ell where
  connected := relabel_connected e edge h.connected
  loopless := fun u ↦ h.loopless (e u)
  multiplicity := fun u v ↦ h.multiplicity (e u) (e v)
  degree := fun u ↦ by rw [relabel_degree]; exact h.degree (e u)
theorem relay_valid {N : Type} [Fintype N] [DecidableEq N]
    (k g : Nat) (core : (Leaders k ⊕ N) → (Leaders k ⊕ N) → Nat) (center : N)
    (fanout : ∀ l, core (.inr center) (.inl l) = 1) (valid : RoundValid core (k + 2)) :
    RoundValid (LowerSeveralRelay.edge core center g) (k + 2) where
  connected := LowerSeveralRelay.stronglyConnected core center g (by simp [Leaders]) valid.connected
  loopless := LowerSeveralRelay.loopless core center g valid.loopless
  multiplicity := by
    intro u v
    simpa [Leaders] using LowerSeveralRelay.multiplicity_le core center g (by simp [Leaders])
      (by simpa [Leaders] using valid.multiplicity) u v
  degree := LowerSeveralRelay.outdegree_le core center g ((k + 2)^2) fanout valid.degree (by
    simp only [Leaders, Fintype.card_fin]
    nlinarith)
theorem star_valid (k : Nat) : RoundValid (star k) (k + 2) where
  connected := star_connected k
  loopless := fun u ↦ by cases u <;> rfl
  multiplicity := fun u v ↦ by cases u <;> cases v <;> simp [star]
  degree := by
    intro u
    cases u with
    | inl l =>
        rw [star_leader_degree]
        simpa using Nat.pow_le_pow_left (show 1 ≤ k + 2 by omega) 2
    | inr n => cases n; rw [star_nonleader_degree]; nlinarith
theorem firstSmall_valid (k g : Nat) : RoundValid (firstSmall k g) (k + 2) :=
  relay_valid k g _ () (firstSmall_fanout k) (star_valid k)
theorem firstLarge_valid (k g : Nat) (i : Leaders k) : RoundValid (firstLarge k g i) (k + 2) := by
  apply relay_valid k g _ (observer k) (firstLarge_fanout k i)
  simpa [firstLargeCore, Leaders] using twoCenter_valid i (observer k) (k + 2) (Or.inr (by simp [Leaders])) le_rfl
theorem secondSmall_valid (k g : Nat) (i : Leaders k) : RoundValid (secondSmall k g i) (k + 2) := by
  apply relay_valid k g _ () (secondSmall_fanout k i)
  simpa [secondSmallCore, Leaders] using twoCenter_valid i () 1 (Or.inl rfl) (by simp [Leaders])
theorem secondLarge_valid (k g : Nat) (i : Leaders k) : RoundValid (secondLarge k g i) (k + 2) := by
  apply relay_valid k g _ i (secondLarge_fanout k i)
  apply relabel_valid
  simpa [Leaders] using twoCenter_valid i (observer k) 1 (Or.inl rfl) le_rfl
end Counting.LowerSeveralPhases
end


