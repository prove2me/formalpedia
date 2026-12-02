-- Prove2me | solution 1 for OneOfManyCC.forced_rectangle_solvable
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:59:56.071666+00:00
-- url     : https://prove2.me/submissions/cfdb11ab-5c4f-4be3-995f-cd92061175c8

import Mathlib
import Definitions.hex_ab.hex_2b.Def_OneOfManyCC_CC
import Definitions.hex_35.hex_f0.Def_OneOfManyCC_OneOut
import Definitions.hex_6b.hex_cf.Def_OneOfManyCC_Formula
import Definitions.hex_42.hex_fe.Def_OneOfManyCC_Solvable
import Definitions.hex_44.hex_b4.Def_OneOfManyCC_LeafSets
import Definitions.hex_9d.hex_1c.Def_OneOfManyCC_Forcing
import Theorems.hex_84.hex_4e.Thm_OneOfManyCC_eq_1

section
namespace OneOfManyCC
namespace Dev.Prot

open Protocol

/-- Relabel a protocol: precompose inputs, postcompose outputs. -/
def pmap {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O) :
    Protocol A' B' O' → Protocol A B O
  | Protocol.leaf o => Protocol.leaf (h o)
  | Protocol.alice f p₀ p₁ => Protocol.alice (f ∘ e) (pmap e e' h p₀) (pmap e e' h p₁)
  | Protocol.bob g p₀ p₁ => Protocol.bob (g ∘ e') (pmap e e' h p₀) (pmap e e' h p₁)

theorem pmap_eval {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O)
    (P : Protocol A' B' O') (x : A) (y : B) :
    (pmap e e' h P).eval x y = h (P.eval (e x) (e' y)) := by
  induction P with
  | leaf o => rfl
  | alice f p₀ p₁ ih₀ ih₁ =>
    simp only [pmap, Protocol.eval, Function.comp]
    split_ifs <;> simp_all
  | bob g p₀ p₁ ih₀ ih₁ =>
    simp only [pmap, Protocol.eval, Function.comp]
    split_ifs <;> simp_all

theorem pmap_depth {A B O A' B' O' : Type} (e : A → A') (e' : B → B') (h : O' → O)
    (P : Protocol A' B' O') : (pmap e e' h P).depth = P.depth := by
  induction P with
  | leaf o => rfl
  | alice f p₀ p₁ ih₀ ih₁ => simp [pmap, Protocol.depth, ih₀, ih₁]
  | bob g p₀ p₁ ih₀ ih₁ => simp [pmap, Protocol.depth, ih₀, ih₁]

end Dev.Prot

namespace Dev.Prot

end Dev.Prot
end OneOfManyCC
end

section
namespace OneOfManyCC
namespace Dev.Forced

open Protocol

noncomputable def build {α β γ A B : Type} : Protocol α β γ → (A → Set (List Bool)) → (B → Set (List Bool)) →
    Protocol A B γ
  | Protocol.leaf o, _, _ => Protocol.leaf o
  | Protocol.alice _ p₀ p₁, LA, LB =>
    Protocol.alice (fun x => @decide _ (Classical.propDecidable (p₁.AliceForces {w | true :: w ∈ LA x})))
      (build p₀ (fun x => {w | false :: w ∈ LA x}) (fun y => {w | false :: w ∈ LB y}))
      (build p₁ (fun x => {w | true :: w ∈ LA x}) (fun y => {w | true :: w ∈ LB y}))
  | Protocol.bob _ p₀ p₁, LA, LB =>
    Protocol.bob (fun y => @decide _ (Classical.propDecidable (p₁.BobForces {w | true :: w ∈ LB y})))
      (build p₀ (fun x => {w | false :: w ∈ LA x}) (fun y => {w | false :: w ∈ LB y}))
      (build p₁ (fun x => {w | true :: w ∈ LA x}) (fun y => {w | true :: w ∈ LB y}))

theorem build_depth {α β γ A B : Type} (P : Protocol α β γ) :
    ∀ (LA : A → Set (List Bool)) (LB : B → Set (List Bool)), (build P LA LB).depth = P.depth := by
  induction P with
  | leaf o => intros; rfl
  | alice f p₀ p₁ ih₀ ih₁ => intros; simp [build, Protocol.depth, ih₀, ih₁]
  | bob g p₀ p₁ ih₀ ih₁ => intros; simp [build, Protocol.depth, ih₀, ih₁]

theorem key {α β γ A B : Type} (P : Protocol α β γ) :
    ∀ (LA : A → Set (List Bool)) (LB : B → Set (List Bool)) (x : A) (y : B),
    P.AliceForces (LA x) → P.BobForces (LB y) →
    ∃ w ∈ LA x ∩ LB y, ∃ v, P.leafOutput w = some v ∧ (build P LA LB).eval x y = v := by
  induction P with
  | leaf o =>
    intro LA LB x y hA hB
    exact ⟨[], ⟨hA, hB⟩, o, rfl, rfl⟩
  | alice f p₀ p₁ ih₀ ih₁ =>
    intro LA LB x y hA hB
    obtain ⟨hB0, hB1⟩ := hB
    by_cases h : p₁.AliceForces {w | true :: w ∈ LA x}
    · obtain ⟨w, ⟨h1, h2⟩, v, hv, he⟩ := ih₁ (fun x => {w | true :: w ∈ LA x})
        (fun y => {w | true :: w ∈ LB y}) x y h hB1
      refine ⟨true :: w, ⟨h1, h2⟩, v, hv, ?_⟩
      simp [build, Protocol.eval, h, he]
    · have h0 : p₀.AliceForces {w | false :: w ∈ LA x} := hA.resolve_right h
      obtain ⟨w, ⟨h1, h2⟩, v, hv, he⟩ := ih₀ (fun x => {w | false :: w ∈ LA x})
        (fun y => {w | false :: w ∈ LB y}) x y h0 hB0
      refine ⟨false :: w, ⟨h1, h2⟩, v, hv, ?_⟩
      simp [build, Protocol.eval, h, he]
  | bob g p₀ p₁ ih₀ ih₁ =>
    intro LA LB x y hA hB
    obtain ⟨hA0, hA1⟩ := hA
    by_cases h : p₁.BobForces {w | true :: w ∈ LB y}
    · obtain ⟨w, ⟨h1, h2⟩, v, hv, he⟩ := ih₁ (fun x => {w | true :: w ∈ LA x})
        (fun y => {w | true :: w ∈ LB y}) x y hA1 h
      refine ⟨true :: w, ⟨h1, h2⟩, v, hv, ?_⟩
      simp [build, Protocol.eval, h, he]
    · have h0 : p₀.BobForces {w | false :: w ∈ LB y} := hB.resolve_right h
      obtain ⟨w, ⟨h1, h2⟩, v, hv, he⟩ := ih₀ (fun x => {w | false :: w ∈ LA x})
        (fun y => {w | false :: w ∈ LB y}) x y hA0 h0
      refine ⟨false :: w, ⟨h1, h2⟩, v, hv, ?_⟩
      simp [build, Protocol.eval, h, he]

end Dev.Forced

theorem chk_forced_rectangle_solvable {A B O : Type} [Fintype A] [Fintype B] [Fintype O]
    (R : A → B → O → Prop) (hR : IsTotal R) (k : ℕ) (hk₁ : 1 ≤ k)
    (hk : k ≤ min (Fintype.card A) (Fintype.card B))
    (P : Protocol (Fin k ↪ A) (Fin k ↪ B) (Fin k × O))
    (hP : P.SolvesOn (OneOut k R) Set.univ Set.univ) (hdepth : P.depth = CC (OneOut k R))
    (i : Fin k) (L' L'' : Set (List Bool)) (hdisj : Disjoint L' L'')
    (hunion : L' ∪ L'' = {w | ∃ j, P.HasIndex w j ∧ j ≠ i}) :
    Solvable k R
      {x | P.AliceForces (L' ∪ {w | P.HasIndex w i ∧ x ∈ P.projS w})}
      {y | P.BobForces (L'' ∪ {w | P.HasIndex w i ∧ y ∈ P.projT w})} := by
  classical
  refine ⟨Dev.Prot.pmap id id Prod.snd
    (Dev.Forced.build P (fun x => L' ∪ {w | P.HasIndex w i ∧ x ∈ P.projS w})
      (fun y => L'' ∪ {w | P.HasIndex w i ∧ y ∈ P.projT w})), ?_, ?_⟩
  · rw [Dev.Prot.pmap_depth, Dev.Forced.build_depth, hdepth]
    exact le_max_left _ _
  · intro x hx y hy
    obtain ⟨w, ⟨hw1, hw2⟩, v, hv, he⟩ := Dev.Forced.key P (fun x => L' ∪ {w | P.HasIndex w i ∧ x ∈ P.projS w}) (fun y => L'' ∪ {w | P.HasIndex w i ∧ y ∈ P.projT w}) x y hx hy
    rw [Dev.Prot.pmap_eval]
    simp only [id]
    rw [he]
    have uniq : ∀ j (o : O), P.HasIndex w j → P.leafOutput w = some (i, o) → j = i := by
      intro j o ⟨o', ho'⟩ h
      rw [h] at ho'
      simp at ho'
      exact ho'.1.symm
    have hi : P.HasIndex w i := by
      rcases hw1 with h1 | h1
      · exfalso
        have hj : w ∈ L' ∪ L'' := Or.inl h1
        rw [hunion] at hj
        obtain ⟨j, hj, hne⟩ := hj
        rcases hw2 with h2 | h2
        · exact Set.disjoint_left.mp hdisj h1 h2
        · obtain ⟨o, ho⟩ := h2.1
          obtain ⟨o', ho'⟩ := hj
          rw [ho] at ho'
          simp at ho'
          exact hne ho'.1.symm
      · exact h1.1
    obtain ⟨o, ho⟩ := hi
    have hvv : v = (i, o) := by rw [ho] at hv; exact (Option.some.inj hv).symm
    subst hvv
    have hx' : x ∈ P.projS w := by
      rcases hw1 with h1 | h1
      · exfalso
        have hj : w ∈ L' ∪ L'' := Or.inl h1
        rw [hunion] at hj
        obtain ⟨j, ⟨o', ho'⟩, hne⟩ := hj
        rw [ho] at ho'
        simp at ho'
        exact hne ho'.1.symm
      · exact h1.2
    have hy' : y ∈ P.projT w := by
      rcases hw2 with h1 | h1
      · exfalso
        have hj : w ∈ L' ∪ L'' := Or.inr h1
        rw [hunion] at hj
        obtain ⟨j, ⟨o', ho'⟩, hne⟩ := hj
        rw [ho] at ho'
        simp at ho'
        exact hne ho'.1.symm
      · exact h1.2
    exact OneOfManyCC.eq_1 R hR k hk₁ hk P hP w i o ho x hx' y hy'

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_forced_rectangle_solvable := @OneOfManyCC.chk_forced_rectangle_solvable
