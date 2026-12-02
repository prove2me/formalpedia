-- Prove2me | solution 1 for KAQROM.lemma_5_10
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-02T17:03:03.709752+00:00
-- url     : https://prove2.me/submissions/17ebc5a1-3e2c-44f6-b8f2-c18aec5fc05d

import Mathlib
import Definitions.hex_5f.hex_39.Def_KAQROM_Oracle
import Definitions.hex_bc.hex_b1.Def_KAQROM_QueryTree
import Definitions.hex_04.hex_fd.Def_KAQROM_ClassicalProtocol

-- ===== Exec =====

namespace KAQROM.BM
open ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}

/-- One micro-step of the execution: step `s` belongs to stage `s / (D+1)`; its index inside the
stage is `s % (D+1)`; indices `< D` are query steps, index `D` is the message. -/
def microStep (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB)
    (s : ℕ) (st : List Msg × Transcript X ℓ × Transcript X ℓ) :
    List Msg × Transcript X ℓ × Transcript X ℓ :=
  if (s / (P.D + 1)) % 2 = 0 then
    if hk : s % (P.D + 1) < P.D then
      (st.1, st.2.1 ++ ((P.queryA rA st.1 st.2.1 ⟨s % (P.D + 1), hk⟩).map (fun x => (x, H x))).toList,
        st.2.2)
    else (st.1 ++ [P.sendA rA st.1 st.2.1], st.2.1, st.2.2)
  else
    if hk : s % (P.D + 1) < P.D then
      (st.1, st.2.1,
        st.2.2 ++ ((P.queryB rB st.1 st.2.2 ⟨s % (P.D + 1), hk⟩).map (fun x => (x, H x))).toList)
    else (st.1 ++ [P.sendB rB st.1 st.2.2], st.2.1, st.2.2)

/-- The execution state after `s` micro-steps. -/
def execAt (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB) (s : ℕ) :
    List Msg × Transcript X ℓ × Transcript X ℓ :=
  (List.range s).foldl (fun st j => microStep P H rA rB j st) ([], [], [])

lemma execAt_succ (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB)
    (s : ℕ) : execAt P H rA rB (s + 1) = microStep P H rA rB s (execAt P H rA rB s) := by
  simp [execAt, List.range_succ, List.foldl_append]

lemma execAt_zero (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB) :
    execAt P H rA rB 0 = ([], [], []) := rfl

/-- The total number of micro-steps. -/
def T (P : ClassicalProtocol X ℓ Msg) : ℕ := P.nMsg * (P.D + 1)

lemma take_finRange_succ {D n : ℕ} (hn : n < D) :
    (List.finRange D).take (n + 1) = (List.finRange D).take n ++ [⟨n, hn⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hn)]
  simp

/-- The block of micro-steps of stage `i` computes exactly the stage of `exec`. -/
lemma execAt_stage (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB)
    (i : ℕ) :
    execAt P H rA rB ((i + 1) * (P.D + 1)) =
      (fun s => if i % 2 = 0 then
        let a := cstage (P.queryA rA) (P.sendA rA) H s.1 s.2.1
        (s.1 ++ [a.2], a.1, s.2.2)
      else
        let b := cstage (P.queryB rB) (P.sendB rB) H s.1 s.2.2
        (s.1 ++ [b.2], s.2.1, b.1)) (execAt P H rA rB (i * (P.D + 1))) := by
  set st := execAt P H rA rB (i * (P.D + 1)) with hst
  have hq : ∀ n, n ≤ P.D → execAt P H rA rB (i * (P.D + 1) + n) =
      if i % 2 = 0 then
        (st.1, ((List.finRange P.D).take n).foldl (fun s k => s ++
            ((P.queryA rA st.1 s k).map (fun x => (x, H x))).toList) st.2.1, st.2.2)
      else
        (st.1, st.2.1, ((List.finRange P.D).take n).foldl (fun s k => s ++
            ((P.queryB rB st.1 s k).map (fun x => (x, H x))).toList) st.2.2) := by
    intro n hn
    induction n with
    | zero => simp only [add_zero, List.take_zero, List.foldl_nil]; split_ifs <;> rfl
    | succ n ih =>
      rw [← add_assoc, execAt_succ, ih (by omega)]
      have hdiv : (i * (P.D + 1) + n) / (P.D + 1) = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
          Nat.div_eq_of_lt (show n < P.D + 1 by omega), zero_add]
      have hmod : (i * (P.D + 1) + n) % (P.D + 1) = n := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
      unfold microStep
      simp only [hdiv, hmod, take_finRange_succ (show n < P.D by omega), List.foldl_append,
        show n < P.D by omega, dite_true]
      split_ifs <;> simp_all
  have hD := hq P.D le_rfl
  have hlast : (i + 1) * (P.D + 1) = (i * (P.D + 1) + P.D) + 1 := by ring
  rw [hlast, execAt_succ, hD]
  have hdiv : (i * (P.D + 1) + P.D) / (P.D + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt (show P.D < P.D + 1 by omega), zero_add]
  have hmod : (i * (P.D + 1) + P.D) % (P.D + 1) = P.D := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (by omega)
  have htk : (List.finRange P.D).take P.D = List.finRange P.D := by simp
  unfold microStep cstage
  simp only [hdiv, hmod, lt_irrefl, dite_false, htk]
  split_ifs <;> simp_all

lemma execAt_T (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB) :
    execAt P H rA rB (T P) = P.exec H rA rB := by
  have : ∀ n, execAt P H rA rB (n * (P.D + 1)) =
      (List.range n).foldl (fun s i => if i % 2 = 0 then
        let a := cstage (P.queryA rA) (P.sendA rA) H s.1 s.2.1
        (s.1 ++ [a.2], a.1, s.2.2)
      else
        let b := cstage (P.queryB rB) (P.sendB rB) H s.1 s.2.2
        (s.1 ++ [b.2], s.2.1, b.1)) ([], [], []) := by
    intro n
    induction n with
    | zero => simp [execAt]
    | succ n ih => rw [execAt_stage, ih, List.range_succ, List.foldl_append]; rfl
  exact this P.nMsg


/-- Number of messages sent in the first `s` micro-steps. -/
def msgCount (D : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => msgCount D s + if s % (D + 1) < D then 0 else 1

section struct
variable (P : ClassicalProtocol X ℓ Msg) (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB)

lemma microStep_cases (s : ℕ) (st : List Msg × Transcript X ℓ × Transcript X ℓ) :
    (microStep P H rA rB s st).1 <+: st.1 ++ [] ∨ True := Or.inr trivial

lemma execAt_succ_prefix (s : ℕ) :
    (execAt P H rA rB s).1 <+: (execAt P H rA rB (s + 1)).1 ∧
    (execAt P H rA rB s).2.1 <+: (execAt P H rA rB (s + 1)).2.1 ∧
    (execAt P H rA rB s).2.2 <+: (execAt P H rA rB (s + 1)).2.2 := by
  rw [execAt_succ]; unfold microStep
  split_ifs <;> simp [List.prefix_append]

lemma execAt_prefix {s s' : ℕ} (h : s ≤ s') :
    (execAt P H rA rB s).1 <+: (execAt P H rA rB s').1 ∧
    (execAt P H rA rB s).2.1 <+: (execAt P H rA rB s').2.1 ∧
    (execAt P H rA rB s).2.2 <+: (execAt P H rA rB s').2.2 := by
  induction s', h using Nat.le_induction with
  | base => exact ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩
  | succ n _ ih =>
    obtain ⟨h1, h2, h3⟩ := execAt_succ_prefix P H rA rB n
    exact ⟨ih.1.trans h1, ih.2.1.trans h2, ih.2.2.trans h3⟩

lemma execAt_pub_length (s : ℕ) : (execAt P H rA rB s).1.length = msgCount P.D s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [execAt_succ, msgCount, ← ih]; unfold microStep
    split_ifs <;> simp_all

lemma mem_opt_le (o : Option X) : ∀ p ∈ (o.map (fun x => (x, H x))).toList, H p.1 = p.2 := by
  intro p hp; cases o <;> simp_all

/-- Transcripts of an execution agree with the oracle. -/
lemma execAt_le (s : ℕ) :
    (execAt P H rA rB s).2.1.Le H ∧ (execAt P H rA rB s).2.2.Le H := by
  induction s with
  | zero => simp [execAt_zero, Transcript.Le]
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [execAt_succ]; unfold microStep
    split_ifs <;> refine ⟨fun p hp => ?_, fun p hp => ?_⟩ <;>
      simp only [List.mem_append] at hp <;>
      first
      | exact ih1 p hp | exact ih2 p hp
      | (rcases hp with hp | hp
         · first | exact ih1 p hp | exact ih2 p hp
         · exact mem_opt_le H _ p hp)

end struct

/-- Two prefixes of the same list with the same length are equal. -/
lemma prefix_eq_of_length {α : Type} {l₁ l₂ m : List α} (h₁ : l₁ <+: m) (h₂ : l₂ <+: m)
    (hl : l₁.length = l₂.length) : l₁ = l₂ := by
  rw [List.prefix_iff_eq_take] at h₁ h₂; rw [h₁, h₂, hl]

/-- **Rectangle property.** If `(rA, a)` is realized together with some Bob and `(rB, b)` together
with some Alice, with the same public transcript, then any oracle agreeing with both transcripts
realizes both views together. -/
lemma rect (P : ClassicalProtocol X ℓ Msg) {H H₁ H₂ : Oracle X ℓ} {rA rA₂ : P.RndA}
    {rB rB₁ : P.RndB} {s : ℕ} {m : List Msg} {a a₂ b b₁ : Transcript X ℓ}
    (h₁ : execAt P H₁ rA rB₁ s = (m, a, b₁)) (h₂ : execAt P H₂ rA₂ rB s = (m, a₂, b))
    (ha : a.Le H) (hb : b.Le H) : execAt P H rA rB s = (m, a, b) := by
  have key : ∀ s', s' ≤ s → execAt P H rA rB s' =
      ((execAt P H₁ rA rB₁ s').1, (execAt P H₁ rA rB₁ s').2.1, (execAt P H₂ rA₂ rB s').2.2) := by
    intro s' hs'
    induction s' with
    | zero => rfl
    | succ n ih =>
      have ih := ih (by omega)
      -- the public transcripts of the two runs agree at times n and n+1
      have hpubg : ∀ j, j ≤ s → (execAt P H₂ rA₂ rB j).1 = (execAt P H₁ rA rB₁ j).1 := by
        intro j hj
        apply prefix_eq_of_length (m := m)
        · have := (execAt_prefix P H₂ rA₂ rB hj).1; rwa [h₂] at this
        · have := (execAt_prefix P H₁ rA rB₁ hj).1; rwa [h₁] at this
        · rw [execAt_pub_length, execAt_pub_length]
      have hpub := hpubg n (by omega)
      have hpub' := hpubg (n + 1) hs'
      have hA := (execAt_prefix P H₁ rA rB₁ (show n + 1 ≤ s by omega)).2.1
      have hB := (execAt_prefix P H₂ rA₂ rB (show n + 1 ≤ s by omega)).2.2
      rw [h₁] at hA; rw [h₂] at hB
      rw [execAt_succ] at hA hB ⊢
      rw [execAt_succ, execAt_succ] at hpub'
      rw [execAt_succ P H₁, execAt_succ P H₂, ih]
      unfold microStep at *
      split_ifs at * with hturn hk
      · -- Alice query step
        simp only [Prod.mk.injEq, true_and, and_true]
        cases hx : P.queryA rA (execAt P H₁ rA rB₁ n).1 (execAt P H₁ rA rB₁ n).2.1 ⟨_, hk⟩ with
        | none => simp
        | some x =>
          simp only [Option.map_some, Option.toList_some, List.append_cancel_left_eq,
            List.cons.injEq, Prod.mk.injEq, true_and, and_true]
          rw [hx] at hA
          exact ha (x, H₁ x) (hA.subset (by simp))
      · simp
      · rename_i hk2
        simp only [Prod.mk.injEq, true_and]
        rw [← hpub]
        cases hx : P.queryB rB (execAt P H₂ rA₂ rB n).1 (execAt P H₂ rA₂ rB n).2.2 ⟨_, hk2⟩ with
        | none => simp
        | some x =>
          simp only [Option.map_some, Option.toList_some, List.append_cancel_left_eq,
            List.cons.injEq, Prod.mk.injEq, true_and, and_true]
          rw [hx] at hB
          exact hb (x, H₂ x) (hB.subset (by simp))
      · simp only [Prod.mk.injEq, and_true]
        simp only at hpub'
        rw [← hpub', hpub]
  have := key s le_rfl
  rw [h₁, h₂] at this
  exact this

end KAQROM.BM

-- ===== Count =====

namespace KAQROM.BM
open Classical

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ}

lemma mem_dom {τ : Transcript X ℓ} {x : X} : x ∈ τ.dom ↔ ∃ p ∈ τ, p.1 = x := by
  simp [Transcript.dom]

/-- Number of oracles agreeing with every transcript in a list. -/
noncomputable def extCard (L : List (Transcript X ℓ)) : ℕ :=
  (Finset.univ.filter (fun H : Oracle X ℓ => ∀ τ ∈ L, τ.Le H)).card

lemma extCard_eq_pow (L : List (Transcript X ℓ)) (H₀ : Oracle X ℓ) (h₀ : ∀ τ ∈ L, τ.Le H₀) :
    extCard L = (Fintype.card (Bits ℓ)) ^
      (Finset.univ.filter (fun x : X => ¬ ∃ τ ∈ L, x ∈ τ.dom)).card := by
  unfold extCard
  have hset : (Finset.univ.filter (fun H : Oracle X ℓ => ∀ τ ∈ L, τ.Le H)) =
      Fintype.piFinset (fun x : X => if (∃ τ ∈ L, x ∈ τ.dom) then {H₀ x} else Finset.univ) := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hH x
      split_ifs with hx
      · obtain ⟨τ, hτ, hxτ⟩ := hx
        obtain ⟨p, hp, rfl⟩ := mem_dom.1 hxτ
        rw [Finset.mem_singleton, hH τ hτ p hp, h₀ τ hτ p hp]
      · exact Finset.mem_univ _
    · intro hH τ hτ p hp
      have := hH p.1
      rw [if_pos ⟨τ, hτ, mem_dom.2 ⟨p, hp, rfl⟩⟩, Finset.mem_singleton] at this
      rw [this, h₀ τ hτ p hp]
  rw [hset, Fintype.card_piFinset]
  have : ∀ i : X, (if ∃ τ ∈ L, i ∈ τ.dom then ({H₀ i} : Finset (Bits ℓ)) else Finset.univ).card =
      if ∃ τ ∈ L, i ∈ τ.dom then 1 else Fintype.card (Bits ℓ) := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite]
  simp [Finset.prod_const]

/-- Oracles extending two transcripts that agree with a third one on their common points can be
glued. -/
lemma glue {Pt A B : Transcript X ℓ}
    (hgood : ∀ x, x ∈ A.dom → x ∈ B.dom → x ∈ Pt.dom) {H₁ H₂ : Oracle X ℓ}
    (h₁ : Pt.Le H₁ ∧ A.Le H₁) (h₂ : Pt.Le H₂ ∧ B.Le H₂) :
    Pt.Le (fun x => if x ∈ A.dom then H₁ x else H₂ x) ∧
    A.Le (fun x => if x ∈ A.dom then H₁ x else H₂ x) ∧
    B.Le (fun x => if x ∈ A.dom then H₁ x else H₂ x) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩ <;> simp only
  · split_ifs
    · exact h₁.1 p hp
    · exact h₂.1 p hp
  · rw [if_pos (mem_dom.2 ⟨p, hp, rfl⟩)]; exact h₁.2 p hp
  · split_ifs with hA
    · have hP := hgood _ hA (mem_dom.2 ⟨p, hp, rfl⟩)
      obtain ⟨p', hp', hpp⟩ := mem_dom.1 hP
      rw [← hpp, h₁.1 p' hp', ← h₂.1 p' hp', hpp]; exact h₂.2 p hp
    · exact h₂.2 p hp

/-- **Product identity** for the number of consistent oracles. -/
lemma extCard_mul (Pt A B : Transcript X ℓ)
    (hgood : ∀ x, x ∈ A.dom → x ∈ B.dom → x ∈ Pt.dom) :
    extCard [Pt, A, B] * extCard [Pt] = extCard [Pt, A] * extCard [Pt, B] := by
  by_cases hex : ∃ H₀ : Oracle X ℓ, Pt.Le H₀ ∧ A.Le H₀ ∧ B.Le H₀
  · obtain ⟨H₀, h0P, h0A, h0B⟩ := hex
    rw [extCard_eq_pow _ H₀ (by simp [h0P, h0A, h0B]), extCard_eq_pow _ H₀ (by simp [h0P]),
      extCard_eq_pow _ H₀ (by simp [h0P, h0A]), extCard_eq_pow _ H₀ (by simp [h0P, h0B]),
      ← pow_add, ← pow_add]
    congr 1
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      not_or]
    -- counting identity on complements
    have e1 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x : X => x ∉ Pt.dom)) (fun x => x ∈ A.dom)
    have e2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter (fun x : X => x ∉ Pt.dom ∧ x ∉ B.dom)) (fun x => x ∈ A.dom)
    rw [Finset.filter_filter, Finset.filter_filter] at e1 e2
    have hsub : Finset.univ.filter (fun x : X => (x ∉ Pt.dom ∧ x ∉ B.dom) ∧ x ∈ A.dom) =
        Finset.univ.filter (fun x : X => x ∉ Pt.dom ∧ x ∈ A.dom) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, fun hb => h1 (hgood x h3 hb)⟩, h3⟩
    rw [hsub] at e2
    have r1 : Finset.univ.filter (fun x : X => (x ∉ Pt.dom ∧ x ∉ B.dom) ∧ ¬ x ∈ A.dom) =
        Finset.univ.filter (fun x : X => x ∉ Pt.dom ∧ x ∉ A.dom ∧ x ∉ B.dom) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have r2 : Finset.univ.filter (fun x : X => x ∉ Pt.dom ∧ ¬ x ∈ A.dom) =
        Finset.univ.filter (fun x : X => x ∉ Pt.dom ∧ x ∉ A.dom) := rfl
    rw [r1] at e2
    omega
  · have h0 : extCard [Pt, A, B] = 0 := by
      unfold extCard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro H _ hH
      exact hex ⟨H, hH Pt (by simp), hH A (by simp), hH B (by simp)⟩
    have : extCard [Pt, A] = 0 ∨ extCard [Pt, B] = 0 := by
      by_contra hne
      rw [not_or] at hne
      obtain ⟨H₁, hH₁⟩ := Finset.card_ne_zero.1 hne.1
      obtain ⟨H₂, hH₂⟩ := Finset.card_ne_zero.1 hne.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hH₁ hH₂
      exact hex ⟨_, glue hgood ⟨hH₁ Pt (by simp), hH₁ A (by simp)⟩
        ⟨hH₂ Pt (by simp), hH₂ B (by simp)⟩⟩
    rcases this with h | h <;> simp [h0, h]

end KAQROM.BM

-- ===== Prob =====

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}

/-- The sample space: oracle and both random tapes. -/
abbrev Ω (P : ClassicalProtocol X ℓ Msg) := Oracle X ℓ × P.RndA × P.RndB

variable (P : ClassicalProtocol X ℓ Msg)

noncomputable def wt (ω : Ω P) : ℝ := P.weight ω.2.1 ω.2.2

/-- Probability of an event. -/
noncomputable def pr (E : Ω P → Prop) : ℝ := ∑ ω, if E ω then wt P ω else 0

lemma wt_nonneg (ω : Ω P) : 0 ≤ wt P ω := by
  unfold wt ClassicalProtocol.weight
  exact mul_nonneg (mul_nonneg (by positivity) (P.pA_nonneg _)) (P.pB_nonneg _)

lemma sum_wt : ∑ ω : Ω P, wt P ω = 1 := by
  have h1 : ∀ H : Oracle X ℓ, ∑ y : P.RndA × P.RndB, wt P (H, y) =
      (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ := by
    intro H
    unfold wt ClassicalProtocol.weight
    rw [Fintype.sum_prod_type]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, P.pB_sum, mul_one, P.pA_sum, mul_one]
  rw [Fintype.sum_prod_type]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card (Oracle X ℓ) := by exact_mod_cast Fintype.card_pos
  field_simp

variable {P}

lemma pr_nonneg (E : Ω P → Prop) : 0 ≤ pr P E :=
  Finset.sum_nonneg fun ω _ => by split_ifs; exact wt_nonneg P ω; exact le_rfl

lemma pr_mono {E F : Ω P → Prop} (h : ∀ ω, E ω → F ω) : pr P E ≤ pr P F :=
  Finset.sum_le_sum fun ω _ => by
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h ω h1) h2
    · exact wt_nonneg P ω
    · exact le_rfl

lemma pr_le_one (E : Ω P → Prop) : pr P E ≤ 1 := by
  rw [← sum_wt P]
  exact Finset.sum_le_sum fun ω _ => by split_ifs; exact le_rfl; exact wt_nonneg P ω

lemma pr_congr {E F : Ω P → Prop} (h : ∀ ω, E ω ↔ F ω) : pr P E = pr P F := by
  unfold pr; congr 1; ext ω; simp [h ω]

lemma pr_split (E F : Ω P → Prop) : pr P E = pr P (fun ω => E ω ∧ F ω) + pr P (fun ω => E ω ∧ ¬ F ω) := by
  unfold pr; rw [← Finset.sum_add_distrib]; congr 1; ext ω
  by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF]

lemma pr_or_le (E F : Ω P → Prop) : pr P (fun ω => E ω ∨ F ω) ≤ pr P E + pr P F := by
  unfold pr; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun ω _ => by
    by_cases hE : E ω <;> by_cases hF : F ω <;> simp [hE, hF, wt_nonneg P ω]

lemma pr_false : pr P (fun _ => False) = 0 := by simp [pr]

/-- Fiberwise decomposition of a probability along a function. -/
lemma pr_fiber {β : Type} (f : Ω P → β) (E : Ω P → Prop) :
    pr P E = ∑ v ∈ Finset.univ.image f, pr P (fun ω => E ω ∧ f ω = v) := by
  unfold pr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ω _
  have hmem : f ω ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ ω)
  rw [Finset.sum_eq_single_of_mem (f ω) hmem]
  · simp
  · intro v _ hv; simp [Ne.symm hv]


section views
variable (P)

/-- Execution state at time `s`. -/
def stAt (ω : Ω P) (s : ℕ) : List Msg × Transcript X ℓ × Transcript X ℓ :=
  execAt P ω.1 ω.2.1 ω.2.2 s

/-- Alice's and Bob's views at time `s` (the public transcript is fixed by conditioning). -/
def vA (ω : Ω P) (s : ℕ) : P.RndA × Transcript X ℓ := (ω.2.1, (stAt P ω s).2.1)
def vB (ω : Ω P) (s : ℕ) : P.RndB × Transcript X ℓ := (ω.2.2, (stAt P ω s).2.2)

/-- No common query outside `Pt`. -/
def goodT (Pt tA tB : Transcript X ℓ) : Prop := ∀ x, x ∈ tA.dom → x ∈ tB.dom → x ∈ Pt.dom

def validA (s : ℕ) (m : List Msg) (a : P.RndA × Transcript X ℓ) : Prop :=
  ∃ (H : Oracle X ℓ) (rB : P.RndB), (execAt P H a.1 rB s).1 = m ∧ (execAt P H a.1 rB s).2.1 = a.2
def validB (s : ℕ) (m : List Msg) (b : P.RndB × Transcript X ℓ) : Prop :=
  ∃ (H : Oracle X ℓ) (rA : P.RndA), (execAt P H rA b.1 s).1 = m ∧ (execAt P H rA b.1 s).2.2 = b.2

/-- The product weights of the graph characterization. -/
noncomputable def fA (s : ℕ) (m : List Msg) (Pt : Transcript X ℓ) (a : P.RndA × Transcript X ℓ) :
    ℝ := P.pA a.1 * (if validA P s m a then 1 else 0) * (extCard [Pt, a.2] : ℝ)
noncomputable def fB (s : ℕ) (m : List Msg) (Pt : Transcript X ℓ) (b : P.RndB × Transcript X ℓ) :
    ℝ := P.pB b.1 * (if validB P s m b then 1 else 0) * (extCard [Pt, b.2] : ℝ)

lemma fA_nonneg (s m Pt a) : 0 ≤ fA P s m Pt a := by
  unfold fA; have := P.pA_nonneg a.1; positivity
lemma fB_nonneg (s m Pt b) : 0 ≤ fB P s m Pt b := by
  unfold fB; have := P.pB_nonneg b.1; positivity

/-- The context event `{M_s = m, Pt ⪯ H}`. -/
def ctx (s : ℕ) (m : List Msg) (Pt : Transcript X ℓ) (ω : Ω P) : Prop :=
  (stAt P ω s).1 = m ∧ Pt.Le ω.1

lemma card_Q (s : ℕ) (m : List Msg) (Pt : Transcript X ℓ) (a : P.RndA × Transcript X ℓ)
    (b : P.RndB × Transcript X ℓ) :
    (Finset.univ.filter (fun H : Oracle X ℓ => (execAt P H a.1 b.1 s).1 = m ∧ Pt.Le H ∧
      (execAt P H a.1 b.1 s).2.1 = a.2 ∧ (execAt P H a.1 b.1 s).2.2 = b.2)).card =
    if validA P s m a ∧ validB P s m b then extCard [Pt, a.2, b.2] else 0 := by
  split_ifs with hv
  · obtain ⟨⟨H₁, rB₁, h1m, h1a⟩, ⟨H₂, rA₂, h2m, h2b⟩⟩ := hv
    unfold extCard; congr 1; ext H
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    constructor
    · rintro ⟨-, hP, ha, hb⟩
      have := execAt_le P H a.1 b.1 s
      rw [ha, hb] at this
      exact ⟨hP, this.1, this.2⟩
    · rintro ⟨hP, ha, hb⟩
      have e := rect P (H := H) (H₁ := H₁) (H₂ := H₂) (rA := a.1) (rA₂ := rA₂) (rB := b.1)
        (rB₁ := rB₁) (s := s) (m := m) (a := a.2) (a₂ := (execAt P H₂ rA₂ b.1 s).2.1)
        (b := b.2) (b₁ := (execAt P H₁ a.1 rB₁ s).2.2)
        (by rw [← h1m, ← h1a]) (by rw [← h2m, ← h2b]) ha hb
      rw [e]; exact ⟨rfl, hP, rfl, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro H - ⟨hm, -, ha, hb⟩
    exact hv ⟨⟨H, b.1, hm, ha⟩, ⟨H, a.1, hm, hb⟩⟩

/-- **Product characterization** of the conditional views on good pairs. -/
lemma pr_view_pair (s : ℕ) (m : List Msg) (Pt : Transcript X ℓ) (a : P.RndA × Transcript X ℓ)
    (b : P.RndB × Transcript X ℓ) (hg : goodT Pt a.2 b.2) :
    pr P (fun ω => ctx P s m Pt ω ∧ vA P ω s = a ∧ vB P ω s = b) * (extCard [Pt] : ℝ) =
      (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * fA P s m Pt a * fB P s m Pt b := by
  have hsum : pr P (fun ω => ctx P s m Pt ω ∧ vA P ω s = a ∧ vB P ω s = b) =
      (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * P.pA a.1 * P.pB b.1 *
      ((Finset.univ.filter (fun H : Oracle X ℓ => (execAt P H a.1 b.1 s).1 = m ∧ Pt.Le H ∧
        (execAt P H a.1 b.1 s).2.1 = a.2 ∧ (execAt P H a.1 b.1 s).2.2 = b.2)).card : ℝ) := by
    unfold pr
    rw [Fintype.sum_prod_type]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro H _
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a.1]
    · rw [Finset.sum_eq_single b.1]
      · unfold ctx vA vB stAt wt ClassicalProtocol.weight
        simp only [Prod.ext_iff, and_true, true_and]
        split_ifs <;> simp_all
      · intro rB _ hrB; rw [if_neg]; rintro ⟨-, -, h⟩; exact hrB (congrArg Prod.fst h)
      · simp
    · intro rA _ hrA
      apply Finset.sum_eq_zero; intro rB _
      rw [if_neg]; rintro ⟨-, h, -⟩; exact hrA (congrArg Prod.fst h)
    · simp
  rw [hsum, card_Q]
  unfold fA fB
  by_cases hv : validA P s m a ∧ validB P s m b
  · rw [if_pos hv, if_pos hv.1, if_pos hv.2]
    have e : ((extCard [Pt, a.2, b.2] : ℕ) : ℝ) * (extCard [Pt] : ℝ) =
        (extCard [Pt, a.2] : ℝ) * (extCard [Pt, b.2] : ℝ) := by
      exact_mod_cast extCard_mul Pt a.2 b.2 hg
    calc (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * P.pA a.1 * P.pB b.1 *
          ((extCard [Pt, a.2, b.2] : ℕ) : ℝ) * (extCard [Pt] : ℝ)
        = (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ * P.pA a.1 * P.pB b.1 *
          (((extCard [Pt, a.2, b.2] : ℕ) : ℝ) * (extCard [Pt] : ℝ)) := by ring
      _ = _ := by rw [e]; ring
  · rw [if_neg hv]
    rcases not_and_or.1 hv with h | h
    · rw [if_neg h]; simp
    · rw [if_neg h]; simp

end views

end KAQROM.BM

-- ===== Graph =====

/-! Weighted graph characterization (Barak–Mahmoody Lemma 3.8 / Lemma 4.? irrational version). -/

namespace KAQROM.BM.Graph
open Classical Finset

variable {α β : Type} (SA : Finset α) (SB : Finset β) (fA : α → ℝ) (fB : β → ℝ) (R : α → β → Prop)

noncomputable def dA (a : α) : ℝ := ∑ b ∈ SB, if R a b then fB b else 0
noncomputable def dB (b : β) : ℝ := ∑ a ∈ SA, if R a b then fA a else 0
noncomputable def Z : ℝ := ∑ a ∈ SA, fA a * dA SB fB R a

lemma Z_comm : Z SA SB fA fB R = ∑ b ∈ SB, fB b * dB SA fA R b := by
  unfold Z dA dB
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro a _
  split_ifs <;> ring

variable {SA SB fA fB R}

lemma dA_nonneg (hB : ∀ b, 0 ≤ fB b) (a : α) : 0 ≤ dA SB fB R a :=
  Finset.sum_nonneg fun b _ => by split_ifs; exact hB b; exact le_rfl

lemma dA_le (hB : ∀ b, 0 ≤ fB b) (a : α) : dA SB fB R a ≤ ∑ b ∈ SB, fB b :=
  Finset.sum_le_sum fun b _ => by split_ifs; exact le_rfl; exact hB b

/-- The one-sided core of the degree lemma: a vertex whose relative degree is below every
relative degree of the other side has relative degree at least `1 - 2ε`. -/
lemma core (ε : ℝ) (hε : ε < 1 / 2) (hε0 : 0 ≤ ε) (hA : ∀ a, 0 ≤ fA a) (hB : ∀ b, 0 ≤ fB b)
    (u : α) (hu : u ∈ SA) (hfu : 0 < fA u)
    (hdeg : ∀ b ∈ SB, 0 < fB b → dA SB fB R u * (∑ a ∈ SA, fA a) ≤
      dB SA fA R b * (∑ b ∈ SB, fB b))
    (hupos : 0 < dA SB fB R u)
    (hu_bad : ∑ b ∈ SB, (if R u b then 0 else fB b * dB SA fA R b) ≤ ε * Z SA SB fA fB R) :
    (1 - 2 * ε) * (∑ b ∈ SB, fB b) ≤ dA SB fB R u := by
  set FA := ∑ a ∈ SA, fA a with hFA
  set FB := ∑ b ∈ SB, fB b with hFB
  set d := dA SB fB R u with hd
  have hFApos : 0 < FA := lt_of_lt_of_le hfu (Finset.single_le_sum (fun a _ => hA a) hu)
  have hFBpos : 0 < FB := lt_of_lt_of_le hupos (dA_le hB u)
  -- split Z into the neighbours and non-neighbours of u
  have hZ : Z SA SB fA fB R = (∑ b ∈ SB, if R u b then fB b * dB SA fA R b else 0) +
      ∑ b ∈ SB, (if R u b then 0 else fB b * dB SA fA R b) := by
    rw [Z_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
  have hR : (∑ b ∈ SB, if R u b then fB b * dB SA fA R b else 0) ≤ d * FA := by
    rw [hd, dA, Finset.sum_mul]
    apply Finset.sum_le_sum; intro b _
    split_ifs
    · exact mul_le_mul_of_nonneg_left (by
        unfold dB; exact Finset.sum_le_sum fun a _ => by split_ifs; exact le_rfl; exact hA a) (hB b)
    · simp
  have hNR : (FB - d) * (d * FA / FB) ≤ ∑ b ∈ SB, (if R u b then 0 else fB b * dB SA fA R b) := by
    have hFBd : FB - d = ∑ b ∈ SB, if R u b then 0 else fB b := by
      rw [hFB, hd, dA, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
    rw [hFBd, Finset.sum_mul]
    apply Finset.sum_le_sum; intro b hb
    split_ifs
    · simp
    · rcases (hB b).lt_or_eq with hpos | hzero
      · apply mul_le_mul_of_nonneg_left _ (hB b)
        rw [div_le_iff₀ hFBpos]; exact hdeg b hb hpos
      · rw [← hzero]; simp
  -- combine
  have key : (1 - ε) * ((FB - d) * (d * FA / FB)) ≤ ε * (d * FA) := by
    have := hu_bad; rw [hZ] at this
    nlinarith [Finset.sum_nonneg (s := SB)
      (f := fun b => if R u b then (0:ℝ) else fB b * dB SA fA R b) (fun b _ => by
        split_ifs; exact le_rfl
        exact mul_nonneg (hB b) (Finset.sum_nonneg fun a _ => by split_ifs; exact hA a; exact le_rfl))]
  -- divide by d * FA / FB > 0
  have hpos : 0 < d * FA / FB := by positivity
  have : (1 - ε) * (FB - d) ≤ ε * FB := by
    have e : ε * (d * FA) = ε * FB * (d * FA / FB) := by field_simp
    rw [e] at key
    have := le_of_mul_le_mul_right (by nlinarith : (1 - ε) * (FB - d) * (d * FA / FB) ≤
      ε * FB * (d * FA / FB)) hpos
    exact this
  nlinarith


lemma dA_pos (ε : ℝ) (hε : ε < 1) (hB : ∀ b, 0 ≤ fB b) (hZ : 0 < Z SA SB fA fB R)
    (a : α) (hbad : ∑ b ∈ SB, (if R a b then 0 else fB b * dB SA fA R b) ≤ ε * Z SA SB fA fB R) :
    0 < dA SB fB R a := by
  rcases (dA_nonneg (R := R) (SB := SB) hB a).lt_or_eq with h | h
  · exact h
  · exfalso
    have hz : ∀ b ∈ SB, (if R a b then fB b else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by split_ifs; exact hB b; exact le_rfl)).1 h.symm
    have : ∑ b ∈ SB, (if R a b then 0 else fB b * dB SA fA R b) = Z SA SB fA fB R := by
      rw [Z_comm]; apply Finset.sum_congr rfl; intro b hb
      have := hz b hb
      split_ifs at this ⊢ with hr
      · rw [this]; simp
      · rfl
    rw [this] at hbad
    nlinarith

/-- **Degree lemma.** If every vertex has at most an `ε` fraction of the edge mass on
non-neighbours of it, every vertex is adjacent to a `1 - 2ε` fraction of the other side. -/
theorem degree (ε : ℝ) (hε : ε < 1 / 2) (hε0 : 0 ≤ ε) (hA : ∀ a, 0 ≤ fA a) (hB : ∀ b, 0 ≤ fB b)
    (hZ : 0 < Z SA SB fA fB R)
    (hbadA : ∀ a ∈ SA, 0 < fA a →
      ∑ b ∈ SB, (if R a b then 0 else fB b * dB SA fA R b) ≤ ε * Z SA SB fA fB R)
    (hbadB : ∀ b ∈ SB, 0 < fB b →
      ∑ a ∈ SA, (if R a b then 0 else fA a * dA SB fB R a) ≤ ε * Z SA SB fA fB R) :
    (∀ a ∈ SA, 0 < fA a → (1 - 2 * ε) * (∑ b ∈ SB, fB b) ≤ dA SB fB R a) ∧
    (∀ b ∈ SB, 0 < fB b → (1 - 2 * ε) * (∑ a ∈ SA, fA a) ≤ dB SA fA R b) := by
  set FA := ∑ a ∈ SA, fA a
  set FB := ∑ b ∈ SB, fB b
  -- nonempty positive parts
  have hneA : (SA.filter (fun a => 0 < fA a)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : Z SA SB fA fB R = 0 := Finset.sum_eq_zero fun a ha => by
      have : fA a = 0 := le_antisymm (not_lt.1 (hne ha)) (hA a)
      rw [this, zero_mul]
    linarith
  have hneB : (SB.filter (fun b => 0 < fB b)).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
    have : Z SA SB fA fB R = 0 := by
      rw [Z_comm]; exact Finset.sum_eq_zero fun b hb => by
        have : fB b = 0 := le_antisymm (not_lt.1 (hne hb)) (hB b)
        rw [this, zero_mul]
    linarith
  obtain ⟨u, hu, humin⟩ := Finset.exists_min_image _ (fun a => dA SB fB R a * FA) hneA
  obtain ⟨v, hv, hvmin⟩ := Finset.exists_min_image _ (fun b => dB SA fA R b * FB) hneB
  rw [Finset.mem_filter] at hu hv
  have hupos := dA_pos ε (by linarith) hB hZ u (hbadA u hu.1 hu.2)
  have hZ' : 0 < Z SB SA fB fA (fun b a => R a b) := by
    have : Z SB SA fB fA (fun b a => R a b) = Z SA SB fA fB R := (Z_comm _ _ _ _ _).symm
    rw [this]; exact hZ
  have hvpos : 0 < dB SA fA R v := by
    have := dA_pos (SA := SB) (SB := SA) (fA := fB) (fB := fA) (R := fun b a => R a b) ε
      (by linarith) hA hZ' v (by
        have e : Z SB SA fB fA (fun b a => R a b) = Z SA SB fA fB R := (Z_comm _ _ _ _ _).symm
        rw [e]; exact hbadB v hv.1 hv.2)
    exact this
  have hFA : 0 < FA := lt_of_lt_of_le hu.2 (Finset.single_le_sum (fun a _ => hA a) hu.1)
  have hFB : 0 < FB := lt_of_lt_of_le hv.2 (Finset.single_le_sum (fun b _ => hB b) hv.1)
  rcases le_total (dA SB fB R u * FA) (dB SA fA R v * FB) with hle | hle
  · have hcore := core ε hε hε0 hA hB u hu.1 hu.2
      (fun b hb hbpos => hle.trans (hvmin b (Finset.mem_filter.2 ⟨hb, hbpos⟩))) hupos
      (hbadA u hu.1 hu.2)
    constructor
    · intro a ha hfa
      have := humin a (Finset.mem_filter.2 ⟨ha, hfa⟩)
      have : dA SB fB R u ≤ dA SB fB R a := le_of_mul_le_mul_right this hFA
      linarith
    · intro b hb hfb
      have h1 := hvmin b (Finset.mem_filter.2 ⟨hb, hfb⟩)
      have h2 : (1 - 2 * ε) * FB * FA ≤ dB SA fA R b * FB := by nlinarith
      have : (1 - 2 * ε) * FA * FB ≤ dB SA fA R b * FB := by linarith
      exact le_of_mul_le_mul_right this hFB
  · have hcore := core (SA := SB) (SB := SA) (fA := fB) (fB := fA) (R := fun b a => R a b) ε hε hε0
      hB hA v hv.1 hv.2
      (fun a ha hapos => hle.trans (humin a (Finset.mem_filter.2 ⟨ha, hapos⟩))) hvpos
      (by
        have e : Z SB SA fB fA (fun b a => R a b) = Z SA SB fA fB R := (Z_comm _ _ _ _ _).symm
        rw [e]; exact hbadB v hv.1 hv.2)
    change (1 - 2 * ε) * FA ≤ dB SA fA R v at hcore
    constructor
    · intro a ha hfa
      have h1 := humin a (Finset.mem_filter.2 ⟨ha, hfa⟩)
      have : (1 - 2 * ε) * FB * FA ≤ dA SB fB R a * FA := by nlinarith
      exact le_of_mul_le_mul_right this hFA
    · intro b hb hfb
      have := hvmin b (Finset.mem_filter.2 ⟨hb, hfb⟩)
      have : dB SA fA R v ≤ dB SA fA R b := le_of_mul_le_mul_right this hFB
      linarith


lemma Z_le (hA : ∀ a, 0 ≤ fA a) (hB : ∀ b, 0 ≤ fB b) :
    Z SA SB fA fB R ≤ (∑ a ∈ SA, fA a) * (∑ b ∈ SB, fB b) := by
  unfold Z; rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (dA_le hB a) (hA a)

lemma Z_ge (ε : ℝ) (hA : ∀ a, 0 ≤ fA a)
    (hdeg : ∀ a ∈ SA, 0 < fA a → (1 - 2 * ε) * (∑ b ∈ SB, fB b) ≤ dA SB fB R a) :
    (1 - 2 * ε) * ((∑ a ∈ SA, fA a) * (∑ b ∈ SB, fB b)) ≤ Z SA SB fA fB R := by
  unfold Z
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum; intro a ha
  rcases (hA a).lt_or_eq with h | h
  · have := hdeg a ha h; nlinarith
  · rw [← h]; simp

/-- **Distance to the product of the weights.** -/
theorem tv_bound (ε : ℝ) (hA : ∀ a, 0 ≤ fA a) (hB : ∀ b, 0 ≤ fB b) (hZ : 0 < Z SA SB fA fB R)
    (hdeg : ∀ a ∈ SA, 0 < fA a → (1 - 2 * ε) * (∑ b ∈ SB, fB b) ≤ dA SB fB R a) :
    ∑ a ∈ SA, ∑ b ∈ SB, |(if R a b then fA a * fB b / Z SA SB fA fB R else 0) -
      fA a * fB b / ((∑ a ∈ SA, fA a) * (∑ b ∈ SB, fB b))| ≤ 4 * ε := by
  set FA := ∑ a ∈ SA, fA a
  set FB := ∑ b ∈ SB, fB b
  set Zv := Z SA SB fA fB R
  have hZle : Zv ≤ FA * FB := Z_le hA hB
  have hFF : 0 < FA * FB := lt_of_lt_of_le hZ hZle
  have hZge := Z_ge ε hA hdeg
  have hpair : ∀ a ∈ SA, ∀ b ∈ SB, |(if R a b then fA a * fB b / Zv else 0) -
      fA a * fB b / (FA * FB)| =
      (if R a b then fA a * fB b * (1 / Zv - 1 / (FA * FB)) else 0) +
      (if R a b then 0 else fA a * fB b / (FA * FB)) := by
    intro a _ b _
    have hab : 0 ≤ fA a * fB b := mul_nonneg (hA a) (hB b)
    have h1 : 1 / (FA * FB) ≤ 1 / Zv := one_div_le_one_div_of_le hZ hZle
    split_ifs
    · rw [abs_of_nonneg]
      · ring
      · have : fA a * fB b / (FA * FB) ≤ fA a * fB b / Zv := div_le_div_of_nonneg_left hab hZ hZle
        linarith
    · rw [zero_sub, abs_neg, abs_of_nonneg (div_nonneg hab hFF.le)]; ring
  rw [Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hpair a ha b hb))]
  simp_rw [Finset.sum_add_distrib]
  have hR : ∑ a ∈ SA, ∑ b ∈ SB, (if R a b then fA a * fB b else 0) = Zv := by
    unfold Zv Z dA; apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
  have hall : ∑ a ∈ SA, ∑ b ∈ SB, fA a * fB b = FA * FB := by
    rw [Finset.sum_mul_sum]
  have hNR : ∑ a ∈ SA, ∑ b ∈ SB, (if R a b then 0 else fA a * fB b) = FA * FB - Zv := by
    rw [← hR, ← hall, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
  have e1 : ∀ c : ℝ, ∑ a ∈ SA, ∑ b ∈ SB, (if R a b then fA a * fB b * c else 0) = Zv * c := by
    intro c
    rw [← hR, Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
  have e2 : ∀ c : ℝ, ∑ a ∈ SA, ∑ b ∈ SB, (if R a b then 0 else fA a * fB b / c) =
      (FA * FB - Zv) / c := by
    intro c
    rw [← hNR, Finset.sum_div]; apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp
  rw [e1, e2]
  have hFF0 : FA * FB ≠ 0 := hFF.ne'
  have : Zv * (1 / Zv - 1 / (FA * FB)) + (FA * FB - Zv) / (FA * FB) = 2 * (1 - Zv / (FA * FB)) := by
    rw [mul_sub, mul_one_div_cancel hZ.ne', sub_div, div_self hFF0]; ring
  rw [this]
  have : (1 - 2 * ε) ≤ Zv / (FA * FB) := by rw [le_div_iff₀ hFF]; linarith
  linarith

/-- **Conditional bound.** Given Bob's vertex `b`, the conditional mass of an Alice-side set `S`
is at most its edge-mass divided by `(1 - 2ε)²`. -/
theorem cond_bound (ε : ℝ) (hε : ε < 1 / 2) (hA : ∀ a, 0 ≤ fA a) (hB : ∀ b, 0 ≤ fB b)
    (hZ : 0 < Z SA SB fA fB R)
    (hdegA : ∀ a ∈ SA, 0 < fA a → (1 - 2 * ε) * (∑ b ∈ SB, fB b) ≤ dA SB fB R a)
    (hdegB : ∀ b ∈ SB, 0 < fB b → (1 - 2 * ε) * (∑ a ∈ SA, fA a) ≤ dB SA fA R b)
    (b : β) (hb : b ∈ SB) (hfb : 0 < fB b) (S : α → Prop) :
    (∑ a ∈ SA, if R a b ∧ S a then fA a else 0) / dB SA fA R b ≤
      ((∑ a ∈ SA, if S a then fA a * dA SB fB R a else 0) / Z SA SB fA fB R) / (1 - 2 * ε) ^ 2 := by
  set FA := ∑ a ∈ SA, fA a
  set FB := ∑ b ∈ SB, fB b
  set Zv := Z SA SB fA fB R
  set FS := ∑ a ∈ SA, if S a then fA a else 0
  have h12 : 0 < 1 - 2 * ε := by linarith
  have hZle : Zv ≤ FA * FB := Z_le hA hB
  have hFF : 0 < FA * FB := lt_of_lt_of_le hZ hZle
  have hFB0 : 0 ≤ FB := Finset.sum_nonneg (fun b _ => hB b)
  have hFA0 : 0 ≤ FA := Finset.sum_nonneg (fun a _ => hA a)
  have hFB : 0 < FB := by
    rcases hFB0.lt_or_eq with h | h
    · exact h
    · exfalso; have h' : FB = 0 := h.symm; rw [h', mul_zero] at hFF; exact lt_irrefl _ hFF
  have hFA : 0 < FA := by
    rcases hFA0.lt_or_eq with h | h
    · exact h
    · exfalso; have h' : FA = 0 := h.symm; rw [h', zero_mul] at hFF; exact lt_irrefl _ hFF
  have hdb := hdegB b hb hfb
  have hdbpos : 0 < dB SA fA R b := lt_of_lt_of_le (by positivity) hdb
  have hnum : (∑ a ∈ SA, if R a b ∧ S a then fA a else 0) ≤ FS :=
    Finset.sum_le_sum fun a _ => by
      by_cases h1 : R a b <;> by_cases h2 : S a <;> simp [h1, h2, hA a]
  have hGS : (1 - 2 * ε) * FB * FS ≤ ∑ a ∈ SA, if S a then fA a * dA SB fB R a else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro a ha
    split_ifs
    · rcases (hA a).lt_or_eq with h | h
      · have := hdegA a ha h; nlinarith
      · rw [← h]; simp
    · simp
  rw [div_le_iff₀ hdbpos]
  have hGS' : FS ≤ (∑ a ∈ SA, if S a then fA a * dA SB fB R a else 0) / Zv * FA / (1 - 2 * ε) := by
    rw [le_div_iff₀ h12, div_mul_eq_mul_div, le_div_iff₀ hZ]
    have : FS * (1 - 2 * ε) * Zv ≤ FS * (1 - 2 * ε) * (FA * FB) :=
      mul_le_mul_of_nonneg_left hZle (mul_nonneg (Finset.sum_nonneg fun a _ => by
        split_ifs; exact hA a; exact le_rfl) h12.le)
    nlinarith
  calc (∑ a ∈ SA, if R a b ∧ S a then fA a else 0) ≤ FS := hnum
    _ ≤ (∑ a ∈ SA, if S a then fA a * dA SB fB R a else 0) / Zv * FA / (1 - 2 * ε) := hGS'
    _ = (∑ a ∈ SA, if S a then fA a * dA SB fB R a else 0) / Zv / (1 - 2 * ε) ^ 2 *
          ((1 - 2 * ε) * FA) := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left hdb
      apply div_nonneg (div_nonneg (Finset.sum_nonneg fun a _ => by
        split_ifs
        · exact mul_nonneg (hA a) (dA_nonneg hB a)
        · exact le_rfl) hZ.le) (by positivity)

end KAQROM.BM.Graph

-- ===== Heavy =====

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
variable (P : ClassicalProtocol X ℓ Msg)

/-- The event `Good(s, Pt)`: no common query of Alice and Bob at time `s` outside `Pt`. -/
def good (s : ℕ) (Pt : Transcript X ℓ) (ω : Ω P) : Prop :=
  goodT Pt (stAt P ω s).2.1 (stAt P ω s).2.2

noncomputable def SAf (s : ℕ) : Finset (P.RndA × Transcript X ℓ) := Finset.univ.image (fun ω => vA P ω s)
noncomputable def SBf (s : ℕ) : Finset (P.RndB × Transcript X ℓ) := Finset.univ.image (fun ω => vB P ω s)

noncomputable def gA (nA s : ℕ) (m : List Msg) (Pt : Transcript X ℓ)
    (a : P.RndA × Transcript X ℓ) : ℝ := if a.2.length ≤ nA then fA P s m Pt a else 0
noncomputable def gB (nB s : ℕ) (m : List Msg) (Pt : Transcript X ℓ)
    (b : P.RndB × Transcript X ℓ) : ℝ := if b.2.length ≤ nB then fB P s m Pt b else 0

lemma gA_nonneg (nA s m Pt a) : 0 ≤ gA P nA s m Pt a := by
  unfold gA; split_ifs; exact fA_nonneg P s m Pt a; exact le_rfl
lemma gB_nonneg (nB s m Pt b) : 0 ≤ gB P nB s m Pt b := by
  unfold gB; split_ifs; exact fB_nonneg P s m Pt b; exact le_rfl

/-- Query bounds on every realized time-`s` view (`s ≤ T`). -/
def QB (nA nB : ℕ) : Prop := ∀ (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB), 0 < P.pA rA →
  0 < P.pB rB → (P.exec H rA rB).2.1.length ≤ nA ∧ (P.exec H rA rB).2.2.length ≤ nB

variable {P}

lemma len_at (nA nB : ℕ) (hq : QB P nA nB) {s : ℕ} (hs : s ≤ T P) (H : Oracle X ℓ)
    (rA : P.RndA) (rB : P.RndB) (hA : 0 < P.pA rA) (hB : 0 < P.pB rB) :
    (execAt P H rA rB s).2.1.length ≤ nA ∧ (execAt P H rA rB s).2.2.length ≤ nB := by
  have hp := execAt_prefix P H rA rB hs
  rw [execAt_T] at hp
  have := hq H rA rB hA hB
  exact ⟨hp.2.1.length_le.trans this.1, hp.2.2.length_le.trans this.2⟩

lemma extCard_pos_iff (L : List (Transcript X ℓ)) :
    0 < extCard L ↔ ∃ H : Oracle X ℓ, ∀ τ ∈ L, τ.Le H := by
  unfold extCard; rw [Finset.card_pos]
  constructor
  · rintro ⟨H, hH⟩; exact ⟨H, (Finset.mem_filter.1 hH).2⟩
  · rintro ⟨H, hH⟩; exact ⟨H, Finset.mem_filter.2 ⟨Finset.mem_univ _, hH⟩⟩

/-- Positive weights on a good pair force the query bounds. -/
lemma fAfB_eq_gAgB (nA nB : ℕ) (hq : QB P nA nB) {s : ℕ} (hs : s ≤ T P) (m : List Msg)
    (Pt : Transcript X ℓ) (a : P.RndA × Transcript X ℓ) (b : P.RndB × Transcript X ℓ)
    (hg : goodT Pt a.2 b.2) :
    fA P s m Pt a * fB P s m Pt b = gA P nA s m Pt a * gB P nB s m Pt b := by
  by_cases hpos : 0 < fA P s m Pt a ∧ 0 < fB P s m Pt b
  · obtain ⟨ha, hb⟩ := hpos
    unfold fA at ha; unfold fB at hb
    have hpa : 0 < P.pA a.1 := by
      by_contra h; push Not at h
      have : P.pA a.1 = 0 := le_antisymm h (P.pA_nonneg _)
      rw [this] at ha; simp at ha
    have hpb : 0 < P.pB b.1 := by
      by_contra h; push Not at h
      have : P.pB b.1 = 0 := le_antisymm h (P.pB_nonneg _)
      rw [this] at hb; simp at hb
    have hva : validA P s m a := by by_contra h; rw [if_neg h] at ha; simp at ha
    have hvb : validB P s m b := by by_contra h; rw [if_neg h] at hb; simp at hb
    have hea : 0 < extCard [Pt, a.2] := by
      by_contra h; push Not at h; have : extCard [Pt, a.2] = 0 := by omega
      rw [this] at ha; simp at ha
    have heb : 0 < extCard [Pt, b.2] := by
      by_contra h; push Not at h; have : extCard [Pt, b.2] = 0 := by omega
      rw [this] at hb; simp at hb
    obtain ⟨H₁, hH₁⟩ := (extCard_pos_iff _).1 hea
    obtain ⟨H₂, hH₂⟩ := (extCard_pos_iff _).1 heb
    have hglue := glue hg ⟨hH₁ Pt (by simp), hH₁ a.2 (by simp)⟩ ⟨hH₂ Pt (by simp), hH₂ b.2 (by simp)⟩
    obtain ⟨G₁, rB₁, h1m, h1a⟩ := hva
    obtain ⟨G₂, rA₂, h2m, h2b⟩ := hvb
    have e := rect P (H := fun x => if x ∈ a.2.dom then H₁ x else H₂ x) (H₁ := G₁) (H₂ := G₂)
      (rA := a.1) (rA₂ := rA₂) (rB := b.1) (rB₁ := rB₁) (s := s) (m := m) (a := a.2)
      (a₂ := (execAt P G₂ rA₂ b.1 s).2.1) (b := b.2) (b₁ := (execAt P G₁ a.1 rB₁ s).2.2)
      (by rw [← h1m, ← h1a]) (by rw [← h2m, ← h2b]) hglue.2.1 hglue.2.2
    have hl := len_at nA nB hq hs (fun x => if x ∈ a.2.dom then H₁ x else H₂ x) a.1 b.1 hpa hpb
    rw [e] at hl
    unfold gA gB; rw [if_pos hl.1, if_pos hl.2]
  · unfold gA gB
    rcases not_and_or.1 hpos with h | h
    · have h0 : fA P s m Pt a = 0 := le_antisymm (not_lt.1 h) (fA_nonneg P s m Pt a)
      rw [h0]; split_ifs <;> simp [h0]
    · have h0 : fB P s m Pt b = 0 := le_antisymm (not_lt.1 h) (fB_nonneg P s m Pt b)
      rw [h0]; split_ifs <;> simp [h0]

/-- Fiber decomposition over a superset of the image. -/
lemma pr_fiber_sup {β : Type} (f : Ω P → β) (S : Finset β) (hS : ∀ ω, f ω ∈ S)
    (E : Ω P → Prop) : pr P E = ∑ v ∈ S, pr P (fun ω => E ω ∧ f ω = v) := by
  rw [pr_fiber f E]
  apply Finset.sum_subset
  · intro v hv; obtain ⟨ω, -, rfl⟩ := Finset.mem_image.1 hv; exact hS ω
  · intro v _ hv
    rw [← pr_false (P := P)]; apply pr_congr; intro ω
    simp only [iff_false, not_and]
    intro _ hω; exact hv (hω ▸ Finset.mem_image_of_mem f (Finset.mem_univ ω))

/-- **Graph form of conditional probabilities** at time `s`. -/
lemma pr_graph (nA nB : ℕ) (hq : QB P nA nB) {s : ℕ} (hs : s ≤ T P) (m : List Msg)
    (Pt : Transcript X ℓ) (E : P.RndA × Transcript X ℓ → Prop)
    (F : P.RndB × Transcript X ℓ → Prop) :
    pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ E (vA P ω s) ∧ F (vB P ω s)) *
      (extCard [Pt] : ℝ) = (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ *
      ∑ a ∈ SAf P s, ∑ b ∈ SBf P s, if goodT Pt a.2 b.2 ∧ E a ∧ F b then
        gA P nA s m Pt a * gB P nB s m Pt b else 0 := by
  rw [pr_fiber_sup (fun ω => (vA P ω s, vB P ω s)) (SAf P s ×ˢ SBf P s)
    (fun ω => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω),
      Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩), Finset.sum_mul, Finset.sum_product,
    Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b _
  by_cases hc : goodT Pt a.2 b.2 ∧ E a ∧ F b
  · rw [if_pos hc]
    have : pr P (fun ω => (ctx P s m Pt ω ∧ good P s Pt ω ∧ E (vA P ω s) ∧ F (vB P ω s)) ∧
        (vA P ω s, vB P ω s) = (a, b)) =
        pr P (fun ω => ctx P s m Pt ω ∧ vA P ω s = a ∧ vB P ω s = b) := by
      apply pr_congr; intro ω
      constructor
      · rintro ⟨⟨h1, -, -, -⟩, h⟩; exact ⟨h1, (Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, ?_, h2 ▸ hc.2.1, h3 ▸ hc.2.2⟩, by rw [h2, h3]⟩
        unfold good; have e2 := congrArg Prod.snd h2; have e3 := congrArg Prod.snd h3
        simp only [vA, vB] at e2 e3; rw [e2, e3]; exact hc.1
    rw [this, pr_view_pair P s m Pt a b hc.1, mul_assoc, fAfB_eq_gAgB nA nB hq hs m Pt a b hc.1]
  · rw [if_neg hc, mul_zero]
    have : pr P (fun ω => (ctx P s m Pt ω ∧ good P s Pt ω ∧ E (vA P ω s) ∧ F (vB P ω s)) ∧
        (vA P ω s, vB P ω s) = (a, b)) = 0 := by
      rw [← pr_false (P := P)]; apply pr_congr; intro ω
      simp only [iff_false, not_and]
      rintro ⟨_, hg, hE, hF⟩ h
      apply hc
      have e2 : vA P ω s = a := (Prod.ext_iff.1 h).1
      have e3 : vB P ω s = b := (Prod.ext_iff.1 h).2
      refine ⟨?_, e2 ▸ hE, e3 ▸ hF⟩
      have e2' := congrArg Prod.snd e2; have e3' := congrArg Prod.snd e3
      simp only [vA, vB] at e2' e3'; unfold good at hg; rw [e2', e3'] at hg; exact hg
    rw [this, zero_mul]

end KAQROM.BM

-- ===== Char =====

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
variable {P : ClassicalProtocol X ℓ Msg}

section sums
variable {α β : Type} (SA : Finset α) (SB : Finset β) (gA : α → ℝ) (gB : β → ℝ)
  (R : α → β → Prop)

lemma sum_G1 (E : α → Prop) (F : β → Prop) (hF : ∀ b, F b) :
    (∑ a ∈ SA, ∑ b ∈ SB, if R a b ∧ E a ∧ F b then gA a * gB b else 0) =
      ∑ a ∈ SA, if E a then gA a * Graph.dA SB gB R a else 0 := by
  apply Finset.sum_congr rfl; intro a _
  unfold Graph.dA
  split_ifs with hE
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
    have := hF b; split_ifs <;> simp_all
  · apply Finset.sum_eq_zero; intro b _; rw [if_neg]; tauto

lemma sum_G2 (E : α → Prop) (F : β → Prop) (hE : ∀ a, E a) :
    (∑ a ∈ SA, ∑ b ∈ SB, if R a b ∧ E a ∧ F b then gA a * gB b else 0) =
      ∑ b ∈ SB, if F b then gB b * Graph.dB SA gA R b else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  unfold Graph.dB
  split_ifs with hF
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
    have := hE a; split_ifs <;> simp_all; ring
  · apply Finset.sum_eq_zero; intro a _; rw [if_neg]; tauto

lemma sum_G3 (E : α → Prop) (F : β → Prop) (b₀ : β) (hb₀ : b₀ ∈ SB) (hF : ∀ b, F b ↔ b = b₀) :
    (∑ a ∈ SA, ∑ b ∈ SB, if R a b ∧ E a ∧ F b then gA a * gB b else 0) =
      gB b₀ * ∑ a ∈ SA, if R a b₀ ∧ E a then gA a else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single b₀]
  · have := (hF b₀).2 rfl; split_ifs <;> simp_all; ring
  · intro b _ hb; rw [if_neg]; intro h; exact hb ((hF b).1 h.2.2)
  · intro h; exact absurd hb₀ h

lemma sum_G3A (E : α → Prop) (F : β → Prop) (a₀ : α) (ha₀ : a₀ ∈ SA) (hE : ∀ a, E a ↔ a = a₀) :
    (∑ a ∈ SA, ∑ b ∈ SB, if R a b ∧ E a ∧ F b then gA a * gB b else 0) =
      gA a₀ * ∑ b ∈ SB, if R a₀ b ∧ F b then gB b else 0 := by
  rw [Finset.sum_eq_single a₀, Finset.mul_sum]
  · have := (hE a₀).2 rfl
    apply Finset.sum_congr rfl; intro b _; split_ifs <;> simp_all
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; rw [if_neg]; intro h
    exact ha ((hE a).1 h.2.1)
  · intro h; exact absurd ha₀ h

lemma sum_G4 (E : α → Prop) (F : β → Prop) (a₀ : α) (ha₀ : a₀ ∈ SA) (b₀ : β) (hb₀ : b₀ ∈ SB)
    (hE : ∀ a, E a ↔ a = a₀) (hF : ∀ b, F b ↔ b = b₀) :
    (∑ a ∈ SA, ∑ b ∈ SB, if R a b ∧ E a ∧ F b then gA a * gB b else 0) =
      if R a₀ b₀ then gA a₀ * gB b₀ else 0 := by
  rw [Finset.sum_eq_single a₀, Finset.sum_eq_single b₀]
  · have := (hE a₀).2 rfl; have := (hF b₀).2 rfl; split_ifs <;> simp_all
  · intro b _ hb; rw [if_neg]; intro h; exact hb ((hF b).1 h.2.2)
  · intro h; exact absurd hb₀ h
  · intro a _ ha; apply Finset.sum_eq_zero; intro b _; rw [if_neg]; intro h
    exact ha ((hE a).1 h.2.1)
  · intro h; exact absurd ha₀ h

end sums

lemma dom_card_le (τ : Transcript X ℓ) : τ.dom.card ≤ τ.length := by
  unfold Transcript.dom
  exact (List.toFinset_card_le _).trans (by simp)

/-- **Graph characterization at an Eve view with no heavy queries.** -/
theorem char (nA nB : ℕ) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hq : QB P nA nB) {s : ℕ}
    (hs : s ≤ T P) (m : List Msg) (Pt : Transcript X ℓ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hpos : 0 < pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω))
    (hlA : ∀ q, q ∉ Pt.dom → pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧
      q ∈ (stAt P ω s).2.1.dom) < ε / nB * pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω))
    (hlB : ∀ q, q ∉ Pt.dom → pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧
      q ∈ (stAt P ω s).2.2.dom) < ε / nA * pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω)) :
    -- conditional lightness given Bob's view
    (∀ (b : P.RndB × Transcript X ℓ) (q : X), q ∉ Pt.dom →
      pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vB P ω s = b ∧ q ∈ (stAt P ω s).2.1.dom) ≤
        pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vB P ω s = b) *
          ((ε / nB) / (1 - 2 * ε) ^ 2)) ∧
    -- conditional lightness given Alice's view
    (∀ (a : P.RndA × Transcript X ℓ) (q : X), q ∉ Pt.dom →
      pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a ∧ q ∈ (stAt P ω s).2.2.dom) ≤
        pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a) *
          ((ε / nA) / (1 - 2 * ε) ^ 2)) ∧
    -- closeness to a product distribution
    (∃ (uA : P.RndA × Transcript X ℓ → ℝ) (uB : P.RndB × Transcript X ℓ → ℝ),
      (∀ a, 0 ≤ uA a) ∧ (∀ b, 0 ≤ uB b) ∧ (∑ a ∈ SAf P s, uA a = 1) ∧ (∑ b ∈ SBf P s, uB b = 1) ∧
      ∑ a ∈ SAf P s, ∑ b ∈ SBf P s,
        |pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a ∧ vB P ω s = b) /
          pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω) - uA a * uB b| ≤ 4 * ε) := by
  set c : ℝ := (Fintype.card (Oracle X ℓ) : ℝ)⁻¹ with hc
  have hc0 : 0 < c := by
    rw [hc]; apply inv_pos.2; exact_mod_cast Fintype.card_pos
  set ext : ℝ := (extCard [Pt] : ℝ) with hext
  set SA := SAf P s
  set SB := SBf P s
  set fa := gA P nA s m Pt
  set fb := gB P nB s m Pt
  set R : P.RndA × Transcript X ℓ → P.RndB × Transcript X ℓ → Prop := fun a b => goodT Pt a.2 b.2
  have hfa : ∀ a, 0 ≤ fa a := gA_nonneg P nA s m Pt
  have hfb : ∀ b, 0 ≤ fb b := gB_nonneg P nB s m Pt
  have hgr : ∀ (E : P.RndA × Transcript X ℓ → Prop) (F : P.RndB × Transcript X ℓ → Prop),
      pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ E (vA P ω s) ∧ F (vB P ω s)) * ext =
        c * ∑ a ∈ SA, ∑ b ∈ SB, if R a b ∧ E a ∧ F b then fa a * fb b else 0 :=
    fun E F => pr_graph (P := P) nA nB hq hs m Pt E F
  -- context probability
  have hT1 : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω) * ext = c * Graph.Z SA SB fa fb R := by
    have := hgr (fun _ => True) (fun _ => True)
    rw [sum_G1 SA SB fa fb R (fun _ => True) (fun _ => True) (fun _ => trivial)] at this
    have l : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ True ∧ True) =
        pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω) := pr_congr fun ω => by simp
    rw [l] at this; rw [this]
    simp [Graph.Z]
  have hext : 0 < ext := by
    rcases (show (0:ℝ) ≤ ext by positivity).lt_or_eq with h | h
    · exact h
    · exfalso
      have : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω) = 0 := by
        rw [← pr_false (P := P)]; apply pr_congr; intro ω
        simp only [iff_false, not_and]; intro hctx _
        have : 0 < extCard [Pt] := (extCard_pos_iff _).2 ⟨ω.1, by simpa using hctx.2⟩
        have : (0:ℝ) < ext := by rw [hext]; exact_mod_cast this
        linarith
      linarith
  have hZ : 0 < Graph.Z SA SB fa fb R := by
    have := mul_pos hpos hext; rw [hT1] at this; exact pos_of_mul_pos_right this hc0.le
  -- light queries in graph form
  have hlB' : ∀ q, q ∉ Pt.dom →
      (∑ b ∈ SB, if q ∈ b.2.dom then fb b * Graph.dB SA fa R b else 0) <
        ε / nA * Graph.Z SA SB fa fb R := by
    intro q hq'
    have h1 := hgr (fun _ => True) (fun b => q ∈ b.2.dom)
    rw [sum_G2 SA SB fa fb R (fun _ => True) (fun b => q ∈ b.2.dom) (fun _ => trivial)] at h1
    have l : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ True ∧ q ∈ (vB P ω s).2.dom) =
        pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ q ∈ (stAt P ω s).2.2.dom) := by
      apply pr_congr; intro ω; simp [vB]
    rw [l] at h1
    have h1' : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ q ∈ (stAt P ω s).2.2.dom) * ext =
        c * (∑ b ∈ SB, if q ∈ b.2.dom then fb b * Graph.dB SA fa R b else 0) := by
      rw [h1]; congr 1; apply Finset.sum_congr rfl; intro b _; split_ifs <;> rfl
    have : c * (∑ b ∈ SB, if q ∈ b.2.dom then fb b * Graph.dB SA fa R b else 0) <
        c * (ε / nA * Graph.Z SA SB fa fb R) := by
      calc _ = _ := h1'.symm
        _ < (ε / nA * pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω)) * ext :=
          mul_lt_mul_of_pos_right (hlB q hq') hext
        _ = _ := by rw [mul_assoc, hT1]; ring
    exact lt_of_mul_lt_mul_left this hc0.le
  have hlA' : ∀ q, q ∉ Pt.dom →
      (∑ a ∈ SA, if q ∈ a.2.dom then fa a * Graph.dA SB fb R a else 0) <
        ε / nB * Graph.Z SA SB fa fb R := by
    intro q hq'
    have h1 := hgr (fun a => q ∈ a.2.dom) (fun _ => True)
    rw [sum_G1 SA SB fa fb R (fun a => q ∈ a.2.dom) (fun _ => True) (fun _ => trivial)] at h1
    have l : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ q ∈ (vA P ω s).2.dom ∧ True) =
        pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ q ∈ (stAt P ω s).2.1.dom) := by
      apply pr_congr; intro ω; simp [vA]
    rw [l] at h1
    have h1' : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ q ∈ (stAt P ω s).2.1.dom) * ext =
        c * (∑ a ∈ SA, if q ∈ a.2.dom then fa a * Graph.dA SB fb R a else 0) := by
      rw [h1]; congr 1; apply Finset.sum_congr rfl; intro a _; split_ifs <;> rfl
    have : c * (∑ a ∈ SA, if q ∈ a.2.dom then fa a * Graph.dA SB fb R a else 0) <
        c * (ε / nB * Graph.Z SA SB fa fb R) := by
      calc _ = _ := h1'.symm
        _ < (ε / nB * pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω)) * ext :=
          mul_lt_mul_of_pos_right (hlA q hq') hext
        _ = _ := by rw [mul_assoc, hT1]; ring
    exact lt_of_mul_lt_mul_left this hc0.le
  have hdB0 : ∀ b, 0 ≤ Graph.dB SA fa R b := fun b =>
    Finset.sum_nonneg fun a _ => by split_ifs; exact hfa a; exact le_rfl
  -- degree hypotheses
  have hbadA : ∀ a ∈ SA, 0 < fa a →
      ∑ b ∈ SB, (if R a b then 0 else fb b * Graph.dB SA fa R b) ≤ ε * Graph.Z SA SB fa fb R := by
    intro a _ hpa
    have hlen : a.2.length ≤ nA := by
      by_contra h; have : fa a = 0 := by simp only [fa, gA, if_neg h]
      linarith
    set Q := a.2.dom.filter (fun q => q ∉ Pt.dom)
    have hQ : (Q.card : ℝ) ≤ nA := by
      have : Q.card ≤ nA := (Finset.card_filter_le _ _).trans ((dom_card_le a.2).trans hlen)
      exact_mod_cast this
    calc ∑ b ∈ SB, (if R a b then 0 else fb b * Graph.dB SA fa R b)
        ≤ ∑ q ∈ Q, ∑ b ∈ SB, (if q ∈ b.2.dom then fb b * Graph.dB SA fa R b else 0) := by
          rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro b _
          have hw : 0 ≤ fb b * Graph.dB SA fa R b := mul_nonneg (hfb b) (hdB0 b)
          split_ifs with hR
          · exact Finset.sum_nonneg fun q _ => by split_ifs; exact hw; exact le_rfl
          · simp only [R, goodT, not_forall] at hR
            obtain ⟨x, hxa, hxb, hxP⟩ := hR
            have hxQ : x ∈ Q := Finset.mem_filter.2 ⟨hxa, hxP⟩
            calc fb b * Graph.dB SA fa R b = if x ∈ b.2.dom then fb b * Graph.dB SA fa R b else 0 := by
                  rw [if_pos hxb]
              _ ≤ _ := Finset.single_le_sum (f := fun q => if q ∈ b.2.dom then
                    fb b * Graph.dB SA fa R b else 0)
                    (fun q _ => by split_ifs; exact hw; exact le_rfl) hxQ
      _ ≤ ∑ q ∈ Q, ε / nA * Graph.Z SA SB fa fb R :=
          Finset.sum_le_sum fun q hq => (hlB' q (Finset.mem_filter.1 hq).2).le
      _ = Q.card * (ε / nA * Graph.Z SA SB fa fb R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ nA * (ε / nA * Graph.Z SA SB fa fb R) := by
          apply mul_le_mul_of_nonneg_right hQ; positivity
      _ = ε * Graph.Z SA SB fa fb R := by
          have : (nA : ℝ) ≠ 0 := by have : (1:ℝ) ≤ nA := by exact_mod_cast hnA
                                    linarith
          field_simp
  have hbadB : ∀ b ∈ SB, 0 < fb b →
      ∑ a ∈ SA, (if R a b then 0 else fa a * Graph.dA SB fb R a) ≤ ε * Graph.Z SA SB fa fb R := by
    intro b _ hpb
    have hlen : b.2.length ≤ nB := by
      by_contra h; have : fb b = 0 := by simp only [fb, gB, if_neg h]
      linarith
    set Q := b.2.dom.filter (fun q => q ∉ Pt.dom)
    have hQ : (Q.card : ℝ) ≤ nB := by
      have : Q.card ≤ nB := (Finset.card_filter_le _ _).trans ((dom_card_le b.2).trans hlen)
      exact_mod_cast this
    calc ∑ a ∈ SA, (if R a b then 0 else fa a * Graph.dA SB fb R a)
        ≤ ∑ q ∈ Q, ∑ a ∈ SA, (if q ∈ a.2.dom then fa a * Graph.dA SB fb R a else 0) := by
          rw [Finset.sum_comm]; apply Finset.sum_le_sum; intro a _
          have hw : 0 ≤ fa a * Graph.dA SB fb R a := mul_nonneg (hfa a) (Graph.dA_nonneg hfb a)
          split_ifs with hR
          · exact Finset.sum_nonneg fun q _ => by split_ifs; exact hw; exact le_rfl
          · simp only [R, goodT, not_forall] at hR
            obtain ⟨x, hxa, hxb, hxP⟩ := hR
            have hxQ : x ∈ Q := Finset.mem_filter.2 ⟨hxb, hxP⟩
            calc fa a * Graph.dA SB fb R a = if x ∈ a.2.dom then fa a * Graph.dA SB fb R a else 0 := by
                  rw [if_pos hxa]
              _ ≤ _ := Finset.single_le_sum (f := fun q => if q ∈ a.2.dom then
                    fa a * Graph.dA SB fb R a else 0)
                    (fun q _ => by split_ifs; exact hw; exact le_rfl) hxQ
      _ ≤ ∑ q ∈ Q, ε / nB * Graph.Z SA SB fa fb R :=
          Finset.sum_le_sum fun q hq => (hlA' q (Finset.mem_filter.1 hq).2).le
      _ = Q.card * (ε / nB * Graph.Z SA SB fa fb R) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ nB * (ε / nB * Graph.Z SA SB fa fb R) := by
          apply mul_le_mul_of_nonneg_right hQ; positivity
      _ = ε * Graph.Z SA SB fa fb R := by
          have : (nB : ℝ) ≠ 0 := by have : (1:ℝ) ≤ nB := by exact_mod_cast hnB
                                    linarith
          field_simp
  obtain ⟨hdegA, hdegB⟩ := Graph.degree ε hε hε0.le hfa hfb hZ hbadA hbadB
  set FA := ∑ a ∈ SA, fa a with hFA
  set FB := ∑ b ∈ SB, fb b with hFB
  have hFF : 0 < FA * FB := lt_of_lt_of_le hZ (Graph.Z_le hfa hfb)
  have hFA0 : 0 ≤ FA := Finset.sum_nonneg fun a _ => hfa a
  have hFB0 : 0 ≤ FB := Finset.sum_nonneg fun b _ => hfb b
  have hFApos : 0 < FA := by
    rcases hFA0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hFF; exact absurd hFF (lt_irrefl 0)
  have hFBpos : 0 < FB := by
    rcases hFB0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hFF; exact absurd hFF (lt_irrefl 0)
  have h12 : 0 < 1 - 2 * ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- (1)
    intro b q hq'
    set K := (ε / nB) / (1 - 2 * ε) ^ 2 with hKdef
    have hK : 0 ≤ K := by positivity
    by_cases hb : b ∈ SB
    · have e1 := hgr (fun a => q ∈ a.2.dom) (fun b' => b' = b)
      rw [sum_G3 SA SB fa fb R (fun a => q ∈ a.2.dom) (fun b' => b' = b) b hb
        (fun _ => Iff.rfl)] at e1
      have e2 := hgr (fun _ => True) (fun b' => b' = b)
      rw [sum_G3 SA SB fa fb R (fun _ => True) (fun b' => b' = b) b hb (fun _ => Iff.rfl)] at e2
      have l1 : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ q ∈ (vA P ω s).2.dom ∧
          vB P ω s = b) = pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vB P ω s = b ∧
          q ∈ (stAt P ω s).2.1.dom) := by
        apply pr_congr; intro ω; simp only [vA]; tauto
      have l2 : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ True ∧ vB P ω s = b) =
          pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vB P ω s = b) := by
        apply pr_congr; intro ω; simp
      rw [l1] at e1; rw [l2] at e2
      have e2' : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vB P ω s = b) * ext =
          c * (fb b * Graph.dB SA fa R b) := by
        rw [e2]; congr 2; unfold Graph.dB; apply Finset.sum_congr rfl; intro a _
        by_cases h : R a b <;> simp [h]
      refine le_of_mul_le_mul_right ?_ hext
      rw [e1, mul_comm _ K, mul_assoc K, e2']
      rcases (hfb b).lt_or_eq with hpb | hpb
      · have hd := hdegB b hb hpb
        have hdpos : 0 < Graph.dB SA fa R b := lt_of_lt_of_le (mul_pos h12 hFApos) hd
        have cb := Graph.cond_bound ε hε hfa hfb hZ hdegA hdegB b hb hpb
          (fun a => q ∈ a.2.dom)
        have h := (div_le_iff₀ hdpos).1 (cb.trans (show _ ≤ K by
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hZ]
          refine Eq.trans_le ?_ (hlA' q hq').le
          apply Finset.sum_congr rfl; intro a _; split_ifs <;> rfl))
        calc _ ≤ c * (fb b * (K * Graph.dB SA fa R b)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (hfb b)) hc0.le
          _ = _ := by ring
      · rw [← hpb]; simp
    · have : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vB P ω s = b ∧
          q ∈ (stAt P ω s).2.1.dom) = 0 := by
        rw [← pr_false (P := P)]; apply pr_congr; intro ω
        simp only [iff_false, not_and]; intro _ _ h
        exact absurd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ ω)) hb
      rw [this]; exact mul_nonneg (pr_nonneg _) hK
  · -- (2)
    intro a q hq'
    set K := (ε / nA) / (1 - 2 * ε) ^ 2 with hKdef
    have hK : 0 ≤ K := by positivity
    by_cases ha : a ∈ SA
    · have e1 := hgr (fun a' => a' = a) (fun b => q ∈ b.2.dom)
      have e2 := hgr (fun a' => a' = a) (fun _ => True)
      rw [sum_G3A SA SB fa fb R (fun a' => a' = a) (fun b => q ∈ b.2.dom) a ha
        (fun _ => Iff.rfl)] at e1
      rw [sum_G3A SA SB fa fb R (fun a' => a' = a) (fun _ => True) a ha (fun _ => Iff.rfl)] at e2
      have l1 : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a ∧
          q ∈ (vB P ω s).2.dom) = pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a ∧
          q ∈ (stAt P ω s).2.2.dom) := by
        apply pr_congr; intro ω; simp only [vB]
      have l2 : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a ∧ True) =
          pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a) := by
        apply pr_congr; intro ω; simp
      rw [l1] at e1; rw [l2] at e2
      have e2' : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a) * ext =
          c * (fa a * Graph.dA SB fb R a) := by
        rw [e2]; congr 2; unfold Graph.dA; apply Finset.sum_congr rfl; intro b _
        by_cases h : R a b <;> simp [h]
      refine le_of_mul_le_mul_right ?_ hext
      rw [e1, mul_comm _ K, mul_assoc K, e2']
      set R' : P.RndB × Transcript X ℓ → P.RndA × Transcript X ℓ → Prop := fun b a => R a b
      have hZs : Graph.Z SB SA fb fa R' = Graph.Z SA SB fa fb R := by
        rw [Graph.Z_comm]; rfl
      rcases (hfa a).lt_or_eq with hpa | hpa
      · have hd := hdegA a ha hpa
        have hdpos : 0 < Graph.dA SB fb R a := lt_of_lt_of_le (mul_pos h12 hFBpos) hd
        have hZ' : 0 < Graph.Z SB SA fb fa R' := by rw [hZs]; exact hZ
        have cb := Graph.cond_bound (SA := SB) (SB := SA) (fA := fb) (fB := fa) (R := R')
          ε hε hfb hfa hZ' (fun b hb hpb => hdegB b hb hpb) (fun a ha hpa => hdegA a ha hpa)
          a ha hpa (fun b => q ∈ b.2.dom)
        rw [hZs] at cb
        have h := (div_le_iff₀ hdpos).1 (cb.trans (show _ ≤ K by
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [div_le_iff₀ hZ]
          refine Eq.trans_le ?_ (hlB' q hq').le
          apply Finset.sum_congr rfl; intro b _; split_ifs <;> rfl))
        calc _ ≤ c * (fa a * (K * Graph.dA SB fb R a)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (hfa a)) hc0.le
          _ = _ := by ring
      · rw [← hpa]; simp
    · have : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a ∧
          q ∈ (stAt P ω s).2.2.dom) = 0 := by
        rw [← pr_false (P := P)]; apply pr_congr; intro ω
        simp only [iff_false, not_and]; intro _ _ h
        exact absurd (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ ω)) ha
      rw [this]; exact mul_nonneg (pr_nonneg _) hK
  · -- (3)
    refine ⟨fun a => fa a / FA, fun b => fb b / FB, fun a => div_nonneg (hfa a) hFA0,
      fun b => div_nonneg (hfb b) hFB0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_div]; exact div_self hFApos.ne'
    · rw [← Finset.sum_div]; exact div_self hFBpos.ne'
    · have hp0 : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω) =
          c * Graph.Z SA SB fa fb R / ext := by
        rw [eq_div_iff hext.ne']; exact hT1
      refine le_trans (le_of_eq ?_) (Graph.tv_bound ε hfa hfb hZ hdegA)
      apply Finset.sum_congr rfl; intro a ha
      apply Finset.sum_congr rfl; intro b hb
      have e := hgr (fun a' => a' = a) (fun b' => b' = b)
      rw [sum_G4 SA SB fa fb R (fun a' => a' = a) (fun b' => b' = b) a ha b hb
        (fun _ => Iff.rfl) (fun _ => Iff.rfl)] at e
      have l : pr P (fun ω => ctx P s m Pt ω ∧ good P s Pt ω ∧ vA P ω s = a ∧ vB P ω s = b) =
          c * (if R a b then fa a * fb b else 0) / ext := by
        rw [eq_div_iff hext.ne']; exact e
      rw [l, hp0]
      have hc' : c ≠ 0 := hc0.ne'
      have he' : ext ≠ 0 := hext.ne'
      have hZ' : Graph.Z SA SB fa fb R ≠ 0 := hZ.ne'
      congr 2
      · split_ifs
        · field_simp
        · simp
      · rw [div_mul_div_comm]

end KAQROM.BM

-- ===== Machine =====

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}

/-- The learner's control flag. -/
inductive Flag | run | halt | done
  deriving DecidableEq

/-- The learner's state: current micro-step, learned pairs, flag. -/
structure St (X : Type) (ℓ : ℕ) where
  s : ℕ
  Pt : Transcript X ℓ
  f : Flag

variable (P : ClassicalProtocol X ℓ Msg) (nA nB : ℕ) (ε : ℝ)

/-- The public prefix at micro-step `s` of a complete transcript. -/
def pre (m : List Msg) (s : ℕ) : List Msg := m.take (msgCount P.D s)

def heavyA (s : ℕ) (m' : List Msg) (Pt : Transcript X ℓ) (q : X) : Prop :=
  ε / nB * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω) ≤
    pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ q ∈ (stAt P ω s).2.1.dom)

def heavyB (s : ℕ) (m' : List Msg) (Pt : Transcript X ℓ) (q : X) : Prop :=
  ε / nA * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω) ≤
    pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ q ∈ (stAt P ω s).2.2.dom)

def heavy (s : ℕ) (m' : List Msg) (Pt : Transcript X ℓ) (q : X) : Prop :=
  q ∉ Pt.dom ∧ (heavyA P nB ε s m' Pt q ∨ heavyB P nA ε s m' Pt q)

/-- Red state: the good event has conditional probability at most `1/2`. -/
def red (s : ℕ) (m' : List Msg) (Pt : Transcript X ℓ) : Prop :=
  pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω) ≤ 1 / 2 * pr P (fun ω => ctx P s m' Pt ω)

noncomputable def hq (s : ℕ) (m' : List Msg) (Pt : Transcript X ℓ) : Option X :=
  if h : ∃ q, heavy P nA nB ε s m' Pt q then some h.choose else none

/-- One step of the learner. -/
noncomputable def mstep (m : List Msg) (H : Oracle X ℓ) (σ : St X ℓ) : St X ℓ :=
  if σ.f = Flag.run then
    if red P σ.s (pre P m σ.s) σ.Pt then ⟨σ.s, σ.Pt, Flag.halt⟩
    else match hq P nA nB ε σ.s (pre P m σ.s) σ.Pt with
      | some q => ⟨σ.s, σ.Pt ++ [(q, H q)], Flag.run⟩
      | none => if σ.s < T P then ⟨σ.s + 1, σ.Pt, Flag.run⟩ else ⟨σ.s, σ.Pt, Flag.done⟩
  else σ

/-- The query made at state `σ` (independent of the oracle). -/
noncomputable def mq (m : List Msg) (σ : St X ℓ) : Option X :=
  if σ.f = Flag.run ∧ ¬ red P σ.s (pre P m σ.s) σ.Pt then hq P nA nB ε σ.s (pre P m σ.s) σ.Pt
  else none

noncomputable def mrun (m : List Msg) (H : Oracle X ℓ) : ℕ → St X ℓ
  | 0 => ⟨0, [], Flag.run⟩
  | i + 1 => mstep P nA nB ε m H (mrun m H i)

/-- The step budget. -/
def NN : ℕ := T P + Fintype.card X + 1

variable {P nA nB ε}

lemma hq_spec {s : ℕ} {m' : List Msg} {Pt : Transcript X ℓ} {q : X}
    (h : hq P nA nB ε s m' Pt = some q) : heavy P nA nB ε s m' Pt q := by
  unfold hq at h; split_ifs at h with h'
  cases h; exact h'.choose_spec

lemma hq_none {s : ℕ} {m' : List Msg} {Pt : Transcript X ℓ}
    (h : hq P nA nB ε s m' Pt = none) (q : X) : ¬ heavy P nA nB ε s m' Pt q := by
  unfold hq at h; split_ifs at h with h'
  intro hq'; exact h' ⟨q, hq'⟩

section step
variable (m : List Msg) (H : Oracle X ℓ) (σ : St X ℓ)

lemma mstep_Pt : (mstep P nA nB ε m H σ).Pt =
    σ.Pt ++ ((mq P nA nB ε m σ).map (fun q => (q, H q))).toList := by
  unfold mstep mq
  by_cases hf : σ.f = Flag.run
  · by_cases hr : red P σ.s (pre P m σ.s) σ.Pt
    · simp [hf, hr]
    · simp only [hf, hr, if_true, if_false, not_false_eq_true, and_self]
      cases h : hq P nA nB ε σ.s (pre P m σ.s) σ.Pt with
      | some q => simp
      | none => simp only [Option.map_none, Option.toList_none, List.append_nil]; split_ifs <;> rfl
  · simp [hf]

lemma mstep_s : (mstep P nA nB ε m H σ).s = σ.s ∨
    ((mstep P nA nB ε m H σ).s = σ.s + 1 ∧ σ.s < T P ∧ σ.f = Flag.run ∧
      mq P nA nB ε m σ = none ∧ (mstep P nA nB ε m H σ).f = Flag.run ∧
      ¬ red P σ.s (pre P m σ.s) σ.Pt ∧ hq P nA nB ε σ.s (pre P m σ.s) σ.Pt = none) := by
  by_cases hf : σ.f = Flag.run
  · by_cases hr : red P σ.s (pre P m σ.s) σ.Pt
    · left; unfold mstep; simp [hf, hr]
    · cases h : hq P nA nB ε σ.s (pre P m σ.s) σ.Pt with
      | some q => left; unfold mstep; simp [hf, hr, h]
      | none =>
        by_cases hT : σ.s < T P
        · have e : mstep P nA nB ε m H σ = ⟨σ.s + 1, σ.Pt, Flag.run⟩ := by
            unfold mstep; simp [hf, hr, h, hT]
          have e2 : mq P nA nB ε m σ = none := by unfold mq; simp [hf, hr, h]
          right; rw [e]; exact ⟨rfl, hT, hf, e2, rfl, hr, rfl⟩
        · left; unfold mstep; simp [hf, hr, h, hT]
  · left; unfold mstep; simp [hf]

lemma mstep_cases (h : (mstep P nA nB ε m H σ).f = Flag.run) :
    σ.f = Flag.run ∧ ((∃ q, mq P nA nB ε m σ = some q) ∨
      ((mstep P nA nB ε m H σ).s = σ.s + 1 ∧ mq P nA nB ε m σ = none ∧
        (mstep P nA nB ε m H σ).Pt = σ.Pt)) := by
  by_cases hf : σ.f = Flag.run
  · refine ⟨hf, ?_⟩
    by_cases hr : red P σ.s (pre P m σ.s) σ.Pt
    · exfalso; unfold mstep at h; simp [hf, hr] at h
    · cases hh : hq P nA nB ε σ.s (pre P m σ.s) σ.Pt with
      | some q => left; exact ⟨q, by unfold mq; simp [hf, hr, hh]⟩
      | none =>
        right
        by_cases hT : σ.s < T P
        · unfold mstep mq; simp [hf, hr, hh, hT]
        · exfalso; unfold mstep at h; simp [hf, hr, hh, hT] at h
  · exfalso; unfold mstep at h; simp [hf] at h

lemma mstep_stuck (hf : σ.f ≠ Flag.run) : mstep P nA nB ε m H σ = σ := by
  unfold mstep; simp [hf]

lemma mq_stuck (hf : σ.f ≠ Flag.run) : mq P nA nB ε m σ = none := by
  unfold mq; simp [hf]

lemma mq_some {q : X} (h : mq P nA nB ε m σ = some q) :
    σ.f = Flag.run ∧ ¬ red P σ.s (pre P m σ.s) σ.Pt ∧ hq P nA nB ε σ.s (pre P m σ.s) σ.Pt = some q ∧
    mstep P nA nB ε m H σ = ⟨σ.s, σ.Pt ++ [(q, H q)], Flag.run⟩ := by
  unfold mq at h
  split_ifs at h with hc
  refine ⟨hc.1, hc.2, h, ?_⟩
  unfold mstep; simp only [hc.1, hc.2, if_true, if_false, h]

lemma mstep_f_run (h : (mstep P nA nB ε m H σ).f = Flag.run) : σ.f = Flag.run := by
  by_contra hf; rw [mstep_stuck m H σ hf] at h; exact hf h

/-- The oracle enters a step only through the query of that step. -/
lemma mstep_H {H' : Oracle X ℓ} (h : ∀ q, mq P nA nB ε m σ = some q → H q = H' q) :
    mstep P nA nB ε m H σ = mstep P nA nB ε m H' σ := by
  cases hm : mq P nA nB ε m σ with
  | some q =>
    rw [(mq_some m H σ hm).2.2.2, (mq_some m H' σ hm).2.2.2, h q hm]
  | none =>
    unfold mq at hm; unfold mstep
    split_ifs at hm ⊢ <;> simp_all

lemma mstep_m {m' : List Msg} (h : pre P m σ.s = pre P m' σ.s) :
    mstep P nA nB ε m H σ = mstep P nA nB ε m' H σ := by
  unfold mstep; rw [h]

lemma mq_m {m' : List Msg} (h : pre P m σ.s = pre P m' σ.s) :
    mq P nA nB ε m σ = mq P nA nB ε m' σ := by
  unfold mq; rw [h]

lemma mq_not_mem {q : X} (h : mq P nA nB ε m σ = some q) : q ∉ σ.Pt.dom :=
  (hq_spec (mq_some m (fun _ => 0) σ h).2.2.1).1

end step

section run
variable (m : List Msg) (H : Oracle X ℓ)

lemma mrun_succ (i : ℕ) : mrun P nA nB ε m H (i + 1) = mstep P nA nB ε m H (mrun P nA nB ε m H i) :=
  rfl

lemma mrun_zero : mrun P nA nB ε m H 0 = ⟨0, [], Flag.run⟩ := rfl

lemma mrun_Pt_succ (i : ℕ) : (mrun P nA nB ε m H (i + 1)).Pt = (mrun P nA nB ε m H i).Pt ++
    ((mq P nA nB ε m (mrun P nA nB ε m H i)).map (fun q => (q, H q))).toList := by
  rw [mrun_succ, mstep_Pt]

lemma mrun_le (i : ℕ) : (mrun P nA nB ε m H i).Pt.Le H := by
  induction i with
  | zero => simp [mrun_zero, Transcript.Le]
  | succ i ih =>
    rw [mrun_Pt_succ]; intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact ih p hp
    · exact mem_opt_le H _ p hp

lemma mrun_prefix {i j : ℕ} (h : i ≤ j) :
    (mrun P nA nB ε m H i).Pt <+: (mrun P nA nB ε m H j).Pt := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ n _ ih => rw [mrun_Pt_succ]; exact ih.trans (List.prefix_append _ _)

lemma mrun_s_mono {i j : ℕ} (h : i ≤ j) :
    (mrun P nA nB ε m H i).s ≤ (mrun P nA nB ε m H j).s := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [mrun_succ]
    rcases mstep_s m H (mrun P nA nB ε m H n) with h | h
    · rw [h]; exact ih
    · rw [h.1]; omega

lemma mrun_s_le (i : ℕ) : (mrun P nA nB ε m H i).s ≤ T P := by
  induction i with
  | zero => simp [mrun_zero]
  | succ i ih =>
    rw [mrun_succ]
    rcases mstep_s m H (mrun P nA nB ε m H i) with h | h
    · rw [h]; exact ih
    · rw [h.1]; omega

lemma mrun_f_run {i j : ℕ} (h : i ≤ j) (hj : (mrun P nA nB ε m H j).f = Flag.run) :
    (mrun P nA nB ε m H i).f = Flag.run := by
  induction j, h using Nat.le_induction with
  | base => exact hj
  | succ n _ ih => exact ih (mstep_f_run m H _ hj)

lemma mrun_stuck {i j : ℕ} (h : i ≤ j) (hi : (mrun P nA nB ε m H i).f ≠ Flag.run) :
    mrun P nA nB ε m H j = mrun P nA nB ε m H i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [mrun_succ, ih, mstep_stuck m H _ hi]

lemma mrun_length (i : ℕ) : (mrun P nA nB ε m H i).Pt.length ≤ i := by
  induction i with
  | zero => simp [mrun_zero]
  | succ i ih =>
    rw [mrun_Pt_succ, List.length_append]
    cases mq P nA nB ε m (mrun P nA nB ε m H i) <;> simp <;> omega

/-- Queries made before step `i` lie in the domain at step `i`. -/
lemma mq_mem {j i : ℕ} (hji : j < i) {q : X}
    (h : mq P nA nB ε m (mrun P nA nB ε m H j) = some q) :
    q ∈ (mrun P nA nB ε m H i).Pt.dom := by
  have hp := mrun_prefix (P := P) (nA := nA) (nB := nB) (ε := ε) m H (show j + 1 ≤ i by omega)
  rw [mrun_Pt_succ, h] at hp
  rw [mem_dom]
  exact ⟨(q, H q), hp.subset (by simp), rfl⟩

/-- **Coupling.** -/
lemma mrun_couple {m' : List Msg} {H' : Oracle X ℓ} (i : ℕ)
    (h : ∀ j < i, pre P m (mrun P nA nB ε m H j).s = pre P m' (mrun P nA nB ε m H j).s ∧
      ∀ q, mq P nA nB ε m (mrun P nA nB ε m H j) = some q → H q = H' q) :
    mrun P nA nB ε m' H' i = mrun P nA nB ε m H i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [mrun_succ, mrun_succ, ih (fun j hj => h j (by omega))]
    obtain ⟨h1, h2⟩ := h i (by omega)
    rw [← mstep_m _ H' _ h1, mstep_H m _ _ h2]

lemma dom_append_card (t : Transcript X ℓ) (q : X) (y : Bits ℓ) (hq : q ∉ t.dom) :
    (t ++ [(q, y)]).dom.card = t.dom.card + 1 := by
  unfold Transcript.dom at *
  rw [List.map_append, List.toFinset_append]
  simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil,
    insert_empty_eq]
  rw [Finset.union_comm, ← Finset.insert_eq, Finset.card_insert_of_notMem hq]

lemma mrun_pot (i : ℕ) (hr : (mrun P nA nB ε m H i).f = Flag.run) :
    i ≤ (mrun P nA nB ε m H i).s + (mrun P nA nB ε m H i).Pt.dom.card := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [mrun_succ] at hr ⊢
    obtain ⟨hr', hc⟩ := mstep_cases m H _ hr
    have ih := ih hr'
    rcases hc with ⟨q, hm⟩ | ⟨hs, -, hP⟩
    · rw [(mq_some m H _ hm).2.2.2]
      simp only
      rw [dom_append_card _ q _ (mq_not_mem m _ hm)]
      omega
    · rw [hs, hP]; omega

/-- **Termination.** -/
lemma mrun_term : (mrun P nA nB ε m H (NN P)).f ≠ Flag.run := by
  intro hr
  have h1 := mrun_pot m H (NN P) hr
  have h2 := mrun_s_le (P := P) (nA := nA) (nB := nB) (ε := ε) m H (NN P)
  have h3 : (mrun P nA nB ε m H (NN P)).Pt.dom.card ≤ Fintype.card X := Finset.card_le_univ _
  have h4 : NN P = T P + Fintype.card X + 1 := rfl
  omega

end run

section tree

/-- An oracle that answers according to a transcript. -/
def Ot (t : Transcript X ℓ) : Oracle X ℓ := fun x => (t.toPartial x).getD 0

lemma toPartial_of_le {t : Transcript X ℓ} {H : Oracle X ℓ} (h : t.Le H) (x : X) :
    t.toPartial x = if x ∈ t.dom then some (H x) else none := by
  unfold Transcript.toPartial
  split_ifs with hx
  · cases hf : t.find? (fun p' => decide (p'.1 = x)) with
    | none =>
      exfalso
      rw [mem_dom] at hx; obtain ⟨p, hp, hpx⟩ := hx
      rw [List.find?_eq_none] at hf; exact hf p hp (by simp [hpx])
    | some p' =>
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      simp only [decide_eq_true_eq] at h1
      simp only [Option.map_some, Option.some.injEq]
      rw [← h1, h p' h2]
  · cases hf : t.find? (fun p' => decide (p'.1 = x)) with
    | none => rfl
    | some p' =>
      exfalso; apply hx
      have h1 := List.find?_some hf
      simp only [decide_eq_true_eq] at h1
      exact mem_dom.2 ⟨p', List.mem_of_find?_eq_some hf, h1⟩

lemma Ot_agree {t : Transcript X ℓ} {H : Oracle X ℓ} (h : t.Le H) {x : X} (hx : x ∈ t.dom) :
    Ot t x = H x := by
  unfold Ot; rw [toPartial_of_le h, if_pos hx]; rfl

lemma le_of_prefix {t t' : Transcript X ℓ} {H : Oracle X ℓ} (hp : t <+: t') (h : t'.Le H) :
    t.Le H := fun p hp' => h p (hp.subset hp')

variable (P nA nB ε)

noncomputable def Lnext (m : List Msg) (t : Transcript X ℓ) : Option X :=
  if h : t.length < (mrun P nA nB ε m (Ot t) (NN P)).Pt.length ∧
      t = (mrun P nA nB ε m (Ot t) (NN P)).Pt.take t.length
  then some ((mrun P nA nB ε m (Ot t) (NN P)).Pt[t.length]'h.1).1 else none

/-- **The learner** as a deterministic query algorithm. -/
noncomputable def learner : QueryTree (List Msg) X ℓ := ⟨NN P, Lnext P nA nB ε⟩

variable {P nA nB ε}
variable (m : List Msg) (H : Oracle X ℓ)

lemma mrun_full_couple {H' : Oracle X ℓ}
    (hag : ∀ x ∈ (mrun P nA nB ε m H (NN P)).Pt.dom, H x = H' x) :
    mrun P nA nB ε m H' (NN P) = mrun P nA nB ε m H (NN P) :=
  mrun_couple m H (NN P) fun j hj => ⟨rfl, fun q hq => hag q (mq_mem m H hj hq)⟩

lemma mrun_prefix_couple (k : ℕ) (hk : k < (mrun P nA nB ε m H (NN P)).Pt.length)
    {H' : Oracle X ℓ}
    (hag : ∀ x ∈ Transcript.dom ((mrun P nA nB ε m H (NN P)).Pt.take k), H x = H' x) :
    ∃ h : k < (mrun P nA nB ε m H' (NN P)).Pt.length,
      (mrun P nA nB ε m H' (NN P)).Pt.take k = (mrun P nA nB ε m H (NN P)).Pt.take k ∧
      ((mrun P nA nB ε m H' (NN P)).Pt[k]'h).1 = ((mrun P nA nB ε m H (NN P)).Pt[k]'hk).1 := by
  set Q := (mrun P nA nB ε m H (NN P)).Pt with hQ
  have hex : ∃ i, k < (mrun P nA nB ε m H i).Pt.length := ⟨NN P, hk⟩
  have hi₀ := Nat.find_spec hex
  have hi₀N : Nat.find hex ≤ NN P := Nat.find_min' hex hk
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    rcases h : Nat.find hex with _ | i
    · rw [h] at hi₀; simp [mrun_zero] at hi₀
    · exact ⟨i, rfl⟩
  rw [hi] at hi₀ hi₀N
  have hle : (mrun P nA nB ε m H i).Pt.length ≤ k :=
    not_lt.1 (Nat.find_min hex (by omega))
  have hsucc := mrun_Pt_succ (P := P) (nA := nA) (nB := nB) (ε := ε) m H i
  cases hm : mq P nA nB ε m (mrun P nA nB ε m H i) with
  | none =>
    exfalso; rw [hm] at hsucc; simp only [Option.map_none, Option.toList_none,
      List.append_nil] at hsucc
    rw [hsucc] at hi₀; omega
  | some q =>
    rw [hm] at hsucc
    simp only [Option.map_some, Option.toList_some] at hsucc
    have hlen : (mrun P nA nB ε m H i).Pt.length = k := by
      rw [hsucc] at hi₀; simp at hi₀; omega
    have hPi : (mrun P nA nB ε m H i).Pt = Q.take k := by
      have := List.prefix_iff_eq_take.1 (mrun_prefix (P := P) (nA := nA) (nB := nB) (ε := ε) m H (show i ≤ NN P by omega))
      rw [hlen] at this; exact this
    -- coupling up to step i
    have hc : mrun P nA nB ε m H' i = mrun P nA nB ε m H i :=
      mrun_couple m H i fun j hj => ⟨rfl, fun q' hq' => hag q' (by
        rw [← hPi]; exact mq_mem m H hj hq')⟩
    have hs' : (mrun P nA nB ε m H' (i + 1)).Pt = (mrun P nA nB ε m H i).Pt ++ [(q, H' q)] := by
      rw [mrun_Pt_succ, hc, hm]; rfl
    have hp' := mrun_prefix (P := P) (nA := nA) (nB := nB) (ε := ε) m H' hi₀N
    have hp := mrun_prefix (P := P) (nA := nA) (nB := nB) (ε := ε) m H hi₀N
    rw [hs'] at hp'; rw [hsucc] at hp
    have hk' : k < (mrun P nA nB ε m H' (NN P)).Pt.length := by
      have := hp'.length_le; simp at this; omega
    refine ⟨hk', ?_, ?_⟩
    · rw [← hPi]
      obtain ⟨r, hr⟩ := hp'
      rw [← hr, List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
    · have e1 := hp'.getElem (i := k) (by simp; omega)
      have e2 := hp.getElem (i := k) (by simp; omega)
      rw [← e1, ← e2]
      simp [← hlen]

lemma learned_eq :
    (learner P nA nB ε).learned H m = (mrun P nA nB ε m H (NN P)).Pt := by
  set Q := (mrun P nA nB ε m H (NN P)).Pt with hQ
  have hQle : Q.Le H := mrun_le (P := P) (nA := nA) (nB := nB) (ε := ε) m H _
  have step : ∀ k, (match Lnext P nA nB ε m (Q.take k) with
      | some x => Q.take k ++ [(x, H x)]
      | none => Q.take k) = Q.take (k + 1) := by
    intro k
    by_cases hk : k < Q.length
    · have hag : ∀ x ∈ Transcript.dom (Q.take k), H x = Ot (Q.take k) x := fun x hx =>
        (Ot_agree (le_of_prefix (List.take_prefix _ _) hQle) hx).symm
      obtain ⟨hk', htake, hget⟩ := mrun_prefix_couple m H k hk hag
      have hlen : (Q.take k).length = k := by simp; omega
      have hnext : Lnext P nA nB ε m (Q.take k) = some (Q[k]'hk).1 := by
        unfold Lnext
        rw [dif_pos]
        · simp only [Option.some.injEq]
          rw [← hget]; congr 1; simp [hlen]
        · refine ⟨by rw [hlen]; exact hk', ?_⟩
          rw [hlen, htake]
      rw [hnext]
      simp only
      rw [List.take_succ, List.getElem?_eq_getElem hk]
      simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true]
      have := hQle (Q[k]'hk) (List.getElem_mem hk)
      rw [this]
    · have ht : Q.take k = Q := List.take_of_length_le (by omega)
      have ht' : Q.take (k + 1) = Q := List.take_of_length_le (by omega)
      rw [ht, ht']
      have hc : mrun P nA nB ε m (Ot Q) (NN P) = mrun P nA nB ε m H (NN P) :=
        mrun_full_couple m H fun x hx => (Ot_agree hQle hx).symm
      have hnext : Lnext P nA nB ε m Q = none := by
        unfold Lnext; rw [dif_neg]; rw [hc]; rintro ⟨h, -⟩; exact lt_irrefl _ h
      rw [hnext]
  have key : ∀ k, (List.range k).foldl (fun t _ => match Lnext P nA nB ε m t with
      | some x => t ++ [(x, H x)]
      | none => t) [] = Q.take k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.foldl_append, ih]; simp only [List.foldl_cons,
        List.foldl_nil]; exact step k
  have := key (NN P)
  rw [List.take_of_length_le (mrun_length m H _)] at this
  exact this

lemma output_eq : (learner P nA nB ε).output H m = (mrun P nA nB ε m H (NN P)).Pt.toPartial := by
  unfold QueryTree.output; rw [learned_eq]

end tree

end KAQROM.BM

-- ===== Analysis =====

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}

section generic
variable {P : ClassicalProtocol X ℓ Msg}

lemma sum_pr_card {ι : Type} (S : Finset ι) (E : ι → Ω P → Prop) :
    ∑ i ∈ S, pr P (E i) = ∑ ω, wt P ω * ((S.filter (fun i => E i ω)).card : ℝ) := by
  unfold pr; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro ω _
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro i _; split_ifs <;> simp

lemma sum_pr_le {ι : Type} (S : Finset ι) (E : ι → Ω P → Prop) (c : ℝ)
    (h : ∀ ω, 0 < wt P ω → ((S.filter (fun i => E i ω)).card : ℝ) ≤ c) :
    ∑ i ∈ S, pr P (E i) ≤ c := by
  rw [sum_pr_card]
  calc ∑ ω, wt P ω * ((S.filter (fun i => E i ω)).card : ℝ) ≤ ∑ ω, wt P ω * c := by
        apply Finset.sum_le_sum; intro ω _
        rcases (wt_nonneg P ω).lt_or_eq with hw | hw
        · exact mul_le_mul_of_nonneg_left (h ω hw) (wt_nonneg P ω)
        · rw [← hw]; simp
    _ = c := by rw [← Finset.sum_mul, sum_wt, one_mul]

lemma sum_pr_disj {ι : Type} (S : Finset ι) (E : ι → Ω P → Prop) (F : Ω P → Prop)
    (h : ∀ ω, (S.filter (fun i => E i ω)).card ≤ 1) :
    ∑ i ∈ S, pr P (fun ω => E i ω ∧ F ω) ≤ pr P F := by
  rw [sum_pr_card]; unfold pr
  apply Finset.sum_le_sum; intro ω _
  by_cases hF : F ω
  · rw [if_pos hF]
    apply mul_le_of_le_one_right (wt_nonneg P ω)
    exact_mod_cast (Finset.card_le_card (fun i hi => by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.1⟩)).trans (h ω)
  · rw [if_neg hF]
    simp [hF]

lemma pr_exists_le {ι : Type} (S : Finset ι) (E : ι → Ω P → Prop) :
    pr P (fun ω => ∃ i ∈ S, E i ω) ≤ ∑ i ∈ S, pr P (E i) := by
  rw [sum_pr_card]; unfold pr
  apply Finset.sum_le_sum; intro ω _
  split_ifs with h
  · obtain ⟨i, hi, hE⟩ := h
    have : (1 : ℝ) ≤ (S.filter (fun i => E i ω)).card := by
      have : 0 < (S.filter (fun i => E i ω)).card :=
        Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hE⟩⟩
      exact_mod_cast this
    nlinarith [wt_nonneg P ω]
  · exact mul_nonneg (wt_nonneg P ω) (by positivity)

lemma wt_pos {ω : Ω P} (h : 0 < wt P ω) : 0 < P.pA ω.2.1 ∧ 0 < P.pB ω.2.2 := by
  unfold wt ClassicalProtocol.weight at h
  have hA := P.pA_nonneg ω.2.1; have hB := P.pB_nonneg ω.2.2
  refine ⟨lt_of_le_of_ne hA ?_, lt_of_le_of_ne hB ?_⟩
  · intro e; rw [← e] at h; simp at h
  · intro e; rw [← e] at h; simp at h

/-- Grouping by a key. -/
lemma pr_le_of_fiber {β : Type} (f : Ω P → β) (F G₁ G₂ : Ω P → Prop) (c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : ∀ ω₀, pr P (fun ω => F ω ∧ f ω = f ω₀) ≤
      c₁ * pr P (fun ω => G₁ ω ∧ f ω = f ω₀) + c₂ * pr P (fun ω => G₂ ω ∧ f ω = f ω₀)) :
    pr P F ≤ c₁ * pr P G₁ + c₂ * pr P G₂ := by
  rw [pr_fiber f F, pr_fiber f G₁, pr_fiber f G₂, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro v hv
  obtain ⟨ω₀, -, rfl⟩ := Finset.mem_image.1 hv
  exact h ω₀

end generic

lemma msgCount_mono (D : ℕ) {s s' : ℕ} (h : s ≤ s') : msgCount D s ≤ msgCount D s' := by
  induction s', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [msgCount]; omega

variable (P : ClassicalProtocol X ℓ Msg) (nA nB : ℕ) (ε : ℝ)

/-- The complete public transcript of a sample point. -/
def mT (ω : Ω P) : List Msg := (stAt P ω (T P)).1

/-- The learner's state after `i` steps on sample point `ω`. -/
noncomputable def sig (ω : Ω P) (i : ℕ) : St X ℓ := mrun P nA nB ε (mT P ω) ω.1 i

/-- The learner's state together with the public prefix it sees. -/
noncomputable def key (ω : Ω P) (i : ℕ) : St X ℓ × List Msg :=
  (sig P nA nB ε ω i, pre P (mT P ω) (sig P nA nB ε ω i).s)

def ctxK (k : St X ℓ × List Msg) (ω : Ω P) : Prop := ctx P k.1.s k.2 k.1.Pt ω

noncomputable def kq (k : St X ℓ × List Msg) : Option X :=
  if k.1.f = Flag.run ∧ ¬ red P k.1.s k.2 k.1.Pt then hq P nA nB ε k.1.s k.2 k.1.Pt else none

def leaveK (k : St X ℓ × List Msg) : Prop :=
  k.1.f = Flag.run ∧ ¬ red P k.1.s k.2 k.1.Pt ∧ hq P nA nB ε k.1.s k.2 k.1.Pt = none ∧ k.1.s < T P
def haltK (k : St X ℓ × List Msg) : Prop := k.1.f = Flag.run ∧ red P k.1.s k.2 k.1.Pt
def doneK (k : St X ℓ × List Msg) : Prop :=
  k.1.f = Flag.run ∧ ¬ red P k.1.s k.2 k.1.Pt ∧ hq P nA nB ε k.1.s k.2 k.1.Pt = none ∧
    ¬ k.1.s < T P

/-- The failure event at learner step `i`: the protocol creates a new intersection while the
learner leaves the micro-step. -/
def failAt (ω : Ω P) (i : ℕ) : Prop :=
  leaveK P nA nB ε (key P nA nB ε ω i) ∧ good P (sig P nA nB ε ω i).s (sig P nA nB ε ω i).Pt ω ∧
    ¬ good P ((sig P nA nB ε ω i).s + 1) (sig P nA nB ε ω i).Pt ω

variable {P nA nB ε}

lemma pre_stAt (ω : Ω P) {s : ℕ} (hs : s ≤ T P) : pre P (mT P ω) s = (stAt P ω s).1 := by
  unfold pre mT stAt
  have hp := (execAt_prefix P ω.1 ω.2.1 ω.2.2 hs).1
  rw [List.prefix_iff_eq_take, execAt_pub_length] at hp
  exact hp.symm

lemma pre_take (m : List Msg) {s s' : ℕ} (h : s ≤ s') :
    pre P m s = (pre P m s').take (msgCount P.D s) := by
  unfold pre; rw [List.take_take, min_eq_left (msgCount_mono P.D h)]

lemma sig_s_le (ω : Ω P) (i : ℕ) : (sig P nA nB ε ω i).s ≤ T P := mrun_s_le _ _ _

lemma sig_le (ω : Ω P) (i : ℕ) : (sig P nA nB ε ω i).Pt.Le ω.1 := mrun_le _ _ _

lemma mq_key (ω : Ω P) (i : ℕ) :
    mq P nA nB ε (mT P ω) (sig P nA nB ε ω i) = kq P nA nB ε (key P nA nB ε ω i) := rfl

lemma Le_agree {t : Transcript X ℓ} {H H' : Oracle X ℓ} (h : t.Le H) (h' : t.Le H') {x : X}
    (hx : x ∈ t.dom) : H x = H' x := by
  rw [mem_dom] at hx; obtain ⟨p, hp, rfl⟩ := hx; rw [h p hp, h' p hp]

/-- **Determinism.** The set of sample points sharing a learner key is a context event. -/
lemma key_char (ω ω' : Ω P) (i : ℕ) :
    key P nA nB ε ω' i = key P nA nB ε ω i ↔ ctxK P (key P nA nB ε ω i) ω' := by
  constructor
  · intro h
    have h1 : sig P nA nB ε ω' i = sig P nA nB ε ω i := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [key] at h2
    unfold ctxK ctx; simp only [key]
    refine ⟨?_, ?_⟩
    · rw [← h2, h1, pre_stAt ω' (sig_s_le ω i)]
    · rw [← h1]; exact sig_le ω' i
  · rintro ⟨hm, hle⟩
    simp only [key] at hm hle
    have hc : sig P nA nB ε ω' i = sig P nA nB ε ω i := by
      unfold sig
      apply mrun_couple
      intro j hj
      have hsj : (mrun P nA nB ε (mT P ω) ω.1 j).s ≤ (sig P nA nB ε ω i).s :=
        mrun_s_mono _ _ hj.le
      refine ⟨?_, fun q hq' => Le_agree (sig_le ω i) hle (mq_mem _ _ hj hq')⟩
      rw [pre_take _ hsj, pre_take (mT P ω') hsj, pre_stAt ω' (sig_s_le ω i), hm]
    unfold key; rw [hc, pre_stAt ω' (sig_s_le ω i), hm]

lemma pr_key (F : Ω P → Prop) (ω₀ : Ω P) (i : ℕ) :
    pr P (fun ω => F ω ∧ key P nA nB ε ω i = key P nA nB ε ω₀ i) =
      pr P (fun ω => F ω ∧ ctxK P (key P nA nB ε ω₀ i) ω) :=
  pr_congr fun ω => by rw [key_char]

/-! ### One learner step -/

section step
variable (ω : Ω P) (i : ℕ)

lemma sig_succ : sig P nA nB ε ω (i + 1) = mstep P nA nB ε (mT P ω) ω.1 (sig P nA nB ε ω i) := rfl

lemma step_query {q : X} (h : kq P nA nB ε (key P nA nB ε ω i) = some q) :
    sig P nA nB ε ω (i + 1) =
      ⟨(sig P nA nB ε ω i).s, (sig P nA nB ε ω i).Pt ++ [(q, ω.1 q)], Flag.run⟩ := by
  rw [sig_succ]; rw [← mq_key] at h; exact (mq_some _ _ _ h).2.2.2

lemma step_leave (h : leaveK P nA nB ε (key P nA nB ε ω i)) :
    sig P nA nB ε ω (i + 1) = ⟨(sig P nA nB ε ω i).s + 1, (sig P nA nB ε ω i).Pt, Flag.run⟩ := by
  obtain ⟨hf, hr, hh, hT⟩ := h
  simp only [key] at hf hr hh hT
  rw [sig_succ]; unfold mstep; simp [hf, hr, hh, hT]

lemma step_halt (h : haltK P (key P nA nB ε ω i)) :
    (sig P nA nB ε ω (i + 1)).f = Flag.halt := by
  obtain ⟨hf, hr⟩ := h
  simp only [key] at hf hr
  rw [sig_succ]; unfold mstep; simp [hf, hr]

lemma step_done (h : doneK P nA nB ε (key P nA nB ε ω i)) :
    sig P nA nB ε ω (i + 1) = ⟨(sig P nA nB ε ω i).s, (sig P nA nB ε ω i).Pt, Flag.done⟩ := by
  obtain ⟨hf, hr, hh, hT⟩ := h
  simp only [key] at hf hr hh hT
  rw [sig_succ]; unfold mstep; simp [hf, hr, hh, hT]

lemma step_classify (hf : (sig P nA nB ε ω i).f = Flag.run) :
    (∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q) ∨ leaveK P nA nB ε (key P nA nB ε ω i) ∨
      haltK P (key P nA nB ε ω i) ∨ doneK P nA nB ε (key P nA nB ε ω i) := by
  by_cases hr : red P (key P nA nB ε ω i).1.s (key P nA nB ε ω i).2 (key P nA nB ε ω i).1.Pt
  · exact Or.inr (Or.inr (Or.inl ⟨hf, hr⟩))
  · cases hh : hq P nA nB ε (key P nA nB ε ω i).1.s (key P nA nB ε ω i).2
      (key P nA nB ε ω i).1.Pt with
    | some q => left; exact ⟨q, by unfold kq; rw [if_pos ⟨hf, hr⟩, hh]⟩
    | none =>
      by_cases hT : (key P nA nB ε ω i).1.s < T P
      · exact Or.inr (Or.inl ⟨hf, hr, hh, hT⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hf, hr, hh, hT⟩))

lemma sig_run_of_succ (h : (sig P nA nB ε ω (i + 1)).f = Flag.run) :
    (sig P nA nB ε ω i).f = Flag.run := mstep_f_run _ _ _ h

end step

lemma good_mono {s : ℕ} {Pt Pt' : Transcript X ℓ} {ω : Ω P} (hP : ∀ x ∈ Pt.dom, x ∈ Pt'.dom)
    (h : good P s Pt ω) : good P s Pt' ω := fun x ha hb => hP x (h x ha hb)

lemma good_zero (ω : Ω P) : good P 0 [] ω := by
  intro x ha _
  simp [stAt, execAt_zero, Transcript.dom] at ha

/-- **Propagation.** A running learner state is good unless an earlier step failed. -/
lemma propagate (ω : Ω P) (i : ℕ) (hr : (sig P nA nB ε ω i).f = Flag.run) :
    good P (sig P nA nB ε ω i).s (sig P nA nB ε ω i).Pt ω ∨ ∃ j < i, failAt P nA nB ε ω j := by
  induction i with
  | zero => left; exact good_zero ω
  | succ i ih =>
    have hr' := sig_run_of_succ ω i hr
    rcases ih hr' with hg | ⟨j, hj, hfj⟩
    · rcases step_classify ω i hr' with ⟨q, hq'⟩ | hl | hh | hd
      · left; rw [step_query ω i hq']
        refine good_mono (fun x hx => ?_) hg
        unfold Transcript.dom at hx ⊢; simp only [List.map_append, List.toFinset_append,
          Finset.mem_union]; exact Or.inl hx
      · rw [step_leave ω i hl]
        by_cases hg' : good P ((sig P nA nB ε ω i).s + 1) (sig P nA nB ε ω i).Pt ω
        · left; exact hg'
        · right; exact ⟨i, by omega, hl, hg, hg'⟩
      · exfalso; rw [step_halt ω i hh] at hr; exact Flag.noConfusion hr
      · exfalso; rw [step_done ω i hd] at hr; exact Flag.noConfusion hr
    · right; exact ⟨j, by omega, hfj⟩

/-- **Termination trichotomy.** -/
lemma terminal_exists (ω : Ω P) :
    ∃ i < NN P, haltK P (key P nA nB ε ω i) ∨ doneK P nA nB ε (key P nA nB ε ω i) := by
  have hex : ∃ i, (sig P nA nB ε ω i).f ≠ Flag.run := ⟨NN P, mrun_term _ _⟩
  have hN : Nat.find hex ≤ NN P := Nat.find_min' hex (mrun_term _ _)
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    rcases h : Nat.find hex with _ | i
    · have := Nat.find_spec hex; rw [h] at this; exact absurd rfl this
    · exact ⟨i, rfl⟩
  have hsp := Nat.find_spec hex
  rw [hi] at hsp hN
  have hr : (sig P nA nB ε ω i).f = Flag.run := by
    by_contra h; exact Nat.find_min hex (by omega) h
  refine ⟨i, by omega, ?_⟩
  rcases step_classify ω i hr with ⟨q, hq'⟩ | hl | hh | hd
  · exfalso; rw [step_query ω i hq'] at hsp; exact hsp rfl
  · exfalso; rw [step_leave ω i hl] at hsp; exact hsp rfl
  · exact Or.inl hh
  · exact Or.inr hd

lemma terminal_unique (ω : Ω P) :
    ((Finset.range (NN P)).filter (fun i => haltK P (key P nA nB ε ω i) ∨
      doneK P nA nB ε (key P nA nB ε ω i))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter] at hi hj
  have hnot : ∀ a b, a < b → (haltK P (key P nA nB ε ω a) ∨
      doneK P nA nB ε (key P nA nB ε ω a)) → (sig P nA nB ε ω b).f ≠ Flag.run := by
    intro a b hab ha hb
    have := mrun_f_run _ _ (show a + 1 ≤ b by omega) hb
    rcases ha with ha | ha
    · rw [show mrun P nA nB ε (mT P ω) ω.1 (a + 1) = sig P nA nB ε ω (a + 1) from rfl,
        step_halt ω a ha] at this; exact Flag.noConfusion this
    · rw [show mrun P nA nB ε (mT P ω) ω.1 (a + 1) = sig P nA nB ε ω (a + 1) from rfl,
        step_done ω a ha] at this; exact Flag.noConfusion this
  have hrun : ∀ a, (haltK P (key P nA nB ε ω a) ∨ doneK P nA nB ε (key P nA nB ε ω a)) →
      (sig P nA nB ε ω a).f = Flag.run := by
    intro a ha; rcases ha with ha | ha; exact ha.1; exact ha.1
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hrun j hj.2) (hnot i j h hi.2)
  · exact h
  · exact absurd (hrun i hi.2) (hnot j i h hj.2)

end KAQROM.BM

-- ===== Count2 =====

/-! Expected number of learner queries. -/

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
variable {P : ClassicalProtocol X ℓ Msg} {nA nB : ℕ} {ε : ℝ}

lemma dom_prefix {t t' : Transcript X ℓ} (h : t <+: t') {x : X} (hx : x ∈ t.dom) :
    x ∈ t'.dom := by
  rw [mem_dom] at hx ⊢; obtain ⟨p, hp, e⟩ := hx; exact ⟨p, h.subset hp, e⟩

lemma tA_len (hq : QB P nA nB) (ω : Ω P) (hw : 0 < wt P ω) :
    (stAt P ω (T P)).2.1.length ≤ nA ∧ (stAt P ω (T P)).2.2.length ≤ nB := by
  have := wt_pos hw
  have h := hq ω.1 ω.2.1 ω.2.2 this.1 this.2
  unfold stAt; rw [execAt_T]; exact h

lemma sig_length (ω : Ω P) (n : ℕ) : (sig P nA nB ε ω n).Pt.length =
    ((Finset.range n).filter (fun i => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q)).card := by
  induction n with
  | zero => simp [sig, mrun_zero]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have e : (sig P nA nB ε ω (n + 1)).Pt = (sig P nA nB ε ω n).Pt ++
        ((kq P nA nB ε (key P nA nB ε ω n)).map (fun q => (q, ω.1 q))).toList := by
      rw [← mq_key]; exact mrun_Pt_succ _ _ _
    rw [e, List.length_append, ih]
    cases h : kq P nA nB ε (key P nA nB ε ω n) with
    | none => simp
    | some q =>
      rw [if_pos ⟨q, rfl⟩, Finset.card_insert_of_notMem (by simp)]
      simp

/-- Distinct learner queries landing in a fixed set. -/
lemma card_queries_le (ω : Ω P) (D : Finset X) :
    ((Finset.range (NN P)).filter (fun i => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q ∧
      q ∈ D)).card ≤ D.card := by
  calc _ ≤ (D.image some).card := by
        apply Finset.card_le_card_of_injOn (fun i => kq P nA nB ε (key P nA nB ε ω i))
        · intro i hi
          obtain ⟨q, hq', hqD⟩ := (Finset.mem_filter.1 hi).2
          simp only [Finset.coe_image]; exact ⟨q, hqD, hq'.symm⟩
        · intro i hi j hj hij
          obtain ⟨q, hqi, -⟩ := (Finset.mem_filter.1 hi).2
          obtain ⟨q', hqj, -⟩ := (Finset.mem_filter.1 hj).2
          simp only at hij
          rw [hqi, hqj] at hij; cases hij
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have h1 := mq_mem (P := P) (nA := nA) (nB := nB) (ε := ε) (mT P ω) ω.1 h
              ((mq_key ω i).trans hqi)
            exact mq_not_mem (mT P ω) _ ((mq_key ω j).trans hqj) h1
          · have h1 := mq_mem (P := P) (nA := nA) (nB := nB) (ε := ε) (mT P ω) ω.1 h
              ((mq_key ω j).trans hqj)
            exact mq_not_mem (mT P ω) _ ((mq_key ω i).trans hqi) h1
    _ ≤ D.card := Finset.card_image_le

lemma dom_card_le' (τ : Transcript X ℓ) : τ.dom.card ≤ τ.length := dom_card_le τ

/-- Per learner step: a query is heavy for one side. -/
lemma pr_query_step (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hε : 0 < ε) (i : ℕ) :
    pr P (fun ω => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q) ≤
      (2 * nB / ε) * pr P (fun ω => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q ∧
        q ∈ (stAt P ω (T P)).2.1.dom) +
      (2 * nA / ε) * pr P (fun ω => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q ∧
        q ∈ (stAt P ω (T P)).2.2.dom) := by
  apply pr_le_of_fiber (fun ω => key P nA nB ε ω i) _ _ _ _ _ (by positivity) (by positivity)
  intro ω₀
  set k := key P nA nB ε ω₀ i with hk
  -- rewrite all three in terms of the context event
  have tr : ∀ F : Option X → Ω P → Prop,
      pr P (fun ω => F (kq P nA nB ε (key P nA nB ε ω i)) ω ∧ key P nA nB ε ω i = k) =
        pr P (fun ω => F (kq P nA nB ε k) ω ∧ ctxK P k ω) := by
    intro F; apply pr_congr; intro ω
    constructor
    · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, (key_char ω₀ ω i).1 h2⟩
    · rintro ⟨h1, h2⟩; have h2' := (key_char ω₀ ω i).2 h2; rw [← hk] at h2'
      rw [h2']; exact ⟨h1, rfl⟩
  rw [tr (fun o _ => ∃ q, o = some q), tr (fun o ω => ∃ q, o = some q ∧ q ∈ (stAt P ω (T P)).2.1.dom),
    tr (fun o ω => ∃ q, o = some q ∧ q ∈ (stAt P ω (T P)).2.2.dom)]
  cases hkq : kq P nA nB ε k with
  | none =>
    have : pr P (fun ω => (∃ q, (none : Option X) = some q) ∧ ctxK P k ω) = 0 := by
      rw [← pr_false (P := P)]; apply pr_congr; intro ω; simp
    rw [this]
    exact add_nonneg (mul_nonneg (by positivity) (pr_nonneg _))
      (mul_nonneg (by positivity) (pr_nonneg _))
  | some q =>
    unfold kq at hkq
    split_ifs at hkq with hc
    obtain ⟨-, hred⟩ := hc
    have hh := hq_spec hkq
    set s := k.1.s
    set m' := k.2
    set Pt := k.1.Pt
    have hs : s ≤ T P := sig_s_le ω₀ i
    have hC : pr P (fun ω => (∃ q', some q = some q') ∧ ctxK P k ω) = pr P (ctx P s m' Pt) :=
      pr_congr fun ω => by simp [ctxK]; rfl
    rw [hC]
    unfold red at hred; push Not at hred
    have hA : pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ q ∈ (stAt P ω s).2.1.dom) ≤
        pr P (fun ω => (∃ q', some q = some q' ∧ q' ∈ (stAt P ω (T P)).2.1.dom) ∧ ctxK P k ω) := by
      apply pr_mono; rintro ω ⟨h1, -, h3⟩
      refine ⟨⟨q, rfl, dom_prefix (execAt_prefix P ω.1 ω.2.1 ω.2.2 hs).2.1 h3⟩, h1⟩
    have hB : pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ q ∈ (stAt P ω s).2.2.dom) ≤
        pr P (fun ω => (∃ q', some q = some q' ∧ q' ∈ (stAt P ω (T P)).2.2.dom) ∧ ctxK P k ω) := by
      apply pr_mono; rintro ω ⟨h1, -, h3⟩
      refine ⟨⟨q, rfl, dom_prefix (execAt_prefix P ω.1 ω.2.1 ω.2.2 hs).2.2 h3⟩, h1⟩
    have hA0 := pr_nonneg (P := P) (fun ω => (∃ q', some q = some q' ∧
      q' ∈ (stAt P ω (T P)).2.1.dom) ∧ ctxK P k ω)
    have hB0 := pr_nonneg (P := P) (fun ω => (∃ q', some q = some q' ∧
      q' ∈ (stAt P ω (T P)).2.2.dom) ∧ ctxK P k ω)
    rcases hh.2 with hA' | hB'
    · unfold heavyA at hA'
      have : pr P (ctx P s m' Pt) ≤ (2 * nB / ε) * pr P (fun ω => (∃ q', some q = some q' ∧
          q' ∈ (stAt P ω (T P)).2.1.dom) ∧ ctxK P k ω) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        have hn : (0:ℝ) < nB := by have : (1:ℝ) ≤ nB := by exact_mod_cast hnB
                                   linarith
        have h1 : pr P (ctx P s m' Pt) ≤ 2 * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω) := by
          linarith
        calc pr P (ctx P s m' Pt) * ε ≤ (2 * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω)) * ε :=
              mul_le_mul_of_nonneg_right h1 hε.le
          _ = 2 * nB * (ε / nB * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω)) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (hA'.trans hA) (by positivity)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 * nA / ε by positivity) hB0]
    · unfold heavyB at hB'
      have : pr P (ctx P s m' Pt) ≤ (2 * nA / ε) * pr P (fun ω => (∃ q', some q = some q' ∧
          q' ∈ (stAt P ω (T P)).2.2.dom) ∧ ctxK P k ω) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hε]
        have hn : (0:ℝ) < nA := by have : (1:ℝ) ≤ nA := by exact_mod_cast hnA
                                   linarith
        have h1 : pr P (ctx P s m' Pt) ≤ 2 * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω) := by
          linarith
        calc pr P (ctx P s m' Pt) * ε ≤ (2 * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω)) * ε :=
              mul_le_mul_of_nonneg_right h1 hε.le
          _ = 2 * nA * (ε / nA * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω)) := by
              field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (hB'.trans hB) (by positivity)
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 * nB / ε by positivity) hA0]

/-- **Item (i): expected number of queries.** -/
theorem query_bound (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hq : QB P nA nB) (hε : 0 < ε) :
    ∑ ω, wt P ω * ((sig P nA nB ε ω (NN P)).Pt.length : ℝ) ≤ 4 * nA * nB / ε := by
  have e : ∑ ω, wt P ω * ((sig P nA nB ε ω (NN P)).Pt.length : ℝ) =
      ∑ i ∈ Finset.range (NN P), pr P (fun ω => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q) := by
    rw [sum_pr_card]; simp only [sig_length]; congr!
  rw [e]
  have hA : ∑ i ∈ Finset.range (NN P), pr P (fun ω => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q ∧
      q ∈ (stAt P ω (T P)).2.1.dom) ≤ nA := by
    apply sum_pr_le; intro ω hw
    have := (card_queries_le (nA := nA) (nB := nB) (ε := ε) ω (stAt P ω (T P)).2.1.dom).trans
      ((dom_card_le _).trans (tA_len hq ω hw).1)
    exact Eq.trans_le (by congr!) ((Nat.cast_le (α := ℝ)).2 this)
  have hB : ∑ i ∈ Finset.range (NN P), pr P (fun ω => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q ∧
      q ∈ (stAt P ω (T P)).2.2.dom) ≤ nB := by
    apply sum_pr_le; intro ω hw
    have := (card_queries_le (nA := nA) (nB := nB) (ε := ε) ω (stAt P ω (T P)).2.2.dom).trans
      ((dom_card_le _).trans (tA_len hq ω hw).2)
    exact Eq.trans_le (by congr!) ((Nat.cast_le (α := ℝ)).2 this)
  calc _ ≤ ∑ i ∈ Finset.range (NN P), ((2 * nB / ε) * pr P (fun ω => ∃ q,
        kq P nA nB ε (key P nA nB ε ω i) = some q ∧ q ∈ (stAt P ω (T P)).2.1.dom) +
        (2 * nA / ε) * pr P (fun ω => ∃ q, kq P nA nB ε (key P nA nB ε ω i) = some q ∧
          q ∈ (stAt P ω (T P)).2.2.dom)) := Finset.sum_le_sum fun i _ => pr_query_step hnA hnB hε i
    _ = (2 * nB / ε) * ∑ i ∈ Finset.range (NN P), pr P (fun ω => ∃ q,
        kq P nA nB ε (key P nA nB ε ω i) = some q ∧ q ∈ (stAt P ω (T P)).2.1.dom) +
        (2 * nA / ε) * ∑ i ∈ Finset.range (NN P), pr P (fun ω => ∃ q,
          kq P nA nB ε (key P nA nB ε ω i) = some q ∧ q ∈ (stAt P ω (T P)).2.2.dom) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (2 * nB / ε) * nA + (2 * nA / ε) * nB := by
        gcongr
    _ = 4 * nA * nB / ε := by ring

end KAQROM.BM

-- ===== Fail =====

/-! The failure event: a new intersection of the parties' query sets outside the learner's set. -/

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}

section qs
variable (P : ClassicalProtocol X ℓ Msg)

/-- Alice's query at micro-step `s` (if it is her query step). -/
def qA (s : ℕ) (m' : List Msg) (a : P.RndA × Transcript X ℓ) : Option X :=
  if (s / (P.D + 1)) % 2 = 0 then
    if hk : s % (P.D + 1) < P.D then P.queryA a.1 m' a.2 ⟨s % (P.D + 1), hk⟩ else none
  else none

/-- Bob's query at micro-step `s` (if it is his query step). -/
def qB (s : ℕ) (m' : List Msg) (b : P.RndB × Transcript X ℓ) : Option X :=
  if (s / (P.D + 1)) % 2 = 0 then none
  else if hk : s % (P.D + 1) < P.D then P.queryB b.1 m' b.2 ⟨s % (P.D + 1), hk⟩ else none

variable {P}

lemma stAt_succ_A (ω : Ω P) (s : ℕ) : (stAt P ω (s + 1)).2.1 = (stAt P ω s).2.1 ++
    ((qA P s (stAt P ω s).1 (vA P ω s)).map (fun x => (x, ω.1 x))).toList := by
  unfold stAt vA qA; rw [execAt_succ]; unfold microStep stAt; split_ifs <;> simp

lemma stAt_succ_B (ω : Ω P) (s : ℕ) : (stAt P ω (s + 1)).2.2 = (stAt P ω s).2.2 ++
    ((qB P s (stAt P ω s).1 (vB P ω s)).map (fun x => (x, ω.1 x))).toList := by
  unfold stAt vB qB; rw [execAt_succ]; unfold microStep stAt; split_ifs <;> simp

lemma qA_qB {s : ℕ} {m m' : List Msg} {a : P.RndA × Transcript X ℓ}
    {b : P.RndB × Transcript X ℓ} {x : X} (h : qA P s m a = some x) : qB P s m' b = none := by
  unfold qA at h; unfold qB; split_ifs at h ⊢ <;> simp_all

end qs

lemma dom_append_opt (t : Transcript X ℓ) (o : Option X) (H : Oracle X ℓ) (x : X) :
    x ∈ (t ++ (o.map (fun x => (x, H x))).toList).dom ↔ x ∈ t.dom ∨ o = some x := by
  cases o <;> simp [Transcript.dom, eq_comm, or_comm]

variable {P : ClassicalProtocol X ℓ Msg} {nA nB : ℕ} {ε : ℝ}

/-- A new intersection is created only by a query into the other party's set. -/
lemma new_inter (ω : Ω P) (s : ℕ) (Pt : Transcript X ℓ) (hg : good P s Pt ω)
    (hg' : ¬ good P (s + 1) Pt ω) :
    (∃ x, qA P s (stAt P ω s).1 (vA P ω s) = some x ∧ x ∉ Pt.dom ∧ x ∈ (stAt P ω s).2.2.dom) ∨
    (∃ x, qB P s (stAt P ω s).1 (vB P ω s) = some x ∧ x ∉ Pt.dom ∧ x ∈ (stAt P ω s).2.1.dom) := by
  unfold good goodT at hg'
  push Not at hg'
  obtain ⟨x, hxa, hxb, hxP⟩ := hg'
  rw [stAt_succ_A, dom_append_opt] at hxa
  rw [stAt_succ_B, dom_append_opt] at hxb
  rcases hxa with hxa | hxa <;> rcases hxb with hxb | hxb
  · exact absurd (hg x hxa hxb) hxP
  · right; exact ⟨x, hxb, hxP, hxa⟩
  · left; exact ⟨x, hxa, hxP, hxb⟩
  · exact absurd hxb (by rw [qA_qB hxa]; simp)

/-- Translating an event read off the learner key into a context event. -/
lemma pr_key_tr (i : ℕ) (ω₀ : Ω P) (F : St X ℓ × List Msg → Ω P → Prop) :
    pr P (fun ω => F (key P nA nB ε ω i) ω ∧ key P nA nB ε ω i = key P nA nB ε ω₀ i) =
      pr P (fun ω => F (key P nA nB ε ω₀ i) ω ∧ ctxK P (key P nA nB ε ω₀ i) ω) := by
  apply pr_congr; intro ω
  constructor
  · rintro ⟨h1, h2⟩; rw [h2] at h1; exact ⟨h1, (key_char ω₀ ω i).1 h2⟩
  · rintro ⟨h1, h2⟩; have h2' := (key_char ω₀ ω i).2 h2
    rw [h2']; exact ⟨h1, rfl⟩

/-- Lightness at a leaving state. -/
lemma light_of_leave {k : St X ℓ × List Msg} (hk : leaveK P nA nB ε k) :
    (0 < pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧ good P k.1.s k.1.Pt ω)) ∧
    (∀ q, q ∉ k.1.Pt.dom → pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧ good P k.1.s k.1.Pt ω ∧
      q ∈ (stAt P ω k.1.s).2.1.dom) < ε / nB * pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧
        good P k.1.s k.1.Pt ω)) ∧
    (∀ q, q ∉ k.1.Pt.dom → pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧ good P k.1.s k.1.Pt ω ∧
      q ∈ (stAt P ω k.1.s).2.2.dom) < ε / nA * pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧
        good P k.1.s k.1.Pt ω)) := by
  obtain ⟨-, hr, hh, -⟩ := hk
  refine ⟨?_, ?_, ?_⟩
  · unfold red at hr; push Not at hr
    have := pr_nonneg (P := P) (ctx P k.1.s k.2 k.1.Pt); linarith
  · intro q hq'
    have := hq_none hh q
    unfold heavy heavyA at this; push Not at this
    exact (this hq').1
  · intro q hq'
    have := hq_none hh q
    unfold heavy heavyB at this; push Not at this
    exact (this hq').2

/-- One side of the failure bound at a context. -/
lemma fail_side_A (nA nB : ℕ) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hq : QB P nA nB) {s : ℕ}
    (hs : s ≤ T P) (m' : List Msg) (Pt : Transcript X ℓ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hpos : 0 < pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω))
    (hlA : ∀ q, q ∉ Pt.dom → pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧
      q ∈ (stAt P ω s).2.1.dom) < ε / nB * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω))
    (hlB : ∀ q, q ∉ Pt.dom → pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧
      q ∈ (stAt P ω s).2.2.dom) < ε / nA * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω)) :
    pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ ∃ x, qA P s m' (vA P ω s) = some x ∧
        x ∉ Pt.dom ∧ x ∈ (stAt P ω s).2.2.dom) ≤
      (ε / nA) / (1 - 2 * ε) ^ 2 * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧
        ∃ x, qA P s m' (vA P ω s) = some x) := by
  have hc := (char nA nB hnA hnB hq hs m' Pt ε hε0 hε hpos hlA hlB).2.1
  rw [pr_fiber_sup (fun ω => vA P ω s) (SAf P s)
      (fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)),
    pr_fiber_sup (fun ω => vA P ω s) (SAf P s)
      (fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)), Finset.mul_sum]
  apply Finset.sum_le_sum; intro a _
  cases hqa : qA P s m' a with
  | none =>
    calc _ ≤ pr P (fun _ => False) := by
          apply pr_mono; rintro ω ⟨⟨-, -, y, hy, -, -⟩, hv⟩
          rw [hv, hqa] at hy; cases hy
      _ = 0 := pr_false
      _ ≤ _ := mul_nonneg (by positivity) (pr_nonneg _)
  | some x =>
    by_cases hx : x ∈ Pt.dom
    · calc _ ≤ pr P (fun _ => False) := by
            apply pr_mono; rintro ω ⟨⟨-, -, y, hy, hyP, -⟩, hv⟩
            rw [hv, hqa] at hy; cases hy; exact hyP hx
        _ = 0 := pr_false
        _ ≤ _ := mul_nonneg (by positivity) (pr_nonneg _)
    · calc _ ≤ pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ vA P ω s = a ∧
              x ∈ (stAt P ω s).2.2.dom) := by
            apply pr_mono; rintro ω ⟨⟨h1, h2, y, hy, -, hyB⟩, hv⟩
            rw [hv, hqa] at hy; cases hy; exact ⟨h1, h2, hv, hyB⟩
        _ ≤ pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ vA P ω s = a) *
              ((ε / nA) / (1 - 2 * ε) ^ 2) := hc a x hx
        _ = _ := by
            rw [mul_comm]; congr 1; apply pr_congr; intro ω
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, x, by rw [h3, hqa]⟩, h3⟩
            · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩

lemma fail_side_B (nA nB : ℕ) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hq : QB P nA nB) {s : ℕ}
    (hs : s ≤ T P) (m' : List Msg) (Pt : Transcript X ℓ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (hpos : 0 < pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω))
    (hlA : ∀ q, q ∉ Pt.dom → pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧
      q ∈ (stAt P ω s).2.1.dom) < ε / nB * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω))
    (hlB : ∀ q, q ∉ Pt.dom → pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧
      q ∈ (stAt P ω s).2.2.dom) < ε / nA * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω)) :
    pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ ∃ x, qB P s m' (vB P ω s) = some x ∧
        x ∉ Pt.dom ∧ x ∈ (stAt P ω s).2.1.dom) ≤
      (ε / nB) / (1 - 2 * ε) ^ 2 * pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧
        ∃ x, qB P s m' (vB P ω s) = some x) := by
  have hc := (char nA nB hnA hnB hq hs m' Pt ε hε0 hε hpos hlA hlB).1
  rw [pr_fiber_sup (fun ω => vB P ω s) (SBf P s)
      (fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)),
    pr_fiber_sup (fun ω => vB P ω s) (SBf P s)
      (fun ω => Finset.mem_image_of_mem _ (Finset.mem_univ ω)), Finset.mul_sum]
  apply Finset.sum_le_sum; intro b _
  cases hqb : qB P s m' b with
  | none =>
    calc _ ≤ pr P (fun _ => False) := by
          apply pr_mono; rintro ω ⟨⟨-, -, y, hy, -, -⟩, hv⟩
          rw [hv, hqb] at hy; cases hy
      _ = 0 := pr_false
      _ ≤ _ := mul_nonneg (by positivity) (pr_nonneg _)
  | some x =>
    by_cases hx : x ∈ Pt.dom
    · calc _ ≤ pr P (fun _ => False) := by
            apply pr_mono; rintro ω ⟨⟨-, -, y, hy, hyP, -⟩, hv⟩
            rw [hv, hqb] at hy; cases hy; exact hyP hx
        _ = 0 := pr_false
        _ ≤ _ := mul_nonneg (by positivity) (pr_nonneg _)
    · calc _ ≤ pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ vB P ω s = b ∧
              x ∈ (stAt P ω s).2.1.dom) := by
            apply pr_mono; rintro ω ⟨⟨h1, h2, y, hy, -, hyA⟩, hv⟩
            rw [hv, hqb] at hy; cases hy; exact ⟨h1, h2, hv, hyA⟩
        _ ≤ pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω ∧ vB P ω s = b) *
              ((ε / nB) / (1 - 2 * ε) ^ 2) := hc b x hx
        _ = _ := by
            rw [mul_comm]; congr 1; apply pr_congr; intro ω
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, x, by rw [h3, hqb]⟩, h3⟩
            · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩

variable (P nA nB ε)

/-- The learner leaves step `i`'s micro-step while Alice queries. -/
def LA (i : ℕ) (ω : Ω P) : Prop := leaveK P nA nB ε (key P nA nB ε ω i) ∧
  ∃ x, qA P (sig P nA nB ε ω i).s (stAt P ω (sig P nA nB ε ω i).s).1
    (vA P ω (sig P nA nB ε ω i).s) = some x
def LB (i : ℕ) (ω : Ω P) : Prop := leaveK P nA nB ε (key P nA nB ε ω i) ∧
  ∃ x, qB P (sig P nA nB ε ω i).s (stAt P ω (sig P nA nB ε ω i).s).1
    (vB P ω (sig P nA nB ε ω i).s) = some x

variable {P nA nB ε}

lemma pr_fail_step (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hq : QB P nA nB) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (i : ℕ) :
    pr P (fun ω => failAt P nA nB ε ω i) ≤
      (ε / nA) / (1 - 2 * ε) ^ 2 * pr P (LA P nA nB ε i) +
      (ε / nB) / (1 - 2 * ε) ^ 2 * pr P (LB P nA nB ε i) := by
  apply pr_le_of_fiber (fun ω => key P nA nB ε ω i) _ _ _ _ _ (by positivity) (by positivity)
  intro ω₀
  set k := key P nA nB ε ω₀ i with hk
  have e1 : pr P (fun ω => failAt P nA nB ε ω i ∧ key P nA nB ε ω i = k) =
      pr P (fun ω => (leaveK P nA nB ε k ∧ good P k.1.s k.1.Pt ω ∧ ¬ good P (k.1.s + 1) k.1.Pt ω) ∧
        ctxK P k ω) :=
    pr_key_tr i ω₀ (fun k ω => leaveK P nA nB ε k ∧ good P k.1.s k.1.Pt ω ∧
      ¬ good P (k.1.s + 1) k.1.Pt ω)
  have e2 : pr P (fun ω => LA P nA nB ε i ω ∧ key P nA nB ε ω i = k) =
      pr P (fun ω => (leaveK P nA nB ε k ∧ ∃ x, qA P k.1.s (stAt P ω k.1.s).1 (vA P ω k.1.s) = some x) ∧
        ctxK P k ω) :=
    pr_key_tr i ω₀ (fun k ω => leaveK P nA nB ε k ∧
      ∃ x, qA P k.1.s (stAt P ω k.1.s).1 (vA P ω k.1.s) = some x)
  have e3 : pr P (fun ω => LB P nA nB ε i ω ∧ key P nA nB ε ω i = k) =
      pr P (fun ω => (leaveK P nA nB ε k ∧ ∃ x, qB P k.1.s (stAt P ω k.1.s).1 (vB P ω k.1.s) = some x) ∧
        ctxK P k ω) :=
    pr_key_tr i ω₀ (fun k ω => leaveK P nA nB ε k ∧
      ∃ x, qB P k.1.s (stAt P ω k.1.s).1 (vB P ω k.1.s) = some x)
  rw [e1, e2, e3]
  by_cases hl : leaveK P nA nB ε k
  · obtain ⟨hpos, hlA, hlB⟩ := light_of_leave hl
    have hs : k.1.s ≤ T P := sig_s_le ω₀ i
    have hA := fail_side_A nA nB hnA hnB hq hs k.2 k.1.Pt ε hε0 hε hpos hlA hlB
    have hB := fail_side_B nA nB hnA hnB hq hs k.2 k.1.Pt ε hε0 hε hpos hlA hlB
    have hK1 : (0:ℝ) ≤ (ε / nA) / (1 - 2 * ε) ^ 2 := by positivity
    have hK2 : (0:ℝ) ≤ (ε / nB) / (1 - 2 * ε) ^ 2 := by positivity
    have m1 : pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧ good P k.1.s k.1.Pt ω ∧
        ∃ x, qA P k.1.s k.2 (vA P ω k.1.s) = some x) ≤
        pr P (fun ω => (leaveK P nA nB ε k ∧ ∃ x, qA P k.1.s (stAt P ω k.1.s).1 (vA P ω k.1.s) =
          some x) ∧ ctxK P k ω) := by
      apply pr_mono; rintro ω ⟨h1, -, h3⟩
      refine ⟨⟨hl, ?_⟩, h1⟩; rw [h1.1]; exact h3
    have m2 : pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧ good P k.1.s k.1.Pt ω ∧
        ∃ x, qB P k.1.s k.2 (vB P ω k.1.s) = some x) ≤
        pr P (fun ω => (leaveK P nA nB ε k ∧ ∃ x, qB P k.1.s (stAt P ω k.1.s).1 (vB P ω k.1.s) =
          some x) ∧ ctxK P k ω) := by
      apply pr_mono; rintro ω ⟨h1, -, h3⟩
      refine ⟨⟨hl, ?_⟩, h1⟩; rw [h1.1]; exact h3
    calc _ ≤ pr P (fun ω => (ctx P k.1.s k.2 k.1.Pt ω ∧ good P k.1.s k.1.Pt ω ∧
            ∃ x, qA P k.1.s k.2 (vA P ω k.1.s) = some x ∧ x ∉ k.1.Pt.dom ∧
              x ∈ (stAt P ω k.1.s).2.2.dom) ∨
          (ctx P k.1.s k.2 k.1.Pt ω ∧ good P k.1.s k.1.Pt ω ∧
            ∃ x, qB P k.1.s k.2 (vB P ω k.1.s) = some x ∧ x ∉ k.1.Pt.dom ∧
              x ∈ (stAt P ω k.1.s).2.1.dom)) := by
          apply pr_mono; rintro ω ⟨⟨-, hg, hg'⟩, hc⟩
          have hc' : ctx P k.1.s k.2 k.1.Pt ω := hc
          rcases new_inter ω k.1.s k.1.Pt hg hg' with h | h
          · left; rw [hc'.1] at h; exact ⟨hc', hg, h⟩
          · right; rw [hc'.1] at h; exact ⟨hc', hg, h⟩
      _ ≤ _ := pr_or_le _ _
      _ ≤ _ := add_le_add (hA.trans (mul_le_mul_of_nonneg_left m1 hK1))
          (hB.trans (mul_le_mul_of_nonneg_left m2 hK2))
  · calc _ ≤ pr P (fun _ => False) := by
          apply pr_mono; rintro ω ⟨⟨h, -⟩, -⟩; exact hl h
      _ = 0 := pr_false
      _ ≤ _ := add_nonneg (mul_nonneg (by positivity) (pr_nonneg _))
          (mul_nonneg (by positivity) (pr_nonneg _))

lemma tA_count (ω : Ω P) (n : ℕ) : (stAt P ω n).2.1.length =
    ((Finset.range n).filter (fun s => ∃ x, qA P s (stAt P ω s).1 (vA P ω s) = some x)).card := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]; simp [stAt, execAt_zero]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, stAt_succ_A, List.length_append, ih]
    cases h : qA P n (stAt P ω n).1 (vA P ω n) with
    | none => simp
    | some q => rw [if_pos ⟨q, rfl⟩, Finset.card_insert_of_notMem (by simp)]; simp

lemma tB_count (ω : Ω P) (n : ℕ) : (stAt P ω n).2.2.length =
    ((Finset.range n).filter (fun s => ∃ x, qB P s (stAt P ω s).1 (vB P ω s) = some x)).card := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.filter_empty, Finset.card_empty]; simp [stAt, execAt_zero]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert, stAt_succ_B, List.length_append, ih]
    cases h : qB P n (stAt P ω n).1 (vB P ω n) with
    | none => simp
    | some q => rw [if_pos ⟨q, rfl⟩, Finset.card_insert_of_notMem (by simp)]; simp

lemma leave_inj (ω : Ω P) {i j : ℕ} (hi : leaveK P nA nB ε (key P nA nB ε ω i))
    (hij : i < j) : (sig P nA nB ε ω i).s < (sig P nA nB ε ω j).s := by
  have h1 := step_leave ω i hi
  have h2 : (sig P nA nB ε ω (i + 1)).s ≤ (sig P nA nB ε ω j).s :=
    mrun_s_mono _ _ (show i + 1 ≤ j by omega)
  rw [h1] at h2; simp only at h2; omega

lemma card_leave_le (ω : Ω P) (Q : ℕ → Prop) :
    ((Finset.range (NN P)).filter (fun i => leaveK P nA nB ε (key P nA nB ε ω i) ∧
      Q (sig P nA nB ε ω i).s)).card ≤ ((Finset.range (T P)).filter Q).card := by
  apply Finset.card_le_card_of_injOn (fun i => (sig P nA nB ε ω i).s)
  · intro i hi
    obtain ⟨hl, hQ⟩ := (Finset.mem_filter.1 hi).2
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq]
    exact ⟨hl.2.2.2, hQ⟩
  · intro i hi j hj hij
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hi hj
    simp only at hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hij (leave_inj ω hi.2.1 h).ne
    · exact absurd hij (leave_inj ω hj.2.1 h).ne'

/-- **The failure bound.** -/
theorem fail_bound (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hq : QB P nA nB) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    pr P (fun ω => ∃ i ∈ Finset.range (NN P), failAt P nA nB ε ω i) ≤ 2 * (ε / (1 - 2 * ε) ^ 2) := by
  have hSA : ∑ i ∈ Finset.range (NN P), pr P (LA P nA nB ε i) ≤ nA := by
    apply sum_pr_le; intro ω hw
    have h1 := card_leave_le (nA := nA) (nB := nB) (ε := ε) ω
      (fun s => ∃ x, qA P s (stAt P ω s).1 (vA P ω s) = some x)
    have h3 := h1.trans (le_of_eq (show _ = (stAt P ω (T P)).2.1.length by
      rw [tA_count]; congr!))
    have h2 := (tA_len hq ω hw).1
    exact Eq.trans_le (by congr!) ((Nat.cast_le (α := ℝ)).2 (h3.trans h2))
  have hSB : ∑ i ∈ Finset.range (NN P), pr P (LB P nA nB ε i) ≤ nB := by
    apply sum_pr_le; intro ω hw
    have h1 := card_leave_le (nA := nA) (nB := nB) (ε := ε) ω
      (fun s => ∃ x, qB P s (stAt P ω s).1 (vB P ω s) = some x)
    have h3 := h1.trans (le_of_eq (show _ = (stAt P ω (T P)).2.2.length by
      rw [tB_count]; congr!))
    have h2 := (tA_len hq ω hw).2
    exact Eq.trans_le (by congr!) ((Nat.cast_le (α := ℝ)).2 (h3.trans h2))
  have hnA' : (0:ℝ) < nA := by have : (1:ℝ) ≤ nA := by exact_mod_cast hnA
                               linarith
  have hnB' : (0:ℝ) < nB := by have : (1:ℝ) ≤ nB := by exact_mod_cast hnB
                               linarith
  calc _ ≤ ∑ i ∈ Finset.range (NN P), pr P (fun ω => failAt P nA nB ε ω i) := pr_exists_le _ _
    _ ≤ ∑ i ∈ Finset.range (NN P), ((ε / nA) / (1 - 2 * ε) ^ 2 * pr P (LA P nA nB ε i) +
          (ε / nB) / (1 - 2 * ε) ^ 2 * pr P (LB P nA nB ε i)) :=
        Finset.sum_le_sum fun i _ => pr_fail_step hnA hnB hq hε0 hε i
    _ = (ε / nA) / (1 - 2 * ε) ^ 2 * ∑ i ∈ Finset.range (NN P), pr P (LA P nA nB ε i) +
          (ε / nB) / (1 - 2 * ε) ^ 2 * ∑ i ∈ Finset.range (NN P), pr P (LB P nA nB ε i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (ε / nA) / (1 - 2 * ε) ^ 2 * nA + (ε / nB) / (1 - 2 * ε) ^ 2 * nB := by
        have hK1 : (0:ℝ) ≤ (ε / nA) / (1 - 2 * ε) ^ 2 := by positivity
        have hK2 : (0:ℝ) ≤ (ε / nB) / (1 - 2 * ε) ^ 2 := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left hSA hK1) (mul_le_mul_of_nonneg_left hSB hK2)
    _ = 2 * (ε / (1 - 2 * ε) ^ 2) := by
        field_simp
        ring

end KAQROM.BM

-- ===== Exc =====

/-! The exceptional event: the learner halts, or ends with a large bad mass. -/

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
variable {P : ClassicalProtocol X ℓ Msg} {nA nB : ℕ} {ε : ℝ}

variable (P nA nB ε)

def Fail (ω : Ω P) : Prop := ∃ i ∈ Finset.range (NN P), failAt P nA nB ε ω i

/-- Conditional probability of the bad event at a key. -/
noncomputable def gK (k : St X ℓ × List Msg) : ℝ :=
  pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧ ¬ good P k.1.s k.1.Pt ω) / pr P (ctx P k.1.s k.2 k.1.Pt)

def doneBad (β : ℝ) (i : ℕ) (ω : Ω P) : Prop :=
  doneK P nA nB ε (key P nA nB ε ω i) ∧ β < gK P (key P nA nB ε ω i)

def Exc (β : ℝ) (ω : Ω P) : Prop :=
  ∃ i ∈ Finset.range (NN P), haltK P (key P nA nB ε ω i) ∨ doneBad P nA nB ε β i ω

variable {P nA nB ε}

/-- A non-good point of a running context forces an earlier failure. -/
lemma fail_of_bad (i : ℕ) (hi : i < NN P) (ω₀ ω : Ω P)
    (hrun : (key P nA nB ε ω₀ i).1.f = Flag.run)
    (hc : ctxK P (key P nA nB ε ω₀ i) ω)
    (hb : ¬ good P (key P nA nB ε ω₀ i).1.s (key P nA nB ε ω₀ i).1.Pt ω) :
    key P nA nB ε ω i = key P nA nB ε ω₀ i ∧ Fail P nA nB ε ω := by
  have hk := (key_char ω₀ ω i).2 hc
  refine ⟨hk, ?_⟩
  have hs : sig P nA nB ε ω i = (key P nA nB ε ω₀ i).1 := congrArg Prod.fst hk
  rw [← hs] at hrun hb
  rcases propagate ω i hrun with h | ⟨j, hj, hf⟩
  · exact absurd h hb
  · exact ⟨j, Finset.mem_range.2 (by omega), hf⟩

lemma ctx_split (s : ℕ) (m' : List Msg) (Pt : Transcript X ℓ) :
    pr P (ctx P s m' Pt) = pr P (fun ω => ctx P s m' Pt ω ∧ good P s Pt ω) +
      pr P (fun ω => ctx P s m' Pt ω ∧ ¬ good P s Pt ω) := pr_split _ _

lemma halt_step (i : ℕ) (hi : i < NN P) :
    pr P (fun ω => haltK P (key P nA nB ε ω i)) ≤
      2 * pr P (fun ω => haltK P (key P nA nB ε ω i) ∧ Fail P nA nB ε ω) := by
  have := pr_le_of_fiber (P := P) (fun ω => key P nA nB ε ω i) (fun ω => haltK P (key P nA nB ε ω i))
    (fun ω => haltK P (key P nA nB ε ω i) ∧ Fail P nA nB ε ω) (fun _ => False) 2 0 (by norm_num)
    le_rfl ?_
  · simpa using this
  intro ω₀
  set k := key P nA nB ε ω₀ i with hk
  have e1 : pr P (fun ω => haltK P (key P nA nB ε ω i) ∧ key P nA nB ε ω i = k) =
      pr P (fun ω => haltK P k ∧ ctxK P k ω) := pr_key_tr i ω₀ (fun k _ => haltK P k)
  rw [e1, zero_mul, add_zero]
  by_cases hh : haltK P k
  · have e2 : pr P (fun ω => haltK P k ∧ ctxK P k ω) = pr P (ctx P k.1.s k.2 k.1.Pt) :=
      pr_congr fun ω => by simp [hh, ctxK]
    rw [e2]
    have hred := hh.2; unfold red at hred
    have hsplit := ctx_split (P := P) k.1.s k.2 k.1.Pt
    have hm : pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧ ¬ good P k.1.s k.1.Pt ω) ≤
        pr P (fun ω => (haltK P (key P nA nB ε ω i) ∧ Fail P nA nB ε ω) ∧ key P nA nB ε ω i = k) := by
      apply pr_mono; rintro ω ⟨hc, hb⟩
      obtain ⟨hk', hf⟩ := fail_of_bad i hi ω₀ ω hh.1 hc hb
      exact ⟨⟨by rw [hk']; exact hh, hf⟩, hk'⟩
    linarith
  · calc pr P (fun ω => haltK P k ∧ ctxK P k ω) ≤ pr P (fun _ => False) := by
          apply pr_mono; rintro ω ⟨h, -⟩; exact hh h
      _ = 0 := pr_false
      _ ≤ _ := mul_nonneg (by norm_num) (pr_nonneg _)

lemma done_step (β : ℝ) (hβ : 0 < β) (i : ℕ) (hi : i < NN P) :
    pr P (doneBad P nA nB ε β i) ≤
      (1 / β) * pr P (fun ω => doneK P nA nB ε (key P nA nB ε ω i) ∧ Fail P nA nB ε ω) := by
  have := pr_le_of_fiber (P := P) (fun ω => key P nA nB ε ω i) (doneBad P nA nB ε β i)
    (fun ω => doneK P nA nB ε (key P nA nB ε ω i) ∧ Fail P nA nB ε ω) (fun _ => False) (1 / β) 0
    (by positivity) le_rfl ?_
  · simpa using this
  intro ω₀
  set k := key P nA nB ε ω₀ i with hk
  have e1 : pr P (fun ω => doneBad P nA nB ε β i ω ∧ key P nA nB ε ω i = k) =
      pr P (fun ω => (doneK P nA nB ε k ∧ β < gK P k) ∧ ctxK P k ω) :=
    pr_key_tr i ω₀ (fun k _ => doneK P nA nB ε k ∧ β < gK P k)
  rw [e1, zero_mul, add_zero]
  by_cases hh : doneK P nA nB ε k ∧ β < gK P k
  · have e2 : pr P (fun ω => (doneK P nA nB ε k ∧ β < gK P k) ∧ ctxK P k ω) =
        pr P (ctx P k.1.s k.2 k.1.Pt) := pr_congr fun ω => by simp [hh, ctxK]
    rw [e2]
    have hg := hh.2; unfold gK at hg
    set C := pr P (ctx P k.1.s k.2 k.1.Pt)
    set Nb := pr P (fun ω => ctx P k.1.s k.2 k.1.Pt ω ∧ ¬ good P k.1.s k.1.Pt ω)
    have hC0 : 0 ≤ C := pr_nonneg _
    have hCpos : 0 < C := by
      rcases hC0.lt_or_eq with h | h
      · exact h
      · rw [← h, div_zero] at hg; linarith
    have hNb : β * C < Nb := by rw [lt_div_iff₀ hCpos] at hg; linarith
    have hm : Nb ≤ pr P (fun ω => (doneK P nA nB ε (key P nA nB ε ω i) ∧ Fail P nA nB ε ω) ∧
        key P nA nB ε ω i = k) := by
      apply pr_mono; rintro ω ⟨hc, hb⟩
      obtain ⟨hk', hf⟩ := fail_of_bad i hi ω₀ ω hh.1.1 hc hb
      exact ⟨⟨by rw [hk']; exact hh.1, hf⟩, hk'⟩
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hβ]
    nlinarith
  · calc pr P (fun ω => (doneK P nA nB ε k ∧ β < gK P k) ∧ ctxK P k ω) ≤ pr P (fun _ => False) := by
          apply pr_mono; rintro ω ⟨h, -⟩; exact hh h
      _ = 0 := pr_false
      _ ≤ _ := mul_nonneg (by positivity) (pr_nonneg _)

/-- Final arithmetic. -/
lemma arith (A B F e α β : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hAB : A + B ≤ F)
    (hF : F ≤ 2 * (e / (1 - 2 * e) ^ 2)) (he0 : 0 < e) (he : e < 1 / 10) (heab : e ≤ α * β)
    (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1) :
    2 * A + (1 / β) * B ≤ 9 * α := by
  have h64 : (16 / 25 : ℝ) < (1 - 2 * e) ^ 2 := by nlinarith
  have hF' : F ≤ 25 / 8 * e := by
    have : e / (1 - 2 * e) ^ 2 ≤ e / (16 / 25) :=
      div_le_div_of_nonneg_left he0.le (by norm_num) h64.le
    linarith
  by_cases hb : 1 / 2 ≤ β
  · have : (1 / β) * B ≤ 2 * B := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hβ]; nlinarith
    nlinarith
  · push Not at hb
    have h2 : 2 * A ≤ (1 / β) * A := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hβ]; nlinarith
    have h3 : (1 / β) * (A + B) ≤ (1 / β) * (25 / 8 * (α * β)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (1 / β) * (25 / 8 * (α * β)) = 25 / 8 * α := by field_simp
    nlinarith

theorem exc_bound (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hq : QB P nA nB) (hε0 : 0 < ε)
    (hε : ε < 1 / 10) (α β : ℝ) (hα : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hβ1 : β < 1)
    (hεab : ε ≤ α * β) : pr P (Exc P nA nB ε β) ≤ 9 * α := by
  set S := Finset.range (NN P)
  set A := ∑ i ∈ S, pr P (fun ω => haltK P (key P nA nB ε ω i) ∧ Fail P nA nB ε ω)
  set B := ∑ i ∈ S, pr P (fun ω => doneK P nA nB ε (key P nA nB ε ω i) ∧ Fail P nA nB ε ω)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => pr_nonneg _
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => pr_nonneg _
  have hAB : A + B ≤ pr P (Fail P nA nB ε) := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ i ∈ S, pr P (fun ω => (haltK P (key P nA nB ε ω i) ∨
          doneK P nA nB ε (key P nA nB ε ω i)) ∧ Fail P nA nB ε ω) := by
          apply Finset.sum_congr rfl; intro i _
          rw [pr_split (fun ω => (haltK P (key P nA nB ε ω i) ∨
            doneK P nA nB ε (key P nA nB ε ω i)) ∧ Fail P nA nB ε ω)
            (fun ω => haltK P (key P nA nB ε ω i))]
          congr 1
          · apply pr_congr; intro ω; tauto
          · apply pr_congr; intro ω
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨⟨Or.inr h1, h2⟩, fun h => h1.2.1 h.2⟩
            · rintro ⟨⟨h1 | h1, h2⟩, h3⟩
              · exact absurd h1 h3
              · exact ⟨h1, h2⟩
      _ ≤ _ := sum_pr_disj S _ _ (fun ω => Eq.trans_le (by congr!)
          (terminal_unique (nA := nA) (nB := nB) (ε := ε) ω))
  have hF := fail_bound hnA hnB hq hε0 (by linarith)
  have key1 : pr P (Exc P nA nB ε β) ≤ 2 * A + (1 / β) * B := by
    calc pr P (Exc P nA nB ε β) ≤ ∑ i ∈ S, pr P (fun ω => haltK P (key P nA nB ε ω i) ∨
          doneBad P nA nB ε β i ω) := pr_exists_le _ _
      _ ≤ ∑ i ∈ S, (pr P (fun ω => haltK P (key P nA nB ε ω i)) +
          pr P (doneBad P nA nB ε β i)) := Finset.sum_le_sum fun i _ => pr_or_le _ _
      _ ≤ ∑ i ∈ S, (2 * pr P (fun ω => haltK P (key P nA nB ε ω i) ∧ Fail P nA nB ε ω) +
          (1 / β) * pr P (fun ω => doneK P nA nB ε (key P nA nB ε ω i) ∧ Fail P nA nB ε ω)) :=
          Finset.sum_le_sum fun i hi => add_le_add (halt_step i (Finset.mem_range.1 hi))
            (done_step β hβ i (Finset.mem_range.1 hi))
      _ = 2 * A + (1 / β) * B := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  exact key1.trans (arith A B _ ε α β hA0 hB0 hAB hF hε0 hε hεab hα hα1 hβ hβ1)

end KAQROM.BM

-- ===== Dist =====

/-! Finitely supported distributions of the statement, in terms of `pr`. -/

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
variable {P : ClassicalProtocol X ℓ Msg}

lemma sum3 (f : Oracle X ℓ → P.RndA → P.RndB → ℝ) :
    ∑ H, ∑ rA, ∑ rB, f H rA rB = ∑ ω : Ω P, f ω.1 ω.2.1 ω.2.2 := by
  symm; rw [Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro H _
  rw [Fintype.sum_prod_type]

lemma exec_eq (ω : Ω P) : P.exec ω.1 ω.2.1 ω.2.2 = stAt P ω (T P) := (execAt_T _ _ _ _).symm

variable (P)

/-- The conditioning event `{M = m, L^H(m) = h}`. -/
def Cond (L : QueryTree (List Msg) X ℓ) (m : List Msg) (h : PartialOracle X ℓ) (ω : Ω P) : Prop :=
  (stAt P ω (T P)).1 = m ∧ L.output ω.1 m = h

/-- Both final views. -/
def views (ω : Ω P) : (P.RndA × Transcript X ℓ) × (P.RndB × Transcript X ℓ) :=
  (vA P ω (T P), vB P ω (T P))

variable {P}
variable (L : QueryTree (List Msg) X ℓ) (m : List Msg) (h : PartialOracle X ℓ)

lemma probMH_eq : P.probMH L m h = pr P (Cond P L m h) := by
  unfold ClassicalProtocol.probMH; rw [sum3]; unfold pr
  apply Finset.sum_congr rfl; intro ω _
  rw [exec_eq]
  by_cases hc : (stAt P ω (T P)).1 = m ∧ L.output ω.1 m = h
  · rw [if_pos hc, if_pos (show Cond P L m h ω from hc)]; rfl
  · rw [if_neg hc, if_neg (show ¬ Cond P L m h ω from hc)]

lemma muAB_apply (z : (P.RndA × Transcript X ℓ) × (P.RndB × Transcript X ℓ)) :
    P.muAB L m h z = (P.probMH L m h)⁻¹ * pr P (fun ω => Cond P L m h ω ∧ views P ω = z) := by
  unfold ClassicalProtocol.muAB
  rw [Finsupp.smul_apply, smul_eq_mul]
  congr 1
  simp only [Finsupp.finsetSum_apply]
  rw [sum3]; unfold pr
  apply Finset.sum_congr rfl; intro ω _
  rw [exec_eq]
  dsimp only
  by_cases hc : (stAt P ω (T P)).1 = m ∧ L.output ω.1 m = h
  · rw [if_pos hc, Finsupp.single_apply]
    by_cases hv : views P ω = z
    · rw [if_pos (by rw [← hv]; rfl), if_pos (show Cond P L m h ω ∧ views P ω = z from ⟨hc, hv⟩)]
      rfl
    · rw [if_neg (by intro e; apply hv; rw [← e]; rfl),
        if_neg (show ¬ (Cond P L m h ω ∧ views P ω = z) from fun h' => hv h'.2)]
  · rw [if_neg hc, if_neg (show ¬ (Cond P L m h ω ∧ views P ω = z) from fun h' => hc h'.1)]; rfl

lemma muAB_support_sub :
    (P.muAB L m h).support ⊆ Finset.univ.image (views P) := by
  intro z hz
  rw [Finsupp.mem_support_iff, muAB_apply] at hz
  by_contra hn
  apply hz
  have : pr P (fun ω => Cond P L m h ω ∧ views P ω = z) = 0 := by
    rw [← pr_false (P := P)]; apply pr_congr; intro ω
    simp only [iff_false, not_and]; intro _ e
    exact hn (e ▸ Finset.mem_image_of_mem _ (Finset.mem_univ ω))
  rw [this, mul_zero]

lemma muA_apply (a : P.RndA × Transcript X ℓ) :
    P.muA L m h a = (P.probMH L m h)⁻¹ * pr P (fun ω => Cond P L m h ω ∧ vA P ω (T P) = a) := by
  unfold ClassicalProtocol.muA
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  rw [Finset.sum_subset (muAB_support_sub L m h)]
  · rw [pr_fiber (views P), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    dsimp only
    rw [Finsupp.single_apply, muAB_apply]
    by_cases hz : z.1 = a
    · rw [if_pos hz]; congr 1; apply pr_congr; intro ω
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [← hz, ← h2]; rfl⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rw [if_neg hz]
      have : pr P (fun ω => (Cond P L m h ω ∧ vA P ω (T P) = a) ∧ views P ω = z) = 0 := by
        rw [← pr_false (P := P)]; apply pr_congr; intro ω
        simp only [iff_false, not_and]; rintro ⟨_, h2⟩ h3
        apply hz; rw [← h3, ← h2]; rfl
      rw [this, mul_zero]
  · intro z _ hz
    rw [Finsupp.notMem_support_iff] at hz
    dsimp only; rw [hz, Finsupp.single_zero, Finsupp.zero_apply]

lemma muB_apply (b : P.RndB × Transcript X ℓ) :
    P.muB L m h b = (P.probMH L m h)⁻¹ * pr P (fun ω => Cond P L m h ω ∧ vB P ω (T P) = b) := by
  unfold ClassicalProtocol.muB
  rw [Finsupp.sum_apply]
  unfold Finsupp.sum
  rw [Finset.sum_subset (muAB_support_sub L m h)]
  · rw [pr_fiber (views P), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    dsimp only
    rw [Finsupp.single_apply, muAB_apply]
    by_cases hz : z.2 = b
    · rw [if_pos hz]; congr 1; apply pr_congr; intro ω
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by rw [← hz, ← h2]; rfl⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rw [if_neg hz]
      have : pr P (fun ω => (Cond P L m h ω ∧ vB P ω (T P) = b) ∧ views P ω = z) = 0 := by
        rw [← pr_false (P := P)]; apply pr_congr; intro ω
        simp only [iff_false, not_and]; rintro ⟨_, h2⟩ h3
        apply hz; rw [← h3, ← h2]; rfl
      rw [this, mul_zero]
  · intro z _ hz
    rw [Finsupp.notMem_support_iff] at hz
    dsimp only; rw [hz, Finsupp.single_zero, Finsupp.zero_apply]

lemma prodDist_apply {α β : Type} (μ : α →₀ ℝ) (ν : β →₀ ℝ) (a : α) (b : β) :
    prodDist μ ν (a, b) = μ a * ν b := by
  unfold prodDist
  rw [Finsupp.sum_apply]; unfold Finsupp.sum
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply, Prod.mk.injEq]
  by_cases ha : a ∈ μ.support
  · rw [Finset.sum_eq_single a]
    · by_cases hb : b ∈ ν.support
      · rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro h'; exact absurd hb h'
      · rw [Finsupp.notMem_support_iff] at hb
        rw [hb, mul_zero]; apply Finset.sum_eq_zero; intro b' _
        split_ifs with h'
        · rw [h'.2, hb, mul_zero]
        · rfl
    · intro a' _ ha'; apply Finset.sum_eq_zero; intro b' _; simp [ha']
    · intro h'; exact absurd ha h'
  · rw [Finsupp.notMem_support_iff] at ha
    rw [ha, zero_mul]; apply Finset.sum_eq_zero; intro a' _; apply Finset.sum_eq_zero; intro b' _
    split_ifs with h'
    · rw [h'.1, ha, zero_mul]
    · rfl

lemma tvDist_eq {α : Type} (μ ν : α →₀ ℝ) (S : Finset α) (hμ : μ.support ⊆ S)
    (hν : ν.support ⊆ S) : tvDist μ ν = 1 / 2 * ∑ z ∈ S, |μ z - ν z| := by
  unfold tvDist
  rw [Finsupp.sum_of_support_subset (μ - ν) ((Finsupp.support_sub).trans
    (Finset.union_subset hμ hν)) (fun _ v => |v|) (fun _ _ => abs_zero)]
  simp [Finsupp.sub_apply]

/-! ### Real inequalities -/

lemma seldep {α β : Type} (SA : Finset α) (SB : Finset β) (μ : α → β → ℝ) (uA : α → ℝ)
    (uB : β → ℝ) (huA : ∑ a ∈ SA, uA a = 1) (huB : ∑ b ∈ SB, uB b = 1) (huA0 : ∀ a, 0 ≤ uA a)
    (hμ1 : ∑ a ∈ SA, ∑ b ∈ SB, μ a b = 1) (hμ0 : ∀ a b, 0 ≤ μ a b) :
    ∑ a ∈ SA, ∑ b ∈ SB, |μ a b - (∑ b' ∈ SB, μ a b') * (∑ a' ∈ SA, μ a' b)| ≤
      3 * ∑ a ∈ SA, ∑ b ∈ SB, |μ a b - uA a * uB b| := by
  set D := ∑ a ∈ SA, ∑ b ∈ SB, |μ a b - uA a * uB b|
  set μA := fun a => ∑ b' ∈ SB, μ a b'
  set μB := fun b => ∑ a' ∈ SA, μ a' b
  have hμB0 : ∀ b, 0 ≤ μB b := fun b => Finset.sum_nonneg fun a _ => hμ0 a b
  have hμB1 : ∑ b ∈ SB, μB b = 1 := by simp only [μB]; rw [Finset.sum_comm]; exact hμ1
  have dA : ∑ a ∈ SA, |μA a - uA a| ≤ D := by
    apply Finset.sum_le_sum; intro a _
    have : μA a - uA a = ∑ b ∈ SB, (μ a b - uA a * uB b) := by
      simp only [μA]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum, huB, mul_one]
    rw [this]; exact Finset.abs_sum_le_sum_abs _ _
  have dB : ∑ b ∈ SB, |μB b - uB b| ≤ D := by
    simp only [D]; rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro b _
    have : μB b - uB b = ∑ a ∈ SA, (μ a b - uA a * uB b) := by
      simp only [μB]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, huA, one_mul]
    rw [this]; exact Finset.abs_sum_le_sum_abs _ _
  have hprod : ∑ a ∈ SA, ∑ b ∈ SB, |uA a * uB b - μA a * μB b| ≤
      ∑ a ∈ SA, |μA a - uA a| + ∑ b ∈ SB, |μB b - uB b| := by
    calc _ ≤ ∑ a ∈ SA, ∑ b ∈ SB, (|μA a - uA a| * μB b + uA a * |μB b - uB b|) := by
          apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
          have e : uA a * uB b - μA a * μB b = -((μA a - uA a) * μB b + uA a * (μB b - uB b)) := by
            ring
          rw [e, abs_neg]
          calc _ ≤ |(μA a - uA a) * μB b| + |uA a * (μB b - uB b)| := abs_add_le _ _
            _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (hμB0 b), abs_of_nonneg (huA0 a)]
      _ = ∑ a ∈ SA, (|μA a - uA a| * ∑ b ∈ SB, μB b + uA a * ∑ b ∈ SB, |μB b - uB b|) := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ = (∑ a ∈ SA, |μA a - uA a|) * 1 + 1 * ∑ b ∈ SB, |μB b - uB b| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hμB1, huA]
      _ = _ := by rw [mul_one, one_mul]
  calc _ ≤ ∑ a ∈ SA, ∑ b ∈ SB, (|μ a b - uA a * uB b| + |uA a * uB b - μA a * μB b|) := by
        apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
        exact abs_sub_le _ _ _
    _ = D + ∑ a ∈ SA, ∑ b ∈ SB, |uA a * uB b - μA a * μB b| := by
        simp only [D]; rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_add_distrib]
    _ ≤ 3 * D := by linarith

lemma good_close {α β : Type} (SA : Finset α) (SB : Finset β) (E G : α → β → ℝ) (c p : ℝ)
    (hE : ∑ a ∈ SA, ∑ b ∈ SB, E a b = c) (hG : ∑ a ∈ SA, ∑ b ∈ SB, G a b = p)
    (hp : 0 < p) (hpc : p ≤ c) (hG0 : ∀ a b, 0 ≤ G a b) (hGE : ∀ a b, G a b ≤ E a b) :
    ∑ a ∈ SA, ∑ b ∈ SB, |E a b / c - G a b / p| ≤ 2 * ((c - p) / c) := by
  have hc : 0 < c := lt_of_lt_of_le hp hpc
  have hk : 0 ≤ 1 / p - 1 / c := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hp hpc
  calc _ ≤ ∑ a ∈ SA, ∑ b ∈ SB, ((E a b - G a b) / c + G a b * (1 / p - 1 / c)) := by
        apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
        have e : E a b / c - G a b / p = (E a b - G a b) / c - G a b * (1 / p - 1 / c) := by
          field_simp; ring
        rw [e]
        calc _ ≤ |(E a b - G a b) / c| + |G a b * (1 / p - 1 / c)| := abs_sub _ _
          _ = _ := by
            rw [abs_of_nonneg (div_nonneg (sub_nonneg.2 (hGE a b)) hc.le),
              abs_of_nonneg (mul_nonneg (hG0 a b) hk)]
    _ = (c - p) / c + p * (1 / p - 1 / c) := by
        rw [← hE, ← hG]
        simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib]
    _ = 2 * ((c - p) / c) := by field_simp; ring

end KAQROM.BM

-- ===== Final =====

namespace KAQROM.BM
open Classical ClassicalProtocol

set_option linter.unusedSectionVars false

variable {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
variable {P : ClassicalProtocol X ℓ Msg} {nA nB : ℕ} {ε : ℝ}

lemma pr_fiber2 (E : Ω P → Prop) : pr P E = ∑ a ∈ SAf P (T P), ∑ b ∈ SBf P (T P),
    pr P (fun ω => E ω ∧ vA P ω (T P) = a ∧ vB P ω (T P) = b) := by
  rw [pr_fiber_sup (views P) (SAf P (T P) ×ˢ SBf P (T P))
    (fun ω => Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω),
      Finset.mem_image_of_mem _ (Finset.mem_univ ω)⟩), Finset.sum_product]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
  apply pr_congr; intro ω; simp [views, Prod.ext_iff]

/-- Facts about the final learner state of a non-exceptional sample point. -/
lemma final_state (β : ℝ) (ω : Ω P) (hne : ¬ Exc P nA nB ε β ω) :
    ∃ i, doneK P nA nB ε (key P nA nB ε ω i) ∧ gK P (key P nA nB ε ω i) ≤ β ∧
      (sig P nA nB ε ω (NN P)).Pt = (key P nA nB ε ω i).1.Pt ∧
      (key P nA nB ε ω i).1.s = T P ∧ (key P nA nB ε ω i).2 = mT P ω ∧ i < NN P := by
  obtain ⟨i, hi, hhd⟩ := terminal_exists (nA := nA) (nB := nB) (ε := ε) ω
  have hd : doneK P nA nB ε (key P nA nB ε ω i) := by
    rcases hhd with h | h
    · exact absurd ⟨i, Finset.mem_range.2 hi, Or.inl h⟩ hne
    · exact h
  have hg : gK P (key P nA nB ε ω i) ≤ β := by
    by_contra h; push Not at h
    exact hne ⟨i, Finset.mem_range.2 hi, Or.inr ⟨hd, h⟩⟩
  have hs : (key P nA nB ε ω i).1.s = T P := by
    have := hd.2.2.2; have := sig_s_le (nA := nA) (nB := nB) (ε := ε) ω i
    simp only [key] at *; omega
  refine ⟨i, hd, hg, ?_, hs, ?_, hi⟩
  · have h1 := step_done ω i hd
    have h2 : sig P nA nB ε ω (NN P) = sig P nA nB ε ω (i + 1) := by
      unfold sig; apply mrun_stuck _ _ (show i + 1 ≤ NN P by omega)
      show (sig P nA nB ε ω (i + 1)).f ≠ Flag.run
      rw [h1]; simp
    rw [h2, h1]; rfl
  · simp only [key] at hs ⊢; rw [hs, pre_stAt ω le_rfl]; rfl

lemma cond_iff (ω : Ω P) (i : ℕ) (hi : i < NN P) (hd : doneK P nA nB ε (key P nA nB ε ω i))
    (hs : (key P nA nB ε ω i).1.s = T P) (hm : (key P nA nB ε ω i).2 = mT P ω)
    (ω' : Ω P) :
    Cond P (learner P nA nB ε) (mT P ω) ((key P nA nB ε ω i).1.Pt.toPartial) ω' ↔
      ctx P (T P) (mT P ω) (key P nA nB ε ω i).1.Pt ω' := by
  set Pt := (key P nA nB ε ω i).1.Pt with hPt
  have hPtle : Pt.Le ω.1 := sig_le ω i
  unfold Cond
  rw [output_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun p hp => ?_⟩
    have hQ := mrun_le (P := P) (nA := nA) (nB := nB) (ε := ε) (mT P ω) ω'.1 (NN P)
    have e1 := congrFun h2 p.1
    rw [toPartial_of_le hQ, toPartial_of_le hPtle] at e1
    have hp1 : p.1 ∈ Pt.dom := mem_dom.2 ⟨p, hp, rfl⟩
    rw [if_pos hp1] at e1
    split_ifs at e1 with hq1
    · simp only [Option.some.injEq] at e1; rw [e1, hPtle p hp]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hc : ctxK P (key P nA nB ε ω i) ω' := by
      unfold ctxK; rw [hs, hm]; exact ⟨h1, h2⟩
    have hk := (key_char ω ω' i).2 hc
    have hmT : mT P ω' = mT P ω := h1
    have hd' : doneK P nA nB ε (key P nA nB ε ω' i) := by rw [hk]; exact hd
    have h3 := step_done ω' i hd'
    have h4 : sig P nA nB ε ω' (NN P) = sig P nA nB ε ω' (i + 1) := by
      unfold sig; apply mrun_stuck _ _ (show i + 1 ≤ NN P by omega)
      show (sig P nA nB ε ω' (i + 1)).f ≠ Flag.run
      rw [h3]; simp
    have h5 : (sig P nA nB ε ω' (NN P)).Pt = Pt := by
      rw [h4, h3]; simp only; rw [hPt, ← hk]; rfl
    rw [← hmT]
    show (sig P nA nB ε ω' (NN P)).Pt.toPartial = Pt.toPartial
    rw [h5]

lemma cqA_eq (L : QueryTree (List Msg) X ℓ) (m : List Msg) (h : PartialOracle X ℓ) (x : X) :
    P.condQueriedA L m h x = (P.probMH L m h)⁻¹ *
      pr P (fun ω => Cond P L m h ω ∧ x ∈ (stAt P ω (T P)).2.1.dom) := by
  unfold ClassicalProtocol.condQueriedA
  congr 1
  rw [sum3]; unfold pr
  apply Finset.sum_congr rfl; intro ω _
  rw [exec_eq]
  by_cases hc : (stAt P ω (T P)).1 = m ∧ L.output ω.1 m = h ∧ x ∈ (stAt P ω (T P)).2.1.dom
  · rw [if_pos hc, if_pos (show Cond P L m h ω ∧ x ∈ (stAt P ω (T P)).2.1.dom from
      ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩)]; rfl
  · rw [if_neg hc, if_neg (show ¬ (Cond P L m h ω ∧ x ∈ (stAt P ω (T P)).2.1.dom) from
      fun h' => hc ⟨h'.1.1, h'.1.2, h'.2⟩)]

lemma cqB_eq (L : QueryTree (List Msg) X ℓ) (m : List Msg) (h : PartialOracle X ℓ) (x : X) :
    P.condQueriedB L m h x = (P.probMH L m h)⁻¹ *
      pr P (fun ω => Cond P L m h ω ∧ x ∈ (stAt P ω (T P)).2.2.dom) := by
  unfold ClassicalProtocol.condQueriedB
  congr 1
  rw [sum3]; unfold pr
  apply Finset.sum_congr rfl; intro ω _
  rw [exec_eq]
  by_cases hc : (stAt P ω (T P)).1 = m ∧ L.output ω.1 m = h ∧ x ∈ (stAt P ω (T P)).2.2.dom
  · rw [if_pos hc, if_pos (show Cond P L m h ω ∧ x ∈ (stAt P ω (T P)).2.2.dom from
      ⟨⟨hc.1, hc.2.1⟩, hc.2.2⟩)]; rfl
  · rw [if_neg hc, if_neg (show ¬ (Cond P L m h ω ∧ x ∈ (stAt P ω (T P)).2.2.dom) from
      fun h' => hc ⟨h'.1.1, h'.1.2, h'.2⟩)]

/-- The final context of a non-exceptional point, with all the facts needed. -/
lemma final_ctx (β : ℝ) (ω : Ω P) (hne : ¬ Exc P nA nB ε β ω) :
    ∃ Pt : Transcript X ℓ, Pt.Le ω.1 ∧
      (learner P nA nB ε).output ω.1 (mT P ω) = Pt.toPartial ∧
      (∀ ω', Cond P (learner P nA nB ε) (mT P ω) Pt.toPartial ω' ↔ ctx P (T P) (mT P ω) Pt ω') ∧
      ¬ red P (T P) (mT P ω) Pt ∧ hq P nA nB ε (T P) (mT P ω) Pt = none ∧
      pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ ¬ good P (T P) Pt ω') /
        pr P (ctx P (T P) (mT P ω) Pt) ≤ β := by
  obtain ⟨i, hd, hg, hfin, hs, hm, hi⟩ := final_state β ω hne
  refine ⟨(key P nA nB ε ω i).1.Pt, sig_le ω i, ?_, cond_iff ω i hi hd hs hm, ?_, ?_, ?_⟩
  · rw [output_eq]; show (sig P nA nB ε ω (NN P)).Pt.toPartial = _; rw [hfin]
  · have := hd.2.1; rw [hs, hm] at this; exact this
  · have := hd.2.2.1; rw [hs, hm] at this; exact this
  · have := hg; unfold gK at this; rw [hs, hm] at this; exact this

/-- **Item (iii) at a non-exceptional point.** -/
lemma cq_le (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hε0 : 0 < ε) (ε' : ℝ) (hεε : ε ≤ ε') (β : ℝ)
    (ω : Ω P) (hne : ¬ Exc P nA nB ε β ω) (x : X)
    (hx : (learner P nA nB ε).output ω.1 (mT P ω) x = none) :
    P.condQueriedA (learner P nA nB ε) (mT P ω) ((learner P nA nB ε).output ω.1 (mT P ω)) x <
        ε' / nB + β ∧
      P.condQueriedB (learner P nA nB ε) (mT P ω) ((learner P nA nB ε).output ω.1 (mT P ω)) x <
        ε' / nA + β := by
  obtain ⟨Pt, hle, hout, hC, hred, hhq, hg⟩ := final_ctx β ω hne
  rw [hout] at hx ⊢
  have hxP : x ∉ Pt.dom := by
    intro h'; rw [toPartial_of_le hle, if_pos h'] at hx; exact Option.some_ne_none _ hx
  set c := pr P (ctx P (T P) (mT P ω) Pt) with hcdef
  set p := pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ good P (T P) Pt ω') with hpdef
  have hprob : P.probMH (learner P nA nB ε) (mT P ω) Pt.toPartial = c := by
    rw [probMH_eq]; exact pr_congr hC
  unfold red at hred; push Not at hred
  have hc0 : 0 ≤ c := pr_nonneg _
  have hp : 0 < p := by linarith
  have hpc : p ≤ c := pr_mono fun ω' h' => h'.1
  have hc : 0 < c := lt_of_lt_of_le hp hpc
  have hsplit := ctx_split (P := P) (T P) (mT P ω) Pt
  have hnot := hq_none hhq x
  unfold heavy heavyA heavyB at hnot; push Not at hnot
  obtain ⟨hlA, hlB⟩ := hnot hxP
  have hnA' : (0:ℝ) < nA := by have : (1:ℝ) ≤ nA := by exact_mod_cast hnA
                               linarith
  have hnB' : (0:ℝ) < nB := by have : (1:ℝ) ≤ nB := by exact_mod_cast hnB
                               linarith
  have hgc : (c - p) / c ≤ β := by
    have : pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ ¬ good P (T P) Pt ω') = c - p := by
      linarith
    rw [← this]; exact hg
  constructor
  · rw [cqA_eq, hprob]
    have e1 : pr P (fun ω' => Cond P (learner P nA nB ε) (mT P ω) Pt.toPartial ω' ∧
        x ∈ (stAt P ω' (T P)).2.1.dom) ≤
        pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ good P (T P) Pt ω' ∧
          x ∈ (stAt P ω' (T P)).2.1.dom) + (c - p) := by
      rw [pr_split _ (fun ω' => good P (T P) Pt ω')]
      apply add_le_add
      · apply pr_mono; rintro ω' ⟨⟨h1, h2⟩, h3⟩; exact ⟨(hC ω').1 h1, h3, h2⟩
      · rw [show c - p = pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ ¬ good P (T P) Pt ω') by
          linarith]
        apply pr_mono; rintro ω' ⟨⟨h1, -⟩, h3⟩; exact ⟨(hC ω').1 h1, h3⟩
    have e2 : c⁻¹ * (ε / nB * p + (c - p)) ≤ ε' / nB + β := by
      rw [mul_add, ← div_eq_inv_mul (c - p)]
      have : c⁻¹ * (ε / nB * p) ≤ ε' / nB := by
        rw [inv_mul_le_iff₀ hc]
        have h1 : ε / nB ≤ ε' / nB := div_le_div_of_nonneg_right hεε hnB'.le
        have h2 : 0 ≤ ε / nB := by positivity
        nlinarith
      linarith
    calc c⁻¹ * _ ≤ c⁻¹ * (pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ good P (T P) Pt ω' ∧
          x ∈ (stAt P ω' (T P)).2.1.dom) + (c - p)) :=
          mul_le_mul_of_nonneg_left e1 (inv_nonneg.2 hc0)
      _ < c⁻¹ * (ε / nB * p + (c - p)) := by
          apply mul_lt_mul_of_pos_left _ (inv_pos.2 hc); linarith
      _ ≤ _ := e2
  · rw [cqB_eq, hprob]
    have e1 : pr P (fun ω' => Cond P (learner P nA nB ε) (mT P ω) Pt.toPartial ω' ∧
        x ∈ (stAt P ω' (T P)).2.2.dom) ≤
        pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ good P (T P) Pt ω' ∧
          x ∈ (stAt P ω' (T P)).2.2.dom) + (c - p) := by
      rw [pr_split _ (fun ω' => good P (T P) Pt ω')]
      apply add_le_add
      · apply pr_mono; rintro ω' ⟨⟨h1, h2⟩, h3⟩; exact ⟨(hC ω').1 h1, h3, h2⟩
      · rw [show c - p = pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ ¬ good P (T P) Pt ω') by
          linarith]
        apply pr_mono; rintro ω' ⟨⟨h1, -⟩, h3⟩; exact ⟨(hC ω').1 h1, h3⟩
    have e2 : c⁻¹ * (ε / nA * p + (c - p)) ≤ ε' / nA + β := by
      rw [mul_add, ← div_eq_inv_mul (c - p)]
      have : c⁻¹ * (ε / nA * p) ≤ ε' / nA := by
        rw [inv_mul_le_iff₀ hc]
        have h1 : ε / nA ≤ ε' / nA := div_le_div_of_nonneg_right hεε hnA'.le
        have h2 : 0 ≤ ε / nA := by positivity
        nlinarith
      linarith
    calc c⁻¹ * _ ≤ c⁻¹ * (pr P (fun ω' => ctx P (T P) (mT P ω) Pt ω' ∧ good P (T P) Pt ω' ∧
          x ∈ (stAt P ω' (T P)).2.2.dom) + (c - p)) :=
          mul_le_mul_of_nonneg_left e1 (inv_nonneg.2 hc0)
      _ < c⁻¹ * (ε / nA * p + (c - p)) := by
          apply mul_lt_mul_of_pos_left _ (inv_pos.2 hc); linarith
      _ ≤ _ := e2

/-- **Item (ii) at a non-exceptional point.** -/
lemma tv_le (hnA : 1 ≤ nA) (hnB : 1 ≤ nB) (hq : QB P nA nB) (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (β : ℝ) (hεβ : ε ≤ β) (ω : Ω P) (hne : ¬ Exc P nA nB ε β ω) :
    tvDist (P.muAB (learner P nA nB ε) (mT P ω) ((learner P nA nB ε).output ω.1 (mT P ω)))
      (prodDist (P.muA (learner P nA nB ε) (mT P ω) ((learner P nA nB ε).output ω.1 (mT P ω)))
        (P.muB (learner P nA nB ε) (mT P ω) ((learner P nA nB ε).output ω.1 (mT P ω)))) ≤
      9 * β := by
  obtain ⟨Pt, hle, hout, hC, hred, hhq, hg⟩ := final_ctx β ω hne
  rw [hout]
  set L := learner P nA nB ε
  set m := mT P ω
  set c := pr P (ctx P (T P) m Pt) with hcdef
  set p := pr P (fun ω' => ctx P (T P) m Pt ω' ∧ good P (T P) Pt ω') with hpdef
  have hprob : P.probMH L m Pt.toPartial = c := by
    rw [probMH_eq]; exact pr_congr hC
  unfold red at hred; push Not at hred
  have hc0 : 0 ≤ c := pr_nonneg _
  have hp : 0 < p := by linarith
  have hpc : p ≤ c := pr_mono fun ω' h' => h'.1
  have hc : 0 < c := lt_of_lt_of_le hp hpc
  have hsplit := ctx_split (P := P) (T P) m Pt
  have hgc : (c - p) / c ≤ β := by
    have : pr P (fun ω' => ctx P (T P) m Pt ω' ∧ ¬ good P (T P) Pt ω') = c - p := by linarith
    rw [← this]; exact hg
  have hlA : ∀ q, q ∉ Pt.dom → pr P (fun ω' => ctx P (T P) m Pt ω' ∧ good P (T P) Pt ω' ∧
      q ∈ (stAt P ω' (T P)).2.1.dom) < ε / nB * p := by
    intro q hq'; have := hq_none hhq q
    unfold heavy heavyA heavyB at this; push Not at this; exact (this hq').1
  have hlB : ∀ q, q ∉ Pt.dom → pr P (fun ω' => ctx P (T P) m Pt ω' ∧ good P (T P) Pt ω' ∧
      q ∈ (stAt P ω' (T P)).2.2.dom) < ε / nA * p := by
    intro q hq'; have := hq_none hhq q
    unfold heavy heavyA heavyB at this; push Not at this; exact (this hq').2
  obtain ⟨-, -, uA, uB, huA0, huB0, huA1, huB1, hclose⟩ :=
    char nA nB hnA hnB hq (le_refl (T P)) m Pt ε hε0 hε hp hlA hlB
  set SA := SAf P (T P)
  set SB := SBf P (T P)
  set E : P.RndA × Transcript X ℓ → P.RndB × Transcript X ℓ → ℝ := fun a b =>
    pr P (fun ω' => ctx P (T P) m Pt ω' ∧ vA P ω' (T P) = a ∧ vB P ω' (T P) = b) with hEdef
  set G : P.RndA × Transcript X ℓ → P.RndB × Transcript X ℓ → ℝ := fun a b =>
    pr P (fun ω' => (ctx P (T P) m Pt ω' ∧ good P (T P) Pt ω') ∧ vA P ω' (T P) = a ∧
      vB P ω' (T P) = b) with hGdef
  have hAB : ∀ a b, P.muAB L m Pt.toPartial (a, b) = E a b / c := by
    intro a b; rw [muAB_apply, hprob, inv_mul_eq_div]; congr 1; apply pr_congr; intro ω'
    rw [hC]; simp [views, Prod.ext_iff]
  have hmemA : ∀ ω', vA P ω' (T P) ∈ SA := fun ω' => Finset.mem_image_of_mem _ (Finset.mem_univ ω')
  have hmemB : ∀ ω', vB P ω' (T P) ∈ SB := fun ω' => Finset.mem_image_of_mem _ (Finset.mem_univ ω')
  have hA : ∀ a, P.muA L m Pt.toPartial a = ∑ b ∈ SB, E a b / c := by
    intro a; rw [muA_apply, hprob, inv_mul_eq_div, ← Finset.sum_div]; congr 1
    rw [pr_fiber_sup (fun ω' => vB P ω' (T P)) SB hmemB]
    apply Finset.sum_congr rfl; intro b _; apply pr_congr; intro ω'; rw [hC]; tauto
  have hB : ∀ b, P.muB L m Pt.toPartial b = ∑ a ∈ SA, E a b / c := by
    intro b; rw [muB_apply, hprob, inv_mul_eq_div, ← Finset.sum_div]; congr 1
    rw [pr_fiber_sup (fun ω' => vA P ω' (T P)) SA hmemA]
    apply Finset.sum_congr rfl; intro a _; apply pr_congr; intro ω'; rw [hC]; tauto
  have hS1 : (P.muAB L m Pt.toPartial).support ⊆ SA ×ˢ SB := by
    refine (muAB_support_sub L m Pt.toPartial).trans ?_
    intro z hz; obtain ⟨ω', -, rfl⟩ := Finset.mem_image.1 hz
    exact Finset.mem_product.2 ⟨hmemA ω', hmemB ω'⟩
  have hS2 : (prodDist (P.muA L m Pt.toPartial) (P.muB L m Pt.toPartial)).support ⊆ SA ×ˢ SB := by
    intro z hz
    obtain ⟨a, b⟩ := z
    rw [Finsupp.mem_support_iff, prodDist_apply] at hz
    have ha := left_ne_zero_of_mul hz
    have hb := right_ne_zero_of_mul hz
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · by_contra hn; apply ha; rw [muA_apply]
      have : pr P (fun ω' => Cond P L m Pt.toPartial ω' ∧ vA P ω' (T P) = a) = 0 := by
        rw [← pr_false (P := P)]; apply pr_congr; intro ω'
        simp only [iff_false, not_and]; intro _ e; exact hn (e ▸ hmemA ω')
      rw [this, mul_zero]
    · by_contra hn; apply hb; rw [muB_apply]
      have : pr P (fun ω' => Cond P L m Pt.toPartial ω' ∧ vB P ω' (T P) = b) = 0 := by
        rw [← pr_false (P := P)]; apply pr_congr; intro ω'
        simp only [iff_false, not_and]; intro _ e; exact hn (e ▸ hmemB ω')
      rw [this, mul_zero]
  rw [tvDist_eq _ _ (SA ×ˢ SB) hS1 hS2, Finset.sum_product]
  simp only [prodDist_apply, hAB, hA, hB]
  have hE : ∑ a ∈ SA, ∑ b ∈ SB, E a b = c := (pr_fiber2 (ctx P (T P) m Pt)).symm
  have hG : ∑ a ∈ SA, ∑ b ∈ SB, G a b = p :=
    (pr_fiber2 (fun ω' => ctx P (T P) m Pt ω' ∧ good P (T P) Pt ω')).symm
  have hμ1 : ∑ a ∈ SA, ∑ b ∈ SB, E a b / c = 1 := by
    simp only [← Finset.sum_div]; rw [hE, div_self hc.ne']
  have hsel := seldep SA SB (fun a b => E a b / c) uA uB huA1 huB1 huA0 hμ1
    (fun a b => div_nonneg (pr_nonneg _) hc0)
  have hgood := good_close SA SB E G c p hE hG hp hpc (fun a b => pr_nonneg _)
    (fun a b => pr_mono fun ω' h' => ⟨h'.1.1, h'.2⟩)
  have hclose' : ∑ a ∈ SA, ∑ b ∈ SB, |G a b / p - uA a * uB b| ≤ 4 * ε := by
    refine le_trans (le_of_eq ?_) hclose
    apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _
    congr 3; apply pr_congr; intro ω'; simp only [and_assoc]
  have htri : ∑ a ∈ SA, ∑ b ∈ SB, |E a b / c - uA a * uB b| ≤
      ∑ a ∈ SA, ∑ b ∈ SB, |E a b / c - G a b / p| +
        ∑ a ∈ SA, ∑ b ∈ SB, |G a b / p - uA a * uB b| := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro a _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro b _
    exact abs_sub_le _ _ _
  calc 1 / 2 * ∑ a ∈ SA, ∑ b ∈ SB, |E a b / c - (∑ b ∈ SB, E a b / c) * ∑ a ∈ SA, E a b / c|
      ≤ 1 / 2 * (3 * ∑ a ∈ SA, ∑ b ∈ SB, |E a b / c - uA a * uB b|) :=
        mul_le_mul_of_nonneg_left hsel (by norm_num)
    _ ≤ 1 / 2 * (3 * (2 * β + 4 * ε)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith
    _ ≤ 9 * β := by linarith

theorem main {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
    (P : ClassicalProtocol X ℓ Msg) (nA nB : ℕ) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB)
    (hq : ∀ (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB), 0 < P.pA rA → 0 < P.pB rB →
      (P.exec H rA rB).2.1.length ≤ nA ∧ (P.exec H rA rB).2.2.length ≤ nB)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂ : ε₂ < 1 / 10) :
    ∃ L : QueryTree (List Msg) X ℓ, ∀ α₀ β₀ : ℝ, 0 < α₀ → α₀ < 1 → 0 < β₀ → β₀ < 1 →
      ε₂ ≤ α₀ * β₀ →
      (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          P.weight rA rB * ((L.learned H (P.exec H rA rB).1).length : ℝ)) ≤
        4 * nA * nB / ε₁ ∧
      (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          if 9 * β₀ < tvDist (P.muAB L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1))
              (prodDist (P.muA L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1))
                (P.muB L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1)))
          then P.weight rA rB else 0) ≤ 9 * α₀ ∧
      (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          if ∀ x, L.output H (P.exec H rA rB).1 x = none →
              P.condQueriedA L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1) x <
                  ε₂ / nB + β₀ ∧
                P.condQueriedB L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1) x <
                  ε₂ / nA + β₀
          then 0 else P.weight rA rB) ≤ 9 * α₀ := by
  refine ⟨learner P nA nB ε₁, fun α₀ β₀ hα hα1 hβ hβ1 hαβ => ⟨?_, ?_, ?_⟩⟩
  · have hq' : QB P nA nB := hq
    rw [sum3]
    refine le_trans (le_of_eq ?_) (query_bound (ε := ε₁) hnA hnB hq' hε₁)
    apply Finset.sum_congr rfl; intro ω _
    rw [exec_eq, learned_eq]; rfl
  · have hq' : QB P nA nB := hq
    have hε10 : ε₁ < 1 / 10 := lt_of_le_of_lt hε₁₂ hε₂
    have hεab : ε₁ ≤ α₀ * β₀ := hε₁₂.trans hαβ
    have hεβ : ε₁ ≤ β₀ := hεab.trans (by nlinarith)
    have hexc := exc_bound hnA hnB hq' hε₁ hε10 α₀ β₀ hα hα1 hβ hβ1 hεab
    rw [sum3]
    refine le_trans ?_ hexc
    unfold pr
    apply Finset.sum_le_sum; intro ω _
    rw [exec_eq]
    by_cases h2 : Exc P nA nB ε₁ β₀ ω
    · rw [if_pos (show (fun ω => Exc P nA nB ε₁ β₀ ω) ω from h2)]
      split_ifs
      · exact le_rfl
      · exact wt_nonneg P ω
    · rw [if_neg (show ¬ (fun ω => Exc P nA nB ε₁ β₀ ω) ω from h2), if_neg]
      exact not_lt.2 (tv_le hnA hnB hq' hε₁ (by linarith) β₀ hεβ ω h2)
  · have hq' : QB P nA nB := hq
    have hε10 : ε₁ < 1 / 10 := lt_of_le_of_lt hε₁₂ hε₂
    have hεab : ε₁ ≤ α₀ * β₀ := hε₁₂.trans hαβ
    have hexc := exc_bound hnA hnB hq' hε₁ hε10 α₀ β₀ hα hα1 hβ hβ1 hεab
    rw [sum3]
    refine le_trans ?_ hexc
    unfold pr
    apply Finset.sum_le_sum; intro ω _
    rw [exec_eq]
    by_cases h2 : Exc P nA nB ε₁ β₀ ω
    · rw [if_pos (show (fun ω => Exc P nA nB ε₁ β₀ ω) ω from h2)]
      split_ifs
      · exact wt_nonneg P ω
      · exact le_rfl
    · rw [if_neg (show ¬ (fun ω => Exc P nA nB ε₁ β₀ ω) ω from h2), if_pos]
      exact fun x hx => cq_le hnA hnB hε₁ ε₂ hε₁₂ β₀ ω h2 x hx

end KAQROM.BM

open KAQROM in
theorem solution {X : Type} [Fintype X] [DecidableEq X] {ℓ : ℕ} {Msg : Type}
    (P : ClassicalProtocol X ℓ Msg) (nA nB : ℕ) (hnA : 1 ≤ nA) (hnB : 1 ≤ nB)
    (hq : ∀ (H : Oracle X ℓ) (rA : P.RndA) (rB : P.RndB), 0 < P.pA rA → 0 < P.pB rB →
      (P.exec H rA rB).2.1.length ≤ nA ∧ (P.exec H rA rB).2.2.length ≤ nB)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hε₂ : ε₂ < 1 / 10) :
    ∃ L : QueryTree (List Msg) X ℓ, ∀ α₀ β₀ : ℝ, 0 < α₀ → α₀ < 1 → 0 < β₀ → β₀ < 1 →
      ε₂ ≤ α₀ * β₀ →
      (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          P.weight rA rB * ((L.learned H (P.exec H rA rB).1).length : ℝ)) ≤
        4 * nA * nB / ε₁ ∧
      (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          if 9 * β₀ < tvDist (P.muAB L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1))
              (prodDist (P.muA L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1))
                (P.muB L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1)))
          then P.weight rA rB else 0) ≤ 9 * α₀ ∧
      (∑ H : Oracle X ℓ, ∑ rA : P.RndA, ∑ rB : P.RndB,
          if ∀ x, L.output H (P.exec H rA rB).1 x = none →
              P.condQueriedA L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1) x <
                  ε₂ / nB + β₀ ∧
                P.condQueriedB L (P.exec H rA rB).1 (L.output H (P.exec H rA rB).1) x <
                  ε₂ / nA + β₀
          then 0 else P.weight rA rB) ≤ 9 * α₀ :=
  KAQROM.BM.main P nA nB hnA hnB hq ε₁ ε₂ hε₁ hε₁₂ hε₂

