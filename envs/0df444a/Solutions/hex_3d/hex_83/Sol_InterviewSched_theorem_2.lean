-- Prove2me | solution 1 for InterviewSched.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:02:17.961472+00:00
-- url     : https://prove2.me/submissions/25268a87-3a5e-4d57-adaf-bee9ab1ffb0b

import Mathlib
import Definitions.hex_1b.hex_cc.Def_InterviewSched_Algorithm2
import Definitions.hex_cd.hex_9f.Def_InterviewSched_AdaptivePolicy
section IS_Basic
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
instance : Countable Act := by
  have : Function.Injective (fun a : Act => match a with
    | Act.interview => (0 : ℕ) | Act.rejectNoInterview => 1
    | Act.proposalRejected => 2 | Act.proposalAccepted => 3) := by
    intro a b h; cases a <;> cases b <;> simp_all
  exact this.countable
instance : Countable (StepInfo n m) := by
  have : Function.Injective (fun e : StepInfo n m => (e.app, e.pos, e.act)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp_all
  exact this.countable
instance : Countable (State n m) := by
  have : Function.Injective (fun s : State n m => (s.μ, s.Z, s.rej)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp_all
  exact this.countable
instance : Countable (Entry n m) := by
  have : Function.Injective (fun e : Entry n m => (e.info, e.before, e.after, e.phase, e.iter)) := by
    rintro ⟨a, b, c, d, e⟩ ⟨a', b', c', d', e'⟩ h; simp_all
  exact this.countable
instance : Countable (Phase1Iter n m) := by
  have : Function.Injective (fun e : Phase1Iter n m => (e.start, e.pending, e.M)) := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h; simp_all
  exact this.countable
instance : Countable (Phase1Result n m) := by
  have : Function.Injective (fun e : Phase1Result n m => (e.log, e.iters, e.final, e.fellBack)) := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h; simp_all
  exact this.countable
instance : Countable (Alg2Run n m) := by
  have : Function.Injective (fun e : Alg2Run n m =>
      (e.log, e.phase1, e.final, e.phase1Rounds, e.phase2Rounds, e.phase3Rounds)) := by
    rintro ⟨a, b, c, d, e, f⟩ ⟨a', b', c', d', e', f'⟩ h; simp_all
  exact this.countable
instance : MeasurableSpace (State n m) := ⊤
instance : DiscreteMeasurableSpace (State n m) := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Alg2Run n m) := ⊤
instance : DiscreteMeasurableSpace (Alg2Run n m) := ⟨fun _ => trivial⟩
def NoTie (I : Instance n m) (ω : ValueTable n m) : Prop :=
  ∀ i j, ω.1 i j ≠ I.V i j ∧ ω.2 j i ≠ I.U j i
def HasLike (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (i : Fin n) : Prop :=
  ∃ j, LikesApp I ω Z i j
structure Inv (I : Instance n m) (ω : ValueTable n m) (s : State n m) : Prop where
  matching : IsMatching s.μ
  matchedZ : ∀ i j, s.μ i = some j → (i, j) ∈ s.Z
  matchedNotRej : ∀ i j, s.μ i = some j → (i, j) ∉ s.rej
  rejValid : ∀ i j, (i, j) ∈ s.rej → ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j
  top : ∀ i j, s.μ i = some j → ∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j
def ListsOK (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (L : PrefLists n m) :
    Prop :=
  (∀ p ∈ L, p ∈ Z) ∧ ∀ i j j', (i, j) ∈ L → (i, j') ∉ L → vZ I ω Z i j' ≤ vZ I ω Z i j
def pot (s : State n m) : ℕ := s.Z.card + s.rej.card + (m - unmatchedPositions s.μ)
noncomputable def unhappyPositions (I : Instance n m) (ω : ValueTable n m) (s : State n m) : ℕ :=
  (Finset.univ.filter fun j : Fin m =>
    ¬ ∃ i, partner s.μ j = some i ∧ LikesPos I ω s.Z j i).card
noncomputable def likedCells (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) :
    Finset (Fin n × Fin m) :=
  Z.filter fun p => I.V p.1 p.2 < ω.1 p.1 p.2
noncomputable def ldCells (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) :
    Finset (Fin n × Fin m) :=
  Z.filter fun p => I.V p.1 p.2 < ω.1 p.1 p.2 ∧ ¬ I.U p.2 p.1 < ω.2 p.2 p.1
def AppHappyAt (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m) (k : ℕ) (i : Fin n) :
    Prop :=
  ∀ t, appCount (tr t).Z i = k → ∃ j, LikesApp I ω (tr t).Z i j
def AppMutualHappyAt (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m) (k : ℕ)
    (i : Fin n) : Prop :=
  ∀ t, appCount (tr t).Z i = k → ∃ j, LikeEachOther I ω (tr t).Z i j
def PosMutualHappyAt (I : Instance n m) (ω : ValueTable n m) (tr : ℕ → State n m) (k : ℕ)
    (j : Fin m) : Prop :=
  ∀ t, posCount (tr t).Z j = k → ∃ i, LikeEachOther I ω (tr t).Z i j
structure P2Start (I : Instance n m) (ω : ValueTable n m) (s0 : State n m) (k : ℕ) : Prop where
  inv : Inv I ω s0
  rej_empty : s0.rej = ∅
  like_iff : ∀ i j, (i, j) ∈ s0.Z → (I.V i j < ω.1 i j ↔ s0.μ i = some j)
  unmatched_fresh : ∀ i, s0.μ i = none → ∀ j, (i, j) ∉ s0.Z
  unmatched_pos : unmatchedPositions s0.μ + 1 ≤ k
  app_le : ∀ i, appCount s0.Z i ≤ k
  pos_le : ∀ j, posCount s0.Z j ≤ k
namespace Basic
theorem find_finRange {N : ℕ} (p : Fin N → Bool) (i : Fin N) :
    (List.finRange N).find? p = some i ↔ p i = true ∧ ∀ i' < i, p i' = false := by
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hp, k, hk, hki, hall⟩
    simp only [List.getElem_finRange] at hki
    subst hki
    refine ⟨hp, fun i' hi' => ?_⟩
    have hk2 : i'.val < k := by simpa [Fin.lt_def] using hi'
    have := hall i'.val hk2
    simpa [List.getElem_finRange] using this
  · rintro ⟨hp, hall⟩
    refine ⟨hp, i.val, by simp, by simp [List.getElem_finRange], fun k hk => ?_⟩
    have := hall ⟨k, by omega⟩ (by simp [Fin.lt_def]; omega)
    simpa [List.getElem_finRange] using this
end Basic
theorem partner_eq_some_iff {μ : Matching n m} (hμ : IsMatching μ) (i : Fin n) (j : Fin m) :
    partner μ j = some i ↔ μ i = some j := by
  constructor
  · intro h; unfold partner at h; simpa using List.find?_some h
  · intro h
    cases hp : partner μ j with
    | none =>
      unfold partner at hp
      have := List.find?_eq_none.1 hp i (List.mem_finRange i)
      simp [h] at this
    | some i' =>
      unfold partner at hp
      have := List.find?_some hp
      simp only [decide_eq_true_eq] at this
      rw [hμ i' i j this h]
theorem partner_eq_none_iff (μ : Matching n m) (j : Fin m) :
    partner μ j = none ↔ ∀ i, μ i ≠ some j := by
  unfold partner; rw [List.find?_eq_none]; simp
theorem selectApplicant_eq_some_iff (s : State n m) (i : Fin n) :
    selectApplicant s = some i ↔ IsActive s i ∧ ∀ i' : Fin n, i' < i → ¬ IsActive s i' := by
  unfold selectApplicant; rw [Basic.find_finRange]; simp
theorem selectApplicant_eq_none_iff (s : State n m) :
    selectApplicant s = none ↔ ∀ i, ¬ IsActive s i := by
  unfold selectApplicant; rw [List.find?_eq_none]; simp
namespace Basic
noncomputable def pickF (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (best : Option (Fin m)) (j : Fin m) : Option (Fin m) :=
  if (i, j) ∈ s.rej then best
  else
    match best with
    | none => some j
    | some b =>
      if vZ I ω s.Z i b < vZ I ω s.Z i j ∨
          (vZ I ω s.Z i j = vZ I ω s.Z i b ∧
            posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ b)
      then some j else some b
theorem pickPosition_eq_fold (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n) :
    pickPosition I ω s i = (List.finRange m).foldl (pickF I ω s i) none := rfl
def PInv (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (r : Option (Fin m)) (l : List (Fin m)) : Prop :=
  (r = none ↔ ∀ j ∈ l, (i, j) ∈ s.rej) ∧
  ∀ b, r = some b → b ∈ l ∧ (i, b) ∉ s.rej ∧ ∀ j' ∈ l, (i, j') ∉ s.rej →
    vZ I ω s.Z i j' ≤ vZ I ω s.Z i b ∧
    (vZ I ω s.Z i j' = vZ I ω s.Z i b → posVal I ω s.Z s.μ b ≤ posVal I ω s.Z s.μ j') ∧
    (j' < b → vZ I ω s.Z i j' = vZ I ω s.Z i b → posVal I ω s.Z s.μ b < posVal I ω s.Z s.μ j')
theorem pickF_step (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (l : List (Fin m)) (a : Fin m) (hla : ∀ x ∈ l, x < a) (best : Option (Fin m))
    (h : PInv I ω s i best l) : PInv I ω s i (pickF I ω s i best a) (l ++ [a]) := by
  obtain ⟨hn, hs⟩ := h
  unfold pickF
  by_cases ha : (i, a) ∈ s.rej
  · rw [if_pos ha]
    refine ⟨?_, ?_⟩
    · rw [hn]; constructor
      · intro h j hj; rcases List.mem_append.1 hj with hj | hj
        · exact h j hj
        · simp at hj; subst hj; exact ha
      · intro h j hj; exact h j (List.mem_append_left _ hj)
    · intro b hb
      obtain ⟨h1, h2, h3⟩ := hs b hb
      refine ⟨List.mem_append_left _ h1, h2, fun j' hj' hr => ?_⟩
      rcases List.mem_append.1 hj' with hj' | hj'
      · exact h3 j' hj' hr
      · simp at hj'; subst hj'; exact absurd ha hr
  · rw [if_neg ha]
    cases best with
    | none =>
      have hall := hn.1 rfl
      refine ⟨?_, ?_⟩
      · simp only [reduceCtorEq, false_iff, not_forall]
        exact ⟨a, by simp, ha⟩
      · intro b hb
        simp only [Option.some.injEq] at hb; subst hb
        refine ⟨by simp, ha, fun j' hj' hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact absurd (hall j' hj') hr
        · simp at hj'; subst hj'
          exact ⟨le_rfl, fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
    | some b =>
      obtain ⟨hbl, hbr, hb3⟩ := hs b rfl
      have hba : b < a := hla b hbl
      dsimp only
      split_ifs with hc
      · refine ⟨by simp [ha], ?_⟩
        intro b' hb'; simp only [Option.some.injEq] at hb'; subst hb'
        refine ⟨by simp, ha, fun j' hj' hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · obtain ⟨c1, c2, c3⟩ := hb3 j' hj' hr
          rcases hc with hc | ⟨hc1, hc2⟩
          · refine ⟨c1.trans hc.le, fun he => absurd (he ▸ c1) (not_le.2 hc),
              fun _ he => absurd (he ▸ c1) (not_le.2 hc)⟩
          · refine ⟨c1.trans hc1.ge, fun he => (hc2.trans_le (c2 (he.trans hc1))).le,
              fun _ he => hc2.trans_le (c2 (he.trans hc1))⟩
        · simp at hj'; subst hj'
          exact ⟨le_rfl, fun _ => le_rfl, fun h => absurd h (lt_irrefl _)⟩
      · refine ⟨by simp [ha], ?_⟩
        intro b' hb'; simp only [Option.some.injEq] at hb'; subst hb'
        refine ⟨List.mem_append_left _ hbl, hbr, fun j' hj' hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact hb3 j' hj' hr
        · simp at hj'; subst hj'
          rw [not_or, not_lt, not_and] at hc
          refine ⟨hc.1, fun he => not_lt.1 (hc.2 he), fun h => absurd h (not_lt.2 hba.le)⟩
theorem pick_all (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (l : List (Fin m)) (hp : l.Pairwise (· < ·)) :
    PInv I ω s i (l.foldl (pickF I ω s i) none) l := by
  induction l using List.reverseRecOn with
  | nil => refine ⟨by simp, fun b hb => ?_⟩; simp at hb
  | append_singleton l a ih =>
    rw [List.pairwise_append] at hp
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    exact pickF_step I ω s i l a (fun x hx => hp.2.2 x hx a (by simp)) _ (ih hp.1)
theorem pick_inv (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n) :
    PInv I ω s i (pickPosition I ω s i) (List.finRange m) := by
  rw [pickPosition_eq_fold]; exact pick_all I ω s i _ (List.pairwise_lt_finRange m)
end Basic
theorem pickPosition_spec (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (j : Fin m) (h : pickPosition I ω s i = some j) :
    (i, j) ∉ s.rej ∧
    (∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j) ∧
    (∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' = vZ I ω s.Z i j →
      posVal I ω s.Z s.μ j ≤ posVal I ω s.Z s.μ j') ∧
    (∀ j', j' < j → (i, j') ∉ s.rej → vZ I ω s.Z i j' = vZ I ω s.Z i j →
      posVal I ω s.Z s.μ j < posVal I ω s.Z s.μ j') := by
  obtain ⟨_, h1, h2⟩ := (Basic.pick_inv I ω s i).2 j h
  exact ⟨h1, fun j' hr => (h2 j' (List.mem_finRange _) hr).1,
    fun j' hr => (h2 j' (List.mem_finRange _) hr).2.1,
    fun j' hlt hr => (h2 j' (List.mem_finRange _) hr).2.2 hlt⟩
theorem pickPosition_eq_none_iff (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (i : Fin n) : pickPosition I ω s i = none ↔ ∀ j, (i, j) ∈ s.rej := by
  rw [(Basic.pick_inv I ω s i).1]; simp
namespace Basic
theorem partner_spec {μ : Matching n m} {j : Fin m} {i : Fin n} (h : partner μ j = some i) :
    μ i = some j := by
  unfold partner at h; simpa using List.find?_some h
theorem posVal_eq_of {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m} (h : μ i = some j) :
    posVal I ω Z μ j = ((uZ I ω Z j i : ℝ) : WithBot ℝ) := by
  unfold posVal; rw [(partner_eq_some_iff hμ i j).2 h]
theorem partner_congr {μ μ' : Matching n m} {j j' : Fin m}
    (h : ∀ i, μ i = some j ↔ μ' i = some j') : partner μ j = partner μ' j' := by
  unfold partner; congr 1; funext i; simp [h i]
theorem acceptInto_eq_some_iff {μ : Matching n m} {i : Fin n} {j : Fin m} (hi : μ i = none)
    (i' : Fin n) (j' : Fin m) :
    acceptInto μ i j i' = some j' ↔ (i' = i ∧ j' = j) ∨ (i' ≠ i ∧ j' ≠ j ∧ μ i' = some j') := by
  unfold acceptInto
  by_cases h1 : i' = i
  · subst h1; simp [eq_comm]
  · by_cases h2 : μ i' = some j
    · simp [h1, h2]; exact fun h e => h e.symm
    · simp only [h1, h2, if_false, false_and, false_or, ne_eq, not_false_eq_true, true_and]
      constructor
      · intro h; exact ⟨fun e => h2 (e ▸ h), h⟩
      · intro h; exact h.2
theorem isMatching_acceptInto {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m}
    (hi : μ i = none) : IsMatching (acceptInto μ i j) := by
  intro a b j0 ha hb
  rw [acceptInto_eq_some_iff hi] at ha hb
  rcases ha with ⟨rfl, rfl⟩ | ⟨ha1, ha2, ha3⟩ <;> rcases hb with ⟨rfl, hb⟩ | ⟨hb1, hb2, hb3⟩
  · rfl
  · exact absurd rfl hb2
  · exact absurd hb ha2
  · exact hμ a b j0 ha3 hb3
theorem partner_acceptInto_ne {μ : Matching n m} {i : Fin n} {j j'' : Fin m} (hi : μ i = none)
    (h : j'' ≠ j) : partner (acceptInto μ i j) j'' = partner μ j'' := by
  apply partner_congr
  intro i'
  rw [acceptInto_eq_some_iff hi]
  constructor
  · rintro (⟨_, e⟩ | ⟨_, _, e⟩)
    · exact absurd e h
    · exact e
  · intro e
    right
    refine ⟨fun e' => ?_, h, e⟩
    subst e'; rw [hi] at e; exact absurd e (by simp)
theorem partner_acceptInto_self {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m}
    (hi : μ i = none) : partner (acceptInto μ i j) j = some i :=
  (partner_eq_some_iff (isMatching_acceptInto hμ hi) i j).2 (by simp [acceptInto])
theorem posVal_accept_ne {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} {i : Fin n} {j j'' : Fin m} (hi : μ i = none) (h : j'' ≠ j) :
    posVal I ω Z (acceptInto μ i j) j'' = posVal I ω Z μ j'' := by
  unfold posVal; rw [partner_acceptInto_ne hi h]
theorem posVal_accept_self {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m} (hi : μ i = none) :
    posVal I ω Z (acceptInto μ i j) j = ((uZ I ω Z j i : ℝ) : WithBot ℝ) := by
  unfold posVal; rw [partner_acceptInto_self hμ hi]
theorem posVal_accept_ge {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m} (hi : μ i = none)
    (hlt : posVal I ω Z μ j < ((uZ I ω Z j i : ℝ) : WithBot ℝ)) (j'' : Fin m) :
    posVal I ω Z μ j'' ≤ posVal I ω Z (acceptInto μ i j) j'' := by
  by_cases h : j'' = j
  · subst h; rw [posVal_accept_self hμ hi]; exact hlt.le
  · rw [posVal_accept_ne hi h]
theorem inv_accept_core {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (hi : s.μ i = none) (hZ : (i, j) ∈ s.Z) (hr : (i, j) ∉ s.rej)
    (hlt : posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ))
    (htop : ∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j)
    (R : Finset (Fin n × Fin m)) (hR1 : s.rej ⊆ R)
    (hR2 : ∀ p ∈ R, p ∈ s.rej ∨ (s.μ p.1 = some j ∧ p.2 = j)) :
    Inv I ω ⟨acceptInto s.μ i j, s.Z, R⟩ := by
  refine ⟨isMatching_acceptInto hs.matching hi, ?_, ?_, ?_, ?_⟩
  · intro i' j' h
    rcases (acceptInto_eq_some_iff hi i' j').1 h with ⟨rfl, rfl⟩ | ⟨_, _, h3⟩
    · exact hZ
    · exact hs.matchedZ i' j' h3
  · intro i' j' h hR
    rcases (acceptInto_eq_some_iff hi i' j').1 h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
    · rcases hR2 _ hR with h | ⟨h, _⟩
      · exact hr h
      · simp only at h; rw [hi] at h; exact absurd h (by simp)
    · rcases hR2 _ hR with h | ⟨_, h⟩
      · exact hs.matchedNotRej i' j' h3 h
      · exact h2 h
  · intro i' j' hR
    show ((uZ I ω s.Z j' i' : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z (acceptInto s.μ i j) j'
    refine le_trans ?_ (posVal_accept_ge hs.matching hi hlt j')
    rcases hR2 _ hR with h | ⟨h1, h2⟩
    · exact hs.rejValid i' j' h
    · simp only at h1 h2; subst h2
      rw [posVal_eq_of hs.matching h1]
  · intro i' j' h j'' hR
    show vZ I ω s.Z i' j'' ≤ vZ I ω s.Z i' j'
    rcases (acceptInto_eq_some_iff hi i' j').1 h with ⟨rfl, rfl⟩ | ⟨_, _, h3⟩
    · exact htop j'' (fun h' => hR (hR1 h'))
    · exact hs.top i' j' h3 j'' (fun h' => hR (hR1 h'))
theorem inv_accept {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (hi : s.μ i = none) (hZ : (i, j) ∈ s.Z) (hr : (i, j) ∉ s.rej)
    (hlt : posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ))
    (htop : ∀ j', (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j) :
    Inv I ω { s with
      μ := acceptInto s.μ i j
      rej := match partner s.μ j with
        | none => s.rej
        | some i' => insert (i', j) s.rej } := by
  cases hp : partner s.μ j with
  | none =>
    exact inv_accept_core hs hi hZ hr hlt htop s.rej subset_rfl (fun p hp => Or.inl hp)
  | some i0 =>
    have h0 := partner_spec hp
    refine inv_accept_core hs hi hZ hr hlt htop (insert (i0, j) s.rej)
      (Finset.subset_insert _ _) (fun p hp' => ?_)
    rcases Finset.mem_insert.1 hp' with rfl | h
    · exact Or.inr ⟨h0, rfl⟩
    · exact Or.inl h
theorem inv_reject {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (hi : s.μ i = none)
    (hle : ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j) :
    Inv I ω { s with rej := insert (i, j) s.rej } := by
  refine ⟨hs.matching, hs.matchedZ, ?_, ?_, ?_⟩
  · intro i' j' h hR
    rcases Finset.mem_insert.1 hR with e | e
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; rw [hi] at h
      exact absurd h (by simp)
    · exact hs.matchedNotRej i' j' h e
  · intro i' j' hR
    rcases Finset.mem_insert.1 hR with e | e
    · simp only [Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact hle
    · exact hs.rejValid i' j' e
  · intro i' j' h j'' hR
    exact hs.top i' j' h j'' (fun h' => hR (Finset.mem_insert_of_mem h'))
theorem uZ_insert_of_ne {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {p : Fin n × Fin m} {i : Fin n} {j : Fin m} (h : (i, j) ≠ p) :
    uZ I ω (insert p Z) j i = uZ I ω Z j i := by
  unfold uZ; simp [Finset.mem_insert, h]
theorem vZ_insert_of_ne {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {p : Fin n × Fin m} {i : Fin n} {j : Fin m} (h : (i, j) ≠ p) :
    vZ I ω (insert p Z) i j = vZ I ω Z i j := by
  unfold vZ; simp [Finset.mem_insert, h]
theorem posVal_insert {I : Instance n m} {ω : ValueTable n m} {Z : InterviewSet n m}
    {μ : Matching n m} (hZ : ∀ i j, μ i = some j → (i, j) ∈ Z) (p : Fin n × Fin m) (j : Fin m) :
    posVal I ω (insert p Z) μ j = posVal I ω Z μ j := by
  unfold posVal
  cases hp : partner μ j with
  | none => rfl
  | some i =>
    have := hZ i j (partner_spec hp)
    simp [uZ, this]
theorem inv_insert' (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    (i : Fin n) (j : Fin m) (hi : s.μ i = none) (hr : (i, j) ∉ s.rej) :
    Inv I ω { s with Z := insert (i, j) s.Z } := by
  refine ⟨hs.matching, fun i' j' h => Finset.mem_insert_of_mem (hs.matchedZ i' j' h),
    hs.matchedNotRej, ?_, ?_⟩
  · intro i' j' hR
    show ((uZ I ω (insert (i, j) s.Z) j' i' : ℝ) : WithBot ℝ) ≤
      posVal I ω (insert (i, j) s.Z) s.μ j'
    have hne : (i', j') ≠ (i, j) := fun e => hr (e ▸ hR)
    rw [uZ_insert_of_ne hne, posVal_insert hs.matchedZ]
    exact hs.rejValid i' j' hR
  · intro i' j' h j'' hR
    show vZ I ω (insert (i, j) s.Z) i' j'' ≤ vZ I ω (insert (i, j) s.Z) i' j'
    have hii : i' ≠ i := by rintro rfl; rw [hi] at h; exact absurd h (by simp)
    rw [vZ_insert_of_ne (by simp [hii]), vZ_insert_of_ne (by simp [hii])]
    exact hs.top i' j' h j'' hR
theorem unmatched_le (μ : Matching n m) : unmatchedPositions μ ≤ m := by
  unfold unmatchedPositions
  exact (Finset.card_filter_le _ _).trans (by simp)
def potR (s : State n m) : ℕ := s.rej.card + (m - unmatchedPositions s.μ)
theorem unmatched_accept {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} {j : Fin m}
    (hi : μ i = none) :
    (Finset.univ.filter fun j'' : Fin m => partner (acceptInto μ i j) j'' = none) =
      (Finset.univ.filter fun j'' : Fin m => partner μ j'' = none).erase j := by
  ext j''
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  by_cases h : j'' = j
  · subst h; simp [partner_acceptInto_self hμ hi]
  · simp [h, partner_acceptInto_ne hi h]
theorem potR_accept {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (hi : s.μ i = none) :
    potR ({ s with
      μ := acceptInto s.μ i j
      rej := match partner s.μ j with
        | none => s.rej
        | some i' => insert (i', j) s.rej } : State n m) = potR s + 1 := by
  unfold potR
  have hle := unmatched_le s.μ
  have hU : unmatchedPositions (acceptInto s.μ i j) =
      ((Finset.univ.filter fun j'' : Fin m => partner s.μ j'' = none).erase j).card := by
    unfold unmatchedPositions; rw [unmatched_accept hs.matching hi]
  cases hp : partner s.μ j with
  | none =>
    simp only
    have hm : j ∈ (Finset.univ.filter fun j'' : Fin m => partner s.μ j'' = none) := by simp [hp]
    rw [hU, Finset.card_erase_of_mem hm]
    have h1 : 1 ≤ unmatchedPositions s.μ := Finset.card_pos.2 ⟨j, hm⟩
    unfold unmatchedPositions at h1 hle ⊢
    omega
  | some i0 =>
    simp only
    have hm : j ∉ (Finset.univ.filter fun j'' : Fin m => partner s.μ j'' = none) := by simp [hp]
    rw [hU, Finset.erase_eq_of_notMem hm,
      Finset.card_insert_of_notMem (hs.matchedNotRej i0 j (partner_spec hp))]
    unfold unmatchedPositions
    omega
theorem potR_reject {s : State n m} {i : Fin n} {j : Fin m} (hr : (i, j) ∉ s.rej) :
    potR ({ s with rej := insert (i, j) s.rej } : State n m) = potR s + 1 := by
  unfold potR; simp only; rw [Finset.card_insert_of_notMem hr]; omega
theorem stateAt_succ_none {I : Instance n m} {ω : ValueTable n m} {s₀ : State n m} {t : ℕ}
    (h : step I ω (stateAt I ω s₀ t) = none) : stateAt I ω s₀ (t + 1) = stateAt I ω s₀ t := by
  simp only [stateAt, h]
theorem stateAt_succ_some {I : Instance n m} {ω : ValueTable n m} {s₀ : State n m} {t : ℕ}
    {e : StepInfo n m} {s' : State n m} (h : step I ω (stateAt I ω s₀ t) = some (e, s')) :
    stateAt I ω s₀ (t + 1) = s' := by
  simp only [stateAt, h]
end Basic
theorem step_cases (I : Instance n m) (ω : ValueTable n m) (s : State n m) (e : StepInfo n m)
    (s' : State n m) (h : step I ω s = some (e, s')) :
    selectApplicant s = some e.app ∧ pickPosition I ω s e.app = some e.pos ∧
    ((e.act = Act.interview ∧ (e.app, e.pos) ∉ s.Z ∧
        posVal I ω s.Z s.μ e.pos < ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ∧
        s' = { s with Z := insert (e.app, e.pos) s.Z }) ∨
     ((e.act = Act.rejectNoInterview ∨ e.act = Act.proposalRejected) ∧
        ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ e.pos ∧
        (e.act = Act.proposalRejected ↔ (e.app, e.pos) ∈ s.Z) ∧
        s' = { s with rej := insert (e.app, e.pos) s.rej }) ∨
     (e.act = Act.proposalAccepted ∧ (e.app, e.pos) ∈ s.Z ∧
        posVal I ω s.Z s.μ e.pos < ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ∧
        s' = { s with
          μ := acceptInto s.μ e.app e.pos
          rej := match partner s.μ e.pos with
            | none => s.rej
            | some i' => insert (i', e.pos) s.rej })) := by
  unfold step at h
  split at h
  · exact absurd h (by simp)
  · next i hsel =>
    split at h
    · exact absurd h (by simp)
    · next j hpick =>
      by_cases h1 : (i, j) ∉ s.Z ∧ posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ)
      · rw [if_pos h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hsel, hpick, Or.inl ⟨rfl, h1.1, h1.2, rfl⟩⟩
      · rw [if_neg h1] at h
        by_cases h2 : ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j
        · rw [if_pos h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨hsel, hpick, Or.inr (Or.inl ⟨?_, h2, ?_, rfl⟩)⟩
          · by_cases hz : (i, j) ∈ s.Z <;> simp [hz]
          · by_cases hz : (i, j) ∈ s.Z <;> simp [hz]
        · rw [if_neg h2] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hlt := lt_of_not_ge h2
          refine ⟨hsel, hpick, Or.inr (Or.inr ⟨rfl, ?_, hlt, rfl⟩)⟩
          by_contra hz; exact h1 ⟨hz, hlt⟩
theorem step_eq_none_iff (I : Instance n m) (ω : ValueTable n m) (s : State n m) :
    step I ω s = none ↔ ∀ i, ¬ IsActive s i := by
  constructor
  · intro h
    cases hsel : selectApplicant s with
    | none => exact (selectApplicant_eq_none_iff s).1 hsel
    | some i' =>
      exfalso
      have ha := ((selectApplicant_eq_some_iff s i').1 hsel).1
      cases hpick : pickPosition I ω s i' with
      | none =>
        obtain ⟨j, hj⟩ := ha.2
        exact hj ((pickPosition_eq_none_iff I ω s i').1 hpick j)
      | some j =>
        unfold step at h; simp only [hsel, hpick] at h
        split_ifs at h
  · intro h; unfold step; rw [(selectApplicant_eq_none_iff s).2 h]
theorem inv_empty (I : Instance n m) (ω : ValueTable n m) : Inv I ω (State.empty : State n m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [State.empty, Matching.empty, IsMatching]
theorem step_inv (I : Instance n m) (ω : ValueTable n m) {s s' : State n m} {e : StepInfo n m}
    (hs : Inv I ω s) (h : step I ω s = some (e, s')) : Inv I ω s' := by
  obtain ⟨hsel, hpick, hc⟩ := step_cases I ω s e s' h
  have hi := ((selectApplicant_eq_some_iff s e.app).1 hsel).1.1
  have hp := pickPosition_spec I ω s e.app e.pos hpick
  rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, hle, _, rfl⟩ | ⟨_, hZ, hlt, rfl⟩
  · exact Basic.inv_insert' I ω hs _ _ hi hp.1
  · exact Basic.inv_reject hs hi hle
  · exact Basic.inv_accept hs hi hZ hp.1 hlt hp.2.1
theorem step_pot (I : Instance n m) (ω : ValueTable n m) {s s' : State n m} {e : StepInfo n m}
    (hs : Inv I ω s) (h : step I ω s = some (e, s')) : pot s' = pot s + 1 := by
  obtain ⟨hsel, hpick, hc⟩ := step_cases I ω s e s' h
  have hi := ((selectApplicant_eq_some_iff s e.app).1 hsel).1.1
  have hp := pickPosition_spec I ω s e.app e.pos hpick
  have hpot : ∀ s : State n m, pot s = s.Z.card + Basic.potR s := fun s => by
    unfold pot Basic.potR; omega
  rcases hc with ⟨_, hz, _, rfl⟩ | ⟨_, hle, _, rfl⟩ | ⟨_, hZ, hlt, rfl⟩
  · rw [hpot, hpot]; unfold Basic.potR; simp only
    rw [Finset.card_insert_of_notMem hz]; omega
  · rw [hpot, hpot, Basic.potR_reject hp.1]; simp only; omega
  · rw [hpot, hpot, Basic.potR_accept hs hi]; simp only; omega
theorem pot_le (s : State n m) : pot s ≤ 2 * n * m + m := by
  unfold pot
  have h1 : s.Z.card ≤ n * m := (Finset.card_le_univ _).trans (by simp)
  have h2 : s.rej.card ≤ n * m := (Finset.card_le_univ _).trans (by simp)
  have h3 : m - unmatchedPositions s.μ ≤ m := Nat.sub_le _ _
  have : 2 * n * m = n * m + n * m := by ring
  rw [this]; omega
theorem step_posVal_mono (I : Instance n m) (ω : ValueTable n m) {s s' : State n m}
    {e : StepInfo n m} (hs : Inv I ω s) (h : step I ω s = some (e, s')) (j : Fin m) :
    posVal I ω s.Z s.μ j ≤ posVal I ω s'.Z s'.μ j := by
  obtain ⟨hsel, hpick, hc⟩ := step_cases I ω s e s' h
  have hi := ((selectApplicant_eq_some_iff s e.app).1 hsel).1.1
  rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, hlt, rfl⟩
  · exact (Basic.posVal_insert hs.matchedZ _ j).ge
  · exact le_rfl
  · exact Basic.posVal_accept_ge hs.matching hi hlt j
theorem step_Z_sub (I : Instance n m) (ω : ValueTable n m) {s s' : State n m} {e : StepInfo n m}
    (h : step I ω s = some (e, s')) : s.Z ⊆ s'.Z ∧ s.rej ⊆ s'.rej := by
  obtain ⟨_, _, hc⟩ := step_cases I ω s e s' h
  rcases hc with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact ⟨Finset.subset_insert _ _, subset_rfl⟩
  · exact ⟨subset_rfl, Finset.subset_insert _ _⟩
  · refine ⟨subset_rfl, ?_⟩
    show s.rej ⊆ (match partner s.μ e.pos with
      | none => s.rej
      | some i' => insert (i', e.pos) s.rej)
    cases partner s.μ e.pos with
    | none => exact subset_rfl
    | some i' => exact Finset.subset_insert _ _
theorem stateAt_add (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (a b : ℕ) :
    stateAt I ω s₀ (a + b) = stateAt I ω (stateAt I ω s₀ a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [stateAt, ih]
theorem stateAt_inv (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m} (h : Inv I ω s₀)
    (t : ℕ) : Inv I ω (stateAt I ω s₀ t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rcases hs : step I ω (stateAt I ω s₀ t) with _ | ⟨e, s'⟩
    · rw [Basic.stateAt_succ_none hs]; exact ih
    · rw [Basic.stateAt_succ_some hs]; exact step_inv I ω ih hs
theorem stateAt_stop (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ)
    (h : step I ω (stateAt I ω s₀ t) = none) (t' : ℕ) (ht : t ≤ t') :
    stateAt I ω s₀ t' = stateAt I ω s₀ t := by
  induction t', ht using Nat.le_induction with
  | base => rfl
  | succ t' _ ih =>
    rw [Basic.stateAt_succ_none (by rw [ih]; exact h), ih]
theorem terminates_of_inv (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m}
    (h : Inv I ω s₀) : Terminates I ω s₀ := by
  unfold Terminates
  by_contra hne
  have hall : ∀ t ≤ fuel1 n m, step I ω (stateAt I ω s₀ t) ≠ none := by
    intro t ht hnone
    exact hne (by rw [stateAt_stop I ω s₀ t hnone _ ht]; exact hnone)
  have hp : ∀ t ≤ fuel1 n m + 1, pot (stateAt I ω s₀ t) = pot s₀ + t := by
    intro t
    induction t with
    | zero => intro; rfl
    | succ t ih =>
      intro ht
      obtain ⟨⟨e, s'⟩, hs⟩ := Option.ne_none_iff_exists'.1 (hall t (by omega))
      rw [Basic.stateAt_succ_some hs, step_pot I ω (stateAt_inv I ω h t) hs, ih (by omega)]
      ring
  have this : pot (stateAt I ω s₀ (fuel1 n m + 1)) ≤ fuel1 n m := pot_le _
  rw [hp _ le_rfl] at this; omega
theorem numIters_spec (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m} (h : Inv I ω s₀) :
    numIters I ω s₀ ≤ fuel1 n m ∧ step I ω (stateAt I ω s₀ (numIters I ω s₀)) = none ∧
      ∀ t < numIters I ω s₀, step I ω (stateAt I ω s₀ t) ≠ none := by
  have hT := terminates_of_inv I ω h
  unfold Terminates at hT
  unfold numIters
  cases hf : (List.range (fuel1 n m + 1)).find?
      (fun t => (step I ω (stateAt I ω s₀ t)).isNone) with
  | none =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hT]) (hf (fuel1 n m) (by simp))
  | some t0 =>
    rw [List.find?_range_eq_some] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [Option.getD_some]
    refine ⟨by simpa [Nat.lt_succ_iff] using h2, by simpa using h1, fun t ht => ?_⟩
    have := h3 t ht
    intro hn; rw [hn] at this; simp at this
theorem stateAt_eq_final (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m}
    (h : Inv I ω s₀) (t : ℕ) (ht : numIters I ω s₀ ≤ t) :
    stateAt I ω s₀ t = finalState I ω s₀ := by
  obtain ⟨h1, h2, _⟩ := numIters_spec I ω h
  unfold finalState
  rw [stateAt_stop I ω s₀ _ h2 t ht, stateAt_stop I ω s₀ _ h2 _ h1]
namespace Basic
theorem stable_of_stuck {I : Instance n m} {ω : ValueTable n m} {s : State n m} (hs : Inv I ω s)
    (h : ∀ i, s.μ i = none → ∀ j, (i, j) ∈ s.rej) : IsInterimStable I ω s.Z s.μ := by
  refine ⟨hs.matching, hs.matchedZ, fun i j ⟨_, happ, hpos⟩ => ?_⟩
  by_cases hr : (i, j) ∈ s.rej
  · exact absurd (hs.rejValid i j hr) (not_le.2 hpos)
  · cases hμ : s.μ i with
    | none => exact hr (h i hμ j)
    | some j0 =>
      have ht := hs.top i j0 hμ j hr
      unfold appVal at happ; rw [hμ] at happ
      exact absurd (WithBot.coe_lt_coe.1 happ) (not_lt.2 ht)
end Basic
theorem stable_of_step_none (I : Instance n m) (ω : ValueTable n m) {s : State n m}
    (hs : Inv I ω s) (h : step I ω s = none) : IsInterimStable I ω s.Z s.μ := by
  rw [step_eq_none_iff] at h
  refine Basic.stable_of_stuck hs (fun i hi j => ?_)
  by_contra hr; exact h i ⟨hi, j, hr⟩
theorem final_stable (I : Instance n m) (ω : ValueTable n m) {s₀ : State n m} (h : Inv I ω s₀) :
    Terminates I ω s₀ ∧ IsInterimStable I ω (finalState I ω s₀).Z (finalState I ω s₀).μ := by
  have hT := terminates_of_inv I ω h
  exact ⟨hT, stable_of_step_none I ω (stateAt_inv I ω h _) hT⟩
theorem lemma3 (I : Instance n m) (ω : ValueTable n m) :
    Terminates I ω State.empty ∧ alg1T I ω ≤ fuel1 n m ∧
      IsInterimStable I ω (alg1 I ω).Z (alg1 I ω).μ := by
  have h := final_stable I ω (inv_empty I ω)
  exact ⟨h.1, (numIters_spec I ω (inv_empty I ω)).1, h.2⟩
namespace Basic
noncomputable def daF (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) (i : Fin n) (best : Option (Fin m)) (j : Fin m) : Option (Fin m) :=
  if (i, j) ∈ L ∧ (i, j) ∉ s.rej then
    match best with
    | none => some j
    | some b => if vZ I ω s.Z i b < vZ I ω s.Z i j then some j else some b
  else best
theorem daTop_eq_fold (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) (i : Fin n) :
    daTop I ω L s i = (List.finRange m).foldl (daF I ω L s i) none := rfl
def DInv (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m) (i : Fin n)
    (r : Option (Fin m)) (l : List (Fin m)) : Prop :=
  (r = none ↔ ∀ j ∈ l, ¬ ((i, j) ∈ L ∧ (i, j) ∉ s.rej)) ∧
  ∀ b, r = some b → (i, b) ∈ L ∧ (i, b) ∉ s.rej ∧ ∀ j' ∈ l, (i, j') ∈ L → (i, j') ∉ s.rej →
    vZ I ω s.Z i j' ≤ vZ I ω s.Z i b
theorem da_all (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m)
    (i : Fin n) (l : List (Fin m)) : DInv I ω L s i (l.foldl (daF I ω L s i) none) l := by
  induction l using List.reverseRecOn with
  | nil => refine ⟨by simp, fun b hb => ?_⟩; simp at hb
  | append_singleton l a ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨hn, hs⟩ := ih
    generalize l.foldl (daF I ω L s i) none = best at hn hs
    unfold daF
    by_cases ha : (i, a) ∈ L ∧ (i, a) ∉ s.rej
    · rw [if_pos ha]
      cases best with
      | none =>
        have hall := hn.1 rfl
        refine ⟨by simp [ha], fun b hb => ?_⟩
        simp only [Option.some.injEq] at hb; subst hb
        refine ⟨ha.1, ha.2, fun j' hj' hL hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact absurd ⟨hL, hr⟩ (hall j' hj')
        · simp at hj'; subst hj'; exact le_rfl
      | some b =>
        obtain ⟨hbL, hbr, hb3⟩ := hs b rfl
        dsimp only
        split_ifs with hc
        · refine ⟨by simp [ha], fun b' hb' => ?_⟩
          simp only [Option.some.injEq] at hb'; subst hb'
          refine ⟨ha.1, ha.2, fun j' hj' hL hr => ?_⟩
          rcases List.mem_append.1 hj' with hj' | hj'
          · exact (hb3 j' hj' hL hr).trans hc.le
          · simp at hj'; subst hj'; exact le_rfl
        · refine ⟨by simp [ha], fun b' hb' => ?_⟩
          simp only [Option.some.injEq] at hb'; subst hb'
          refine ⟨hbL, hbr, fun j' hj' hL hr => ?_⟩
          rcases List.mem_append.1 hj' with hj' | hj'
          · exact hb3 j' hj' hL hr
          · simp at hj'; subst hj'; exact not_lt.1 hc
    · rw [if_neg ha]
      refine ⟨?_, fun b hb => ?_⟩
      · rw [hn]; constructor
        · intro h j hj; rcases List.mem_append.1 hj with hj | hj
          · exact h j hj
          · simp at hj; subst hj; exact ha
        · intro h j hj; exact h j (List.mem_append_left _ hj)
      · obtain ⟨h1, h2, h3⟩ := hs b hb
        refine ⟨h1, h2, fun j' hj' hL hr => ?_⟩
        rcases List.mem_append.1 hj' with hj' | hj'
        · exact h3 j' hj' hL hr
        · simp at hj'; subst hj'; exact absurd ⟨hL, hr⟩ ha
theorem daTop_inv (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m)
    (i : Fin n) : DInv I ω L s i (daTop I ω L s i) (List.finRange m) := by
  rw [daTop_eq_fold]; exact da_all I ω L s i _
end Basic
theorem daStep_cases (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m)
    (e : StepInfo n m) (s' : State n m) (h : daStep I ω L s = some (e, s')) :
    s.μ e.app = none ∧ (e.app, e.pos) ∈ L ∧ (e.app, e.pos) ∉ s.rej ∧
    (∀ j', (e.app, j') ∈ L → (e.app, j') ∉ s.rej → vZ I ω s.Z e.app j' ≤ vZ I ω s.Z e.app e.pos) ∧
    ((e.act = Act.proposalAccepted ∧
        posVal I ω s.Z s.μ e.pos < ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ∧
        s' = { s with
          μ := acceptInto s.μ e.app e.pos
          rej := match partner s.μ e.pos with
            | none => s.rej
            | some i' => insert (i', e.pos) s.rej }) ∨
     (e.act = Act.proposalRejected ∧
        ((uZ I ω s.Z e.pos e.app : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ e.pos ∧
        s' = { s with rej := insert (e.app, e.pos) s.rej })) := by
  unfold daStep at h
  split at h
  · exact absurd h (by simp)
  · next i hf =>
    split at h
    · exact absurd h (by simp)
    · next j hj =>
      have hi : s.μ i = none := by
        have := List.find?_some hf; simp only [decide_eq_true_eq] at this; exact this.1
      obtain ⟨hjL, hjr, hmax⟩ := (Basic.daTop_inv I ω L s i).2 j hj
      have hmax' : ∀ j', (i, j') ∈ L → (i, j') ∉ s.rej → vZ I ω s.Z i j' ≤ vZ I ω s.Z i j :=
        fun j' => hmax j' (List.mem_finRange _)
      by_cases h1 : posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ)
      · rw [if_pos h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hi, hjL, hjr, hmax', Or.inl ⟨rfl, h1, rfl⟩⟩
      · rw [if_neg h1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hi, hjL, hjr, hmax', Or.inr ⟨rfl, not_lt.1 h1, rfl⟩⟩
theorem daStep_eq_none_iff (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    (s : State n m) :
    daStep I ω L s = none ↔ ∀ i, s.μ i = none → ∀ j, (i, j) ∈ L → (i, j) ∈ s.rej := by
  constructor
  · intro h
    unfold daStep at h
    split at h
    · next hf =>
      intro i hi j hL
      have := List.find?_eq_none.1 hf i (List.mem_finRange i)
      by_contra hr
      exact this (by simp only [decide_eq_true_eq]; exact ⟨hi, j, hL, hr⟩)
    · next i hf =>
      exfalso
      have := List.find?_some hf
      simp only [decide_eq_true_eq] at this
      obtain ⟨_, j, hL, hr⟩ := this
      split at h
      · next hn =>
        exact ((Basic.daTop_inv I ω L s i).1.1 hn) j (List.mem_finRange _) ⟨hL, hr⟩
      · split_ifs at h
  · intro h
    unfold daStep
    have : (List.finRange n).find?
        (fun i => decide (s.μ i = none ∧ ∃ j, (i, j) ∈ L ∧ (i, j) ∉ s.rej)) = none := by
      rw [List.find?_eq_none]
      intro i _
      simp only [decide_eq_true_eq, not_and, not_exists]
      intro hi j hL hr; exact hr (h i hi j hL)
    rw [this]
theorem daStep_inv (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    {s s' : State n m} {e : StepInfo n m} (hs : Inv I ω s) (hL : ListsOK I ω s.Z L)
    (h : daStep I ω L s = some (e, s')) : Inv I ω s' ∧ s'.Z = s.Z := by
  obtain ⟨hi, hjL, hjr, hmax, hc⟩ := daStep_cases I ω L s e s' h
  rcases hc with ⟨_, hlt, rfl⟩ | ⟨_, hle, rfl⟩
  · refine ⟨Basic.inv_accept hs hi (hL.1 _ hjL) hjr hlt (fun j' hr => ?_), rfl⟩
    by_cases hj' : (e.app, j') ∈ L
    · exact hmax j' hj' hr
    · exact hL.2 _ _ _ hjL hj'
  · exact ⟨Basic.inv_reject hs hi hle, rfl⟩
namespace Basic
theorem daStep_potR (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m)
    {s s' : State n m} {e : StepInfo n m} (hs : Inv I ω s)
    (h : daStep I ω L s = some (e, s')) : potR s' = potR s + 1 := by
  obtain ⟨hi, _, hjr, _, hc⟩ := daStep_cases I ω L s e s' h
  rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
  · exact potR_accept hs hi
  · exact potR_reject hjr
theorem potR_le (s : State n m) : potR s ≤ fuelDA n m := by
  unfold potR fuelDA
  have h2 : s.rej.card ≤ n * m := (Finset.card_le_univ _).trans (by simp)
  have h3 : m - unmatchedPositions s.μ ≤ m := Nat.sub_le _ _
  omega
theorem daLog_spec (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (f : ℕ) :
    ∀ s : State n m, Inv I ω s → ListsOK I ω s.Z L →
      Inv I ω (daLog I ω L f s).2 ∧ (daLog I ω L f s).2.Z = s.Z ∧
        (daStep I ω L (daLog I ω L f s).2 = none ∨ potR s + f ≤ potR (daLog I ω L f s).2) := by
  induction f with
  | zero => intro s hs _; exact ⟨hs, rfl, Or.inr le_rfl⟩
  | succ f ih =>
    intro s hs hL
    cases hd : daStep I ω L s with
    | none =>
      have : daLog I ω L (f + 1) s = ([], s) := by simp only [daLog, hd]
      rw [this]; exact ⟨hs, rfl, Or.inl hd⟩
    | some p =>
      obtain ⟨e, s'⟩ := p
      have : (daLog I ω L (f + 1) s).2 = (daLog I ω L f s').2 := by simp only [daLog, hd]
      rw [this]
      obtain ⟨hs', hZ⟩ := daStep_inv I ω L hs hL hd
      obtain ⟨h1, h2, h3⟩ := ih s' hs' (hZ ▸ hL)
      refine ⟨h1, h2.trans hZ, ?_⟩
      rcases h3 with h3 | h3
      · exact Or.inl h3
      · right; rw [daStep_potR I ω L hs hd] at h3; omega
end Basic
theorem daRun_spec (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) {s : State n m}
    (hs : Inv I ω s) (hL : ListsOK I ω s.Z L) :
    Inv I ω (daRun I ω L s) ∧ (daRun I ω L s).Z = s.Z ∧ daStep I ω L (daRun I ω L s) = none := by
  obtain ⟨h1, h2, h3⟩ := Basic.daLog_spec I ω L (fuelDA n m) s hs hL
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | h3
  · exact h3
  · unfold daRun
    cases hd : daStep I ω L (daLog I ω L (fuelDA n m) s).2 with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨e, s'⟩ := p
      have := Basic.daStep_potR I ω L h1 hd
      have := Basic.potR_le s'
      omega
theorem truncated_ok (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) :
    ListsOK I ω Z (truncatedLists I ω Z) := by
  refine ⟨fun p hp => (Finset.mem_filter.1 hp).1, fun i j j' hj hj' => ?_⟩
  simp only [truncatedLists, Finset.mem_filter] at hj hj'
  obtain ⟨_, hjr⟩ := hj
  by_cases hz : (i, j') ∈ Z
  · have hn : ¬ ∀ j'', (i, j'') ∉ Z → RanksAbove I ω Z i j' j'' := fun h => hj' ⟨hz, h⟩
    rw [not_forall] at hn
    obtain ⟨j'', hn⟩ := hn
    rw [Classical.not_imp] at hn
    obtain ⟨hj''Z, hnr⟩ := hn
    have h1 := hjr j'' hj''Z
    unfold RanksAbove at h1 hnr
    rw [not_or, not_lt] at hnr
    rcases h1 with h1 | ⟨h1, _⟩
    · exact hnr.1.trans h1.le
    · exact hnr.1.trans h1.ge
  · rcases hjr j' hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.ge
theorem full_ok (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (hZ : ∀ p, p ∈ Z) : ListsOK I ω Z fullLists :=
  ⟨fun p _ => hZ p, fun i j j' _ hj' => absurd (Finset.mem_univ _) hj'⟩
theorem stable_of_daStep_none_full (I : Instance n m) (ω : ValueTable n m) {s : State n m}
    (hs : Inv I ω s) (h : daStep I ω fullLists s = none) : IsInterimStable I ω s.Z s.μ := by
  rw [daStep_eq_none_iff] at h
  exact Basic.stable_of_stuck hs (fun i hi j => h i hi j (Finset.mem_univ _))
theorem inv_insert (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    (i : Fin n) (j : Fin m) (hi : s.μ i = none) (hr : (i, j) ∉ s.rej) :
    Inv I ω { s with Z := insert (i, j) s.Z } := Basic.inv_insert' I ω hs i j hi hr
theorem ld_le_unhappy (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    (hl : ∀ i j, (i, j) ∈ s.Z → I.V i j < ω.1 i j → s.μ i = some j) :
    (ldCells I ω s.Z).card ≤ unhappyPositions I ω s := by
  unfold ldCells unhappyPositions
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    obtain ⟨hpZ, hv, hu⟩ := hp
    have hμ := hl p.1 p.2 hpZ hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rintro ⟨i', hi', hlike⟩
    have := (partner_eq_some_iff hs.matching i' p.2).1 hi'
    have he : i' = p.1 := hs.matching i' p.1 p.2 this hμ
    subst he
    exact hu hlike.2
  · intro p hp q hq he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have h1 := hl p.1 p.2 hp.1 hp.2.1
    have h2 := hl q.1 q.2 hq.1 hq.2.1
    rw [← he] at h2
    exact Prod.ext (hs.matching _ _ _ h1 h2) he
theorem liked_card (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    (hl : ∀ i j, (i, j) ∈ s.Z → (I.V i j < ω.1 i j ↔ s.μ i = some j)) :
    (likedCells I ω s.Z).card + unmatchedPositions s.μ = m := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j => partner s.μ j = none)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  unfold unmatchedPositions
  suffices hc : (likedCells I ω s.Z).card =
      (Finset.univ.filter fun j : Fin m => ¬ partner s.μ j = none).card by omega
  unfold likedCells
  refine Finset.card_nbij Prod.snd ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    have hμ := (hl p.1 p.2 hp.1).1 hp.2
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [(partner_eq_some_iff hs.matching p.1 p.2).2 hμ]; simp
  · intro p hp q hq he
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have h1 := (hl p.1 p.2 hp.1).1 hp.2
    have h2 := (hl q.1 q.2 hq.1).1 hq.2
    rw [← he] at h2
    exact Prod.ext (hs.matching _ _ _ h1 h2) he
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hj
    have hμ := Basic.partner_spec hi
    have hZ := hs.matchedZ i j hμ
    refine ⟨(i, j), ?_, rfl⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hZ, (hl i j hZ).2 hμ⟩
end InterviewSched

end IS_Basic

section IS_Meas
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
def DMeas {Ω α : Type*} [MeasurableSpace Ω] (f : Ω → α) : Prop :=
  ∀ a, MeasurableSet {ω | f ω = a}
theorem DMeas.const {Ω α : Type*} [MeasurableSpace Ω] (a : α) : DMeas (fun _ : Ω => a) := by
  intro b; exact MeasurableSet.const _
theorem DMeas.bind {Ω α β : Type*} [MeasurableSpace Ω] [Countable α] {f : Ω → α}
    {g : α → Ω → β} (hf : DMeas f) (hg : ∀ a, DMeas (g a)) : DMeas (fun ω => g (f ω) ω) := by
  intro b
  have : {ω | g (f ω) ω = b} = ⋃ a, {ω | f ω = a} ∩ {ω | g a ω = b} := by
    ext ω; simp
  rw [this]; exact MeasurableSet.iUnion fun a => (hf a).inter (hg a b)
theorem DMeas.comp {Ω α β : Type*} [MeasurableSpace Ω] [Countable α] {f : Ω → α} (hf : DMeas f)
    (h : α → β) : DMeas (fun ω => h (f ω)) :=
  DMeas.bind (g := fun a _ => h a) hf (fun a => DMeas.const (h a))
theorem DMeas.ite {Ω α : Type*} [MeasurableSpace Ω] {p : Ω → Prop} (hp : MeasurableSet {ω | p ω})
    {f g : Ω → α} (hf : DMeas f) (hg : DMeas g) : DMeas (fun ω => if p ω then f ω else g ω) := by
  intro a
  have : {ω | (if p ω then f ω else g ω) = a} =
      ({ω | p ω} ∩ {ω | f ω = a}) ∪ ({ω | p ω}ᶜ ∩ {ω | g ω = a}) := by
    ext ω; by_cases h : p ω <;> simp [h]
  rw [this]; exact (hp.inter (hf a)).union (hp.compl.inter (hg a))
theorem DMeas.decide {Ω : Type*} [MeasurableSpace Ω] {p : Ω → Prop}
    (hp : MeasurableSet {ω | p ω}) : DMeas (fun ω => decide (p ω)) := by
  intro b
  cases b
  · have : {ω | Decidable.decide (p ω) = false} = {ω | p ω}ᶜ := by ext ω; simp
    rw [this]; exact hp.compl
  · have : {ω | Decidable.decide (p ω) = true} = {ω | p ω} := by ext ω; simp
    rw [this]; exact hp
theorem DMeas.measurable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [Countable α] {f : Ω → α} (hf : DMeas f) : Measurable f := by
  intro s _
  have : f ⁻¹' s = ⋃ a ∈ s, {ω | f ω = a} := by ext ω; simp
  rw [this]; exact MeasurableSet.biUnion (Set.to_countable s) fun a _ => hf a
theorem DMeas.of_measurable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : Ω → α} (hf : Measurable f) : DMeas f :=
  fun a => hf (measurableSet_singleton a)
theorem DMeas.prodMk {Ω α β : Type*} [MeasurableSpace Ω] [Countable α] [Countable β]
    {f : Ω → α} {g : Ω → β} (hf : DMeas f) (hg : DMeas g) : DMeas (fun ω => (f ω, g ω)) := by
  rintro ⟨a, b⟩
  have : {ω | (f ω, g ω) = (a, b)} = {ω | f ω = a} ∩ {ω | g ω = b} := by
    ext ω; simp [Prod.ext_iff]
  rw [this]; exact (hf a).inter (hg b)
theorem measurable_vZ (I : Instance n m) (Z : InterviewSet n m) (i : Fin n) (j : Fin m) :
    Measurable (fun ω : ValueTable n m => vZ I ω Z i j) := by
  by_cases h : (i, j) ∈ Z
  · simp only [vZ, h, if_true]
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  · simp only [vZ, h, if_false]; exact measurable_const
theorem measurable_uZ (I : Instance n m) (Z : InterviewSet n m) (j : Fin m) (i : Fin n) :
    Measurable (fun ω : ValueTable n m => uZ I ω Z j i) := by
  by_cases h : (i, j) ∈ Z
  · simp only [uZ, h, if_true]
    exact (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd)
  · simp only [uZ, h, if_false]; exact measurable_const
theorem measurableSet_likesApp (I : Instance n m) (Z : InterviewSet n m) (i : Fin n) (j : Fin m) :
    MeasurableSet {ω : ValueTable n m | LikesApp I ω Z i j} := by
  by_cases h : (i, j) ∈ Z
  · simp only [LikesApp, h, true_and]
    exact measurableSet_lt measurable_const
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
  · simp only [LikesApp, h, false_and, Set.ofPred_false]; exact MeasurableSet.empty
theorem measurableSet_likesPos (I : Instance n m) (Z : InterviewSet n m) (j : Fin m) (i : Fin n) :
    MeasurableSet {ω : ValueTable n m | LikesPos I ω Z j i} := by
  by_cases h : (i, j) ∈ Z
  · simp only [LikesPos, h, true_and]
    exact measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd))
  · simp only [LikesPos, h, false_and, Set.ofPred_false]; exact MeasurableSet.empty
theorem measurableSet_noTie (I : Instance n m) : MeasurableSet {ω : ValueTable n m | NoTie I ω} := by
  simp only [NoTie, Set.ofPred_forall, Set.ofPred_and]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  refine MeasurableSet.inter ?_ ?_
  · exact (measurableSet_eq_fun
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
      measurable_const).compl
  · exact (measurableSet_eq_fun
      ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd))
      measurable_const).compl
theorem measurableSet_hasLike (I : Instance n m) (Z : InterviewSet n m) (i : Fin n) :
    MeasurableSet {ω : ValueTable n m | HasLike I ω Z i} := by
  simp only [HasLike, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun j => measurableSet_likesApp I Z i j
namespace Meas
theorem foldl {Ω α β : Type*} [MeasurableSpace Ω] [Countable α] (F : Ω → α → β → α)
    (l : List β) (init : Ω → α) (hinit : DMeas init) (hF : ∀ a b, DMeas (fun ω => F ω a b)) :
    DMeas (fun ω => l.foldl (F ω) (init ω)) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons b l ih =>
    exact ih (fun ω => F ω (init ω) b) (DMeas.bind (g := fun a ω => F ω a b) hinit fun a => hF a b)
theorem ite {Ω α : Type*} [MeasurableSpace Ω] {p : Ω → Prop} {inst : ∀ ω, Decidable (p ω)}
    (hp : MeasurableSet {ω | p ω}) {f g : Ω → α} (hf : DMeas f) (hg : DMeas g) :
    DMeas (fun ω => @_root_.ite _ (p ω) (inst ω) (f ω) (g ω)) := by
  intro a
  have : {ω | @_root_.ite _ (p ω) (inst ω) (f ω) (g ω) = a} =
      ({ω | p ω} ∩ {ω | f ω = a}) ∪ ({ω | p ω}ᶜ ∩ {ω | g ω = a}) := by
    ext ω; by_cases h : p ω <;> simp [h]
  rw [this]; exact (hp.inter (hf a)).union (hp.compl.inter (hg a))
variable {n m : ℕ}
theorem vlt (I : Instance n m) (Z : InterviewSet n m) (i : Fin n) (a b : Fin m) :
    MeasurableSet {ω : ValueTable n m | vZ I ω Z i a < vZ I ω Z i b} :=
  measurableSet_lt (measurable_vZ I Z i a) (measurable_vZ I Z i b)
theorem veq (I : Instance n m) (Z : InterviewSet n m) (i : Fin n) (a b : Fin m) :
    MeasurableSet {ω : ValueTable n m | vZ I ω Z i a = vZ I ω Z i b} :=
  measurableSet_eq_fun (measurable_vZ I Z i a) (measurable_vZ I Z i b)
theorem pp_lt (I : Instance n m) (Z : InterviewSet n m) (μ : Matching n m) (a b : Fin m) :
    MeasurableSet {ω : ValueTable n m | posVal I ω Z μ a < posVal I ω Z μ b} := by
  unfold posVal
  cases ha : partner μ a <;> cases hb : partner μ b <;> simp only
  · simp
  · simp
  · simp
  · simp only [WithBot.coe_lt_coe]; exact measurableSet_lt (measurable_uZ I Z _ _) (measurable_uZ I Z _ _)
theorem pu_lt (I : Instance n m) (Z : InterviewSet n m) (μ : Matching n m) (j : Fin m) (i : Fin n) :
    MeasurableSet {ω : ValueTable n m | posVal I ω Z μ j < ((uZ I ω Z j i : ℝ) : WithBot ℝ)} := by
  unfold posVal
  cases ha : partner μ j <;> simp only
  · simp
  · simp only [WithBot.coe_lt_coe]; exact measurableSet_lt (measurable_uZ I Z _ _) (measurable_uZ I Z _ _)
theorem up_le (I : Instance n m) (Z : InterviewSet n m) (μ : Matching n m) (j : Fin m) (i : Fin n) :
    MeasurableSet {ω : ValueTable n m | ((uZ I ω Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω Z μ j} := by
  have : {ω : ValueTable n m | ((uZ I ω Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω Z μ j} =
      {ω : ValueTable n m | posVal I ω Z μ j < ((uZ I ω Z j i : ℝ) : WithBot ℝ)}ᶜ := by
    ext ω; simp
  rw [this]; exact (pu_lt I Z μ j i).compl
theorem pick (I : Instance n m) (s : State n m) (i : Fin n) :
    DMeas (fun ω : ValueTable n m => pickPosition I ω s i) := by
  unfold pickPosition
  refine foldl _ _ _ (DMeas.const none) ?_
  intro best j
  by_cases hr : (i, j) ∈ s.rej
  · simp only [hr, if_true]; exact DMeas.const _
  · simp only [hr, if_false]
    cases best with
    | none => exact DMeas.const _
    | some b =>
      exact ite ((vlt I s.Z i b j).union ((veq I s.Z i j b).inter (pp_lt I s.Z s.μ j b)))
        (DMeas.const _) (DMeas.const _)
noncomputable def stepBody (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (j : Fin m) : Option (StepInfo n m × State n m) :=
  if (i, j) ∉ s.Z ∧ posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) then
    some (⟨i, j, Act.interview⟩, { s with Z := insert (i, j) s.Z })
  else if ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j then
    some (⟨i, j, if (i, j) ∈ s.Z then Act.proposalRejected else Act.rejectNoInterview⟩,
      { s with rej := insert (i, j) s.rej })
  else
    some (⟨i, j, Act.proposalAccepted⟩,
      { s with
        μ := acceptInto s.μ i j
        rej := match partner s.μ j with
          | none => s.rej
          | some i' => insert (i', j) s.rej })
theorem step_eq (I : Instance n m) (ω : ValueTable n m) (s : State n m) :
    step I ω s = match selectApplicant s with
      | none => none
      | some i => (pickPosition I ω s i).bind (stepBody I ω s i) := by
  unfold step
  rcases h : selectApplicant s with _ | i
  · rfl
  · rcases h2 : pickPosition I ω s i with _ | j
    · simp only [h2, Option.bind_none]
    · simp only [h2, Option.bind_some]; rfl
theorem stepBody_dmeas (I : Instance n m) (s : State n m) (i : Fin n) (j : Fin m) :
    DMeas (fun ω : ValueTable n m => stepBody I ω s i j) := by
  unfold stepBody
  by_cases hz : (i, j) ∈ s.Z
  · simp only [hz, not_true_eq_false, false_and, if_false]
    exact ite (up_le I s.Z s.μ j i) (DMeas.const _) (DMeas.const _)
  · simp only [hz, not_false_eq_true, true_and]
    exact ite (pu_lt I s.Z s.μ j i) (DMeas.const _)
      (ite (up_le I s.Z s.μ j i) (DMeas.const _) (DMeas.const _))
theorem daTop_dmeas (I : Instance n m) (L : PrefLists n m) (s : State n m) (i : Fin n) :
    DMeas (fun ω : ValueTable n m => daTop I ω L s i) := by
  unfold daTop
  refine foldl _ _ _ (DMeas.const none) ?_
  intro best j
  by_cases hr : (i, j) ∈ L ∧ (i, j) ∉ s.rej
  · simp only [hr]
    cases best with
    | none => exact DMeas.const _
    | some b => exact ite (vlt I s.Z i b j) (DMeas.const _) (DMeas.const _)
  · simp only [hr, if_false]; exact DMeas.const _
noncomputable def daBody (I : Instance n m) (ω : ValueTable n m) (s : State n m) (i : Fin n)
    (j : Fin m) : Option (StepInfo n m × State n m) :=
  if posVal I ω s.Z s.μ j < ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) then
    some (⟨i, j, Act.proposalAccepted⟩,
      { s with
        μ := acceptInto s.μ i j
        rej := match partner s.μ j with
          | none => s.rej
          | some i' => insert (i', j) s.rej })
  else
    some (⟨i, j, Act.proposalRejected⟩, { s with rej := insert (i, j) s.rej })
theorem daStep_eq (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (s : State n m) :
    daStep I ω L s = match (List.finRange n).find?
        (fun i => decide (s.μ i = none ∧ ∃ j, (i, j) ∈ L ∧ (i, j) ∉ s.rej)) with
      | none => none
      | some i => (daTop I ω L s i).bind (daBody I ω s i) := by
  unfold daStep
  rcases h : (List.finRange n).find?
      (fun i => decide (s.μ i = none ∧ ∃ j, (i, j) ∈ L ∧ (i, j) ∉ s.rej)) with _ | i
  · rfl
  · rcases h2 : daTop I ω L s i with _ | j
    · simp only [h2, Option.bind_none]
    · simp only [h2, Option.bind_some]; rfl
theorem step_Z_mono (I : Instance n m) (ω : ValueTable n m) {s s' : State n m}
    {e : StepInfo n m} (h : step I ω s = some (e, s')) : s.Z ⊆ s'.Z := by
  rw [step_eq] at h
  rcases hs : selectApplicant s with _ | i
  · simp [hs] at h
  · simp only [hs] at h
    rcases hp : pickPosition I ω s i with _ | j
    · simp [hp] at h
    · simp only [hp, Option.bind_some, stepBody] at h
      split_ifs at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
      all_goals first | exact Finset.subset_insert _ _ | exact subset_rfl
end Meas
theorem dmeas_step (I : Instance n m) (s : State n m) :
    DMeas (fun ω : ValueTable n m => step I ω s) := by
  simp only [Meas.step_eq]
  cases selectApplicant s with
  | none => exact DMeas.const _
  | some i =>
    exact DMeas.bind (g := fun o ω => Option.bind o (Meas.stepBody I ω s i)) (Meas.pick I s i)
      fun o => by
        cases o with
        | none => exact DMeas.const _
        | some j => exact Meas.stepBody_dmeas I s i j
theorem dmeas_daStep (I : Instance n m) (L : PrefLists n m) (s : State n m) :
    DMeas (fun ω : ValueTable n m => daStep I ω L s) := by
  simp only [Meas.daStep_eq]
  cases (List.finRange n).find? (fun i => decide (s.μ i = none ∧ ∃ j, (i, j) ∈ L ∧ (i, j) ∉ s.rej)) with
  | none => exact DMeas.const _
  | some i =>
    exact DMeas.bind (g := fun o ω => Option.bind o (Meas.daBody I ω s i)) (Meas.daTop_dmeas I L s i)
      fun o => by
        cases o with
        | none => exact DMeas.const _
        | some j =>
          exact Meas.ite (Meas.pu_lt I s.Z s.μ j i) (DMeas.const _) (DMeas.const _)
theorem dmeas_truncatedLists (I : Instance n m) (Z : InterviewSet n m) :
    DMeas (fun ω : ValueTable n m => truncatedLists I ω Z) := by
  let P : ValueTable n m → Fin n × Fin m → Prop := fun ω p =>
    ∀ j', (p.1, j') ∉ Z → RanksAbove I ω Z p.1 p.2 j'
  have hP : ∀ p, MeasurableSet {ω | P ω p} := by
    intro p
    have : {ω | P ω p} = ⋂ j', {ω | (p.1, j') ∉ Z → RanksAbove I ω Z p.1 p.2 j'} := by
      ext ω; simp [P]
    rw [this]
    refine MeasurableSet.iInter fun j' => ?_
    by_cases hj : (p.1, j') ∈ Z
    · convert MeasurableSet.univ using 1
      ext ω; simp [hj]
    · convert (Meas.vlt I Z p.1 j' p.2).union
        ((Meas.veq I Z p.1 p.2 j').inter (MeasurableSet.const (p.2 < j'))) using 1
      ext ω; simp [hj, RanksAbove]
  have hD : DMeas (fun ω => fun p => decide (P ω p)) := by
    intro v
    have : {ω | (fun p => decide (P ω p)) = v} = ⋂ p, {ω | decide (P ω p) = v p} := by
      ext ω; simp [funext_iff]
    rw [this]
    refine MeasurableSet.iInter fun p => ?_
    cases v p
    · convert (hP p).compl using 1; ext ω; simp
    · convert (hP p) using 1; ext ω; simp
  have heq : (fun ω : ValueTable n m => truncatedLists I ω Z) =
      fun ω => (fun v : Fin n × Fin m → Bool => Z.filter fun p => v p = true)
        (fun p => decide (P ω p)) := by
    funext ω; ext p; simp [truncatedLists, P]
  rw [heq]; exact DMeas.comp hD (fun v : Fin n × Fin m → Bool => Z.filter fun p => v p = true)
theorem measurable_stateAt (I : Instance n m) (s₀ : State n m) (t : ℕ) :
    Measurable (fun ω : ValueTable n m => stateAt I ω s₀ t) := by
  refine DMeas.measurable ?_
  induction t with
  | zero => exact DMeas.const _
  | succ t ih =>
    have heq : (fun ω : ValueTable n m => stateAt I ω s₀ (t + 1)) = fun ω =>
        (fun (a : State n m) ω => match step I ω a with
          | none => a
          | some (_, s') => s') (stateAt I ω s₀ t) ω := by
      funext ω; rfl
    rw [heq]
    refine DMeas.bind (g := fun (a : State n m) ω => match step I ω a with
          | none => a
          | some (_, s') => s') ih fun a => ?_
    exact DMeas.bind (g := fun o _ => match o with
      | none => a
      | some (_, s') => s') (dmeas_step I a) fun o => DMeas.const _
theorem measurable_finalState (I : Instance n m) (s₀ : State n m) :
    Measurable (fun ω : ValueTable n m => finalState I ω s₀) :=
  measurable_stateAt I s₀ (fuel1 n m)
theorem agree_vZ {I : Instance n m} {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') : vZ I ω Z = vZ I ω' Z := by
  funext i j
  by_cases hm : (i, j) ∈ Z
  · simp [vZ, hm, (h _ hm).1]
  · simp [vZ, hm]
theorem agree_uZ {I : Instance n m} {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') : uZ I ω Z = uZ I ω' Z := by
  funext j i
  by_cases hm : (i, j) ∈ Z
  · simp [uZ, hm, (h _ hm).2]
  · simp [uZ, hm]
theorem agree_posVal {I : Instance n m} {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') : posVal I ω Z = posVal I ω' Z := by
  funext μ j
  simp only [posVal, agree_uZ (I := I) h]
theorem agree_appVal {I : Instance n m} {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') : appVal I ω Z = appVal I ω' Z := by
  funext μ i
  simp only [appVal, agree_vZ (I := I) h]
theorem agree_likesApp {I : Instance n m} {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') (i : Fin n) (j : Fin m) : LikesApp I ω Z i j ↔ LikesApp I ω' Z i j := by
  unfold LikesApp
  constructor
  · rintro ⟨hm, hl⟩; exact ⟨hm, (h _ hm).1 ▸ hl⟩
  · rintro ⟨hm, hl⟩; exact ⟨hm, (h _ hm).1 ▸ hl⟩
theorem agree_likesPos {I : Instance n m} {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') (j : Fin m) (i : Fin n) : LikesPos I ω Z j i ↔ LikesPos I ω' Z j i := by
  unfold LikesPos
  constructor
  · rintro ⟨hm, hl⟩; exact ⟨hm, (h _ hm).2 ▸ hl⟩
  · rintro ⟨hm, hl⟩; exact ⟨hm, (h _ hm).2 ▸ hl⟩
theorem agree_mono {Z Z' : InterviewSet n m} {ω ω' : ValueTable n m} (h : AgreeOn Z' ω ω')
    (hZ : Z ⊆ Z') : AgreeOn Z ω ω' := fun p hp => h p (hZ hp)
theorem agree_symm {Z : InterviewSet n m} {ω ω' : ValueTable n m} (h : AgreeOn Z ω ω') :
    AgreeOn Z ω' ω := fun p hp => ⟨(h p hp).1.symm, (h p hp).2.symm⟩
theorem step_agree (I : Instance n m) (s : State n m) {ω ω' : ValueTable n m}
    (h : AgreeOn s.Z ω ω') : step I ω s = step I ω' s := by
  have e1 := agree_vZ (I := I) h
  have e2 := agree_uZ (I := I) h
  have e3 := agree_posVal (I := I) h
  simp only [step, pickPosition, e1, e2, e3]
theorem daStep_agree (I : Instance n m) (L : PrefLists n m) (s : State n m)
    {ω ω' : ValueTable n m} (h : AgreeOn s.Z ω ω') : daStep I ω L s = daStep I ω' L s := by
  have e1 := agree_vZ (I := I) h
  have e2 := agree_uZ (I := I) h
  have e3 := agree_posVal (I := I) h
  simp only [daStep, daTop, e1, e2, e3]
theorem truncatedLists_agree (I : Instance n m) (Z : InterviewSet n m) {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') : truncatedLists I ω Z = truncatedLists I ω' Z := by
  have e1 := agree_vZ (I := I) h
  unfold truncatedLists RanksAbove; rw [e1]
theorem stateAt_pred (I : Instance n m) (s₀ : State n m) (t : ℕ) {ω ω' : ValueTable n m}
    (h : AgreeOn (stateAt I ω s₀ t).Z ω ω') :
    stateAt I ω' s₀ t = stateAt I ω s₀ t ∧ stateAt I ω' s₀ (t + 1) = stateAt I ω s₀ (t + 1) := by
  have mono : ∀ t, (stateAt I ω s₀ t).Z ⊆ (stateAt I ω s₀ (t + 1)).Z := by
    intro t
    show (stateAt I ω s₀ t).Z ⊆ (match step I ω (stateAt I ω s₀ t) with
      | none => stateAt I ω s₀ t
      | some (_, s') => s').Z
    rcases hs : step I ω (stateAt I ω s₀ t) with _ | ⟨e, s'⟩
    · exact subset_rfl
    · exact Meas.step_Z_mono I ω hs
  have key : ∀ t, AgreeOn (stateAt I ω s₀ t).Z ω ω' → stateAt I ω' s₀ t = stateAt I ω s₀ t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro h
      have h' := agree_mono h (mono t)
      have e := ih h'
      show (match step I ω' (stateAt I ω' s₀ t) with
        | none => stateAt I ω' s₀ t
        | some (_, s') => s') = (match step I ω (stateAt I ω s₀ t) with
        | none => stateAt I ω s₀ t
        | some (_, s') => s')
      rw [e, step_agree I _ h']
  refine ⟨key t h, ?_⟩
  have e := key t h
  show (match step I ω' (stateAt I ω' s₀ t) with
    | none => stateAt I ω' s₀ t
    | some (_, s') => s') = (match step I ω (stateAt I ω s₀ t) with
    | none => stateAt I ω s₀ t
    | some (_, s') => s')
  rw [e, step_agree I _ h]
end InterviewSched

end IS_Meas

section IS_Prob
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
namespace Prob
theorem lmarg_idem {δ : Type*} [DecidableEq δ] {X : δ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : δ)
    (f : (∀ i, X i) → ℝ≥0∞) :
    lmarginal μ {i} (lmarginal μ {i} f) = lmarginal μ {i} f := by
  ext x
  rw [lmarginal_singleton (μ := μ) (lmarginal μ {i} f) i]
  simp only
  simp_rw [lmarginal_update_of_mem (μ := μ) (Finset.mem_singleton_self i)]
  simp [lintegral_const, measure_univ]
theorem pi_resample {δ : Type*} [Fintype δ] [DecidableEq δ] {X : δ → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : δ)
    (f : (∀ i, X i) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi μ = ∫⁻ x, ∫⁻ y, f (Function.update x i y) ∂μ i ∂Measure.pi μ := by
  have h := lintegral_eq_of_lmarginal_eq (μ := μ) {i} hf (hf.lmarginal μ) (lmarg_idem μ i f).symm
  rw [h]
  congr 1
  ext x
  rw [lmarginal_singleton]
theorem pi2_resample {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ν : α → β → Measure ℝ) [∀ a b, IsProbabilityMeasure (ν a b)] (a : α) (b : β)
    (f : (α → β → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f x ∂Measure.pi (fun a => Measure.pi (ν a)) =
      ∫⁻ x, ∫⁻ y, f (Function.update x a (Function.update (x a) b y)) ∂ν a b
        ∂Measure.pi (fun a => Measure.pi (ν a)) := by
  have hm : Measurable (fun q : (α → β → ℝ) × ℝ =>
      f (Function.update q.1 a (Function.update (q.1 a) b q.2))) := by
    fun_prop
  let ψ : (α → β → ℝ) → ℝ≥0∞ := fun g =>
    ∫⁻ y, f (Function.update g a (Function.update (g a) b y)) ∂ν a b
  have hψ : Measurable ψ := hm.lintegral_prod_right'
  rw [pi_resample (fun a => Measure.pi (ν a)) a f hf,
    pi_resample (fun a => Measure.pi (ν a)) a ψ hψ]
  refine lintegral_congr (fun x => ?_)
  have h1 : Measurable (fun z : β → ℝ => f (Function.update x a z)) :=
    hf.comp (measurable_update x)
  rw [pi_resample (ν a) b _ h1]
  refine lintegral_congr (fun z => ?_)
  simp only [ψ, Function.update_idem, Function.update_self]
theorem lawA_resample {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {γ : Type*} [MeasurableSpace γ]
    (ν : α → β → Measure ℝ) [∀ a b, IsProbabilityMeasure (ν a b)] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] (a : α) (b : β)
    (g : (α → β → ℝ) × γ → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂(Measure.pi (fun a => Measure.pi (ν a))).prod ρ =
      ∫⁻ z, ∫⁻ y, g (Function.update z.1 a (Function.update (z.1 a) b y), z.2) ∂ν a b
        ∂(Measure.pi (fun a => Measure.pi (ν a))).prod ρ := by
  have hm : Measurable (fun z : (α → β → ℝ) × γ =>
      ∫⁻ y, g (Function.update z.1 a (Function.update (z.1 a) b y), z.2) ∂ν a b) :=
    Measurable.lintegral_prod_right' (f := fun q : ((α → β → ℝ) × γ) × ℝ =>
      g (Function.update q.1.1 a (Function.update (q.1.1 a) b q.2), q.1.2)) (by fun_prop)
  rw [lintegral_prod_symm _ hg.aemeasurable, lintegral_prod_symm _ hm.aemeasurable]
  refine lintegral_congr (fun c => ?_)
  exact pi2_resample ν a b (fun x => g (x, c)) (by fun_prop)
theorem lawB_resample {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {γ : Type*} [MeasurableSpace γ]
    (ν : α → β → Measure ℝ) [∀ a b, IsProbabilityMeasure (ν a b)] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] (a : α) (b : β)
    (g : γ × (α → β → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ z, g z ∂ρ.prod (Measure.pi (fun a => Measure.pi (ν a))) =
      ∫⁻ z, ∫⁻ y, g (z.1, Function.update z.2 a (Function.update (z.2 a) b y)) ∂ν a b
        ∂ρ.prod (Measure.pi (fun a => Measure.pi (ν a))) := by
  have hm : Measurable (fun z : γ × (α → β → ℝ) =>
      ∫⁻ y, g (z.1, Function.update z.2 a (Function.update (z.2 a) b y)) ∂ν a b) :=
    Measurable.lintegral_prod_right' (f := fun q : (γ × (α → β → ℝ)) × ℝ =>
      g (q.1.1, Function.update q.1.2 a (Function.update (q.1.2 a) b q.2))) (by fun_prop)
  rw [lintegral_prod _ hg.aemeasurable, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr (fun c => ?_)
  exact pi2_resample ν a b (fun x => g (c, x)) (by fun_prop)
end Prob
noncomputable def cellLaw (I : Instance n m) (p : Fin n × Fin m) : Measure (ℝ × ℝ) :=
  (I.F p.1 p.2 : Measure ℝ).prod (I.G p.2 p.1 : Measure ℝ)
def setCell (ω : ValueTable n m) (p : Fin n × Fin m) (x : ℝ × ℝ) : ValueTable n m :=
  (Function.update ω.1 p.1 (Function.update (ω.1 p.1) p.2 x.1),
   Function.update ω.2 p.2 (Function.update (ω.2 p.2) p.1 x.2))
def cellVal (ω : ValueTable n m) (p : Fin n × Fin m) : ℝ × ℝ := (ω.1 p.1 p.2, ω.2 p.2 p.1)
instance (I : Instance n m) (p : Fin n × Fin m) : IsProbabilityMeasure (cellLaw I p) := by
  unfold cellLaw; infer_instance
theorem cellVal_setCell (ω : ValueTable n m) (p : Fin n × Fin m) (x : ℝ × ℝ) :
    cellVal (setCell ω p x) p = x := by
  simp [cellVal, setCell]
theorem cellVal_setCell_ne (ω : ValueTable n m) (p q : Fin n × Fin m) (x : ℝ × ℝ) (h : q ≠ p) :
    cellVal (setCell ω p x) q = cellVal ω q := by
  obtain ⟨a, b⟩ := q; obtain ⟨c, d⟩ := p
  simp only [cellVal, setCell, Function.update_apply]
  by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp_all
theorem agree_setCell (ω : ValueTable n m) {Z : InterviewSet n m} {p : Fin n × Fin m}
    (hp : p ∉ Z) (x : ℝ × ℝ) : AgreeOn Z ω (setCell ω p x) := by
  intro q hq
  have hne : q ≠ p := fun h => hp (h ▸ hq)
  have := cellVal_setCell_ne ω p q x hne
  simp only [cellVal, Prod.ext_iff] at this
  exact ⟨this.1.symm, this.2.symm⟩
theorem measurable_setCell (p : Fin n × Fin m) :
    Measurable (fun q : ValueTable n m × (ℝ × ℝ) => setCell q.1 p q.2) := by
  unfold setCell
  fun_prop
theorem resample (I : Instance n m) (p : Fin n × Fin m) (g : ValueTable n m → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ ω, g ω ∂I.law = ∫⁻ ω, ∫⁻ x, g (setCell ω p x) ∂(cellLaw I p) ∂I.law := by
  have hA := Prob.lawA_resample (fun i j => (I.F i j : Measure ℝ))
    (Measure.pi fun j => Measure.pi fun i => (I.G j i : Measure ℝ)) p.1 p.2 g hg
  let h : ValueTable n m → ℝ≥0∞ := fun z =>
    ∫⁻ y, g (Function.update z.1 p.1 (Function.update (z.1 p.1) p.2 y), z.2) ∂(I.F p.1 p.2 : Measure ℝ)
  have hh : Measurable h :=
    Measurable.lintegral_prod_right' (f := fun q : ValueTable n m × ℝ =>
      g (Function.update q.1.1 p.1 (Function.update (q.1.1 p.1) p.2 q.2), q.1.2)) (by fun_prop)
  have hB := Prob.lawB_resample (fun j i => (I.G j i : Measure ℝ))
    (Measure.pi fun i => Measure.pi fun j => (I.F i j : Measure ℝ)) p.2 p.1 h hh
  unfold Instance.law
  rw [hA]
  change ∫⁻ z, h z ∂_ = _
  rw [hB]
  refine lintegral_congr (fun ω => ?_)
  simp only [h, cellLaw]
  rw [lintegral_prod _ (by unfold setCell; fun_prop), lintegral_lintegral_swap (by fun_prop)]
  rfl
instance (I : Instance n m) : IsProbabilityMeasure I.law := by
  unfold Instance.law; infer_instance
theorem Prob.F_half (I : Instance n m) (i : Fin n) (j : Fin m) :
    (I.F i j : Measure ℝ) {a | I.V i j < a} = 1 / 2 := I.F_median i j
theorem Prob.G_half (I : Instance n m) (j : Fin m) (i : Fin n) :
    (I.G j i : Measure ℝ) {a | I.U j i < a} = 1 / 2 := I.G_median j i
theorem Prob.G_half_compl (I : Instance n m) (j : Fin m) (i : Fin n) :
    (I.G j i : Measure ℝ) {a | I.U j i < a}ᶜ = 1 / 2 := by
  have hm : MeasurableSet {a | I.U j i < a} := measurableSet_Ioi
  rw [prob_compl_eq_one_sub hm, Prob.G_half]
  simp [ENNReal.one_sub_inv_two]
theorem Prob.F_half_compl (I : Instance n m) (i : Fin n) (j : Fin m) :
    (I.F i j : Measure ℝ) {a | I.V i j < a}ᶜ = 1 / 2 := by
  have hm : MeasurableSet {a | I.V i j < a} := measurableSet_Ioi
  rw [prob_compl_eq_one_sub hm, Prob.F_half]
  simp [ENNReal.one_sub_inv_two]
theorem Prob.half_mul_half : (1 / 2 : ℝ≥0∞) * (1 / 2) = 1 / 4 := by
  rw [one_div, one_div, ← ENNReal.mul_inv (by norm_num) (by norm_num)]; norm_num
theorem cell_like_app (I : Instance n m) (p : Fin n × Fin m) :
    cellLaw I p {x | I.V p.1 p.2 < x.1} = 1 / 2 := by
  have : {x : ℝ × ℝ | I.V p.1 p.2 < x.1} = {a | I.V p.1 p.2 < a} ×ˢ Set.univ := by
    ext x; simp
  rw [this, cellLaw, Measure.prod_prod, Prob.F_half]; simp
theorem cell_like_pos (I : Instance n m) (p : Fin n × Fin m) :
    cellLaw I p {x | I.U p.2 p.1 < x.2} = 1 / 2 := by
  have : {x : ℝ × ℝ | I.U p.2 p.1 < x.2} = Set.univ ×ˢ {a | I.U p.2 p.1 < a} := by
    ext x; simp
  rw [this, cellLaw, Measure.prod_prod, Prob.G_half]; simp
theorem cell_like_both (I : Instance n m) (p : Fin n × Fin m) :
    cellLaw I p {x | I.V p.1 p.2 < x.1 ∧ I.U p.2 p.1 < x.2} = 1 / 4 := by
  have : {x : ℝ × ℝ | I.V p.1 p.2 < x.1 ∧ I.U p.2 p.1 < x.2} =
      {a | I.V p.1 p.2 < a} ×ˢ {a | I.U p.2 p.1 < a} := by
    ext x; simp
  rw [this, cellLaw, Measure.prod_prod, Prob.F_half, Prob.G_half, Prob.half_mul_half]
theorem cell_like_app_not_pos (I : Instance n m) (p : Fin n × Fin m) :
    cellLaw I p {x | I.V p.1 p.2 < x.1 ∧ ¬ I.U p.2 p.1 < x.2} = 1 / 4 := by
  have : {x : ℝ × ℝ | I.V p.1 p.2 < x.1 ∧ ¬ I.U p.2 p.1 < x.2} =
      {a | I.V p.1 p.2 < a} ×ˢ {a | I.U p.2 p.1 < a}ᶜ := by
    ext x; simp
  rw [this, cellLaw, Measure.prod_prod, Prob.F_half, Prob.G_half_compl, Prob.half_mul_half]
theorem Prob.law_fst_null (I : Instance n m) (i : Fin n) (j : Fin m) (c : ℝ) :
    I.law {ω | ω.1 i j = c} = 0 := by
  have h1 : {ω : ValueTable n m | ω.1 i j = c} = {f : Fin n → Fin m → ℝ | f i j = c} ×ˢ Set.univ := by
    ext; simp
  rw [h1, Instance.law, Measure.prod_prod]
  have h2 : {f : Fin n → Fin m → ℝ | f i j = c} =
      (Function.eval i) ⁻¹' ((Function.eval j) ⁻¹' {c}) := by ext; simp
  rw [h2, (measurePreserving_eval _ i).measure_preimage (by
      exact (measurableSet_singleton c |>.preimage (measurable_pi_apply j)).nullMeasurableSet),
    (measurePreserving_eval _ j).measure_preimage (measurableSet_singleton c).nullMeasurableSet,
    I.F_noAtoms]
  simp
theorem Prob.law_snd_null (I : Instance n m) (j : Fin m) (i : Fin n) (c : ℝ) :
    I.law {ω | ω.2 j i = c} = 0 := by
  have h1 : {ω : ValueTable n m | ω.2 j i = c} = Set.univ ×ˢ {f : Fin m → Fin n → ℝ | f j i = c} := by
    ext; simp
  rw [h1, Instance.law, Measure.prod_prod]
  have h2 : {f : Fin m → Fin n → ℝ | f j i = c} =
      (Function.eval j) ⁻¹' ((Function.eval i) ⁻¹' {c}) := by ext; simp
  rw [h2, (measurePreserving_eval _ j).measure_preimage (by
      exact (measurableSet_singleton c |>.preimage (measurable_pi_apply i)).nullMeasurableSet),
    (measurePreserving_eval _ i).measure_preimage (measurableSet_singleton c).nullMeasurableSet,
    I.G_noAtoms]
  simp
theorem noTie_ae (I : Instance n m) : I.law {ω | ¬ NoTie I ω} = 0 := by
  have : {ω | ¬ NoTie I ω} ⊆ ⋃ i, ⋃ j,
      ({ω : ValueTable n m | ω.1 i j = I.V i j} ∪ {ω | ω.2 j i = I.U j i}) := by
    intro ω hω
    simp only [NoTie, not_forall, not_and_or, not_not, Set.mem_ofPred_eq] at hω
    obtain ⟨i, j, h⟩ := hω
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
    exact ⟨i, j, h⟩
  refine measure_mono_null this ?_
  refine measure_iUnion_null (fun i => measure_iUnion_null (fun j => ?_))
  exact measure_union_null (Prob.law_fst_null I i j _) (Prob.law_snd_null I j i _)
structure Proc (tr : ℕ → ValueTable n m → State n m) : Prop where
  init : ∀ ω ω', tr 0 ω = tr 0 ω'
  pred : ∀ t ω ω', AgreeOn (tr t ω).Z ω ω' → tr (t + 1) ω' = tr (t + 1) ω
  grow : ∀ t ω, (tr (t + 1) ω).Z = (tr t ω).Z ∨
    ∃ p, p ∉ (tr t ω).Z ∧ (tr (t + 1) ω).Z = insert p (tr t ω).Z
  meas : ∀ t, Measurable (tr t)
namespace Prob
theorem meas_fun_of {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {β : Type*} [MeasurableSpace β] {g : ValueTable n m → S} (hg : Measurable g)
    (F : S → ValueTable n m → β) (hF : ∀ s, Measurable (F s)) :
    Measurable (fun ω => F (g ω) ω) :=
  (measurable_from_prod_countable_right (f := fun q : S × ValueTable n m => F q.1 q.2) hF).comp
    (hg.prodMk measurable_id)
theorem meas_set_of {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    {g : ValueTable n m → S} (hg : Measurable g)
    (P : S → ValueTable n m → Prop) (hP : ∀ s, MeasurableSet {ω | P s ω}) :
    MeasurableSet {ω | P (g ω) ω} :=
  measurableSet_setOfPred.2 (meas_fun_of hg (fun s ω => P s ω) (fun s => measurableSet_setOfPred.1 (hP s)))
theorem agree_mono' {Z Z' : InterviewSet n m} {ω ω' : ValueTable n m} (h : AgreeOn Z ω ω')
    (hZ : Z' ⊆ Z) : AgreeOn Z' ω ω' := fun p hp => h p (hZ hp)
theorem setCell_setCell_self (ω : ValueTable n m) (p : Fin n × Fin m) (x : ℝ × ℝ) :
    setCell (setCell ω p x) p (cellVal ω p) = ω := by
  obtain ⟨a, b⟩ := ω
  simp [setCell, cellVal]
end Prob
theorem Proc.mono_succ {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr) (t : ℕ)
    (ω : ValueTable n m) : (tr t ω).Z ⊆ (tr (t + 1) ω).Z := by
  rcases hP.grow t ω with h | ⟨p, -, h⟩
  · rw [h]
  · rw [h]; exact Finset.subset_insert _ _
theorem Proc.adapted {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr) (t : ℕ)
    {ω ω' : ValueTable n m} (h : AgreeOn (tr t ω).Z ω ω') : tr t ω' = tr t ω := by
  cases t with
  | zero => exact hP.init ω' ω
  | succ t => exact hP.pred t ω ω' (Prob.agree_mono' h (hP.mono_succ t ω))
theorem Proc.mono {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr) {t t' : ℕ} (h : t ≤ t')
    (ω : ValueTable n m) : (tr t ω).Z ⊆ (tr t' ω).Z := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (hP.mono_succ _ ω)
theorem Proc.frozen {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr) {t : ℕ}
    {ω : ValueTable n m} {p : Fin n × Fin m} (hp : p ∉ (tr t ω).Z) (x : ℝ × ℝ) {s : ℕ}
    (hs : s ≤ t + 1) : tr s (setCell ω p x) = tr s ω := by
  have hag : AgreeOn (tr t ω).Z ω (setCell ω p x) := agree_setCell ω hp x
  rcases Nat.lt_or_ge s (t + 1) with h | h
  · exact hP.adapted s (Prob.agree_mono' hag (hP.mono (by omega) ω))
  · have : s = t + 1 := by omega
    subst this
    exact hP.pred t ω _ hag
theorem Proc.measurableSet_at {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (P : State n m → ValueTable n m → Prop) (hPm : ∀ s, MeasurableSet {ω | P s ω}) (t : ℕ) :
    MeasurableSet {ω | P (tr t ω) ω} :=
  Prob.meas_set_of (hP.meas t) P hPm
theorem Proc.measurableSet_exists {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (P : State n m → ValueTable n m → Prop) (hPm : ∀ s, MeasurableSet {ω | P s ω}) (T : ℕ) :
    MeasurableSet {ω | ∃ t ≤ T, P (tr t ω) ω} := by
  have : {ω | ∃ t ≤ T, P (tr t ω) ω} = ⋃ t, {ω | t ≤ T ∧ P (tr t ω) ω} := by
    ext; simp
  rw [this]
  exact MeasurableSet.iUnion fun t => (MeasurableSet.const _).inter (hP.measurableSet_at P hPm t)
namespace Prob
theorem meas_pair {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr) (t : ℕ)
    (Q : State n m × State n m → Prop) :
    MeasurableSet {ω | Q (tr t ω, tr (t + 1) ω)} :=
  (Set.to_countable {q : State n m × State n m | Q q}).measurableSet.preimage
    ((hP.meas t).prodMk (hP.meas (t + 1)))
theorem diff_cases {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr) (t : ℕ)
    (ω : ValueTable n m) :
    ((tr (t + 1) ω).Z \ (tr t ω).Z = ∅ ∧ (tr (t + 1) ω).Z = (tr t ω).Z) ∨
    ∃ p, p ∉ (tr t ω).Z ∧ (tr (t + 1) ω).Z = insert p (tr t ω).Z ∧
      (tr (t + 1) ω).Z \ (tr t ω).Z = {p} := by
  rcases hP.grow t ω with h | ⟨p, hp, h⟩
  · left; rw [h]; simp
  · right; refine ⟨p, hp, h, ?_⟩
    rw [h, Finset.insert_sdiff_of_notMem _ hp, Finset.sdiff_self, insert_empty_eq]
theorem decomp {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr) (t : ℕ)
    (f : ValueTable n m → ℝ≥0∞) (ω : ValueTable n m) :
    f ω = {ω | (tr (t + 1) ω).Z \ (tr t ω).Z = ∅}.indicator f ω +
      ∑ p, {ω | p ∈ (tr (t + 1) ω).Z \ (tr t ω).Z}.indicator f ω := by
  simp only [Set.indicator, Set.mem_ofPred_eq]
  rcases diff_cases hP t ω with ⟨h, -⟩ | ⟨p, -, -, h⟩
  · simp [h]
  · simp [h]
end Prob
theorem supermart (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (Φ : ℕ → ValueTable n m → ℝ≥0∞) (hΦ : ∀ t, Measurable (Φ t))
    (h_none : ∀ t ω, (tr (t + 1) ω).Z = (tr t ω).Z → Φ (t + 1) ω ≤ Φ t ω)
    (h_some : ∀ t ω p, p ∉ (tr t ω).Z → (tr (t + 1) ω).Z = insert p (tr t ω).Z →
      ∫⁻ x, Φ (t + 1) (setCell ω p x) ∂(cellLaw I p) ≤ Φ t ω)
    (T : ℕ) : ∫⁻ ω, Φ T ω ∂I.law ≤ ∫⁻ ω, Φ 0 ω ∂I.law := by
  induction T with
  | zero => exact le_rfl
  | succ t ih =>
    refine le_trans ?_ ih
    set E0 := {ω | (tr (t + 1) ω).Z \ (tr t ω).Z = ∅} with hE0
    set E : Fin n × Fin m → Set (ValueTable n m) :=
      fun p => {ω | p ∈ (tr (t + 1) ω).Z \ (tr t ω).Z} with hE
    have hE0m : MeasurableSet E0 := Prob.meas_pair hP t (fun q => q.2.Z \ q.1.Z = ∅)
    have hEm : ∀ p, MeasurableSet (E p) := fun p => Prob.meas_pair hP t (fun q => p ∈ q.2.Z \ q.1.Z)
    have key : ∀ f : ValueTable n m → ℝ≥0∞, Measurable f →
        ∫⁻ ω, f ω ∂I.law = ∫⁻ ω, E0.indicator f ω ∂I.law + ∑ p, ∫⁻ ω, (E p).indicator f ω ∂I.law := by
      intro f hf
      rw [← lintegral_finsetSum _ (fun p _ => hf.indicator (hEm p)),
        ← lintegral_add_left (hf.indicator hE0m)]
      exact lintegral_congr (fun ω => Prob.decomp hP t f ω)
    rw [key _ (hΦ (t + 1)), key _ (hΦ t)]
    apply add_le_add
    · apply lintegral_mono; intro ω
      by_cases hω : ω ∈ E0
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        rcases Prob.diff_cases hP t ω with ⟨-, h⟩ | ⟨q, -, -, h⟩
        · exact h_none t ω h
        · simp only [hE0, Set.mem_ofPred_eq, h] at hω; simp at hω
      · rw [Set.indicator_of_notMem hω]; exact bot_le
    · apply Finset.sum_le_sum; intro p _
      rw [resample I p _ ((hΦ (t + 1)).indicator (hEm p))]
      apply lintegral_mono; intro ω
      by_cases hω : ω ∈ E p
      · rw [Set.indicator_of_mem hω]
        have hd := hω
        simp only [hE, Set.mem_ofPred_eq] at hd
        rcases Prob.diff_cases hP t ω with ⟨h, -⟩ | ⟨q, hq, hins, h⟩
        · rw [h] at hd; simp at hd
        · rw [h, Finset.mem_singleton] at hd
          rw [← hd] at hq hins
          have hmem : ∀ x, setCell ω p x ∈ E p := by
            intro x
            simp only [hE, Set.mem_ofPred_eq]
            rw [hP.frozen hq x le_rfl, hP.frozen hq x (Nat.le_succ t)]
            exact hω
          calc ∫⁻ x, (E p).indicator (Φ (t + 1)) (setCell ω p x) ∂cellLaw I p
              = ∫⁻ x, Φ (t + 1) (setCell ω p x) ∂cellLaw I p :=
                lintegral_congr (fun x => Set.indicator_of_mem (hmem x) _)
            _ ≤ Φ t ω := h_some t ω p hq hins
      · rw [Set.indicator_of_notMem hω]
        have hz : ∀ x, setCell ω p x ∉ E p := by
          intro x hx
          apply hω
          have hd := hx
          simp only [hE, Set.mem_ofPred_eq, Finset.mem_sdiff] at hd
          have h1 := hP.frozen (ω := setCell ω p x) hd.2 (cellVal ω p) (Nat.le_succ t)
          have h2 := hP.frozen (ω := setCell ω p x) hd.2 (cellVal ω p) le_rfl
          rw [Prob.setCell_setCell_self] at h1 h2
          simp only [hE, Set.mem_ofPred_eq]
          rw [h1, h2]; exact hx
        simp [Set.indicator_of_notMem (hz _)]
namespace Prob
theorem flag_bound (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (F : State n m → ValueTable n m → ℝ≥0∞) (Ev : State n m → ValueTable n m → Prop)
    (hF : ∀ s, Measurable (F s)) (hEv : ∀ s, MeasurableSet {ω | Ev s ω})
    (hEvA : ∀ s ω ω', AgreeOn s.Z ω ω' → (Ev s ω ↔ Ev s ω'))
    (c B : ℝ≥0∞) (hc : ∀ s ω, Ev s ω → c ≤ F s ω)
    (h_none : ∀ t ω, ¬ Ev (tr t ω) ω → (tr (t + 1) ω).Z = (tr t ω).Z →
      F (tr (t + 1) ω) ω ≤ F (tr t ω) ω)
    (h_some : ∀ t ω p, ¬ Ev (tr t ω) ω → p ∉ (tr t ω).Z →
      (tr (t + 1) ω).Z = insert p (tr t ω).Z →
      ∫⁻ x, F (tr (t + 1) ω) (setCell ω p x) ∂(cellLaw I p) ≤ F (tr t ω) ω)
    (h0 : ∀ ω, F (tr 0 ω) ω ≤ B) (h0' : ∀ ω, Ev (tr 0 ω) ω → c ≤ B) (T : ℕ) :
    c * I.law {ω | ∃ t ≤ T, Ev (tr t ω) ω} ≤ B := by
  let S : ℕ → ValueTable n m → Prop := fun t ω => ∃ s ≤ t, Ev (tr s ω) ω
  let Φ : ℕ → ValueTable n m → ℝ≥0∞ := fun t ω => if S t ω then c else F (tr t ω) ω
  have hSm : ∀ t, MeasurableSet {ω | S t ω} := fun t => hP.measurableSet_exists Ev hEv t
  have hΦ : ∀ t, Measurable (Φ t) := fun t =>
    Measurable.ite (hSm t) measurable_const (meas_fun_of (hP.meas t) F hF)
  have hSinv : ∀ t ω p x, p ∉ (tr t ω).Z → (S t (setCell ω p x) ↔ S t ω) := by
    intro t ω p x hp
    have hag : AgreeOn (tr t ω).Z ω (setCell ω p x) := agree_setCell ω hp x
    constructor
    · rintro ⟨s, hs, h⟩
      refine ⟨s, hs, ?_⟩
      rw [hP.frozen hp x (by omega)] at h
      exact (hEvA _ _ _ (agree_mono' hag (hP.mono hs ω))).2 h
    · rintro ⟨s, hs, h⟩
      refine ⟨s, hs, ?_⟩
      rw [hP.frozen hp x (by omega)]
      exact (hEvA _ _ _ (agree_mono' hag (hP.mono hs ω))).1 h
  have hstep : ∀ t ω, ¬ S t ω → Φ (t + 1) ω ≤ F (tr (t + 1) ω) ω := by
    intro t ω hS
    simp only [Φ]
    split_ifs with h
    · obtain ⟨s, hs, hE⟩ := h
      rcases Nat.lt_or_ge s (t + 1) with h1 | h1
      · exact absurd ⟨s, by omega, hE⟩ hS
      · have : s = t + 1 := by omega
        subst this; exact hc _ _ hE
    · exact le_rfl
  have hsup := supermart I hP Φ hΦ ?_ ?_ T
  · have hB : ∫⁻ ω, Φ 0 ω ∂I.law ≤ B := by
      calc ∫⁻ ω, Φ 0 ω ∂I.law ≤ ∫⁻ _ω, B ∂I.law := by
            apply lintegral_mono; intro ω
            simp only [Φ]
            split_ifs with h
            · obtain ⟨s, hs, hE⟩ := h
              have : s = 0 := by omega
              subst this; exact h0' ω hE
            · exact h0 ω
        _ = B := by simp
    have hlow : c * I.law {ω | ∃ t ≤ T, Ev (tr t ω) ω} ≤ ∫⁻ ω, Φ T ω ∂I.law := by
      rw [← lintegral_indicator_const (hSm T)]
      apply lintegral_mono; intro ω
      by_cases h : S T ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | S T ω} from h)]
        simp [Φ, h]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | S T ω} from h)]; exact bot_le
    exact hlow.trans (hsup.trans hB)
  · intro t ω hZ
    by_cases hS : S t ω
    · have hS' : S (t + 1) ω := by obtain ⟨s, hs, h⟩ := hS; exact ⟨s, by omega, h⟩
      simp [Φ, hS, hS']
    · have hEt : ¬ Ev (tr t ω) ω := fun h => hS ⟨t, le_rfl, h⟩
      calc Φ (t + 1) ω ≤ F (tr (t + 1) ω) ω := hstep t ω hS
        _ ≤ F (tr t ω) ω := h_none t ω hEt hZ
        _ = Φ t ω := by simp [Φ, hS]
  · intro t ω p hp hins
    by_cases hS : S t ω
    · have hS' : ∀ x, S (t + 1) (setCell ω p x) := by
        intro x
        obtain ⟨s, hs, h⟩ := (hSinv t ω p x hp).2 hS
        exact ⟨s, by omega, h⟩
      simp only [Φ, hS', if_true, hS]
      simp
    · have hEt : ¬ Ev (tr t ω) ω := fun h => hS ⟨t, le_rfl, h⟩
      calc ∫⁻ x, Φ (t + 1) (setCell ω p x) ∂cellLaw I p
          ≤ ∫⁻ x, F (tr (t + 1) ω) (setCell ω p x) ∂cellLaw I p := by
            apply lintegral_mono; intro x
            have h1 := hstep t (setCell ω p x) (fun h => hS ((hSinv t ω p x hp).1 h))
            rwa [hP.frozen hp x le_rfl] at h1
        _ ≤ F (tr t ω) ω := h_some t ω p hEt hp hins
        _ = Φ t ω := by simp [Φ, hS]
theorem measurableSet_cellVal (p : Fin n × Fin m) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    MeasurableSet {ω : ValueTable n m | cellVal ω p ∈ A} :=
  hA.preimage (by unfold cellVal; fun_prop)
theorem measurableSet_allbad (Z : InterviewSet n m) (own : Fin n × Fin m → Prop)
    (G : Fin n × Fin m → Set (ℝ × ℝ)) (hG : ∀ p, MeasurableSet (G p)) :
    MeasurableSet {ω : ValueTable n m | ∀ p ∈ Z, own p → cellVal ω p ∉ G p} := by
  have : {ω : ValueTable n m | ∀ p ∈ Z, own p → cellVal ω p ∉ G p} =
      ⋂ p ∈ Z.filter own, {ω | cellVal ω p ∈ (G p)ᶜ} := by
    ext ω; simp
  rw [this]
  exact Finset.measurableSet_biInter _ (fun p _ => measurableSet_cellVal p (hG p).compl)
theorem allbad_insert (ω : ValueTable n m) {Z : InterviewSet n m} {p : Fin n × Fin m}
    (hp : p ∉ Z) (x : ℝ × ℝ) (own : Fin n × Fin m → Prop) (G : Fin n × Fin m → Set (ℝ × ℝ)) :
    (∀ q ∈ insert p Z, own q → cellVal (setCell ω p x) q ∉ G q) ↔
      ((∀ q ∈ Z, own q → cellVal ω q ∉ G q) ∧ (own p → x ∉ G p)) := by
  constructor
  · intro h
    refine ⟨fun q hq ho => ?_, fun ho => ?_⟩
    · have hne : q ≠ p := fun e => hp (e ▸ hq)
      have := h q (Finset.mem_insert_of_mem hq) ho
      rwa [cellVal_setCell_ne ω p q x hne] at this
    · have := h p (Finset.mem_insert_self p Z) ho
      rwa [cellVal_setCell] at this
  · rintro ⟨h1, h2⟩ q hq ho
    rcases Finset.mem_insert.1 hq with e | hq
    · subst e; rw [cellVal_setCell]; exact h2 ho
    · have hne : q ≠ p := fun e => hp (e ▸ hq)
      rw [cellVal_setCell_ne ω p q x hne]; exact h1 q hq ho
theorem allbad_agree {Z : InterviewSet n m} {ω ω' : ValueTable n m} (h : AgreeOn Z ω ω')
    (own : Fin n × Fin m → Prop) (G : Fin n × Fin m → Set (ℝ × ℝ)) :
    (∀ q ∈ Z, own q → cellVal ω q ∉ G q) ↔ (∀ q ∈ Z, own q → cellVal ω' q ∉ G q) := by
  have e : ∀ q ∈ Z, cellVal ω q = cellVal ω' q := fun q hq => by
    simp only [cellVal, (h q hq).1, (h q hq).2]
  constructor
  · intro h1 q hq ho; rw [← e q hq]; exact h1 q hq ho
  · intro h1 q hq ho; rw [e q hq]; exact h1 q hq ho
theorem card_filter_insert {Z : InterviewSet n m} {p : Fin n × Fin m} (hp : p ∉ Z)
    (own : Fin n × Fin m → Prop) :
    ((insert p Z).filter own).card = (Z.filter own).card + (if own p then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hp])]
  · simp
end Prob
theorem streak_bound (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (h0 : ∀ ω, (tr 0 ω).Z = ∅) (own : Fin n × Fin m → Prop) (G : Fin n × Fin m → Set (ℝ × ℝ))
    (hG : ∀ p, MeasurableSet (G p)) (q : ℝ≥0∞) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hq : ∀ p, own p → cellLaw I p (G p)ᶜ ≤ q) (k T : ℕ) :
    I.law {ω | ∃ t ≤ T, ((tr t ω).Z.filter own).card = k ∧
      ∀ p ∈ (tr t ω).Z, own p → cellVal ω p ∉ G p} ≤ q ^ k := by
  have hq0' : q ≠ 0 := hq0.ne'
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  let AB : InterviewSet n m → ValueTable n m → Prop := fun Z ω =>
    ∀ p ∈ Z, own p → cellVal ω p ∉ G p
  let Fz : InterviewSet n m → ValueTable n m → ℝ≥0∞ := fun Z ω =>
    if (Z.filter own).card ≤ k ∧ AB Z ω then q⁻¹ ^ (Z.filter own).card else 0
  have hABm : ∀ Z, MeasurableSet {ω | AB Z ω} := fun Z => Prob.measurableSet_allbad Z own G hG
  have key := Prob.flag_bound I hP (fun s ω => Fz s.Z ω)
    (fun s ω => (s.Z.filter own).card = k ∧ AB s.Z ω)
    (fun s => Measurable.ite ((MeasurableSet.const _).inter (hABm s.Z)) measurable_const
      measurable_const)
    (fun s => (MeasurableSet.const _).inter (hABm s.Z))
    (fun s ω ω' h => by simp only [AB]; rw [Prob.allbad_agree h own G])
    (q⁻¹ ^ k) 1
    (fun s ω ⟨h1, h2⟩ => by simp [Fz, h1, h2])
    (fun t ω _ hZ => by simp only [Fz]; rw [hZ])
    ?_
    (fun ω => by simp [Fz, h0, AB])
    (fun ω ⟨h1, _⟩ => by rw [h0] at h1; simp at h1; subst h1; simp)
    T
  · have hle : I.law {ω | ∃ t ≤ T, ((tr t ω).Z.filter own).card = k ∧ AB (tr t ω).Z ω} ≤
        (q⁻¹ ^ k)⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact key
    rwa [ENNReal.inv_pow, inv_inv] at hle
  · intro t ω p hEv hp hins
    simp only [hins]
    have hc := Prob.card_filter_insert hp own
    by_cases hA : (((tr t ω).Z.filter own).card ≤ k ∧ AB (tr t ω).Z ω)
    · have hlt : ((tr t ω).Z.filter own).card < k :=
        lt_of_le_of_ne hA.1 (fun e => hEv ⟨e, hA.2⟩)
      have hFt : Fz (tr t ω).Z ω = q⁻¹ ^ ((tr t ω).Z.filter own).card := by simp [Fz, hA]
      rw [hFt]
      by_cases ho : own p
      · rw [if_pos ho] at hc
        have hpt : ∀ x, Fz (insert p (tr t ω).Z) (setCell ω p x) =
            (G p)ᶜ.indicator (fun _ => q⁻¹ ^ (((tr t ω).Z.filter own).card + 1)) x := by
          intro x
          simp only [Fz, AB, hc, Prob.allbad_insert ω hp x own G]
          by_cases hx : x ∈ G p
          · rw [Set.indicator_of_notMem (by simpa using hx)]; simp [hx, ho]
          · rw [Set.indicator_of_mem (by simpa using hx)]
            rw [if_pos ⟨by omega, hA.2, fun _ => hx⟩]
        simp_rw [hpt]
        rw [lintegral_indicator_const (hG p).compl]
        calc q⁻¹ ^ (((tr t ω).Z.filter own).card + 1) * cellLaw I p (G p)ᶜ
            ≤ q⁻¹ ^ (((tr t ω).Z.filter own).card + 1) * q := by gcongr; exact hq p ho
          _ = q⁻¹ ^ ((tr t ω).Z.filter own).card := by
            rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel hq0' hqt, mul_one]
      · rw [if_neg ho, add_zero] at hc
        have hpt : ∀ x, Fz (insert p (tr t ω).Z) (setCell ω p x) =
            q⁻¹ ^ ((tr t ω).Z.filter own).card := by
          intro x
          simp only [Fz, AB, hc, Prob.allbad_insert ω hp x own G]
          rw [if_pos ⟨hA.1, hA.2, fun h => absurd h ho⟩]
        simp_rw [hpt]; simp
    · have hFt : Fz (tr t ω).Z ω = 0 := by simp only [Fz]; rw [if_neg hA]
      rw [hFt]
      have hpt : ∀ x, Fz (insert p (tr t ω).Z) (setCell ω p x) = 0 := by
        intro x
        simp only [Fz, AB, hc, Prob.allbad_insert ω hp x own G]
        rw [if_neg]
        rintro ⟨h1, h2, _⟩
        apply hA
        refine ⟨?_, h2⟩
        split_ifs at h1 <;> omega
      simp_rw [hpt]; simp
namespace Prob
theorem compl_app (I : Instance n m) (p : Fin n × Fin m) :
    cellLaw I p {x | I.V p.1 p.2 < x.1}ᶜ = 1 / 2 := by
  have hm : MeasurableSet {x : ℝ × ℝ | I.V p.1 p.2 < x.1} :=
    measurableSet_Ioi.preimage measurable_fst
  rw [prob_compl_eq_one_sub hm, cell_like_app]; simp [ENNReal.one_sub_inv_two]
theorem compl_pos (I : Instance n m) (p : Fin n × Fin m) :
    cellLaw I p {x | I.U p.2 p.1 < x.2}ᶜ = 1 / 2 := by
  have hm : MeasurableSet {x : ℝ × ℝ | I.U p.2 p.1 < x.2} :=
    measurableSet_Ioi.preimage measurable_snd
  rw [prob_compl_eq_one_sub hm, cell_like_pos]; simp [ENNReal.one_sub_inv_two]
theorem one_sub_quarter : (1 : ℝ≥0∞) - 1 / 4 = 3 / 4 := by
  have h : (3/4 : ℝ≥0∞) + 1/4 = 1 := by
    calc _ = ((3/4 + 1/4 : NNReal) : ℝ≥0∞) := by push_cast; rfl
      _ = 1 := by rw [ENNReal.coe_eq_one]; apply NNReal.eq; push_cast; norm_num
  exact (ENNReal.eq_sub_of_add_eq (by simp) h).symm
theorem measurableSet_both (I : Instance n m) (p : Fin n × Fin m) :
    MeasurableSet {x : ℝ × ℝ | I.V p.1 p.2 < x.1 ∧ I.U p.2 p.1 < x.2} :=
  (measurableSet_Ioi.preimage measurable_fst).inter (measurableSet_Ioi.preimage measurable_snd)
theorem compl_both (I : Instance n m) (p : Fin n × Fin m) :
    cellLaw I p {x | I.V p.1 p.2 < x.1 ∧ I.U p.2 p.1 < x.2}ᶜ = 3 / 4 := by
  rw [prob_compl_eq_one_sub (measurableSet_both I p), cell_like_both, one_sub_quarter]
theorem streak_event (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (h0 : ∀ ω, (tr 0 ω).Z = ∅) (T : ℕ) (hT : ∀ ω t, T ≤ t → tr t ω = tr T ω)
    (own : Fin n × Fin m → Prop) (G : Fin n × Fin m → Set (ℝ × ℝ))
    (hG : ∀ p, MeasurableSet (G p)) (q : ℝ≥0∞) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hq : ∀ p, own p → cellLaw I p (G p)ᶜ ≤ q) (k : ℕ) (E : ValueTable n m → Prop)
    (hE : ∀ ω, E ω ↔ ∃ t, ((tr t ω).Z.filter own).card = k ∧
      ∀ p ∈ (tr t ω).Z, own p → cellVal ω p ∉ G p) :
    MeasurableSet {ω | E ω} ∧ I.law {ω | E ω} ≤ q ^ k := by
  have hset : {ω | E ω} = {ω | ∃ t ≤ T, ((tr t ω).Z.filter own).card = k ∧
      ∀ p ∈ (tr t ω).Z, own p → cellVal ω p ∉ G p} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hE]
    constructor
    · rintro ⟨t, h⟩
      refine ⟨min t T, min_le_right _ _, ?_⟩
      rcases le_total t T with h1 | h1
      · rwa [min_eq_left h1]
      · rw [min_eq_right h1, ← hT ω t h1]; exact h
    · rintro ⟨t, -, h⟩; exact ⟨t, h⟩
  rw [hset]
  refine ⟨hP.measurableSet_exists
    (fun s ω => (s.Z.filter own).card = k ∧ ∀ p ∈ s.Z, own p → cellVal ω p ∉ G p)
    (fun s => (MeasurableSet.const _).inter (measurableSet_allbad s.Z own G hG)) T, ?_⟩
  exact streak_bound I hP h0 own G hG q hq0 hq1 hq k T
end Prob
theorem app_happy_bound (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (h0 : ∀ ω, (tr 0 ω).Z = ∅) (k T : ℕ) (hT : ∀ ω t, T ≤ t → tr t ω = tr T ω) (i : Fin n) :
    MeasurableSet {ω | ¬ AppHappyAt I ω (fun t => tr t ω) k i} ∧
    I.law {ω | ¬ AppHappyAt I ω (fun t => tr t ω) k i} ≤ (1 / 2 : ℝ≥0∞) ^ k := by
  refine Prob.streak_event I hP h0 T hT (fun p => p.1 = i) (fun p => {x | I.V p.1 p.2 < x.1})
    (fun p => measurableSet_Ioi.preimage measurable_fst) (1 / 2) (by norm_num) (by norm_num)
    (fun p _ => (Prob.compl_app I p).le) k _ (fun ω => ?_)
  simp only [AppHappyAt, appCount, LikesApp, not_forall, not_exists, not_and]
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨t, by convert h1, fun p hp hpi hx => ?_⟩
    obtain ⟨a, b⟩ := p
    simp only at hpi; subst hpi
    exact h2 b hp hx
  · rintro ⟨t, h1, h2⟩
    exact ⟨t, by convert h1, fun j hj hx => h2 (i, j) hj rfl hx⟩
theorem app_mutual_bound (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (h0 : ∀ ω, (tr 0 ω).Z = ∅) (k T : ℕ) (hT : ∀ ω t, T ≤ t → tr t ω = tr T ω) (i : Fin n) :
    MeasurableSet {ω | ¬ AppMutualHappyAt I ω (fun t => tr t ω) k i} ∧
    I.law {ω | ¬ AppMutualHappyAt I ω (fun t => tr t ω) k i} ≤ (3 / 4 : ℝ≥0∞) ^ k := by
  refine Prob.streak_event I hP h0 T hT (fun p => p.1 = i)
    (fun p => {x | I.V p.1 p.2 < x.1 ∧ I.U p.2 p.1 < x.2})
    (fun p => Prob.measurableSet_both I p) (3 / 4) (by norm_num)
    (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
    (fun p _ => (Prob.compl_both I p).le) k _ (fun ω => ?_)
  simp only [AppMutualHappyAt, appCount, LikeEachOther, LikesApp, LikesPos, not_forall,
    not_exists, not_and]
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨t, by convert h1, fun p hp hpi hx => ?_⟩
    obtain ⟨a, b⟩ := p
    simp only at hpi; subst hpi
    exact h2 b ⟨hp, hx.1⟩ hp hx.2
  · rintro ⟨t, h1, h2⟩
    exact ⟨t, by convert h1, fun j hj _ hy => h2 (i, j) hj.1 rfl ⟨hj.2, hy⟩⟩
theorem pos_mutual_bound (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (h0 : ∀ ω, (tr 0 ω).Z = ∅) (k T : ℕ) (hT : ∀ ω t, T ≤ t → tr t ω = tr T ω) (j : Fin m) :
    MeasurableSet {ω | ¬ PosMutualHappyAt I ω (fun t => tr t ω) k j} ∧
    I.law {ω | ¬ PosMutualHappyAt I ω (fun t => tr t ω) k j} ≤ (3 / 4 : ℝ≥0∞) ^ k := by
  refine Prob.streak_event I hP h0 T hT (fun p => p.2 = j)
    (fun p => {x | I.V p.1 p.2 < x.1 ∧ I.U p.2 p.1 < x.2})
    (fun p => Prob.measurableSet_both I p) (3 / 4) (by norm_num)
    (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
    (fun p _ => (Prob.compl_both I p).le) k _ (fun ω => ?_)
  simp only [PosMutualHappyAt, posCount, LikeEachOther, LikesApp, LikesPos, not_forall,
    not_exists, not_and]
  constructor
  · rintro ⟨t, h1, h2⟩
    refine ⟨t, by convert h1, fun p hp hpj hx => ?_⟩
    obtain ⟨a, b⟩ := p
    simp only at hpj; subst hpj
    exact h2 a ⟨hp, hx.1⟩ hp hx.2
  · rintro ⟨t, h1, h2⟩
    exact ⟨t, by convert h1, fun i hi _ hy => h2 (i, j) hi.1 rfl ⟨hi.2, hy⟩⟩
theorem app_streak_bound (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (h0 : ∀ ω, (tr 0 ω).Z = ∅) (r T : ℕ) (hT : ∀ ω t, T ≤ t → tr t ω = tr T ω) (i : Fin n) :
    MeasurableSet {ω | ∃ t, appCount (tr t ω).Z i = r ∧ ¬ HasLike I ω (tr t ω).Z i} ∧
    I.law {ω | ∃ t, appCount (tr t ω).Z i = r ∧ ¬ HasLike I ω (tr t ω).Z i} ≤
      (1 / 2 : ℝ≥0∞) ^ r := by
  have h := app_happy_bound I hP h0 r T hT i
  have e : {ω | ∃ t, appCount (tr t ω).Z i = r ∧ ¬ HasLike I ω (tr t ω).Z i} =
      {ω | ¬ AppHappyAt I ω (fun t => tr t ω) r i} := by
    ext ω; simp [AppHappyAt, HasLike]
  rw [e]; exact h
noncomputable def unhappyReveals (I : Instance n m) (tr : ℕ → ValueTable n m → State n m) (T : ℕ)
    (ω : ValueTable n m) : ℕ :=
  ((Finset.range T).filter fun t => ∃ p, p ∉ (tr t ω).Z ∧
    (tr (t + 1) ω).Z = insert p (tr t ω).Z ∧ ¬ HasLike I ω (tr t ω).Z p.1).card
noncomputable def happyReveals (I : Instance n m) (tr : ℕ → ValueTable n m → State n m) (T : ℕ)
    (ω : ValueTable n m) : ℕ :=
  ((Finset.range T).filter fun t => ∃ p, p ∉ (tr t ω).Z ∧
    (tr (t + 1) ω).Z = insert p (tr t ω).Z ∧ HasLike I ω (tr t ω).Z p.1).card
namespace Prob
def Rev (tr : ℕ → ValueTable n m → State n m) (t : ℕ) (ω : ValueTable n m) : Prop :=
  ∃ p, p ∉ (tr t ω).Z ∧ (tr (t + 1) ω).Z = insert p (tr t ω).Z
theorem insert_inj' {Z : InterviewSet n m} {p p' : Fin n × Fin m} (hp : p ∉ Z)
    (h : insert p Z = insert p' Z) : p = p' := by
  have : p ∈ insert p' Z := h ▸ Finset.mem_insert_self p Z
  rcases Finset.mem_insert.1 this with e | e
  · exact e
  · exact absurd e hp
theorem reveal_count {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (ω : ValueTable n m) (a T : ℕ) (h : a ≤ T) :
    (tr T ω).Z.card = (tr a ω).Z.card + ((Finset.Ico a T).filter (fun t => Rev tr t ω)).card := by
  induction T, h using Nat.le_induction with
  | base => simp
  | succ T hle ih =>
    rw [Nat.Ico_succ_right_eq_insert_Ico hle, Finset.filter_insert]
    rcases hP.grow T ω with h | ⟨p, hp, h⟩
    · have hn : ¬ Rev tr T ω := by
        rintro ⟨p, hp, h'⟩
        rw [h] at h'
        exact hp (by rw [h']; exact Finset.mem_insert_self _ _)
      rw [if_neg hn, h, ih]
    · rw [if_pos ⟨p, hp, h⟩, Finset.card_insert_of_notMem (by simp), h,
        Finset.card_insert_of_notMem hp, ih]
      ring
end Prob
theorem card_eq_reveals (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (T : ℕ) (ω : ValueTable n m) :
    (tr T ω).Z.card = (tr 0 ω).Z.card + unhappyReveals I tr T ω + happyReveals I tr T ω := by
  rw [Prob.reveal_count hP ω 0 T (Nat.zero_le T), ← Finset.range_eq_Ico, add_assoc]
  congr 1
  unfold unhappyReveals happyReveals
  rw [← Finset.card_union_of_disjoint]
  · apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter, Finset.mem_union]
    simp only [Prob.Rev]
    constructor
    · rintro ⟨ht, p, hp, h⟩
      by_cases hl : HasLike I ω (tr t ω).Z p.1
      · exact Or.inr ⟨ht, p, hp, h, hl⟩
      · exact Or.inl ⟨ht, p, hp, h, hl⟩
    · rintro (⟨ht, p, hp, h, -⟩ | ⟨ht, p, hp, h, -⟩) <;> exact ⟨ht, p, hp, h⟩
  · rw [Finset.disjoint_filter]
    rintro t - ⟨p, hp, h, hl⟩ ⟨p', hp', h', hl'⟩
    have : p = p' := Prob.insert_inj' hp (h.symm.trans h')
    subst this; exact hl hl'
theorem happyReveals_le (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (a T : ℕ) (ω : ValueTable n m) (hT : a ≤ T)
    (h : ∀ t < a, ∀ p, p ∉ (tr t ω).Z → (tr (t + 1) ω).Z = insert p (tr t ω).Z →
      ¬ HasLike I ω (tr t ω).Z p.1) :
    happyReveals I tr T ω ≤ (tr T ω).Z.card - (tr a ω).Z.card := by
  have hc := Prob.reveal_count hP ω a T hT
  have hsub : ((Finset.range T).filter fun t => ∃ p, p ∉ (tr t ω).Z ∧
      (tr (t + 1) ω).Z = insert p (tr t ω).Z ∧ HasLike I ω (tr t ω).Z p.1) ⊆
      (Finset.Ico a T).filter (fun t => Prob.Rev tr t ω) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢
    obtain ⟨htT, p, hp, hins, hl⟩ := ht
    refine ⟨⟨?_, htT⟩, p, hp, hins⟩
    by_contra hlt
    exact h t (by omega) p hp hins hl
  have := Finset.card_le_card hsub
  unfold happyReveals
  omega
namespace Prob
theorem measurableSet_hasLike' (I : Instance n m) (Z : InterviewSet n m) (i : Fin n) :
    MeasurableSet {ω : ValueTable n m | HasLike I ω Z i} := by
  have : {ω : ValueTable n m | HasLike I ω Z i} =
      ⋃ j, {ω | (i, j) ∈ Z} ∩ {ω : ValueTable n m | I.V i j < ω.1 i j} := by
    ext ω; simp [HasLike, LikesApp]
  rw [this]
  exact MeasurableSet.iUnion fun j => (MeasurableSet.const _).inter
    (measurableSet_lt measurable_const (by fun_prop))
theorem hasLike_agree (I : Instance n m) {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') (i : Fin n) : HasLike I ω Z i ↔ HasLike I ω' Z i := by
  unfold HasLike LikesApp
  constructor
  · rintro ⟨j, hj, hv⟩; exact ⟨j, hj, (h (i, j) hj).1 ▸ hv⟩
  · rintro ⟨j, hj, hv⟩; exact ⟨j, hj, (h (i, j) hj).1 ▸ hv⟩
theorem setCell_fst_self (ω : ValueTable n m) (p : Fin n × Fin m) (x : ℝ × ℝ) :
    (setCell ω p x).1 p.1 p.2 = x.1 := by
  have := cellVal_setCell ω p x; simp only [cellVal, Prod.ext_iff] at this; exact this.1
theorem setCell_fst_ne (ω : ValueTable n m) (p q : Fin n × Fin m) (x : ℝ × ℝ) (h : q ≠ p) :
    (setCell ω p x).1 q.1 q.2 = ω.1 q.1 q.2 := by
  have := cellVal_setCell_ne ω p q x h; simp only [cellVal, Prod.ext_iff] at this; exact this.1
theorem setCell_snd_self (ω : ValueTable n m) (p : Fin n × Fin m) (x : ℝ × ℝ) :
    (setCell ω p x).2 p.2 p.1 = x.2 := by
  have := cellVal_setCell ω p x; simp only [cellVal, Prod.ext_iff] at this; exact this.2
theorem setCell_snd_ne (ω : ValueTable n m) (p q : Fin n × Fin m) (x : ℝ × ℝ) (h : q ≠ p) :
    (setCell ω p x).2 q.2 q.1 = ω.2 q.2 q.1 := by
  have := cellVal_setCell_ne ω p q x h; simp only [cellVal, Prod.ext_iff] at this; exact this.2
theorem hasLike_insert (I : Instance n m) (ω : ValueTable n m) {Z : InterviewSet n m}
    {p : Fin n × Fin m} (hp : p ∉ Z) (x : ℝ × ℝ) (i : Fin n) :
    HasLike I (setCell ω p x) (insert p Z) i ↔
      HasLike I ω Z i ∨ (p.1 = i ∧ I.V p.1 p.2 < x.1) := by
  unfold HasLike LikesApp
  constructor
  · rintro ⟨j, hj, hv⟩
    rcases Finset.mem_insert.1 hj with e | e
    · right; subst e; exact ⟨rfl, by rwa [setCell_fst_self] at hv⟩
    · left
      have hne : (i, j) ≠ p := fun h => hp (h ▸ e)
      exact ⟨j, e, by rwa [setCell_fst_ne ω p (i, j) x hne] at hv⟩
  · rintro (⟨j, hj, hv⟩ | ⟨e, hv⟩)
    · have hne : (i, j) ≠ p := fun h => hp (h ▸ hj)
      exact ⟨j, Finset.mem_insert_of_mem hj, by rwa [setCell_fst_ne ω p (i, j) x hne]⟩
    · refine ⟨p.2, ?_, ?_⟩
      · rw [← e]; exact Finset.mem_insert_self _ _
      · have := setCell_fst_self ω p x
        rw [← e]; rw [this]; exact hv
theorem measurableSet_unh (I : Instance n m) {tr : ℕ → ValueTable n m → State n m}
    (hP : Proc tr) (t : ℕ) :
    MeasurableSet {ω | ∃ p, p ∉ (tr t ω).Z ∧ (tr (t + 1) ω).Z = insert p (tr t ω).Z ∧
      ¬ HasLike I ω (tr t ω).Z p.1} := by
  refine meas_set_of (g := fun ω => (tr t ω, tr (t + 1) ω)) ((hP.meas t).prodMk (hP.meas (t + 1)))
    (fun q ω => ∃ p, p ∉ q.1.Z ∧ q.2.Z = insert p q.1.Z ∧ ¬ HasLike I ω q.1.Z p.1) (fun q => ?_)
  have : {ω | ∃ p, p ∉ q.1.Z ∧ q.2.Z = insert p q.1.Z ∧ ¬ HasLike I ω q.1.Z p.1} =
      ⋃ p, {ω : ValueTable n m | p ∉ q.1.Z ∧ q.2.Z = insert p q.1.Z} ∩
        {ω | HasLike I ω q.1.Z p.1}ᶜ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, and_assoc]
  rw [this]
  exact MeasurableSet.iUnion fun p => (MeasurableSet.const _).inter
    (measurableSet_hasLike' I _ _).compl
end Prob
theorem measurable_unhappyReveals (I : Instance n m) {tr : ℕ → ValueTable n m → State n m}
    (hP : Proc tr) (T : ℕ) : Measurable (fun ω => unhappyReveals I tr T ω) := by
  have e : (fun ω => unhappyReveals I tr T ω) = fun ω => ∑ t ∈ Finset.range T,
      (if ∃ p, p ∉ (tr t ω).Z ∧ (tr (t + 1) ω).Z = insert p (tr t ω).Z ∧
        ¬ HasLike I ω (tr t ω).Z p.1 then 1 else 0) := by
    ext ω; unfold unhappyReveals; rw [Finset.card_filter]
  rw [e]
  exact Finset.measurable_sum _ (fun t _ =>
    Measurable.ite (Prob.measurableSet_unh I hP t) measurable_const measurable_const)
theorem unhappy_bound (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (h0 : ∀ ω, (tr 0 ω).Z = ∅) (T : ℕ) :
    ∫⁻ ω, (unhappyReveals I tr T ω : ℝ≥0∞) ∂I.law ≤ 2 * (n : ℝ≥0∞) := by
  let Q : ℕ → ValueTable n m → Prop := fun t ω => ∃ p, p ∉ (tr t ω).Z ∧
    (tr (t + 1) ω).Z = insert p (tr t ω).Z ∧ ¬ HasLike I ω (tr t ω).Z p.1
  let Un : ℕ → ValueTable n m → ℝ≥0∞ := fun t ω =>
    ∑ i, if HasLike I ω (tr t ω).Z i then 0 else 1
  let Φ : ℕ → ValueTable n m → ℝ≥0∞ := fun t ω =>
    (unhappyReveals I tr t ω : ℝ≥0∞) + 2 * Un t ω
  have hR : ∀ t ω, unhappyReveals I tr (t + 1) ω =
      unhappyReveals I tr t ω + if Q t ω then 1 else 0 := by
    intro t ω
    unfold unhappyReveals
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : Q t ω
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, add_zero]
  have hRfr : ∀ t ω p x, p ∉ (tr t ω).Z →
      unhappyReveals I tr t (setCell ω p x) = unhappyReveals I tr t ω := by
    intro t ω p x hp
    unfold unhappyReveals
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro s hs
    rw [Finset.mem_range] at hs
    rw [hP.frozen hp x (by omega : s ≤ t + 1), hP.frozen hp x (by omega : s + 1 ≤ t + 1)]
    have hag : AgreeOn (tr s ω).Z ω (setCell ω p x) :=
      Prob.agree_mono' (agree_setCell ω hp x) (hP.mono (by omega) ω)
    simp_rw [← Prob.hasLike_agree I hag]
  have hΦm : ∀ t, Measurable (Φ t) := fun t => by
    have h1 : Measurable (fun ω => (unhappyReveals I tr t ω : ℝ≥0∞)) :=
      (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_unhappyReveals I hP t)
    have h2 : Measurable (Un t) := by
      exact Finset.measurable_sum _ (fun i _ => Prob.meas_fun_of (hP.meas t)
        (fun s ω => if HasLike I ω s.Z i then (0 : ℝ≥0∞) else 1)
        (fun s => Measurable.ite (Prob.measurableSet_hasLike' I s.Z i) measurable_const
          measurable_const))
    show Measurable (fun ω => (unhappyReveals I tr t ω : ℝ≥0∞) + 2 * Un t ω)
    fun_prop
  have hsup := supermart I hP Φ hΦm ?_ ?_ T
  · have h0Φ : ∀ ω, Φ 0 ω = 2 * n := by
      intro ω
      have hnl : ∀ i, ¬ HasLike I ω (tr 0 ω).Z i := by
        intro i ⟨j, hj, _⟩; rw [h0] at hj; simp at hj
      simp [Φ, Un, unhappyReveals, hnl]
    calc ∫⁻ ω, (unhappyReveals I tr T ω : ℝ≥0∞) ∂I.law ≤ ∫⁻ ω, Φ T ω ∂I.law :=
          lintegral_mono (fun ω => le_self_add)
      _ ≤ ∫⁻ ω, Φ 0 ω ∂I.law := hsup
      _ = 2 * n := by simp [h0Φ]
  · intro t ω hZ
    have hQ : ¬ Q t ω := by
      rintro ⟨p, hp, h, -⟩
      rw [hZ] at h
      exact hp (by rw [h]; exact Finset.mem_insert_self _ _)
    simp only [Φ, Un, hR, if_neg hQ, add_zero, hZ, le_refl]
  · intro t ω p hp hins
    have hfr1 : ∀ x, tr (t + 1) (setCell ω p x) = tr (t + 1) ω := fun x => hP.frozen hp x le_rfl
    have hfr0 : ∀ x, tr t (setCell ω p x) = tr t ω := fun x => hP.frozen hp x (Nat.le_succ t)
    have hagZ : ∀ x, AgreeOn (tr t ω).Z ω (setCell ω p x) := fun x => agree_setCell ω hp x
    have hQ' : ∀ x, (Q t (setCell ω p x) ↔ ¬ HasLike I ω (tr t ω).Z p.1) := by
      intro x
      simp only [Q, hfr0, hfr1, hins]
      constructor
      · rintro ⟨p', hp', he, hl⟩
        have := Prob.insert_inj' hp he
        subst this
        rwa [Prob.hasLike_agree I (hagZ x)]
      · intro hl
        exact ⟨p, hp, rfl, by rwa [← Prob.hasLike_agree I (hagZ x)]⟩
    have hUn' : ∀ x, Un (t + 1) (setCell ω p x) = ∑ i,
        if (HasLike I ω (tr t ω).Z i ∨ (p.1 = i ∧ I.V p.1 p.2 < x.1)) then 0 else 1 := by
      intro x
      simp only [Un, hfr1, hins]
      simp_rw [Prob.hasLike_insert I ω hp x]
    by_cases H : HasLike I ω (tr t ω).Z p.1
    · have hpt : ∀ x, Φ (t + 1) (setCell ω p x) = Φ t ω := by
        intro x
        simp only [Φ]
        rw [hR, hRfr t ω p x hp, if_neg (by rw [hQ' x]; exact not_not.2 H), hUn' x, add_zero]
        congr 2
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : p.1 = i
        · subst hi; simp [H]
        · simp [hi]
      rw [lintegral_congr hpt]; simp
    · let A : ℝ≥0∞ := ∑ i ∈ Finset.univ.erase p.1,
        (if HasLike I ω (tr t ω).Z i then (0 : ℝ≥0∞) else 1)
      have hUnt : Un t ω = 1 + A := by
        simp only [Un]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
        simp [H, A]
      have hpt : ∀ x, Φ (t + 1) (setCell ω p x) =
          ((unhappyReveals I tr t ω : ℝ≥0∞) + 1 + 2 * A) +
            2 * ({x : ℝ × ℝ | I.V p.1 p.2 < x.1}ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x) := by
        intro x
        simp only [Φ]
        rw [hR, hRfr t ω p x hp, if_pos ((hQ' x).2 H), hUn' x,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
        have hA : ∑ i ∈ Finset.univ.erase p.1,
            (if (HasLike I ω (tr t ω).Z i ∨ (p.1 = i ∧ I.V p.1 p.2 < x.1)) then (0 : ℝ≥0∞)
              else 1) = A := by
          apply Finset.sum_congr rfl
          intro i hi
          have : p.1 ≠ i := (Finset.ne_of_mem_erase hi).symm
          simp [this]
        rw [hA]
        by_cases hx : I.V p.1 p.2 < x.1
        · simp [H, hx]
        · simp [H, hx]; ring_nf
      have hm : MeasurableSet {x : ℝ × ℝ | I.V p.1 p.2 < x.1}ᶜ :=
        (measurableSet_Ioi.preimage measurable_fst).compl
      rw [lintegral_congr hpt, lintegral_add_left measurable_const, lintegral_const_mul _
        ((measurable_const).indicator hm), lintegral_indicator_const hm, Prob.compl_app,
        lintegral_const, measure_univ, mul_one]
      have h2 : (2 : ℝ≥0∞) * (1 * (1 / 2)) = 1 := by
        rw [one_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
      rw [h2]
      apply le_of_eq
      simp only [Φ, hUnt]
      ring
namespace Prob
theorem measurable_card_filter (Z : InterviewSet n m) (P : Fin n × Fin m → ValueTable n m → Prop)
    [∀ ω, DecidablePred (fun p => P p ω)]
    (hP : ∀ p, MeasurableSet {ω | P p ω}) :
    Measurable (fun ω => (Z.filter fun p => P p ω).card) := by
  have e : (fun ω => (Z.filter fun p => P p ω).card) =
      fun ω => ∑ p ∈ Z, (if P p ω then 1 else 0) := by
    ext ω; rw [Finset.card_filter]
  rw [e]
  exact Finset.measurable_sum _ (fun p _ => Measurable.ite (hP p) measurable_const measurable_const)
theorem measurable_liked (I : Instance n m) (Z : InterviewSet n m) :
    Measurable (fun ω => (likedCells I ω Z).card) :=
  measurable_card_filter Z (fun p ω => I.V p.1 p.2 < ω.1 p.1 p.2)
    (fun p => measurableSet_lt measurable_const (by fun_prop))
theorem measurable_ld (I : Instance n m) (Z : InterviewSet n m) :
    Measurable (fun ω => (ldCells I ω Z).card) :=
  measurable_card_filter Z (fun p ω => I.V p.1 p.2 < ω.1 p.1 p.2 ∧ ¬ I.U p.2 p.1 < ω.2 p.2 p.1)
    (fun p => by
      have h1 : MeasurableSet {ω : ValueTable n m | I.V p.1 p.2 < ω.1 p.1 p.2} :=
        measurableSet_lt measurable_const (by fun_prop)
      have h2 : MeasurableSet {ω : ValueTable n m | I.U p.2 p.1 < ω.2 p.2 p.1} :=
        measurableSet_lt measurable_const (by fun_prop)
      exact h1.inter h2.compl)
theorem liked_agree (I : Instance n m) {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') : likedCells I ω Z = likedCells I ω' Z := by
  unfold likedCells
  apply Finset.filter_congr
  intro p hp; rw [(h p hp).1]
theorem ld_agree (I : Instance n m) {Z : InterviewSet n m} {ω ω' : ValueTable n m}
    (h : AgreeOn Z ω ω') : ldCells I ω Z = ldCells I ω' Z := by
  unfold ldCells
  apply Finset.filter_congr
  intro p hp; rw [(h p hp).1, (h p hp).2]
theorem liked_card_insert (I : Instance n m) (ω : ValueTable n m) {Z : InterviewSet n m}
    {p : Fin n × Fin m} (hp : p ∉ Z) (x : ℝ × ℝ) :
    (likedCells I (setCell ω p x) (insert p Z)).card =
      (likedCells I ω Z).card + if I.V p.1 p.2 < x.1 then 1 else 0 := by
  rw [liked_agree I (agree_setCell ω hp x) |>.symm.trans rfl |>.symm] at *
  have e : likedCells I (setCell ω p x) Z = likedCells I ω Z :=
    (liked_agree I (agree_setCell ω hp x)).symm
  unfold likedCells at e ⊢
  rw [Finset.filter_insert, setCell_fst_self, e]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hp])]
  · simp
theorem ld_card_insert (I : Instance n m) (ω : ValueTable n m) {Z : InterviewSet n m}
    {p : Fin n × Fin m} (hp : p ∉ Z) (x : ℝ × ℝ) :
    (ldCells I (setCell ω p x) (insert p Z)).card =
      (ldCells I ω Z).card + if (I.V p.1 p.2 < x.1 ∧ ¬ I.U p.2 p.1 < x.2) then 1 else 0 := by
  have e : ldCells I (setCell ω p x) Z = ldCells I ω Z :=
    (ld_agree I (agree_setCell ω hp x)).symm
  unfold ldCells at e ⊢
  rw [Finset.filter_insert, setCell_fst_self, setCell_snd_self, e]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hp])]
  · simp
theorem ld_numeric : (4 / 3 : ℝ≥0∞) * (1 / 4) + 4 / 3 * (1 / 2) * (1 / 4) + 1 * (1 / 2) = 1 := by
  calc _ = ((4 / 3 * (1 / 4) + 4 / 3 * (1 / 2) * (1 / 4) + 1 * (1 / 2) : NNReal) : ℝ≥0∞) := by
        push_cast; rfl
    _ = 1 := by rw [ENNReal.coe_eq_one]; apply NNReal.eq; push_cast; norm_num
theorem ld_integral (I : Instance n m) (p : Fin n × Fin m) :
    ∫⁻ x, (if I.V p.1 p.2 < x.1 then (if I.U p.2 p.1 < x.2 then (4 / 3 : ℝ≥0∞)
      else 4 / 3 * (1 / 2)) else 1) ∂cellLaw I p = 1 := by
  set A1 := {x : ℝ × ℝ | I.V p.1 p.2 < x.1 ∧ I.U p.2 p.1 < x.2}
  set A2 := {x : ℝ × ℝ | I.V p.1 p.2 < x.1 ∧ ¬ I.U p.2 p.1 < x.2}
  set A0 := {x : ℝ × ℝ | I.V p.1 p.2 < x.1}ᶜ
  have h1 : MeasurableSet A1 := measurableSet_both I p
  have h2 : MeasurableSet A2 := (measurableSet_Ioi.preimage measurable_fst).inter
    (measurableSet_Ioi.preimage measurable_snd).compl
  have h0 : MeasurableSet A0 := (measurableSet_Ioi.preimage measurable_fst).compl
  have e : ∀ x : ℝ × ℝ, (if I.V p.1 p.2 < x.1 then (if I.U p.2 p.1 < x.2 then (4 / 3 : ℝ≥0∞)
      else 4 / 3 * (1 / 2)) else 1) =
      A1.indicator (fun _ => 4 / 3) x + A2.indicator (fun _ => 4 / 3 * (1 / 2)) x +
        A0.indicator (fun _ => 1) x := by
    intro x
    by_cases ha : I.V p.1 p.2 < x.1 <;> by_cases hb : I.U p.2 p.1 < x.2
    · have h3 : ¬ x.2 ≤ I.U p.2 p.1 := not_le.2 hb
      simp [A1, A2, A0, ha, hb, h3]
    · simp [A1, A2, A0, ha, hb, not_lt.1 hb]
    · simp [A1, A2, A0, ha, hb]
    · simp [A1, A2, A0, ha, hb]
  rw [lintegral_congr e, lintegral_add_left (show Measurable (fun x =>
      A1.indicator (fun _ => (4 / 3 : ℝ≥0∞)) x + A2.indicator (fun _ => 4 / 3 * (1 / 2)) x) from
      (measurable_const.indicator h1).add (measurable_const.indicator h2)),
    lintegral_add_left (measurable_const.indicator h1),
    lintegral_indicator_const h1, lintegral_indicator_const h2, lintegral_indicator_const h0,
    cell_like_both, cell_like_app_not_pos, compl_app]
  exact ld_numeric
end Prob
theorem ld_bound (I : Instance n m) {tr : ℕ → ValueTable n m → State n m} (hP : Proc tr)
    (h0 : ∀ ω, (tr 0 ω).Z = ∅) (L d T : ℕ) :
    I.law {ω | ∃ t ≤ T, (likedCells I ω (tr t ω).Z).card = L ∧
      (ldCells I ω (tr t ω).Z).card < d} ≤ 2 ^ d * (3 / 4 : ℝ≥0∞) ^ L := by
  let a : ℝ≥0∞ := 1 / 2
  let b : ℝ≥0∞ := 4 / 3
  have ha1 : a ≤ 1 := by norm_num [a]
  let g : ℕ × ℕ → ℝ≥0∞ := fun q => if q.1 ≤ L then b ^ q.1 * a ^ q.2 else 0
  let F : State n m → ValueTable n m → ℝ≥0∞ := fun s ω =>
    g ((likedCells I ω s.Z).card, (ldCells I ω s.Z).card)
  have key := Prob.flag_bound I hP F
    (fun s ω => (likedCells I ω s.Z).card = L ∧ (ldCells I ω s.Z).card < d)
    (fun s => (measurable_of_countable g).comp
      ((Prob.measurable_liked I s.Z).prodMk (Prob.measurable_ld I s.Z)))
    (fun s => (Set.to_countable {q : ℕ × ℕ | q.1 = L ∧ q.2 < d}).measurableSet.preimage
      ((Prob.measurable_liked I s.Z).prodMk (Prob.measurable_ld I s.Z)))
    (fun s ω ω' h => by rw [Prob.liked_agree I h, Prob.ld_agree I h])
    (b ^ L * a ^ d) 1
    (fun s ω ⟨h1, h2⟩ => by
      simp only [F, g, h1, le_refl, if_true]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right_of_le_one' ha1 h2.le) bot_le)
    (fun t ω _ hZ => by simp only [F]; rw [hZ])
    ?_
    (fun ω => by simp [F, g, h0, likedCells, ldCells])
    (fun ω ⟨h1, _⟩ => by
      rw [h0] at h1; simp [likedCells] at h1; subst h1
      simp only [pow_zero, one_mul]; exact pow_le_one₀ (by positivity) ha1)
    T
  · have hle : I.law {ω | ∃ t ≤ T, (likedCells I ω (tr t ω).Z).card = L ∧
        (ldCells I ω (tr t ω).Z).card < d} ≤ (b ^ L * a ^ d)⁻¹ := by
      rw [ENNReal.le_inv_iff_mul_le, mul_comm]; exact key
    refine hle.trans (le_of_eq ?_)
    simp only [a, b]
    rw [ENNReal.mul_inv (by simp) (by simp), ENNReal.inv_pow, ENNReal.inv_pow,
      ENNReal.inv_div (by simp) (by simp), one_div, inv_inv, mul_comm]
  · intro t ω p _ hp hins
    simp only [F, hins, Prob.liked_card_insert I ω hp, Prob.ld_card_insert I ω hp]
    set l := (likedCells I ω (tr t ω).Z).card
    set e := (ldCells I ω (tr t ω).Z).card
    by_cases hL : l ≤ L
    · have hFt : g (l, e) = b ^ l * a ^ e := by simp [g, hL]
      rw [hFt]
      calc ∫⁻ x : ℝ × ℝ, g (l + (if I.V p.1 p.2 < x.1 then 1 else 0),
            e + (if (I.V p.1 p.2 < x.1 ∧ ¬ I.U p.2 p.1 < x.2) then 1 else 0)) ∂cellLaw I p
          ≤ ∫⁻ x : ℝ × ℝ, b ^ l * a ^ e * (if I.V p.1 p.2 < x.1 then (if I.U p.2 p.1 < x.2 then
              (4 / 3 : ℝ≥0∞) else 4 / 3 * (1 / 2)) else 1) ∂cellLaw I p := by
            apply lintegral_mono; intro x
            simp only [g]
            split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [pow_succ, b, a, mul_assoc, mul_comm,
              mul_left_comm]
        _ = b ^ l * a ^ e := by
            rw [lintegral_const_mul _ (by
              apply Measurable.ite (measurableSet_Ioi.preimage measurable_fst) _ measurable_const
              exact Measurable.ite (measurableSet_Ioi.preimage measurable_snd) measurable_const
                measurable_const), Prob.ld_integral, mul_one]
    · have hFt : g (l, e) = 0 := by simp [g, hL]
      rw [hFt]
      have : ∀ x : ℝ × ℝ, g (l + (if I.V p.1 p.2 < x.1 then 1 else 0),
          e + (if (I.V p.1 p.2 < x.1 ∧ ¬ I.U p.2 p.1 < x.2) then 1 else 0)) = 0 := by
        intro x; simp only [g]; rw [if_neg]; split_ifs <;> omega
      rw [lintegral_congr this]; simp
end InterviewSched

end IS_Prob

section IS_Alg2B
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
namespace Alg2B
def ChainTo : State n m → List (Entry n m) → State n m → Prop
  | s, [], s' => s' = s
  | s, e :: l, s' => e.before = s ∧ ChainTo e.after l s'
def GoodEntry (e : Entry n m) : Prop :=
  e.after.Z = e.before.Z ∨ ∃ p, e.after.Z = insert p e.before.Z
theorem GoodEntry.sub {e : Entry n m} (h : GoodEntry e) : e.before.Z ⊆ e.after.Z := by
  rcases h with h | ⟨p, h⟩ <;> rw [h]
  exact Finset.subset_insert _ _
def ChainZ : State n m → List (Entry n m) → State n m → Prop
  | s, [], s' => s'.Z = s.Z
  | s, e :: l, s' => e.before.Z = s.Z ∧ ChainZ e.after l s'
theorem ChainTo.toZ {s f : State n m} {l : List (Entry n m)} (h : ChainTo s l f) :
    ChainZ s l f := by
  induction l generalizing s with
  | nil => simp only [ChainTo] at h; subst h; rfl
  | cons e l ih => exact ⟨congrArg State.Z h.1, ih h.2⟩
theorem chainZ_congr {s s' f : State n m} {l : List (Entry n m)} (h : ChainZ s l f)
    (hs : s'.Z = s.Z) : ChainZ s' l f := by
  cases l with
  | nil => exact (show f.Z = s.Z from h).trans hs.symm
  | cons e l => exact ⟨h.1.trans hs.symm, h.2⟩
def stAt (s : State n m) (l : List (Entry n m)) (f : State n m) (k : ℕ) : State n m :=
  if k = 0 then s else
    match l[k - 1]? with
    | some e => e.after
    | none => f
theorem stAt_zero (s : State n m) (l : List (Entry n m)) (f : State n m) : stAt s l f 0 = s := by
  simp [stAt]
theorem stAt_cons_succ (s : State n m) (e : Entry n m) (l : List (Entry n m)) (f : State n m)
    (k : ℕ) : stAt s (e :: l) f (k + 1) = stAt e.after l f k := by
  cases k <;> simp [stAt]
theorem chain_append {s s1 s2 : State n m} {l1 l2 : List (Entry n m)} (h1 : ChainTo s l1 s1)
    (h2 : ChainTo s1 l2 s2) : ChainTo s (l1 ++ l2) s2 := by
  induction l1 generalizing s with
  | nil => simp only [ChainTo] at h1; subst h1; simpa using h2
  | cons e l ih => exact ⟨h1.1, ih h1.2⟩
theorem chainZ_append {s s1 s2 : State n m} {l1 l2 : List (Entry n m)} (h1 : ChainZ s l1 s1)
    (h2 : ChainZ s1 l2 s2) : ChainZ s (l1 ++ l2) s2 := by
  induction l1 generalizing s with
  | nil => exact chainZ_congr h2 (show s1.Z = s.Z from h1).symm
  | cons e l ih => exact ⟨h1.1, ih h1.2⟩
theorem stAt_ge {s f : State n m} {l : List (Entry n m)} (h : ChainZ s l f) {k : ℕ}
    (hk : l.length ≤ k) : (stAt s l f k).Z = f.Z := by
  induction l generalizing s k with
  | nil =>
    by_cases hk0 : k = 0
    · simp only [stAt, hk0, if_true]; exact (show f.Z = s.Z from h).symm
    · simp [stAt, hk0]
  | cons e l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [stAt_cons_succ]; exact ih h.2 (by simpa using hk)
theorem stAt_append_le {s s1 f : State n m} {l1 l2 : List (Entry n m)}
    {k : ℕ} (hk : k ≤ l1.length) : stAt s (l1 ++ l2) f k = stAt s l1 s1 k := by
  induction l1 generalizing s k with
  | nil => simp at hk; subst hk; simp [stAt_zero]
  | cons e l ih =>
    cases k with
    | zero => simp [stAt_zero]
    | succ k =>
      rw [List.cons_append, stAt_cons_succ, stAt_cons_succ]
      exact ih (by simpa using hk)
theorem stAt_append_ge {s s1 f : State n m} {l1 l2 : List (Entry n m)} (h : ChainZ s l1 s1)
    (k : ℕ) : (stAt s (l1 ++ l2) f (l1.length + k)).Z = (stAt s1 l2 f k).Z := by
  induction l1 generalizing s with
  | nil =>
    cases k with
    | zero => simp only [List.nil_append, List.length_nil, stAt_zero]; exact (show s1.Z = s.Z from h).symm
    | succ k => simp [stAt]
  | cons e l ih =>
    rw [List.cons_append, List.length_cons, show l.length + 1 + k = (l.length + k) + 1 by omega,
      stAt_cons_succ]
    exact ih h.2
theorem stAt_sub {s f : State n m} {l : List (Entry n m)} (h : ChainZ s l f)
    (hg : ∀ e ∈ l, GoodEntry e) (k : ℕ) : s.Z ⊆ (stAt s l f k).Z := by
  induction l generalizing s k with
  | nil =>
    by_cases hk0 : k = 0
    · simp [stAt, hk0]
    · simp only [stAt, hk0, if_false]
      simp only [List.getElem?_nil]
      exact (show f.Z = s.Z from h).symm.subset
  | cons e l ih =>
    cases k with
    | zero => simp [stAt_zero]
    | succ k =>
      rw [stAt_cons_succ, ← h.1]
      exact (hg e (by simp)).sub.trans (ih h.2 (fun e' he' => hg e' (by simp [he'])) k)
theorem stAt_Z_restart {s s' f : State n m} {l : List (Entry n m)} (hs : s'.Z = s.Z) (k : ℕ) :
    (stAt s' l f k).Z = (stAt s l f k).Z := by
  cases k with
  | zero => simpa [stAt_zero] using hs
  | succ k => simp [stAt]
structure Good (s : State n m) {γ : Type*} (C : ValueTable n m → γ) (log : γ → List (Entry n m))
    (fin : γ → State n m) : Prop where
  chain : ∀ ω, ChainZ s (log (C ω)) (fin (C ω))
  good : ∀ ω, ∀ e ∈ log (C ω), GoodEntry e
  det : ∀ ω ω' k, AgreeOn (stAt s (log (C ω)) (fin (C ω)) k).Z ω ω' →
    (log (C ω')).take (k + 1) = (log (C ω)).take (k + 1) ∧
      ((log (C ω)).length ≤ k → C ω' = C ω)
theorem good_const (s : State n m) {γ : Type*} (c : γ) (log : γ → List (Entry n m))
    (fin : γ → State n m) (hc : ChainZ s (log c) (fin c)) (hg : ∀ e ∈ log c, GoodEntry e) :
    Good s (fun _ => c) log fin :=
  ⟨fun _ => hc, fun _ => hg, fun _ _ _ _ => ⟨rfl, fun _ => rfl⟩⟩
theorem good_map {s : State n m} {γ γ' : Type*} {C : ValueTable n m → γ}
    {log : γ → List (Entry n m)} {fin : γ → State n m} (hC : Good s C log fin) (F : γ → γ')
    (log' : γ' → List (Entry n m)) (fin' : γ' → State n m) (hl : ∀ x, log' (F x) = log x)
    (hf : ∀ x, fin' (F x) = fin x) : Good s (fun ω => F (C ω)) log' fin' := by
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω ω' k h => ?_⟩
  · rw [hl, hf]; exact hC.chain ω
  · rw [hl]; exact hC.good ω
  · rw [hl, hf] at h; rw [hl, hl]
    obtain ⟨h1, h2⟩ := hC.det ω ω' k h
    exact ⟨h1, fun hk => by rw [h2 hk]⟩
theorem good_congr {s : State n m} {γ : Type*} {C C' : ValueTable n m → γ}
    {log : γ → List (Entry n m)} {fin : γ → State n m} (hC : Good s C log fin)
    (h : ∀ ω, C' ω = C ω) : Good s C' log fin := by
  have : C' = C := funext h
  subst this; exact hC
theorem good_case {s : State n m} {β γ : Type*} (b : ValueTable n m → β)
    (hb : ∀ ω ω', AgreeOn s.Z ω ω' → b ω' = b ω) (D : β → ValueTable n m → γ)
    {log : γ → List (Entry n m)} {fin : γ → State n m} (hD : ∀ ω, Good s (D (b ω)) log fin) :
    Good s (fun ω => D (b ω) ω) log fin := by
  refine ⟨fun ω => (hD ω).chain ω, fun ω => (hD ω).good ω, fun ω ω' k h => ?_⟩
  have hsub := stAt_sub ((hD ω).chain ω) ((hD ω).good ω) k
  have hbb : b ω' = b ω := hb ω ω' (agree_mono h hsub)
  simp only [hbb]
  exact (hD ω).det ω ω' k h
theorem good_bind {s : State n m} {γ₁ γ₂ : Type*} {C1 : ValueTable n m → γ₁}
    {log1 : γ₁ → List (Entry n m)} {fin1 : γ₁ → State n m} (h1 : Good s C1 log1 fin1)
    (C2 : γ₁ → ValueTable n m → γ₂) (log2 : γ₂ → List (Entry n m)) (fin2 : γ₂ → State n m)
    (h2 : ∀ ω, Good (fin1 (C1 ω)) (C2 (C1 ω)) log2 fin2) :
    Good s (fun ω => (C1 ω, C2 (C1 ω) ω)) (fun p => log1 p.1 ++ log2 p.2) (fun p => fin2 p.2) := by
  refine ⟨fun ω => chainZ_append (h1.chain ω) ((h2 ω).chain ω), fun ω e he => ?_,
    fun ω ω' k h => ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact h1.good ω e he
    · exact (h2 ω).good ω e he
  · simp only at h ⊢
    set r := C1 ω with hr
    by_cases hk : k < (log1 r).length
    · rw [stAt_append_le (s1 := fin1 r) hk.le] at h
      obtain ⟨ht, -⟩ := h1.det ω ω' k h
      rw [← hr] at ht
      have hlen : k + 1 ≤ (log1 (C1 ω')).length := by
        have := congrArg List.length ht
        simp only [List.length_take] at this; omega
      refine ⟨?_, fun hk' => by simp at hk'; omega⟩
      rw [List.take_append_of_le_length hlen, List.take_append_of_le_length (by omega), ht]
    · push Not at hk
      obtain ⟨j, rfl⟩ : ∃ j, k = (log1 r).length + j := ⟨k - (log1 r).length, by omega⟩
      rw [stAt_append_ge (h1.chain ω)] at h
      have hsub := stAt_sub ((h2 ω).chain ω) ((h2 ω).good ω) j
      have hfin : (stAt s (log1 r) (fin1 r) (log1 r).length).Z = (fin1 r).Z :=
        stAt_ge (h1.chain ω) le_rfl
      have hag : AgreeOn (stAt s (log1 r) (fin1 r) (log1 r).length).Z ω ω' := by
        rw [hfin]; exact agree_mono h hsub
      have hC1 : C1 ω' = r := (h1.det ω ω' _ hag).2 le_rfl
      rw [hC1]
      obtain ⟨ht, hall⟩ := (h2 ω).det ω ω' j h
      rw [← hr] at ht hall
      refine ⟨?_, fun hk' => ?_⟩
      · rw [List.take_append, List.take_append]
        simp only [show (log1 r).length + j + 1 - (log1 r).length = j + 1 by omega]
        rw [ht]
      · simp only [List.length_append] at hk'
        rw [hall (by omega)]
theorem isMatching_acceptInto {μ : Matching n m} (hμ : IsMatching μ) (i : Fin n) (j : Fin m) :
    IsMatching (acceptInto μ i j) := by
  intro a b k ha hb
  simp only [acceptInto] at ha hb
  split_ifs at ha hb <;> simp_all
  exact hμ _ _ _ ha hb
theorem daStep_Z {I : Instance n m} {ω : ValueTable n m} {L : PrefLists n m}
    {s s' : State n m} {e : StepInfo n m} (h : daStep I ω L s = some (e, s')) :
    s'.Z = s.Z ∧ (IsMatching s.μ → IsMatching s'.μ) := by
  unfold daStep at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split_ifs at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
      · exact ⟨rfl, fun hm => isMatching_acceptInto hm _ _⟩
      · exact ⟨rfl, id⟩
theorem step_Z {I : Instance n m} {ω : ValueTable n m}
    {s s' : State n m} {e : StepInfo n m} (h : step I ω s = some (e, s')) :
    (IsMatching s.μ → IsMatching s'.μ) ∧
    ((e.act = Act.interview ∧ ∃ p, p ∉ s.Z ∧ s'.Z = insert p s.Z) ∨
      (e.act ≠ Act.interview ∧ s'.Z = s.Z)) := by
  obtain ⟨-, -, hc⟩ := step_cases I ω s e s' h
  rcases hc with ⟨ha, hz, -, rfl⟩ | ⟨ha, -, -, rfl⟩ | ⟨ha, -, -, rfl⟩
  · exact ⟨id, Or.inl ⟨ha, _, hz, rfl⟩⟩
  · refine ⟨id, Or.inr ⟨?_, rfl⟩⟩
    rcases ha with ha | ha <;> rw [ha] <;> decide
  · exact ⟨fun hm => isMatching_acceptInto hm _ _, Or.inr ⟨by rw [ha]; decide, rfl⟩⟩
theorem ie_spec (ph it : ℕ) (ps : List (Fin n × Fin m)) (s : State n m) :
    (interviewEntries ph it ps s).2 = { s with Z := s.Z ∪ ps.toFinset } ∧
    ChainTo s (interviewEntries ph it ps s).1 (interviewEntries ph it ps s).2 ∧
    (∀ e ∈ (interviewEntries ph it ps s).1, GoodEntry e ∧ e.info.act = Act.interview ∧
      e.phase = ph) ∧
    (interviewEntries ph it ps s).1.length = ps.length := by
  induction ps generalizing s with
  | nil => simp [interviewEntries, ChainTo]
  | cons p ps ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih { s with Z := insert p s.Z }
    simp only [interviewEntries]
    refine ⟨?_, ⟨rfl, h2⟩, ?_, by simp [h4]⟩
    · rw [h1]; simp [Finset.insert_union, Finset.union_insert]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨Or.inr ⟨p, rfl⟩, rfl, rfl⟩
      · exact h3 e he
theorem good_daEntries (I : Instance n m) (L : PrefLists n m) (ph it : ℕ) :
    ∀ (f : ℕ) (s : State n m),
      Good s (fun ω => daEntries I ω L ph it f s) Prod.fst Prod.snd := by
  intro f
  induction f with
  | zero => intro s; exact good_const s ([], s) _ _ rfl (by simp)
  | succ f ih =>
    intro s
    let D : Option (StepInfo n m × State n m) → ValueTable n m → List (Entry n m) × State n m :=
      fun o ω => match o with
        | none => ([], s)
        | some (e, s') =>
          (⟨e, s, s', ph, it⟩ :: (daEntries I ω L ph it f s').1, (daEntries I ω L ph it f s').2)
    have hg : Good s (fun ω => D (daStep I ω L s) ω) Prod.fst Prod.snd := by
      refine good_case (fun ω => daStep I ω L s)
        (fun ω ω' h => (daStep_agree I L s h).symm) D (fun ω0 => ?_)
      rcases ho : daStep I ω0 L s with _ | ⟨e, s'⟩
      · exact good_const s ([], s) _ _ rfl (by simp)
      · have hc := good_bind (good_const s (([⟨e, s, s', ph, it⟩] : List (Entry n m)), s')
          Prod.fst Prod.snd ⟨rfl, rfl⟩ (by
            intro e' he'; simp only [List.mem_singleton] at he'; subst he'
            exact Or.inl (daStep_Z ho).1))
          (fun _ ω => daEntries I ω L ph it f s') Prod.fst Prod.snd (fun _ => ih s')
        exact good_map hc (fun p => (p.1.1 ++ p.2.1, p.2.2)) Prod.fst Prod.snd
          (fun _ => rfl) (fun _ => rfl)
    exact good_congr hg (fun ω => rfl)
theorem daEntries_spec (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (ph it : ℕ) :
    ∀ (f : ℕ) (s : State n m),
      (daEntries I ω L ph it f s).2.Z = s.Z ∧
      (IsMatching s.μ → IsMatching (daEntries I ω L ph it f s).2.μ) ∧
      (daEntries I ω L ph it f s).1.length ≤ f ∧
      (∀ e ∈ (daEntries I ω L ph it f s).1, e.info.act ≠ Act.interview ∧ e.phase = ph) ∧
      (daEntries I ω L ph it f s).2 = (daLog I ω L f s).2 := by
  intro f
  induction f with
  | zero => intro s; simp [daEntries, daLog]
  | succ f ih =>
    intro s
    simp only [daEntries, daLog]
    rcases ho : daStep I ω L s with _ | ⟨e, s'⟩
    · simp
    · obtain ⟨h1, h2, h3, h4, h5⟩ := ih s'
      obtain ⟨hz, hm⟩ := daStep_Z ho
      refine ⟨h1.trans hz, fun h => h2 (hm h), by simp; omega, ?_, h5⟩
      intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · refine ⟨?_, rfl⟩
        unfold daStep at ho
        split at ho
        · simp at ho
        · split at ho
          · simp at ho
          · split_ifs at ho
            · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho; simp
            · simp only [Option.some.injEq, Prod.mk.injEq] at ho; obtain ⟨rfl, -⟩ := ho; simp
      · exact h4 e' he'
theorem interviewGraph_agree (I : Instance n m) (s : State n m) (A : Finset (Fin n))
    {ω ω' : ValueTable n m} (h : AgreeOn s.Z ω ω') :
    interviewGraph I ω' s A = interviewGraph I ω s A := by
  have hv := agree_vZ (I := I) h
  unfold interviewGraph topPositions
  rw [hv]
theorem good_daTrunc (I : Instance n m) (ph it : ℕ) (s : State n m) :
    Good s (fun ω => daEntries I ω (truncatedLists I ω s.Z) ph it (fuelDA n m) s)
      Prod.fst Prod.snd :=
  good_case (fun ω => truncatedLists I ω s.Z) (fun _ _ h => (truncatedLists_agree I s.Z h).symm)
    (fun L ω => daEntries I ω L ph it (fuelDA n m) s)
    (fun _ => good_daEntries I _ ph it (fuelDA n m) s)
theorem good_phase1 (I : Instance n m) (sel : Selector n m) :
    ∀ (f t : ℕ) (s : State n m),
      Good s (fun ω => phase1Loop I ω sel f t s) Phase1Result.log Phase1Result.final := by
  intro f
  induction f with
  | zero => intro t s; exact good_const s (⟨[], [], s, false⟩ : Phase1Result n m) Phase1Result.log Phase1Result.final rfl (by simp)
  | succ f ih =>
    intro t s
    by_cases hA : (pendingApplicants s).card = 0
    · refine good_congr (good_const s (⟨[], [], s, false⟩ : Phase1Result n m) Phase1Result.log Phase1Result.final rfl (by simp)) (fun ω => ?_)
      simp [phase1Loop, hA]
    let D : Finset (Fin n × Fin m) → ValueTable n m → Phase1Result n m := fun E ω =>
      if (sel s E).card = (pendingApplicants s).card then
        ⟨(interviewEntries 1 t (matchingList (sel s E)) s).1 ++
          ((daEntries I ω (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).1 ++
            (phase1Loop I ω sel f (t + 1) (daEntries I ω
              (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).2).log),
          ⟨s, pendingApplicants s, sel s E⟩ :: (phase1Loop I ω sel f (t + 1) (daEntries I ω
              (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).2).iters,
          (phase1Loop I ω sel f (t + 1) (daEntries I ω
              (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).2).final,
          (phase1Loop I ω sel f (t + 1) (daEntries I ω
              (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).2).fellBack⟩
      else ⟨[], [⟨s, pendingApplicants s, sel s E⟩], s, true⟩
    have hg : Good s (fun ω => D (interviewGraph I ω s (pendingApplicants s)) ω)
        Phase1Result.log Phase1Result.final := by
      refine good_case (fun ω => interviewGraph I ω s (pendingApplicants s))
        (fun ω ω' h => interviewGraph_agree I s _ h) D (fun ω0 => ?_)
      set E := interviewGraph I ω0 s (pendingApplicants s)
      by_cases hM : (sel s E).card = (pendingApplicants s).card
      · set r1 := interviewEntries 1 t (matchingList (sel s E)) s
        obtain ⟨-, hc1, hg1, -⟩ := ie_spec 1 t (matchingList (sel s E)) s
        have h1 := good_const s r1 Prod.fst Prod.snd hc1.toZ (fun e he => (hg1 e he).1)
        have h2 := good_bind h1 (fun r ω => daEntries I ω (truncatedLists I ω r.2.Z) 1 t
          (fuelDA n m) r.2) Prod.fst Prod.snd (fun ω => good_daTrunc I 1 t _)
        have h3 := good_bind h2 (fun p ω => phase1Loop I ω sel f (t + 1) p.2.2)
          Phase1Result.log Phase1Result.final (fun ω => ih (t + 1) _)
        refine good_congr (good_map h3 (fun q => (⟨q.1.1.1 ++ (q.1.2.1 ++ q.2.log),
          ⟨s, pendingApplicants s, sel s E⟩ :: q.2.iters, q.2.final, q.2.fellBack⟩ :
            Phase1Result n m)) Phase1Result.log Phase1Result.final
          (fun q => by simp [List.append_assoc]) (fun q => rfl)) (fun ω => ?_)
        simp only [D, hM, if_true]
        try rfl
      · refine good_congr (good_const s (⟨[], [⟨s, pendingApplicants s, sel s E⟩], s, true⟩ : Phase1Result n m)
          Phase1Result.log Phase1Result.final rfl
          (by simp)) (fun ω => ?_)
        simp only [D, hM, if_false]
    refine good_congr hg (fun ω => ?_)
    simp only [phase1Loop, hA, D, if_false, List.append_assoc]
noncomputable def gRej (s : State n m) : Finset (Fin n × Fin m) :=
  s.rej.filter fun p => s.μ p.1 ≠ some p.2
noncomputable def mPosM (μ : Matching n m) : Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ i, μ i = some j
noncomputable def potA (s : State n m) : ℕ := s.Z.card + (gRej s).card + (mPosM s.μ).card
theorem potA_le (s : State n m) : potA s ≤ 2 * n * m + m := by
  have h1 : s.Z.card ≤ n * m := by
    simpa using Finset.card_le_univ s.Z
  have h2 : (gRej s).card ≤ n * m := by
    simpa using Finset.card_le_univ (gRej s)
  have h3 : (mPosM s.μ).card ≤ m := by simpa using Finset.card_le_univ (mPosM s.μ)
  unfold potA; nlinarith
theorem partner_some {μ : Matching n m} {j : Fin m} {i : Fin n} (h : partner μ j = some i) :
    μ i = some j := by
  have := List.find?_some h
  simpa using this
theorem partner_none {μ : Matching n m} {j : Fin m} (h : partner μ j = none) (i : Fin n) :
    μ i ≠ some j := by
  have := List.find?_eq_none.1 h i (List.mem_finRange i)
  simpa using this
theorem potA_step {I : Instance n m} {ω : ValueTable n m} {s s' : State n m} {e : StepInfo n m}
    (h : step I ω s = some (e, s')) : potA s + 1 ≤ potA s' := by
  obtain ⟨hsel, hpick, hc⟩ := step_cases I ω s e s' h
  have hact : IsActive s e.app := ((selectApplicant_eq_some_iff s e.app).1 hsel).1
  have hi : s.μ e.app = none := hact.1
  have hrej : (e.app, e.pos) ∉ s.rej := (pickPosition_spec I ω s e.app e.pos hpick).1
  set i := e.app
  set j := e.pos
  rcases hc with ⟨-, hz, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
  · simp only [potA, gRej]
    rw [Finset.card_insert_of_notMem hz]; omega
  · have hg : gRej { s with rej := insert (i, j) s.rej } = insert (i, j) (gRej s) := by
      ext p
      simp only [gRej, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact Or.inl h1
        · exact Or.inr ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, by simp [hi]⟩
        · exact ⟨Or.inr h1, h2⟩
    have hn : (i, j) ∉ gRej s := fun h' => hrej (Finset.mem_filter.1 h').1
    simp only [potA] at hg ⊢
    rw [hg, Finset.card_insert_of_notMem hn]; omega
  · 
    have hGsub : ∀ (R : Finset (Fin n × Fin m)), s.rej ⊆ R →
        gRej s ⊆ R.filter (fun p => acceptInto s.μ i j p.1 ≠ some p.2) := by
      intro R hR p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      refine Finset.mem_filter.2 ⟨hR hp1, ?_⟩
      simp only [acceptInto]
      split_ifs with ha hb
      · intro hpj
        apply hrej
        have : p.2 = j := by simpa using hpj.symm
        rw [← ha, ← this]; exact hp1
      · simp
      · exact hp2
    have hMsub : mPosM s.μ ⊆ mPosM (acceptInto s.μ i j) := by
      intro j' hj'
      obtain ⟨i'', hi''⟩ := (Finset.mem_filter.1 hj').2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      by_cases hjj : j' = j
      · exact ⟨i, by simp [acceptInto, hjj]⟩
      · refine ⟨i'', ?_⟩
        have hne : i'' ≠ i := by rintro rfl; rw [hi] at hi''; simp at hi''
        simp [acceptInto, hne, hi'', hjj]
    rcases hp : partner s.μ j with _ | i'
    · have hjn : j ∉ mPosM s.μ := by
        intro hj; obtain ⟨i'', hi''⟩ := (Finset.mem_filter.1 hj).2
        exact partner_none hp i'' hi''
      have hjin : j ∈ mPosM (acceptInto s.μ i j) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, i, by simp [acceptInto]⟩
      have h1 : (mPosM s.μ).card + 1 ≤ (mPosM (acceptInto s.μ i j)).card := by
        rw [← Finset.card_insert_of_notMem hjn]
        exact Finset.card_le_card (Finset.insert_subset hjin hMsub)
      have h2 := Finset.card_le_card (hGsub s.rej subset_rfl)
      simp only [potA, gRej] at h1 h2 ⊢
      omega
    · have hi' : s.μ i' = some j := partner_some hp
      have hii : i' ≠ i := by rintro rfl; rw [hi] at hi'; simp at hi'
      have hn : (i', j) ∉ gRej s := by
        intro h'; exact (Finset.mem_filter.1 h').2 hi'
      have hin : (i', j) ∈ (insert (i', j) s.rej).filter
          (fun p => acceptInto s.μ i j p.1 ≠ some p.2) :=
        Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, by simp [acceptInto, hii, hi']⟩
      have h1 : (gRej s).card + 1 ≤ ((insert (i', j) s.rej).filter
          (fun p => acceptInto s.μ i j p.1 ≠ some p.2)).card := by
        rw [← Finset.card_insert_of_notMem hn]
        exact Finset.card_le_card (Finset.insert_subset hin
          (hGsub _ (Finset.subset_insert _ _)))
      have h2 := Finset.card_le_card hMsub
      simp only [potA, gRej] at h1 h2 ⊢
      omega
theorem stateAt_succ_some {I : Instance n m} {ω : ValueTable n m} {s₀ : State n m} {t : ℕ}
    {e : StepInfo n m} {s' : State n m} (h : step I ω (stateAt I ω s₀ t) = some (e, s')) :
    stateAt I ω s₀ (t + 1) = s' := by
  simp only [stateAt, h]
theorem stateAt_succ_none {I : Instance n m} {ω : ValueTable n m} {s₀ : State n m} {t : ℕ}
    (h : step I ω (stateAt I ω s₀ t) = none) : stateAt I ω s₀ (t + 1) = stateAt I ω s₀ t := by
  simp only [stateAt, h]
theorem term_any (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) :
    step I ω (stateAt I ω s₀ (fuel1 n m)) = none := by
  by_contra hne
  have hall : ∀ t ≤ fuel1 n m, step I ω (stateAt I ω s₀ t) ≠ none := by
    intro t ht h0
    exact hne (by rw [stateAt_stop I ω s₀ t h0 _ ht]; exact h0)
  have hgrow : ∀ t ≤ fuel1 n m + 1, t ≤ potA (stateAt I ω s₀ t) := by
    intro t
    induction t with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      obtain ⟨⟨e, s'⟩, hs⟩ := Option.ne_none_iff_exists'.1 (hall t (by omega))
      rw [stateAt_succ_some hs]
      have := potA_step hs
      have := ih (by omega)
      omega
  have := hgrow _ le_rfl
  have := potA_le (stateAt I ω s₀ (fuel1 n m + 1))
  unfold fuel1 at *
  omega
theorem numIters_any (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) :
    numIters I ω s₀ ≤ fuel1 n m ∧ step I ω (stateAt I ω s₀ (numIters I ω s₀)) = none ∧
      ∀ t < numIters I ω s₀, step I ω (stateAt I ω s₀ t) ≠ none := by
  have ht := term_any I ω s₀
  unfold numIters
  rcases hf : (List.range (fuel1 n m + 1)).find?
      (fun t => (step I ω (stateAt I ω s₀ t)).isNone) with _ | N
  · rw [List.find?_range_eq_none] at hf
    have := hf (fuel1 n m) (by omega)
    simp [ht] at this
  · rw [List.find?_range_eq_some] at hf
    obtain ⟨h1, h2, h3⟩ := hf
    simp only [Option.getD_some]
    refine ⟨by simp at h2; omega, by simpa using h1, fun t htN => ?_⟩
    have := h3 t htN
    exact Option.isSome_iff_ne_none.mp (by simpa using this)
theorem numIters_eq (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (N : ℕ)
    (h1 : ∀ t < N, step I ω (stateAt I ω s₀ t) ≠ none)
    (h2 : step I ω (stateAt I ω s₀ N) = none) : numIters I ω s₀ = N := by
  obtain ⟨a1, a2, a3⟩ := numIters_any I ω s₀
  rcases lt_trichotomy (numIters I ω s₀) N with h | h | h
  · exact absurd a2 (h1 _ h)
  · exact h
  · exact absurd h2 (a3 _ h)
theorem stateAt_numIters (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ)
    (ht : numIters I ω s₀ ≤ t) : stateAt I ω s₀ t = stateAt I ω s₀ (numIters I ω s₀) :=
  stateAt_stop I ω s₀ _ (numIters_any I ω s₀).2.1 t ht
theorem finalState_eq (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) :
    finalState I ω s₀ = stateAt I ω s₀ (numIters I ω s₀) :=
  stateAt_numIters I ω s₀ _ (numIters_any I ω s₀).1
noncomputable def p2e (I : Instance n m) (ω : ValueTable n m) (s : State n m) (t : ℕ) :
    Option (Entry n m) :=
  (step I ω (stateAt I ω s t)).map fun r => ⟨r.1, stateAt I ω s t, r.2, 2, 0⟩
theorem phase2Entries_eq (I : Instance n m) (ω : ValueTable n m) (s : State n m) :
    phase2Entries I ω s = (List.range (numIters I ω s)).filterMap (p2e I ω s) := rfl
def P2Entry (e : Entry n m) : Prop :=
  GoodEntry e ∧ e.phase = 2 ∧
    ((e.info.act = Act.interview ∧ ∃ p, p ∉ e.before.Z ∧ e.after.Z = insert p e.before.Z) ∨
      (e.info.act ≠ Act.interview ∧ e.after.Z = e.before.Z))
theorem p2_list (I : Instance n m) (ω : ValueTable n m) (s : State n m) (N : ℕ)
    (hN : ∀ t < N, step I ω (stateAt I ω s t) ≠ none) :
    ChainTo s ((List.range N).filterMap (p2e I ω s)) (stateAt I ω s N) ∧
    (∀ e ∈ (List.range N).filterMap (p2e I ω s), P2Entry e) ∧
    ((List.range N).filterMap (p2e I ω s)).length = N ∧
    (IsMatching s.μ → IsMatching (stateAt I ω s N).μ) := by
  induction N with
  | zero => simp [ChainTo, stateAt]
  | succ N ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun t ht => hN t (by omega))
    obtain ⟨⟨e, s'⟩, hs⟩ := Option.ne_none_iff_exists'.1 (hN N (by omega))
    have hst := stateAt_succ_some hs
    have hp : p2e I ω s N = some ⟨e, stateAt I ω s N, s', 2, 0⟩ := by simp [p2e, hs]
    obtain ⟨hm, hz⟩ := step_Z hs
    rw [List.range_succ, List.filterMap_append]
    simp only [List.filterMap_cons, hp, List.filterMap_nil]
    refine ⟨chain_append h1 ⟨rfl, hst⟩, ?_, by simp [h3], fun hmu => hst ▸ hm (h4 hmu)⟩
    intro e' he'
    rcases List.mem_append.1 he' with he' | he'
    · exact h2 e' he'
    · simp only [List.mem_singleton] at he'; subst he'
      refine ⟨?_, rfl, hz⟩
      rcases hz with ⟨-, p, -, hp'⟩ | ⟨-, hp'⟩
      · exact Or.inr ⟨p, hp'⟩
      · exact Or.inl hp'
theorem p2_split (I : Instance n m) (ω : ValueTable n m) (s : State n m) {k N : ℕ} (hk : k ≤ N) :
    ∃ rest, (List.range N).filterMap (p2e I ω s) =
      (List.range k).filterMap (p2e I ω s) ++ rest := by
  obtain ⟨d, rfl⟩ : ∃ d, N = k + d := ⟨N - k, by omega⟩
  rw [List.range_add, List.filterMap_append]
  exact ⟨_, rfl⟩
theorem stateAt_Z_mono (I : Instance n m) (ω : ValueTable n m) (s : State n m) {t t' : ℕ}
    (h : t ≤ t') : (stateAt I ω s t).Z ⊆ (stateAt I ω s t').Z := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih =>
    refine ih.trans ?_
    rename_i k _
    rcases hs : step I ω (stateAt I ω s k) with _ | ⟨e, s'⟩
    · rw [stateAt_succ_none hs]
    · rw [stateAt_succ_some hs]
      rcases (step_Z hs).2 with ⟨-, p, -, hp⟩ | ⟨-, hp⟩
      · rw [hp]; exact Finset.subset_insert _ _
      · rw [hp]
theorem stateAt_agree_upto (I : Instance n m) (s : State n m) {ω ω' : ValueTable n m} (K : ℕ)
    (h : AgreeOn (stateAt I ω s K).Z ω ω') :
    ∀ t ≤ K, stateAt I ω' s t = stateAt I ω s t ∧
      step I ω' (stateAt I ω' s t) = step I ω (stateAt I ω s t) := by
  intro t ht
  have ha : AgreeOn (stateAt I ω s t).Z ω ω' := agree_mono h (stateAt_Z_mono I ω s ht)
  have h1 := (stateAt_pred I s t ha).1
  refine ⟨h1, ?_⟩
  rw [h1]; exact (step_agree I _ ha).symm
theorem good_phase2 (I : Instance n m) (s : State n m) :
    Good s (fun ω => (phase2Entries I ω s, finalState I ω s)) Prod.fst Prod.snd := by
  have hchain : ∀ ω, ChainTo s (phase2Entries I ω s) (finalState I ω s) ∧
      (∀ e ∈ phase2Entries I ω s, P2Entry e) ∧ (phase2Entries I ω s).length = numIters I ω s := by
    intro ω
    obtain ⟨-, -, h3⟩ := numIters_any I ω s
    obtain ⟨a1, a2, a3, -⟩ := p2_list I ω s _ h3
    rw [phase2Entries_eq, finalState_eq]
    exact ⟨a1, a2, a3⟩
  refine ⟨fun ω => (hchain ω).1.toZ, fun ω e he => ((hchain ω).2.1 e he).1, fun ω ω' k h => ?_⟩
  simp only at h ⊢
  set N := numIters I ω s with hNdef
  obtain ⟨hN1, hN2, hN3⟩ := numIters_any I ω s
  rw [← hNdef] at hN1 hN2 hN3
  have hstK : (stAt s (phase2Entries I ω s) (finalState I ω s) k).Z =
      (stateAt I ω s (min k N)).Z := by
    rcases le_total k N with hk | hk
    · obtain ⟨rest, hrest⟩ := p2_split I ω s hk
      obtain ⟨b1, -, b3, -⟩ := p2_list I ω s k (fun t ht => hN3 t (by omega))
      rw [phase2Entries_eq, ← hNdef, hrest, stAt_append_le (s1 := stateAt I ω s k) (by omega),
        stAt_ge b1.toZ (by omega), min_eq_left hk]
    · rw [stAt_ge (hchain ω).1.toZ (by rw [(hchain ω).2.2]; exact hk), finalState_eq,
        min_eq_right hk]
  rw [hstK] at h
  have hag := stateAt_agree_upto I s (min k N) h
  have hpe : ∀ t ≤ min k N, p2e I ω' s t = p2e I ω s t := by
    intro t ht
    obtain ⟨e1, e2⟩ := hag t ht
    unfold p2e; rw [e2, e1]
  have hfm : ∀ K ≤ min k N + 1, (List.range K).filterMap (p2e I ω' s) =
      (List.range K).filterMap (p2e I ω s) := by
    intro K hK
    apply List.filterMap_congr
    intro t ht
    exact hpe t (by simp at ht; omega)
  rcases lt_or_ge k N with hk | hk
  · 
    have hmin : min k N = k := min_eq_left hk.le
    rw [hmin] at hag hfm
    have hsome' : ∀ t ≤ k, step I ω' (stateAt I ω' s t) ≠ none := by
      intro t ht; rw [(hag t ht).2]; exact hN3 t (by omega)
    have hN' : k + 1 ≤ numIters I ω' s := by
      by_contra hc
      push Not at hc
      exact hsome' _ (by omega) (numIters_any I ω' s).2.1
    refine ⟨?_, fun hk' => by rw [(hchain ω).2.2] at hk'; omega⟩
    obtain ⟨r1, hr1⟩ := p2_split I ω' s hN'
    obtain ⟨r2, hr2⟩ := p2_split I ω s (show k + 1 ≤ N by omega)
    have l1 := (p2_list I ω' s (k + 1) (fun t ht => hsome' t (by omega))).2.2.1
    rw [phase2Entries_eq, phase2Entries_eq, hr1, ← hNdef, hr2, List.take_left' l1,
      List.take_left' (by rw [← hfm (k + 1) le_rfl]; exact l1), hfm (k + 1) le_rfl]
  · 
    have hmin : min k N = N := min_eq_right hk
    rw [hmin] at hag hfm
    have hN' : numIters I ω' s = N := by
      apply numIters_eq
      · intro t ht; rw [(hag t ht.le).2]; exact hN3 t ht
      · rw [(hag N le_rfl).2]; exact hN2
    have hC : (phase2Entries I ω' s, finalState I ω' s) = (phase2Entries I ω s, finalState I ω s) := by
      rw [phase2Entries_eq, phase2Entries_eq, hN', ← hNdef, hfm N (by omega), finalState_eq,
        finalState_eq, hN', ← hNdef, (hag N le_rfl).1]
    have hP : phase2Entries I ω' s = phase2Entries I ω s := congrArg Prod.fst hC
    exact ⟨by rw [hP], fun _ => hC⟩
theorem stAt_ge_exact {s f : State n m} {l : List (Entry n m)} (h : ChainTo s l f) {k : ℕ}
    (hk : l.length ≤ k) : stAt s l f k = f := by
  induction l generalizing s k with
  | nil =>
    simp only [ChainTo] at h; subst h
    by_cases hk0 : k = 0 <;> simp [stAt, hk0]
  | cons e l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [stAt_cons_succ]; exact ih h.2 (by simpa using hk)
theorem stAt_append_ge_exact {s s1 f : State n m} {l1 l2 : List (Entry n m)}
    (h : ChainTo s l1 s1) (k : ℕ) : stAt s (l1 ++ l2) f (l1.length + k) = stAt s1 l2 f k := by
  induction l1 generalizing s with
  | nil => simp only [ChainTo] at h; subst h; simp
  | cons e l ih =>
    rw [List.cons_append, List.length_cons, show l.length + 1 + k = (l.length + k) + 1 by omega,
      stAt_cons_succ]
    exact ih h.2
theorem daEntries_chain (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (ph it : ℕ) :
    ∀ (f : ℕ) (s : State n m),
      ChainTo s (daEntries I ω L ph it f s).1 (daEntries I ω L ph it f s).2 := by
  intro f
  induction f with
  | zero => intro s; simp [daEntries, ChainTo]
  | succ f ih =>
    intro s
    simp only [daEntries]
    rcases daStep I ω L s with _ | ⟨e, s'⟩
    · simp [ChainTo]
    · exact ⟨rfl, ih s'⟩
theorem phase1_chain (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    ∀ (f t : ℕ) (s : State n m),
      ChainTo s (phase1Loop I ω sel f t s).log (phase1Loop I ω sel f t s).final := by
  intro f
  induction f with
  | zero => intro t s; simp [phase1Loop, ChainTo]
  | succ f ih =>
    intro t s
    simp only [phase1Loop]
    split_ifs with h1 h2
    · simp [ChainTo]
    · exact chain_append (chain_append (ie_spec 1 t _ s).2.1 (daEntries_chain I ω _ 1 t _ _))
        (ih (t + 1) _)
    · simp [ChainTo]
theorem ai_spec (ls : List ℕ) (s : State n m) :
    ChainTo s (allInterviews ls s).1 (allInterviews ls s).2.1 ∧
    (∀ e ∈ (allInterviews ls s).1, GoodEntry e) ∧
    (allInterviews ls s).1.length ≤ ls.length * n ∧
    (allInterviews ls s).2.2 ≤ ls.length ∧
    s.Z ⊆ (allInterviews ls s).2.1.Z ∧
    (∀ ℓ ∈ ls, ∀ (i : Fin n) (j : Fin m), j.val = (i.val + ℓ) % m →
      (i, j) ∈ (allInterviews ls s).2.1.Z) := by
  induction ls generalizing s with
  | nil => simp [allInterviews, ChainTo]
  | cons ℓ ls ih =>
    obtain ⟨a1, a2, a3, a4⟩ := ie_spec 3 0 (allInterviewsPass ℓ s) s
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ih (interviewEntries 3 0 (allInterviewsPass ℓ s) s).2
    have hlen : (allInterviewsPass ℓ s).length ≤ n := by
      unfold allInterviewsPass
      exact (List.length_filterMap_le _ _).trans (by simp)
    simp only [allInterviews]
    refine ⟨chain_append a2 b1, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact (a3 e he).1
      · exact b2 e he
    · simp only [List.length_append, a4, List.length_cons]
      nlinarith
    · simp only [List.length_cons]
      split_ifs <;> omega
    · rw [a1] at b5 ⊢
      exact (Finset.subset_union_left).trans b5
    · intro ℓ' hℓ' i j hij
      simp only [List.mem_cons] at hℓ'
      rcases hℓ' with rfl | hℓ'
      · rw [a1] at b5 ⊢
        apply b5
        show (i, j) ∈ s.Z ∪ _
        by_cases hz : (i, j) ∈ s.Z
        · exact Finset.mem_union_left _ hz
        · apply Finset.mem_union_right
          rw [List.mem_toFinset]
          unfold allInterviewsPass
          rw [List.mem_filterMap]
          refine ⟨i, List.mem_finRange i, ?_⟩
          have hfind : (List.finRange m).find? (fun j' => decide (j'.val = (i.val + ℓ') % m)) =
              some j := by
            rcases hf : (List.finRange m).find? (fun j' => decide (j'.val = (i.val + ℓ') % m))
              with _ | j'
            · rw [List.find?_eq_none] at hf
              exact absurd (by simpa using hij) (hf j (List.mem_finRange j))
            · have := List.find?_some hf
              simp only [decide_eq_true_eq] at this
              rw [hf, show j' = j from Fin.ext (this.trans hij.symm)]
          rw [hfind]
          simp [hz]
      · exact b6 ℓ' hℓ' i j hij
theorem all_pairs_range (i : Fin n) (j : Fin m) :
    ∃ ℓ ∈ List.range m, j.val = (i.val + ℓ) % m := by
  have hm : 0 < m := Fin.pos j
  refine ⟨(j.val + m - i.val % m) % m, by simp [Nat.mod_lt _ hm], ?_⟩
  rw [Nat.add_mod_mod]
  have h1 := Nat.mod_add_div i.val m
  have h2 := Nat.mod_lt i.val hm
  have : i.val + (j.val + m - i.val % m) = j.val + m * (i.val / m + 1) := by
    rw [Nat.mul_add, Nat.mul_one]; omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
theorem ai_all (s : State n m) (p : Fin n × Fin m) :
    p ∈ (allInterviews (List.range m) s).2.1.Z := by
  obtain ⟨ℓ, hℓ, h⟩ := all_pairs_range p.1 p.2
  exact (ai_spec _ s).2.2.2.2.2 ℓ hℓ p.1 p.2 h
noncomputable def tail (I : Instance n m) (p1 : Phase1Result n m) (ω : ValueTable n m) :
    List (Entry n m) × State n m × ℕ × ℕ :=
  if p1.fellBack then
    ((allInterviews (List.range m) p1.final).1 ++
        (daEntries I ω fullLists 3 0 (fuelDA n m)
          ⟨Matching.empty, (allInterviews (List.range m) p1.final).2.1.Z, ∅⟩).1,
      (daEntries I ω fullLists 3 0 (fuelDA n m)
          ⟨Matching.empty, (allInterviews (List.range m) p1.final).2.1.Z, ∅⟩).2,
      0, (allInterviews (List.range m) p1.final).2.2)
  else
    (phase2Entries I ω p1.final, finalState I ω p1.final,
      ((phase2Entries I ω p1.final).filter fun e => decide (e.info.act = Act.interview)).length, 0)
theorem alg2_eq (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    alg2 I ω sel =
      ⟨(phase1Loop I ω sel (n * m + 1) 1 State.empty).log ++
          (tail I (phase1Loop I ω sel (n * m + 1) 1 State.empty) ω).1,
        phase1Loop I ω sel (n * m + 1) 1 State.empty,
        (tail I (phase1Loop I ω sel (n * m + 1) 1 State.empty) ω).2.1,
        (phase1Loop I ω sel (n * m + 1) 1 State.empty).iters.length -
          (if (phase1Loop I ω sel (n * m + 1) 1 State.empty).fellBack then 1 else 0),
        (tail I (phase1Loop I ω sel (n * m + 1) 1 State.empty) ω).2.2.1,
        (tail I (phase1Loop I ω sel (n * m + 1) 1 State.empty) ω).2.2.2⟩ := by
  unfold alg2 tail
  by_cases h : (phase1Loop I ω sel (n * m + 1) 1 State.empty).fellBack = true <;>
    simp [h, List.append_assoc]
theorem good_restart {s s' : State n m} {γ : Type*} {C : ValueTable n m → γ}
    {log : γ → List (Entry n m)} {fin : γ → State n m} (hC : Good s C log fin)
    (hs : s'.Z = s.Z) : Good s' C log fin := by
  refine ⟨fun ω => chainZ_congr (hC.chain ω) hs, hC.good, fun ω ω' k h => ?_⟩
  rw [stAt_Z_restart hs] at h
  exact hC.det ω ω' k h
theorem good_tail (I : Instance n m) (p1 : Phase1Result n m) :
    Good p1.final (fun ω => tail I p1 ω) Prod.fst (fun x => x.2.1) := by
  by_cases hf : p1.fellBack = true
  · set p3 := allInterviews (List.range m) p1.final
    obtain ⟨c1, c2, -⟩ := ai_spec (List.range m) p1.final
    have h1 := good_const p1.final p3 Prod.fst (fun x => x.2.1) c1.toZ c2
    have h2 := good_bind h1 (fun _ ω => daEntries I ω fullLists 3 0 (fuelDA n m)
        ⟨Matching.empty, p3.2.1.Z, ∅⟩) Prod.fst Prod.snd
      (fun ω => good_restart (good_daEntries I fullLists 3 0 (fuelDA n m) _) rfl)
    refine good_congr (good_map h2 (fun q => (q.1.1 ++ q.2.1, q.2.2, 0, q.1.2.2)) Prod.fst
      (fun x => x.2.1) (fun _ => rfl) (fun _ => rfl)) (fun ω => ?_)
    simp [tail, hf, p3]
  · have h1 := good_phase2 I p1.final
    refine good_congr (good_map h1 (fun q => (q.1, q.2,
        (q.1.filter fun e => decide (e.info.act = Act.interview)).length, 0)) Prod.fst
      (fun x => x.2.1) (fun _ => rfl) (fun _ => rfl)) (fun ω => ?_)
    simp [tail, hf]
theorem good_alg2 (I : Instance n m) (sel : Selector n m) :
    Good State.empty (fun ω => alg2 I ω sel) Alg2Run.log Alg2Run.final := by
  have h := good_bind (good_phase1 I sel (n * m + 1) 1 State.empty) (fun p1 ω => tail I p1 ω)
    Prod.fst (fun x => x.2.1) (fun ω => good_tail I _)
  refine good_congr (good_map h (fun q => (⟨q.1.log ++ q.2.1, q.1, q.2.2.1,
      q.1.iters.length - (if q.1.fellBack then 1 else 0), q.2.2.2.1, q.2.2.2.2⟩ : Alg2Run n m))
    Alg2Run.log Alg2Run.final (fun _ => rfl) (fun _ => rfl)) (fun ω => ?_)
  rw [alg2_eq]
theorem trace_eq (r : Alg2Run n m) (t : ℕ) : r.trace t = stAt State.empty r.log r.final t := rfl
theorem trace_zero (r : Alg2Run n m) : r.trace 0 = State.empty := by simp [Alg2Run.trace]
theorem dmeas_congr {Ω α : Type*} [MeasurableSpace Ω] {f g : Ω → α} (hg : DMeas g)
    (h : ∀ ω, f ω = g ω) : DMeas f := by
  have : f = g := funext h
  subst this; exact hg
theorem dmeas_filter {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] (P : α → Ω → Prop)
    [∀ ω, DecidablePred (fun a => P a ω)] (hP : ∀ a, MeasurableSet {ω | P a ω}) :
    DMeas (fun ω => Finset.univ.filter (fun a => P a ω)) := by
  intro E
  have : {ω | Finset.univ.filter (fun a => P a ω) = E} = ⋂ a, {ω | P a ω ↔ a ∈ E} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [this]
  refine MeasurableSet.iInter (fun a => ?_)
  by_cases ha : a ∈ E
  · simpa [ha] using hP a
  · convert (hP a).compl using 1
    ext ω; simp [ha]
theorem ms_const_and {Ω : Type*} [MeasurableSpace Ω] (c : Prop) {S : Ω → Prop}
    (h : MeasurableSet {ω | S ω}) : MeasurableSet {ω | c ∧ S ω} := by
  by_cases hc : c <;> simp [hc, h]
theorem ms_topPos (I : Instance n m) (s : State n m) (i : Fin n) (j : Fin m) :
    MeasurableSet {ω : ValueTable n m | j ∈ topPositions I ω s i} := by
  simp only [topPositions, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ms_const_and _ ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun j' => ?_)
  by_cases hc : (i, j') ∉ s.rej
  · simpa [hc] using measurableSet_le (measurable_vZ I s.Z i j') (measurable_vZ I s.Z i j)
  · simp [hc]
theorem dmeas_interviewGraph (I : Instance n m) (s : State n m) (A : Finset (Fin n)) :
    DMeas (fun ω : ValueTable n m => interviewGraph I ω s A) := by
  unfold interviewGraph
  refine dmeas_filter _ (fun p => ?_)
  refine ms_const_and _ (ms_const_and _ ?_)
  have h := (ms_topPos I s p.1 p.2).inter (MeasurableSet.const (p ∉ s.Z))
  simpa [Set.ofPred_and] using h
theorem dmeas_daEntries (I : Instance n m) (L : PrefLists n m) (ph it : ℕ) :
    ∀ (f : ℕ) (s : State n m), DMeas (fun ω => daEntries I ω L ph it f s) := by
  intro f
  induction f with
  | zero => intro s; exact dmeas_congr (DMeas.const ([], s)) (fun _ => rfl)
  | succ f ih =>
    intro s
    refine dmeas_congr (DMeas.bind (dmeas_daStep I L s)
      (g := fun o ω => match o with
        | none => (([] : List (Entry n m)), s)
        | some (e, s') =>
          (⟨e, s, s', ph, it⟩ :: (daEntries I ω L ph it f s').1, (daEntries I ω L ph it f s').2))
      (fun o => ?_)) (fun ω => rfl)
    rcases o with _ | ⟨e, s'⟩
    · exact DMeas.const _
    · exact DMeas.comp (ih s') (fun r => (⟨e, s, s', ph, it⟩ :: r.1, r.2))
theorem dmeas_phase1 (I : Instance n m) (sel : Selector n m) :
    ∀ (f t : ℕ) (s : State n m), DMeas (fun ω => phase1Loop I ω sel f t s) := by
  intro f
  induction f with
  | zero => intro t s; exact dmeas_congr (DMeas.const ⟨[], [], s, false⟩) (fun _ => rfl)
  | succ f ih =>
    intro t s
    by_cases hA : (pendingApplicants s).card = 0
    · refine dmeas_congr (DMeas.const ⟨[], [], s, false⟩) (fun ω => ?_)
      simp [phase1Loop, hA]
    let D : Finset (Fin n × Fin m) → ValueTable n m → Phase1Result n m := fun E ω =>
      if (sel s E).card = (pendingApplicants s).card then
        ⟨(interviewEntries 1 t (matchingList (sel s E)) s).1 ++
          ((daEntries I ω (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).1 ++
            (phase1Loop I ω sel f (t + 1) (daEntries I ω
              (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).2).log),
          ⟨s, pendingApplicants s, sel s E⟩ :: (phase1Loop I ω sel f (t + 1) (daEntries I ω
              (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).2).iters,
          (phase1Loop I ω sel f (t + 1) (daEntries I ω
              (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).2).final,
          (phase1Loop I ω sel f (t + 1) (daEntries I ω
              (truncatedLists I ω (interviewEntries 1 t (matchingList (sel s E)) s).2.Z)
              1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s E)) s).2).2).fellBack⟩
      else ⟨[], [⟨s, pendingApplicants s, sel s E⟩], s, true⟩
    have hD : ∀ E, DMeas (D E) := by
      intro E
      by_cases hM : (sel s E).card = (pendingApplicants s).card
      · set r1 := interviewEntries 1 t (matchingList (sel s E)) s
        have h2 : DMeas (fun ω => daEntries I ω (truncatedLists I ω r1.2.Z) 1 t (fuelDA n m) r1.2) :=
          DMeas.bind (dmeas_truncatedLists I r1.2.Z)
            (g := fun L ω => daEntries I ω L 1 t (fuelDA n m) r1.2)
            (fun L => dmeas_daEntries I L 1 t _ _)
        have h3 : DMeas (fun ω => ((daEntries I ω (truncatedLists I ω r1.2.Z) 1 t (fuelDA n m) r1.2),
            phase1Loop I ω sel f (t + 1)
              (daEntries I ω (truncatedLists I ω r1.2.Z) 1 t (fuelDA n m) r1.2).2)) :=
          DMeas.bind h2 (g := fun x ω => (x, phase1Loop I ω sel f (t + 1) x.2))
            (fun x => DMeas.comp (ih (t + 1) x.2) (fun y => (x, y)))
        refine dmeas_congr (DMeas.comp h3 (fun q => (⟨r1.1 ++ (q.1.1 ++ q.2.log),
          ⟨s, pendingApplicants s, sel s E⟩ :: q.2.iters, q.2.final, q.2.fellBack⟩ :
            Phase1Result n m))) (fun ω => ?_)
        simp only [D, hM, if_true]
        try rfl
      · refine dmeas_congr (DMeas.const (⟨[], [⟨s, pendingApplicants s, sel s E⟩], s, true⟩ :
          Phase1Result n m)) (fun ω => ?_)
        simp only [D, hM, if_false]
    refine dmeas_congr (DMeas.bind (dmeas_interviewGraph I s (pendingApplicants s)) hD)
      (fun ω => ?_)
    simp only [phase1Loop, hA, D, if_false, List.append_assoc]
theorem dmeas_find {Ω α : Type*} [MeasurableSpace Ω] (L : List α) (p : α → Ω → Bool)
    (hp : ∀ a, DMeas (p a)) : DMeas (fun ω => L.find? (fun a => p a ω)) := by
  induction L with
  | nil => exact dmeas_congr (DMeas.const none) (fun _ => rfl)
  | cons a L ih =>
    refine dmeas_congr (DMeas.bind (hp a) (g := fun b ω => if b then some a else
      L.find? (fun a => p a ω)) (fun b => ?_)) (fun ω => ?_)
    · cases b
      · exact dmeas_congr ih (fun _ => rfl)
      · exact DMeas.const _
    · simp only [List.find?_cons]
      cases p a ω <;> rfl
theorem dmeas_filterMap {Ω α β : Type*} [MeasurableSpace Ω] [Countable β] (L : List α)
    (f : α → Ω → Option β) (hf : ∀ a, DMeas (f a)) :
    DMeas (fun ω => L.filterMap (fun a => f a ω)) := by
  induction L with
  | nil => exact dmeas_congr (DMeas.const []) (fun _ => rfl)
  | cons a L ih =>
    refine dmeas_congr (DMeas.bind (hf a) (g := fun o ω => match o with
      | none => L.filterMap (fun a => f a ω)
      | some b => b :: L.filterMap (fun a => f a ω)) (fun o => ?_)) (fun ω => ?_)
    · cases o
      · exact ih
      · exact DMeas.comp ih _
    · simp only [List.filterMap_cons]
      cases f a ω <;> rfl
theorem dmeas_stateAt (I : Instance n m) (s : State n m) (t : ℕ) :
    DMeas (fun ω : ValueTable n m => stateAt I ω s t) :=
  DMeas.of_measurable (measurable_stateAt I s t)
theorem dmeas_numIters (I : Instance n m) (s : State n m) :
    DMeas (fun ω : ValueTable n m => numIters I ω s) := by
  have h := dmeas_find (List.range (fuel1 n m + 1))
    (fun t ω => (step I ω (stateAt I ω s t)).isNone)
    (fun t => DMeas.bind (dmeas_stateAt I s t) (g := fun a ω => (step I ω a).isNone)
      (fun a => DMeas.comp (dmeas_step I a) _))
  exact dmeas_congr (DMeas.comp h (fun o => o.getD (fuel1 n m + 1))) (fun ω => rfl)
theorem dmeas_phase2 (I : Instance n m) (s : State n m) :
    DMeas (fun ω : ValueTable n m => phase2Entries I ω s) := by
  refine dmeas_congr (DMeas.bind (dmeas_numIters I s)
    (g := fun N ω => (List.range N).filterMap (fun t => p2e I ω s t)) (fun N => ?_)) (fun ω => rfl)
  refine dmeas_filterMap _ _ (fun t => ?_)
  exact DMeas.bind (dmeas_stateAt I s t)
    (g := fun a ω => (step I ω a).map fun r => (⟨r.1, a, r.2, 2, 0⟩ : Entry n m))
    (fun a => DMeas.comp (dmeas_step I a) _)
theorem dmeas_tail (I : Instance n m) (p1 : Phase1Result n m) :
    DMeas (fun ω => tail I p1 ω) := by
  by_cases hf : p1.fellBack = true
  · refine dmeas_congr (DMeas.comp (dmeas_daEntries I fullLists 3 0 (fuelDA n m)
      ⟨Matching.empty, (allInterviews (List.range m) p1.final).2.1.Z, ∅⟩)
      (fun d => ((allInterviews (List.range m) p1.final).1 ++ d.1, d.2, 0,
        (allInterviews (List.range m) p1.final).2.2))) (fun ω => ?_)
    simp [tail, hf]
  · have h := DMeas.prodMk (dmeas_phase2 I p1.final)
      (DMeas.of_measurable (measurable_finalState I p1.final))
    refine dmeas_congr (DMeas.comp h (fun q => (q.1, q.2,
      (q.1.filter fun e => decide (e.info.act = Act.interview)).length, 0))) (fun ω => ?_)
    simp [tail, hf]
theorem measurable_alg2' (I : Instance n m) (sel : Selector n m) :
    Measurable (fun ω : ValueTable n m => alg2 I ω sel) := by
  have h := DMeas.bind (dmeas_phase1 I sel (n * m + 1) 1 State.empty)
    (g := fun p1 ω => (⟨p1.log ++ (tail I p1 ω).1, p1, (tail I p1 ω).2.1,
      p1.iters.length - (if p1.fellBack then 1 else 0), (tail I p1 ω).2.2.1,
      (tail I p1 ω).2.2.2⟩ : Alg2Run n m))
    (fun p1 => DMeas.comp (dmeas_tail I p1) (fun x => (⟨p1.log ++ x.1, p1, x.2.1,
      p1.iters.length - (if p1.fellBack then 1 else 0), x.2.2.1, x.2.2.2⟩ : Alg2Run n m)))
  exact DMeas.measurable (dmeas_congr h (fun ω => alg2_eq I ω sel))
theorem good_pred {s : State n m} {γ : Type*} {C : ValueTable n m → γ}
    {log : γ → List (Entry n m)} {fin : γ → State n m} (hC : Good s C log fin)
    {ω ω' : ValueTable n m} (t : ℕ) (h : AgreeOn (stAt s (log (C ω)) (fin (C ω)) t).Z ω ω') :
    stAt s (log (C ω')) (fin (C ω')) (t + 1) = stAt s (log (C ω)) (fin (C ω)) (t + 1) := by
  obtain ⟨h1, h2⟩ := hC.det ω ω' t h
  by_cases ht : t < (log (C ω)).length
  · have e1 : (log (C ω'))[t]? = (log (C ω))[t]? := by
      have := congrArg (fun l => l[t]?) h1
      simpa [List.getElem?_take] using this
    obtain ⟨e, he⟩ : ∃ e, (log (C ω))[t]? = some e :=
      Option.ne_none_iff_exists'.1 (by simp; omega)
    simp only [stAt, Nat.add_sub_cancel, e1, he]
  · rw [h2 (by omega)]
theorem chainZ_get {s f : State n m} {l : List (Entry n m)} (h : ChainZ s l f) {t : ℕ}
    {e : Entry n m} (he : l[t]? = some e) : e.before.Z = (stAt s l f t).Z := by
  induction l generalizing s t with
  | nil => simp at he
  | cons e' l ih =>
    cases t with
    | zero => simp at he; subst he; simpa [stAt_zero] using h.1
    | succ t => rw [stAt_cons_succ]; exact ih h.2 (by simpa using he)
theorem good_grow {s : State n m} {γ : Type*} {C : ValueTable n m → γ}
    {log : γ → List (Entry n m)} {fin : γ → State n m} (hC : Good s C log fin)
    (ω : ValueTable n m) (t : ℕ) :
    (stAt s (log (C ω)) (fin (C ω)) (t + 1)).Z = (stAt s (log (C ω)) (fin (C ω)) t).Z ∨
      ∃ p, p ∉ (stAt s (log (C ω)) (fin (C ω)) t).Z ∧
        (stAt s (log (C ω)) (fin (C ω)) (t + 1)).Z =
          insert p (stAt s (log (C ω)) (fin (C ω)) t).Z := by
  rcases he : (log (C ω))[t]? with _ | e
  · have hlen : (log (C ω)).length ≤ t := by simpa using he
    left
    rw [stAt_ge (hC.chain ω) hlen]
    simp [stAt, he]
  · have hb := chainZ_get (hC.chain ω) he
    have ha : stAt s (log (C ω)) (fin (C ω)) (t + 1) = e.after := by simp [stAt, he]
    have hg := hC.good ω e (List.mem_of_getElem? he)
    rw [ha, ← hb]
    rcases hg with hg | ⟨p, hg⟩
    · exact Or.inl hg
    · by_cases hp : p ∈ e.before.Z
      · left; rw [hg, Finset.insert_eq_of_mem hp]
      · exact Or.inr ⟨p, hp, hg⟩
theorem chain_end {s f : State n m} {l : List (Entry n m)} (h : ChainTo s l f) :
    (l = [] → f = s) ∧ ∀ e, l.getLast? = some e → e.after = f := by
  induction l generalizing s with
  | nil => simp only [ChainTo] at h; simp [h]
  | cons e l ih =>
    refine ⟨fun h' => by simp at h', fun e' he' => ?_⟩
    obtain ⟨-, ih2⟩ := ih h.2
    cases l with
    | nil => simp only [ChainTo] at h; simp at he'; rw [← he', h.2]
    | cons e2 l2 =>
      rw [List.getLast?_cons_cons] at he'
      exact ih2 e' he'
theorem state_eq_noPairs (hno : ∀ (_ : Fin n) (_ : Fin m), False) {s s' : State n m}
    (h : s.Z = s'.Z) : s = s' := by
  cases s with
  | mk μ Z rej =>
    cases s' with
    | mk μ' Z' rej' =>
      simp only at h
      subst h
      have hμ : μ = μ' := by
        funext i
        rcases h1 : μ i with _ | j
        · rcases h2 : μ' i with _ | j'
          · rfl
          · exact (hno i j').elim
        · exact (hno i j).elim
      have hr : rej = rej' := by
        ext p; exact (hno p.1 p.2).elim
      rw [hμ, hr]
theorem daEntries_nil_noPairs (I : Instance n m) (ω : ValueTable n m) (s : State n m)
    (hs : s.μ = Matching.empty ∧ s.rej = ∅)
    (h : (daEntries I ω fullLists 3 0 (fuelDA n m) s).1 = []) :
    ∀ (_ : Fin n) (_ : Fin m), False := by
  intro i j
  have hm : fuelDA n m = (n * m + m - 1) + 1 := by
    have := Fin.pos j; unfold fuelDA; omega
  rw [hm] at h
  simp only [daEntries] at h
  rcases hd : daStep I ω fullLists s with _ | ⟨e, s'⟩
  · have := (daStep_eq_none_iff I ω fullLists s).1 hd i (by rw [hs.1]; rfl) j (Finset.mem_univ _)
    rw [hs.2] at this; simp at this
  · rw [hd] at h; simp at h
theorem alg2_end (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    ((alg2 I ω sel).log = [] → (alg2 I ω sel).final = State.empty) ∧
      ∀ e, (alg2 I ω sel).log.getLast? = some e → e.after = (alg2 I ω sel).final := by
  rw [alg2_eq]
  simp only
  set p1 := phase1Loop I ω sel (n * m + 1) 1 State.empty
  have hc1 := phase1_chain I ω sel (n * m + 1) 1 State.empty
  by_cases hf : p1.fellBack = true
  · simp only [tail, hf, if_true]
    set p3 := allInterviews (List.range m) p1.final
    set st : State n m := ⟨Matching.empty, p3.2.1.Z, ∅⟩
    have hc3 := (ai_spec (List.range m) p1.final).1
    have hcd := daEntries_chain I ω fullLists 3 0 (fuelDA n m) st
    by_cases hd : (daEntries I ω fullLists 3 0 (fuelDA n m) st).1 = []
    · have hno := daEntries_nil_noPairs I ω st ⟨rfl, rfl⟩ hd
      have hst : (daEntries I ω fullLists 3 0 (fuelDA n m) st).2 = p3.2.1 := by
        rw [(chain_end hcd).1 hd]; exact state_eq_noPairs hno rfl
      rw [hd, hst, List.append_nil]
      exact chain_end (chain_append hc1 hc3)
    · refine ⟨fun h => by simp [hd] at h, fun e he => ?_⟩
      rw [List.getLast?_append_of_ne_nil _ (by simp [hd]), List.getLast?_append_of_ne_nil _ hd] at he
      exact (chain_end hcd).2 e he
  · simp only [tail, hf]
    have h2 : ChainTo p1.final (phase2Entries I ω p1.final) (finalState I ω p1.final) := by
      obtain ⟨-, -, h3⟩ := numIters_any I ω p1.final
      rw [phase2Entries_eq, finalState_eq]
      exact (p2_list I ω p1.final _ h3).1
    exact chain_end (chain_append hc1 h2)
theorem p2_stAt (I : Instance n m) (ω : ValueTable n m) (s : State n m) (t : ℕ) :
    stAt s (phase2Entries I ω s) (finalState I ω s) t = stateAt I ω s t := by
  obtain ⟨-, hN2, hN3⟩ := numIters_any I ω s
  rcases le_total t (numIters I ω s) with ht | ht
  · obtain ⟨rest, hrest⟩ := p2_split I ω s ht
    obtain ⟨b1, -, b3, -⟩ := p2_list I ω s t (fun t' ht' => hN3 t' (by omega))
    rw [phase2Entries_eq, hrest, stAt_append_le (s1 := stateAt I ω s t) (by omega),
      stAt_ge_exact b1 (by omega)]
  · obtain ⟨b1, -, b3, -⟩ := p2_list I ω s _ hN3
    rw [phase2Entries_eq, finalState_eq, stAt_ge_exact b1 (by omega),
      stateAt_numIters I ω s t ht]
theorem mem_matchingList {M : Finset (Fin n × Fin m)} {p : Fin n × Fin m}
    (h : p ∈ matchingList M) : p ∈ M := by
  unfold matchingList at h
  rw [List.mem_filterMap] at h
  obtain ⟨i, -, hi⟩ := h
  rcases hf : (List.finRange m).find? (fun j => decide ((i, j) ∈ M)) with _ | j
  · rw [hf] at hi; simp at hi
  · rw [hf] at hi
    simp only [Option.map_some, Option.some.injEq] at hi
    subst hi
    simpa using List.find?_some hf
theorem exists_mem_matchingList {M : Finset (Fin n × Fin m)} {i : Fin n} {j : Fin m}
    (h : (i, j) ∈ M) : ∃ j', (i, j') ∈ matchingList M := by
  rcases hf : (List.finRange m).find? (fun j => decide ((i, j) ∈ M)) with _ | j'
  · rw [List.find?_eq_none] at hf
    exact absurd (by simpa using h) (hf j (List.mem_finRange j))
  · exact ⟨j', List.mem_filterMap.2 ⟨i, List.mem_finRange i, by simp [hf]⟩⟩
theorem matchingList_length (M : Finset (Fin n × Fin m)) : (matchingList M).length ≤ n := by
  unfold matchingList
  exact (List.length_filterMap_le _ _).trans (by simp)
theorem inv_interviews (I : Instance n m) (ω : ValueTable n m) (ph it : ℕ) :
    ∀ (ps : List (Fin n × Fin m)) (s : State n m), Inv I ω s →
      (∀ p ∈ ps, s.μ p.1 = none ∧ p ∉ s.rej) → Inv I ω (interviewEntries ph it ps s).2 := by
  intro ps
  induction ps with
  | nil => intro s hs _; simpa [interviewEntries] using hs
  | cons p ps ih =>
    intro s hs hp
    simp only [interviewEntries]
    have h0 := hp p (by simp)
    have hs' : Inv I ω { s with Z := insert (p.1, p.2) s.Z } := inv_insert I ω hs p.1 p.2 h0.1 h0.2
    exact ih _ hs' (fun q hq => hp q (by simp [hq]))
theorem inv_daEntries (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (ph it : ℕ) :
    ∀ (f : ℕ) (s : State n m), Inv I ω s → ListsOK I ω s.Z L →
      Inv I ω (daEntries I ω L ph it f s).2 := by
  intro f
  induction f with
  | zero => intro s hs _; simpa [daEntries] using hs
  | succ f ih =>
    intro s hs hL
    simp only [daEntries]
    rcases hd : daStep I ω L s with _ | ⟨e, s'⟩
    · simpa using hs
    · obtain ⟨h1, h2⟩ := daStep_inv I ω L hs hL hd
      exact ih s' h1 (by rw [h2]; exact hL)
theorem inv_phase1 (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m)
    (hsel : IsMaxMatchingSelector sel) :
    ∀ (f t : ℕ) (s : State n m), Inv I ω s → Inv I ω (phase1Loop I ω sel f t s).final := by
  intro f
  induction f with
  | zero => intro t s hs; simpa [phase1Loop] using hs
  | succ f ih =>
    intro t s hs
    simp only [phase1Loop]
    split_ifs with h1 h2
    · exact hs
    · apply ih
      have hsub := (hsel s (interviewGraph I ω s (pendingApplicants s))).1.1
      have hr1 := inv_interviews I ω 1 t _ s hs (fun p hp => by
        have hE := hsub (mem_matchingList hp)
        simp only [interviewGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hE
        obtain ⟨hA, -, hT, -⟩ := hE
        simp only [pendingApplicants, Finset.mem_filter] at hA
        simp only [topPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hT
        exact ⟨hA.2.1, hT.1⟩)
      exact inv_daEntries I ω _ 1 t _ _ hr1 (truncated_ok I ω _)
    · exact hs
theorem card_Z_le (Z : InterviewSet n m) : Z.card ≤ n * m := by
  simpa using Finset.card_le_univ Z
theorem phase1_term (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m)
    (hsel : IsMaxMatchingSelector sel) :
    ∀ (f t : ℕ) (s : State n m), n * m < s.Z.card + f →
      (phase1Loop I ω sel f t s).fellBack = true ∨
        pendingApplicants (phase1Loop I ω sel f t s).final = ∅ := by
  intro f
  induction f with
  | zero => intro t s h; have := card_Z_le s.Z; omega
  | succ f ih =>
    intro t s h
    simp only [phase1Loop]
    split_ifs with h1 h2
    · right; exact Finset.card_eq_zero.1 h1
    · apply ih
      set E := interviewGraph I ω s (pendingApplicants s)
      have hsub := (hsel s E).1.1
      obtain ⟨p, hpM⟩ : (sel s E).Nonempty := by
        rw [← Finset.card_pos, h2]; exact Nat.pos_of_ne_zero h1
      obtain ⟨j', hj'⟩ := exists_mem_matchingList (show (p.1, p.2) ∈ sel s E from hpM)
      have hnZ : (p.1, j') ∉ s.Z := by
        have hE := hsub (mem_matchingList hj')
        simp only [E, interviewGraph, Finset.mem_filter, Finset.mem_univ, true_and] at hE
        exact hE.2.2.2
      obtain ⟨a1, -, -, -⟩ := ie_spec 1 t (matchingList (sel s E)) s
      obtain ⟨d1, -, -, -, -⟩ := daEntries_spec I ω (truncatedLists I ω
        (interviewEntries 1 t (matchingList (sel s E)) s).2.Z) 1 t (fuelDA n m)
        (interviewEntries 1 t (matchingList (sel s E)) s).2
      rw [d1, a1]
      have hlt : s.Z.card < (s.Z ∪ (matchingList (sel s E)).toFinset).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.subset_union_left, fun hc => hnZ (hc ?_)⟩
        exact Finset.mem_union_right _ (List.mem_toFinset.2 hj')
      simp only
      omega
    · left; rfl
theorem inv_start (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) :
    Inv I ω (⟨Matching.empty, Z, ∅⟩ : State n m) := by
  constructor <;> simp [IsMatching, Matching.empty]
theorem p2_count {s f : State n m} {l : List (Entry n m)} (h : ChainTo s l f)
    (hl : ∀ e ∈ l, P2Entry e) :
    (l.filter fun e => decide (e.info.act = Act.interview)).length + s.Z.card = f.Z.card := by
  induction l generalizing s with
  | nil => simp only [ChainTo] at h; subst h; simp
  | cons e l ih =>
    have h1 := ih h.2 (fun e' he' => hl e' (by simp [he']))
    obtain ⟨-, -, hc⟩ := hl e (by simp)
    rw [← h.1]
    rcases hc with ⟨ha, p, hp, hZ⟩ | ⟨ha, hZ⟩
    · rw [List.filter_cons_of_pos (by simp [ha]), List.length_cons, ← h1, hZ,
        Finset.card_insert_of_notMem hp]
      omega
    · rw [List.filter_cons_of_neg (by simp [ha]), ← h1, hZ]
theorem phase1_iters_le (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    ∀ (f t : ℕ) (s : State n m), (phase1Loop I ω sel f t s).iters.length ≤ f ∧
      (phase1Loop I ω sel f t s).log.length ≤ f * (n + fuelDA n m) := by
  intro f
  induction f with
  | zero => intro t s; simp [phase1Loop]
  | succ f ih =>
    intro t s
    simp only [phase1Loop]
    split_ifs with h1 h2
    · simp
    · obtain ⟨i1, i2⟩ := ih (t + 1) (daEntries I ω (truncatedLists I ω
        (interviewEntries 1 t (matchingList (sel s (interviewGraph I ω s (pendingApplicants s))))
          s).2.Z) 1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s
            (interviewGraph I ω s (pendingApplicants s)))) s).2).2
      have a4 := (ie_spec 1 t (matchingList (sel s (interviewGraph I ω s (pendingApplicants s))))
        s).2.2.2
      have a5 := matchingList_length (sel s (interviewGraph I ω s (pendingApplicants s)))
      have d3 := (daEntries_spec I ω (truncatedLists I ω
        (interviewEntries 1 t (matchingList (sel s (interviewGraph I ω s (pendingApplicants s))))
          s).2.Z) 1 t (fuelDA n m) (interviewEntries 1 t (matchingList (sel s
            (interviewGraph I ω s (pendingApplicants s)))) s).2).2.2.1
      simp only [List.length_append, List.length_cons]
      constructor
      · omega
      · rw [Nat.succ_mul]; omega
    · simp
theorem phase1_m0 (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) (hm : m = 0)
    (t : ℕ) (s : State n m) (f : ℕ) : (phase1Loop I ω sel f t s).iters = [] := by
  cases f with
  | zero => simp [phase1Loop]
  | succ f =>
    have hA : pendingApplicants s = ∅ := by
      ext i
      simp only [pendingApplicants, alg2Parallel, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      intro h; subst hm; simp at h
    simp [phase1Loop, hA]
theorem chainTo_get {s f : State n m} {l : List (Entry n m)} (h : ChainTo s l f) {t : ℕ}
    {e : Entry n m} (he : l[t]? = some e) : e.before = stAt s l f t := by
  induction l generalizing s t with
  | nil => simp at he
  | cons e' l ih =>
    cases t with
    | zero => simp at he; subst he; simpa [stAt_zero] using h.1
    | succ t => rw [stAt_cons_succ]; exact ih h.2 (by simpa using he)
theorem trace_succ_of_get (r : Alg2Run n m) {t : ℕ} {e : Entry n m} (h : r.log[t]? = some e) :
    r.trace (t + 1) = e.after := by
  simp [Alg2Run.trace, h]
theorem alg2_trace_log_Z (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) (t : ℕ)
    (e : Entry n m) (h : (alg2 I ω sel).log[t]? = some e) :
    e.before.Z = ((alg2 I ω sel).trace t).Z ∧ e.after = (alg2 I ω sel).trace (t + 1) :=
  ⟨by rw [trace_eq]; exact chainZ_get ((good_alg2 I sel).chain ω) h,
    (trace_succ_of_get _ h).symm⟩
theorem alg2_trace_log_phase1 (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m)
    (t : ℕ) (ht : t < (alg2 I ω sel).phase1.log.length) (e : Entry n m)
    (h : (alg2 I ω sel).log[t]? = some e) :
    e.before = (alg2 I ω sel).trace t ∧ e.after = (alg2 I ω sel).trace (t + 1) := by
  refine ⟨?_, (trace_succ_of_get _ h).symm⟩
  have hp1 : (alg2 I ω sel).phase1 = phase1Loop I ω sel (n * m + 1) 1 State.empty := by
    rw [alg2_eq]
  obtain ⟨rest, hrest⟩ : ∃ rest, (alg2 I ω sel).log = (alg2 I ω sel).phase1.log ++ rest := by
    rw [hp1, alg2_eq]; exact ⟨_, rfl⟩
  have hc1 : ChainTo State.empty (alg2 I ω sel).phase1.log (alg2 I ω sel).phase1.final := by
    rw [hp1]; exact phase1_chain I ω sel _ 1 _
  rw [hrest, List.getElem?_append_left ht] at h
  rw [trace_eq, hrest, stAt_append_le (s1 := (alg2 I ω sel).phase1.final) ht.le]
  exact chainTo_get hc1 h
theorem alg2_trace_log_noFallback (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m)
    (hf : (alg2 I ω sel).phase1.fellBack = false) (t : ℕ) (e : Entry n m)
    (h : (alg2 I ω sel).log[t]? = some e) :
    e.before = (alg2 I ω sel).trace t ∧ e.after = (alg2 I ω sel).trace (t + 1) := by
  refine ⟨?_, (trace_succ_of_get _ h).symm⟩
  have hp1 : (alg2 I ω sel).phase1 = phase1Loop I ω sel (n * m + 1) 1 State.empty := by
    rw [alg2_eq]
  have hlog : (alg2 I ω sel).log = (alg2 I ω sel).phase1.log ++
      phase2Entries I ω (alg2 I ω sel).phase1.final := by
    rw [hp1] at hf ⊢; rw [alg2_eq]; simp [tail, hf]
  have hfin : (alg2 I ω sel).final = finalState I ω (alg2 I ω sel).phase1.final := by
    rw [hp1] at hf ⊢; rw [alg2_eq]; simp [tail, hf]
  have hc1 : ChainTo State.empty (alg2 I ω sel).phase1.log (alg2 I ω sel).phase1.final := by
    rw [hp1]; exact phase1_chain I ω sel _ 1 _
  have hc2 : ChainTo (alg2 I ω sel).phase1.final (phase2Entries I ω (alg2 I ω sel).phase1.final)
      (finalState I ω (alg2 I ω sel).phase1.final) := by
    obtain ⟨-, -, h3⟩ := numIters_any I ω (alg2 I ω sel).phase1.final
    rw [phase2Entries_eq, finalState_eq]
    exact (p2_list I ω _ _ h3).1
  rw [trace_eq, hlog, hfin]
  rw [hlog] at h
  exact chainTo_get (chain_append hc1 hc2) h
end Alg2B
theorem lemma12 (I : Instance n m) (hnm : n ≤ m) (sel : Selector n m)
    (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) :
    Alg2Run.Terminated I ω (alg2 I ω sel) ∧
      IsInterimStable I ω (alg2 I ω sel).final.Z (alg2 I ω sel).final.μ := by
  have hp1 : (alg2 I ω sel).phase1 = phase1Loop I ω sel (n * m + 1) 1 State.empty := by
    rw [Alg2B.alg2_eq]
  have hfin : (alg2 I ω sel).final = (Alg2B.tail I (alg2 I ω sel).phase1 ω).2.1 := by
    rw [hp1, Alg2B.alg2_eq]
  have hInv : Inv I ω (alg2 I ω sel).phase1.final := by
    rw [hp1]; exact Alg2B.inv_phase1 I ω sel hsel _ _ _ (inv_empty I ω)
  set p1 := (alg2 I ω sel).phase1
  have hda : p1.fellBack = true → (alg2 I ω sel).final =
      daRun I ω fullLists ⟨Matching.empty, (allInterviews (List.range m) p1.final).2.1.Z, ∅⟩ ∧
      ListsOK I ω (allInterviews (List.range m) p1.final).2.1.Z fullLists := by
    intro hf
    rw [hfin]
    simp only [Alg2B.tail, hf, if_true]
    refine ⟨(Alg2B.daEntries_spec I ω fullLists 3 0 _ _).2.2.2.2, ?_⟩
    exact full_ok I ω _ (fun q => Alg2B.ai_all p1.final q)
  have hnf : p1.fellBack = false → (alg2 I ω sel).final = finalState I ω p1.final := by
    intro hf
    rw [hfin]
    simp [Alg2B.tail, hf]
  refine ⟨⟨?_, fun _ => Alg2B.term_any I ω _, fun hf => ?_⟩, ?_⟩
  · rw [show (alg2 I ω sel).phase1 = phase1Loop I ω sel (n * m + 1) 1 State.empty by
      rw [Alg2B.alg2_eq]]
    exact Alg2B.phase1_term I ω sel hsel _ _ _ (by simp [State.empty])
  · obtain ⟨h1, h2⟩ := hda hf
    rw [h1]
    exact (daRun_spec I ω fullLists (Alg2B.inv_start I ω _) h2).2.2
  · cases hf : p1.fellBack
    · rw [hnf hf]; exact (final_stable I ω hInv).2
    · obtain ⟨h1, h2⟩ := hda hf
      have hs := daRun_spec I ω fullLists (Alg2B.inv_start I ω _) h2
      rw [h1]
      exact stable_of_daStep_none_full I ω hs.1 hs.2.2
def alg2Bound (n m : ℕ) : ℕ := (n * m + 2) * (n * m + n + m + 2) + 2 * n * m + 2 * m + 4
theorem alg2_log_length (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) :
    (alg2 I ω sel).log.length ≤ alg2Bound n m := by
  have h1 := (Alg2B.phase1_iters_le I ω sel (n * m + 1) 1 State.empty).2
  rw [Alg2B.alg2_eq]
  simp only [List.length_append]
  have ht : (Alg2B.tail I (phase1Loop I ω sel (n * m + 1) 1 State.empty) ω).1.length ≤
      2 * n * m + m := by
    unfold Alg2B.tail
    split_ifs with hf
    · have a := (Alg2B.ai_spec (List.range m)
        (phase1Loop I ω sel (n * m + 1) 1 State.empty).final).2.2.1
      have d := (Alg2B.daEntries_spec I ω fullLists 3 0 (fuelDA n m) ⟨Matching.empty,
        (allInterviews (List.range m) (phase1Loop I ω sel (n * m + 1) 1 State.empty).final).2.1.Z,
        ∅⟩).2.2.1
      simp only [List.length_range] at a
      simp only [List.length_append]
      unfold fuelDA at d ⊢
      nlinarith
    · obtain ⟨n1, -, h3⟩ := Alg2B.numIters_any I ω
        (phase1Loop I ω sel (n * m + 1) 1 State.empty).final
      have := (Alg2B.p2_list I ω _ _ h3).2.2.1
      rw [← Alg2B.phase2Entries_eq] at this
      simp only
      unfold fuel1 at n1
      omega
  unfold alg2Bound
  unfold fuelDA at h1
  nlinarith
theorem alg2_trace_log (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) (t : ℕ)
    (ht : t < (alg2 I ω sel).phase1.log.length)
    (e : Entry n m) (h : (alg2 I ω sel).log[t]? = some e) :
    e.before = (alg2 I ω sel).trace t ∧ e.after = (alg2 I ω sel).trace (t + 1) :=
  Alg2B.alg2_trace_log_phase1 I sel ω t ht e h
theorem alg2_trace_final (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) (t : ℕ)
    (ht : (alg2 I ω sel).log.length ≤ t) : (alg2 I ω sel).trace t = (alg2 I ω sel).final := by
  obtain ⟨h1, h2⟩ := Alg2B.alg2_end I ω sel
  rw [Alg2B.trace_eq]
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · have : (alg2 I ω sel).log = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [h1 this]; rfl
  · rcases Nat.lt_or_ge (t - 1) (alg2 I ω sel).log.length with hl | hl
    · have ht' : t = (alg2 I ω sel).log.length := by omega
      obtain ⟨e, he⟩ : ∃ e, (alg2 I ω sel).log[t - 1]? = some e :=
        Option.ne_none_iff_exists'.1 (by simp; omega)
      have hlast : (alg2 I ω sel).log.getLast? = some e := by
        rw [List.getLast?_eq_getElem?, ← ht', he]
      simp only [Alg2B.stAt, show t ≠ 0 by omega, if_false, he]
      exact h2 e hlast
    · have : (alg2 I ω sel).log[t - 1]? = none := by simpa using hl
      simp only [Alg2B.stAt, show t ≠ 0 by omega, if_false, this]
theorem alg2_proc (I : Instance n m) (sel : Selector n m) :
    Proc (fun t ω => (alg2 I ω sel).trace t) := by
  have hG := Alg2B.good_alg2 I sel
  refine ⟨fun ω ω' => by rw [Alg2B.trace_zero, Alg2B.trace_zero], fun t ω ω' h => ?_,
    fun t ω => ?_, fun t => ?_⟩
  · simp only [Alg2B.trace_eq] at h ⊢
    exact Alg2B.good_pred hG t h
  · simp only [Alg2B.trace_eq]
    exact Alg2B.good_grow hG ω t
  · exact Measurable.comp (g := fun r : Alg2Run n m => r.trace t) Measurable.of_discrete
      (Alg2B.measurable_alg2' I sel)
theorem measurable_alg2 (I : Instance n m) (sel : Selector n m) :
    Measurable (fun ω : ValueTable n m => alg2 I ω sel) := Alg2B.measurable_alg2' I sel
theorem alg2_trace_phase2 (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m)
    (h : (alg2 I ω sel).phase1.fellBack = false) (t : ℕ) :
    (alg2 I ω sel).trace ((alg2 I ω sel).phase1.log.length + t) =
      stateAt I ω (alg2 I ω sel).phase1.final t := by
  have hp1 : (alg2 I ω sel).phase1 = phase1Loop I ω sel (n * m + 1) 1 State.empty := by
    rw [Alg2B.alg2_eq]
  have hlog : (alg2 I ω sel).log = (alg2 I ω sel).phase1.log ++
      phase2Entries I ω (alg2 I ω sel).phase1.final := by
    rw [hp1] at h ⊢; rw [Alg2B.alg2_eq]; simp [Alg2B.tail, h]
  have hfin : (alg2 I ω sel).final = finalState I ω (alg2 I ω sel).phase1.final := by
    rw [hp1] at h ⊢; rw [Alg2B.alg2_eq]; simp [Alg2B.tail, h]
  have hc1 : Alg2B.ChainTo State.empty (alg2 I ω sel).phase1.log (alg2 I ω sel).phase1.final := by
    rw [hp1]; exact Alg2B.phase1_chain I ω sel _ 1 _
  rw [Alg2B.trace_eq, hlog, hfin, Alg2B.stAt_append_ge_exact hc1, Alg2B.p2_stAt]
theorem alg2_phase1_trace_final (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) :
    (alg2 I ω sel).trace (alg2 I ω sel).phase1.log.length = (alg2 I ω sel).phase1.final := by
  have hp1 : (alg2 I ω sel).phase1 = phase1Loop I ω sel (n * m + 1) 1 State.empty := by
    rw [Alg2B.alg2_eq]
  have hlog : ∃ rest, (alg2 I ω sel).log = (alg2 I ω sel).phase1.log ++ rest := by
    rw [hp1]; rw [Alg2B.alg2_eq]; exact ⟨_, rfl⟩
  obtain ⟨rest, hrest⟩ := hlog
  have hc1 : Alg2B.ChainTo State.empty (alg2 I ω sel).phase1.log (alg2 I ω sel).phase1.final := by
    rw [hp1]; exact Alg2B.phase1_chain I ω sel _ 1 _
  rw [Alg2B.trace_eq, hrest, Alg2B.stAt_append_le (s1 := (alg2 I ω sel).phase1.final) le_rfl,
    Alg2B.stAt_ge_exact hc1 le_rfl]
theorem alg2_final_noFallback (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m)
    (h : (alg2 I ω sel).phase1.fellBack = false) :
    (alg2 I ω sel).final = finalState I ω (alg2 I ω sel).phase1.final ∧
      (alg2 I ω sel).phase3Rounds = 0 ∧
      (alg2 I ω sel).phase2Rounds + (alg2 I ω sel).phase1.final.Z.card =
        (alg2 I ω sel).final.Z.card := by
  rw [Alg2B.alg2_eq] at h ⊢
  simp only at h ⊢
  set p1 := phase1Loop I ω sel (n * m + 1) 1 State.empty
  simp only [Alg2B.tail, h, Bool.false_eq_true, if_false]
  refine ⟨by simp, by simp, ?_⟩
  obtain ⟨-, -, h3⟩ := Alg2B.numIters_any I ω p1.final
  obtain ⟨b1, b2, -, -⟩ := Alg2B.p2_list I ω p1.final _ h3
  rw [← Alg2B.phase2Entries_eq, ← Alg2B.finalState_eq] at b1
  rw [← Alg2B.phase2Entries_eq] at b2
  exact Alg2B.p2_count b1 b2
theorem alg2_rounds_le (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) :
    (alg2 I ω sel).rounds ≤ 2 * n * m + m := by
  have hit := (Alg2B.phase1_iters_le I ω sel (n * m + 1) 1 State.empty).1
  have hm0 : m = 0 → (phase1Loop I ω sel (n * m + 1) 1 State.empty).iters = [] :=
    fun hm => Alg2B.phase1_m0 I ω sel hm 1 State.empty _
  cases hf : (alg2 I ω sel).phase1.fellBack
  · have h := alg2_final_noFallback I sel ω hf
    have hc := Alg2B.card_Z_le (alg2 I ω sel).final.Z
    have hp1 : (alg2 I ω sel).phase1Rounds =
        (phase1Loop I ω sel (n * m + 1) 1 State.empty).iters.length := by
      rw [Alg2B.alg2_eq] at hf ⊢; simp only at hf ⊢; simp [hf]
    unfold Alg2Run.rounds
    rw [h.2.1, hp1]
    have h22 := h.2.2
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm0 hm]
      have hc0 : (alg2 I ω sel).final.Z.card = 0 := by
        have h0 : n * m = 0 := by rw [hm, Nat.mul_zero]
        omega
      simp only [List.length_nil]; omega
    · have : n * m + 1 ≤ n * m + m := by omega
      nlinarith [h.2.2]
  · rw [Alg2B.alg2_eq] at hf ⊢
    simp only at hf ⊢
    have h3 := (Alg2B.ai_spec (List.range m)
      (phase1Loop I ω sel (n * m + 1) 1 State.empty).final).2.2.2.1
    simp only [List.length_range] at h3
    simp only [Alg2Run.rounds, Alg2B.tail, hf, if_true]
    have : n * m ≤ 2 * n * m := by nlinarith
    omega
theorem alg2_inv_phase1 (I : Instance n m) (sel : Selector n m) (hsel : IsMaxMatchingSelector sel)
    (ω : ValueTable n m) : Inv I ω (alg2 I ω sel).phase1.final := by
  have hp1 : (alg2 I ω sel).phase1 = phase1Loop I ω sel (n * m + 1) 1 State.empty := by
    rw [Alg2B.alg2_eq]
  rw [hp1]; exact Alg2B.inv_phase1 I ω sel hsel _ _ _ (inv_empty I ω)
end InterviewSched

end IS_Alg2B

section IS_DetA
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
namespace DetA
theorem posVal_of_none (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (μ : Matching n m) (j : Fin m) (h : partner μ j = none) : posVal I ω Z μ j = ⊥ := by
  simp [posVal, h]
theorem partner_none_of_posVal (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (μ : Matching n m) (j : Fin m) (h : posVal I ω Z μ j ≤ ⊥) : partner μ j = none := by
  unfold posVal at h
  rcases hp : partner μ j with _ | i
  · rfl
  · rw [hp] at h; simp at h
theorem coe_not_le_bot (x : ℝ) : ¬ ((x : WithBot ℝ) ≤ ⊥) := by simp
theorem stateAt_succ_cases (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ) :
    (step I ω (stateAt I ω s₀ t) = none ∧ stateAt I ω s₀ (t + 1) = stateAt I ω s₀ t) ∨
    ∃ e s', step I ω (stateAt I ω s₀ t) = some (e, s') ∧ stateAt I ω s₀ (t + 1) = s' := by
  rcases h : step I ω (stateAt I ω s₀ t) with _ | ⟨e, s'⟩
  · left; exact ⟨rfl, by simp [stateAt, h]⟩
  · right; exact ⟨e, s', rfl, by simp [stateAt, h]⟩
theorem filter_insert_card_le (q : Fin n × Fin m → Prop) [DecidablePred q]
    (Z : Finset (Fin n × Fin m)) (p : Fin n × Fin m) :
    (Finset.filter q (insert p Z)).card ≤ (Finset.filter q Z).card + 1 := by
  rw [Finset.filter_insert]; split_ifs
  · exact Finset.card_insert_le _ _
  · omega
theorem filter_insert_card_of_not (q : Fin n × Fin m → Prop) [DecidablePred q]
    (Z : Finset (Fin n × Fin m)) (p : Fin n × Fin m) (hq : ¬ q p) :
    (Finset.filter q (insert p Z)).card = (Finset.filter q Z).card := by
  rw [Finset.filter_insert, if_neg hq]
theorem filter_insert_card_of (q : Fin n × Fin m → Prop) [DecidablePred q]
    (Z : Finset (Fin n × Fin m)) (p : Fin n × Fin m) (hq : q p) (hp : p ∉ Z) :
    (Finset.filter q (insert p Z)).card = (Finset.filter q Z).card + 1 := by
  rw [Finset.filter_insert, if_pos hq, Finset.card_insert_of_notMem]
  simp [hp]
theorem matchedPos_card (μ : Matching n m) (hμ : IsMatching μ) :
    (Finset.univ.filter fun j : Fin m => ¬ partner μ j = none).card =
      (Finset.univ.filter fun i : Fin n => μ i ≠ none).card := by
  symm
  refine Finset.card_bij (fun i hi => (μ i).get (Option.isSome_iff_ne_none.2
    (Finset.mem_filter.1 hi).2)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [partner_eq_none_iff]; push Not
    exact ⟨i, by simp⟩
  · intro a ha b hb h
    apply hμ a b ((μ a).get (Option.isSome_iff_ne_none.2 (Finset.mem_filter.1 ha).2))
    · simp
    · rw [h]; simp
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [partner_eq_none_iff] at hj; push Not at hj
    obtain ⟨i, hi⟩ := hj
    refine ⟨i, by simp [hi], ?_⟩
    simp [hi]
theorem unmatched_add_matched (μ : Matching n m) (hμ : IsMatching μ) :
    unmatchedPositions μ + (Finset.univ.filter fun i : Fin n => μ i ≠ none).card = m := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun j => partner μ j = none)
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  unfold unmatchedPositions
  rw [← matchedPos_card μ hμ]; exact h1
theorem unmatched_all_matched (μ : Matching n m) (hμ : IsMatching μ) (h : ∀ i, μ i ≠ none) :
    unmatchedPositions μ + n = m := by
  have := unmatched_add_matched μ hμ
  have h2 : (Finset.univ.filter fun i : Fin n => μ i ≠ none) = Finset.univ := by
    ext i; simp [h i]
  rw [h2, Finset.card_univ, Fintype.card_fin] at this; exact this
theorem matched_le_of_unmatched (μ : Matching n m) (i : Fin n) (hi : μ i = none) :
    (Finset.univ.filter fun i : Fin n => μ i ≠ none).card ≤ n - 1 := by
  have : (Finset.univ.filter fun i : Fin n => μ i ≠ none) ⊆ Finset.univ.erase i := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl; exact hx hi
  have h2 := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h2
  exact h2
theorem unmatched_ge_of_unmatched (μ : Matching n m) (hμ : IsMatching μ) (i : Fin n)
    (hi : μ i = none) : m ≤ unmatchedPositions μ + (n - 1) := by
  have := unmatched_add_matched μ hμ
  have := matched_le_of_unmatched μ i hi
  omega
theorem unmatched_acceptInto (μ : Matching n m) (i : Fin n) (j : Fin m) :
    unmatchedPositions μ ≤ unmatchedPositions (acceptInto μ i j) + 1 := by
  unfold unmatchedPositions
  have hsub : (Finset.univ.filter fun j' : Fin m => partner μ j' = none).erase j ⊆
      Finset.univ.filter fun j' : Fin m => partner (acceptInto μ i j) j' = none := by
    intro j' hj'
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    rw [partner_eq_none_iff] at hj' ⊢
    intro i' hi'
    unfold acceptInto at hi'
    split_ifs at hi' with h1 h2
    · exact hj'.1 (Option.some_injective _ hi').symm
    · exact hj'.2 i' hi'
  have := Finset.card_le_card hsub
  have h3 := Finset.pred_card_le_card_erase
    (s := Finset.univ.filter fun j' : Fin m => partner μ j' = none) (a := j)
  omega
structure C (I : Instance n m) (ω : ValueTable n m) (k : ℕ) (s : State n m) : Prop where
  inv : Inv I ω s
  rej : s.rej = ∅
  liked : ∀ i j, (i, j) ∈ s.Z → I.V i j < ω.1 i j →
    s.μ i = some j ∨ (s.μ i = none ∧ partner s.μ j = none ∧ selectApplicant s = some i)
  matchedLiked : ∀ i j, s.μ i = some j → I.V i j < ω.1 i j
  oneLike : ∀ i j j', (i, j) ∈ s.Z → (i, j') ∈ s.Z → I.V i j < ω.1 i j →
    I.V i j' < ω.1 i j' → j = j'
  fresh : ∀ i j, s.μ i = none → (i, j) ∈ s.Z → selectApplicant s = some i
  appLe : ∀ i, appCount s.Z i ≤ k
  posIdx : ∀ i j, (i, j) ∈ s.Z → j.val + 1 < n + k
theorem C_empty (I : Instance n m) (ω : ValueTable n m) (k : ℕ) :
    C I ω k (State.empty : State n m) where
  inv := inv_empty I ω
  rej := rfl
  liked := by intro i j h; simp [State.empty] at h
  matchedLiked := by intro i j h; simp [State.empty, Matching.empty] at h
  oneLike := by intro i j j' h; simp [State.empty] at h
  fresh := by intro i j _ h; simp [State.empty] at h
  appLe := by intro i; simp [State.empty, appCount]
  posIdx := by intro i j h; simp [State.empty] at h
theorem select_congr {s s' : State n m} (h1 : s'.μ = s.μ) (h2 : s'.rej = s.rej) :
    selectApplicant s' = selectApplicant s := by
  unfold selectApplicant
  congr 1
  funext x
  have : IsActive s' x ↔ IsActive s x := by simp only [IsActive, h1, h2]
  simp only [this]
theorem vZ_mem (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (i : Fin n)
    (j : Fin m) (h : (i, j) ∈ Z) : vZ I ω Z i j = ω.1 i j := by simp [vZ, h]
theorem vZ_not_mem (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (i : Fin n)
    (j : Fin m) (h : (i, j) ∉ Z) : vZ I ω Z i j = I.V i j := by simp [vZ, h]
theorem active_none {s : State n m} {i : Fin n} (h : selectApplicant s = some i) : s.μ i = none :=
  ((selectApplicant_eq_some_iff s i).1 h).1.1
theorem stepA (I : Instance n m) (ω : ValueTable n m) (k : ℕ) {s s' : State n m}
    {e : StepInfo n m} (hC : C I ω k s) (hV : ∀ i j j', I.V i j = I.V i j')
    (h : step I ω s = some (e, s')) (hl : HasLike I ω s.Z e.app) :
    C I ω k s' ∧ e.act = Act.proposalAccepted ∧ s'.Z = s.Z ∧
      ∀ i j, s'.μ i = none → (i, j) ∉ s'.Z := by
  obtain ⟨hsel, hpick, hcase⟩ := step_cases I ω s e s' h
  set i := e.app
  set jp := e.pos
  have hi : s.μ i = none := active_none hsel
  obtain ⟨j0, hj0Z, hj0⟩ := hl
  obtain ⟨-, hmax, -, -⟩ := pickPosition_spec I ω s i jp hpick
  have h0 := hmax j0 (by rw [hC.rej]; simp)
  rw [vZ_mem I ω s.Z i j0 hj0Z] at h0
  have hjpZ : (i, jp) ∈ s.Z := by
    by_contra hn
    rw [vZ_not_mem I ω s.Z i jp hn, hV i jp j0] at h0
    linarith
  rw [vZ_mem I ω s.Z i jp hjpZ] at h0
  have hlike : I.V i jp < ω.1 i jp := by rw [hV i jp j0]; linarith
  have hpart : partner s.μ jp = none := by
    rcases hC.liked i jp hjpZ hlike with h1 | h1
    · rw [hi] at h1; exact absurd h1 (by simp)
    · exact h1.2.1
  have hpv := posVal_of_none I ω s.Z s.μ jp hpart
  rcases hcase with ⟨-, hn, -⟩ | ⟨-, hle, -⟩ | ⟨hact, -, -, hs'⟩
  · exact absurd hjpZ hn
  · rw [hpv] at hle; exact absurd hle (coe_not_le_bot _)
  have hZ : s'.Z = s.Z := by rw [hs']
  have hrej : s'.rej = s.rej := by rw [hs']; simp only [hpart]
  have hnot : ∀ i', s.μ i' ≠ some jp := (partner_eq_none_iff s.μ jp).1 hpart
  have hμ : ∀ i', s'.μ i' = if i' = i then some jp else s.μ i' := by
    intro i'; rw [hs']; simp only [acceptInto]
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (hnot i')
    · rfl
  have hsettled : ∀ i' j, s'.μ i' = none → (i', j) ∉ s'.Z := by
    intro i' j h1 h2
    rw [hμ] at h1
    split_ifs at h1 with h3
    rw [hZ] at h2
    have := hC.fresh i' j h1 h2
    rw [hsel] at this
    exact h3 (Option.some_injective _ this).symm
  refine ⟨⟨step_inv I ω hC.inv h, by rw [hrej, hC.rej], ?_, ?_, ?_, ?_, ?_, ?_⟩, hact, hZ, hsettled⟩
  · intro i' j hZ' hl'
    left
    rw [hZ] at hZ'
    rw [hμ]
    split_ifs with h3
    · subst h3; rw [hC.oneLike i jp j hjpZ hZ' hlike hl']
    · rcases hC.liked i' j hZ' hl' with h1 | ⟨-, -, h1⟩
      · exact h1
      · rw [hsel] at h1; exact absurd (Option.some_injective _ h1).symm h3
  · intro i' j h1
    rw [hμ] at h1
    split_ifs at h1 with h3
    · subst h3; cases h1; exact hlike
    · exact hC.matchedLiked i' j h1
  · rw [hZ]; exact hC.oneLike
  · intro i' j h1 h2; exact absurd h2 (hsettled i' j h1)
  · rw [hZ]; exact hC.appLe
  · rw [hZ]; exact hC.posIdx
theorem dislike_lt (I : Instance n m) (ω : ValueTable n m) (hT : NoTie I ω) {Z : InterviewSet n m}
    {i : Fin n} (hnl : ¬ HasLike I ω Z i) {j : Fin m} (hj : (i, j) ∈ Z) : ω.1 i j < I.V i j := by
  have h1 : ¬ I.V i j < ω.1 i j := fun h => hnl ⟨j, hj, h⟩
  have h2 := (hT i j).1
  push Not at h1
  exact lt_of_le_of_ne h1 h2
theorem stepB (I : Instance n m) (ω : ValueTable n m) (k : ℕ) {s s' : State n m}
    {e : StepInfo n m} (hC : C I ω k s) (hk : 1 ≤ k) (hT : NoTie I ω)
    (hV : ∀ i j j', I.V i j = I.V i j') (hU : k ≤ unmatchedPositions s.μ)
    (h : step I ω s = some (e, s')) (hnl : ¬ HasLike I ω s.Z e.app)
    (hcnt : appCount s.Z e.app < k) :
    C I ω k s' ∧ e.act = Act.interview ∧ (∀ i', ¬ LikesApp I ω s.Z i' e.pos) ∧
      (e.app, e.pos) ∉ s.Z ∧ s'.Z = insert (e.app, e.pos) s.Z ∧ s'.μ = s.μ ∧
      e.pos.val + 1 < n + k := by
  obtain ⟨hsel, hpick, hcase⟩ := step_cases I ω s e s' h
  set i := e.app
  set jp := e.pos
  have hi : s.μ i = none := active_none hsel
  set T := (s.Z.filter fun p => p.1 = i).image Prod.snd with hTdef
  have hTcard : T.card < k := lt_of_le_of_lt Finset.card_image_le hcnt
  obtain ⟨jf, hjfU, hjfT⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ.filter fun j : Fin m => partner s.μ j = none) (s := T)
    (by unfold unmatchedPositions at hU; omega)
  have hjfZ : (i, jf) ∉ s.Z := by
    intro hm; apply hjfT; rw [hTdef, Finset.mem_image]
    exact ⟨(i, jf), Finset.mem_filter.2 ⟨hm, rfl⟩, rfl⟩
  have hjfp : partner s.μ jf = none := (Finset.mem_filter.1 hjfU).2
  obtain ⟨-, hmax, hmin, hleast⟩ := pickPosition_spec I ω s i jp hpick
  have h0 := hmax jf (by rw [hC.rej]; simp)
  rw [vZ_not_mem I ω s.Z i jf hjfZ] at h0
  have hjpZ : (i, jp) ∉ s.Z := by
    intro hm
    rw [vZ_mem I ω s.Z i jp hm] at h0
    have := dislike_lt I ω hT hnl hm
    rw [hV i jp jf] at this; linarith
  have hveq : vZ I ω s.Z i jf = vZ I ω s.Z i jp := by
    rw [vZ_not_mem I ω s.Z i jf hjfZ, vZ_not_mem I ω s.Z i jp hjpZ, hV i jp jf]
  have hpv : posVal I ω s.Z s.μ jp ≤ ⊥ := by
    have := hmin jf (by rw [hC.rej]; simp) hveq
    rwa [posVal_of_none I ω s.Z s.μ jf hjfp] at this
  have hpart : partner s.μ jp = none := partner_none_of_posVal I ω s.Z s.μ jp hpv
  have hpv' := posVal_of_none I ω s.Z s.μ jp hpart
  rcases hcase with ⟨hact, -, -, hs'⟩ | ⟨-, hle, -⟩ | ⟨-, hm, -⟩
  rotate_left
  · rw [hpv'] at hle; exact absurd hle (coe_not_le_bot _)
  · exact absurd hm hjpZ
  have hZ : s'.Z = insert (i, jp) s.Z := by rw [hs']
  have hμ : s'.μ = s.μ := by rw [hs']
  have hrej : s'.rej = s.rej := by rw [hs']
  have hsel' : selectApplicant s' = selectApplicant s := select_congr hμ hrej
  have hnot : ∀ i', s.μ i' ≠ some jp := (partner_eq_none_iff s.μ jp).1 hpart
  have hnolike : ∀ i', ¬ LikesApp I ω s.Z i' jp := by
    rintro i' ⟨hm, hl⟩
    rcases hC.liked i' jp hm hl with h1 | ⟨-, -, h1⟩
    · exact hnot i' h1
    · rw [hsel] at h1
      have := (Option.some_injective _ h1); subst this
      exact hnl ⟨jp, hm, hl⟩
  have hidx : jp.val + 1 < n + k := by
    have hsub : Finset.Iio jp ⊆ T ∪ (Finset.univ.filter fun j : Fin m => ¬ partner s.μ j = none) := by
      intro j' hj'
      rw [Finset.mem_Iio] at hj'
      rw [Finset.mem_union]
      by_cases hz : (i, j') ∈ s.Z
      · left; rw [hTdef, Finset.mem_image]
        exact ⟨(i, j'), Finset.mem_filter.2 ⟨hz, rfl⟩, rfl⟩
      · right
        have hv' : vZ I ω s.Z i j' = vZ I ω s.Z i jp := by
          rw [vZ_not_mem I ω s.Z i j' hz, vZ_not_mem I ω s.Z i jp hjpZ, hV i j' jp]
        have := hleast j' hj' (by rw [hC.rej]; simp) hv'
        rw [hpv'] at this
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hn
        rw [posVal_of_none I ω s.Z s.μ j' hn] at this
        exact lt_irrefl _ this
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le T (Finset.univ.filter fun j : Fin m => ¬ partner s.μ j = none)
    rw [Fin.card_Iio] at h1
    have h3 := matchedPos_card s.μ hC.inv.matching
    have h4 := matched_le_of_unmatched s.μ i hi
    have hn : 0 < n := Fin.pos i
    omega
  refine ⟨⟨step_inv I ω hC.inv h, by rw [hrej, hC.rej], ?_, ?_, ?_, ?_, ?_, ?_⟩,
    hact, hnolike, hjpZ, hZ, hμ, hidx⟩
  · intro i' j hZ' hl'
    rw [hZ, Finset.mem_insert] at hZ'
    rw [hμ, hsel']
    rcases hZ' with hp | hp
    · cases hp
      exact Or.inr ⟨hi, hpart, hsel⟩
    · rcases hC.liked i' j hp hl' with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl h1
      · rw [hsel] at h3
        have := (Option.some_injective _ h3); subst this
        exact absurd ⟨j, hp, hl'⟩ hnl
  · intro i' j h1; rw [hμ] at h1; exact hC.matchedLiked i' j h1
  · intro i' j j' h1 h2 h3 h4
    rw [hZ, Finset.mem_insert] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · cases h1; cases h2; rfl
    · cases h1; exact absurd ⟨j', h2, h4⟩ hnl
    · cases h2; exact absurd ⟨j, h1, h3⟩ hnl
    · exact hC.oneLike i' j j' h1 h2 h3 h4
  · intro i' j h1 h2
    rw [hμ] at h1
    rw [hZ, Finset.mem_insert] at h2
    rw [hsel']
    rcases h2 with h2 | h2
    · cases h2; exact hsel
    · exact hC.fresh i' j h1 h2
  · intro i'
    rw [hZ]
    by_cases hii : i' = i
    · subst hii
      unfold appCount
      rw [filter_insert_card_of (fun p : Fin n × Fin m => p.1 = i) _ _ rfl hjpZ]
      unfold appCount at hcnt; omega
    · unfold appCount
      rw [filter_insert_card_of_not (fun p : Fin n × Fin m => p.1 = i') _ _
        (by simpa using Ne.symm hii)]
      exact hC.appLe i'
  · intro i' j h1
    rw [hZ, Finset.mem_insert] at h1
    rcases h1 with h1 | h1
    · cases h1; exact hidx
    · exact hC.posIdx i' j h1
theorem stepC (I : Instance n m) (ω : ValueTable n m) (k : ℕ) {s s' : State n m}
    {e : StepInfo n m} (hC : C I ω k s) (hk : 1 ≤ k) (hT : NoTie I ω)
    (hV : ∀ i j j', I.V i j = I.V i j') (hU : k ≤ unmatchedPositions s.μ)
    (hcnt : ∀ i, ¬ HasLike I ω s.Z i → appCount s.Z i < k)
    (h : step I ω s = some (e, s')) :
    C I ω k s' ∧
    ((e.act = Act.interview ∧ ¬ HasLike I ω s.Z e.app ∧ (∀ i', ¬ LikesApp I ω s.Z i' e.pos) ∧
      (e.app, e.pos) ∉ s.Z ∧ s'.Z = insert (e.app, e.pos) s.Z ∧ s'.μ = s.μ) ∨
     (e.act = Act.proposalAccepted ∧ s'.Z = s.Z ∧ ∀ i j, s'.μ i = none → (i, j) ∉ s'.Z)) := by
  by_cases hl : HasLike I ω s.Z e.app
  · obtain ⟨h1, h2, h3, h4⟩ := stepA I ω k hC hV h hl
    exact ⟨h1, Or.inr ⟨h2, h3, h4⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := stepB I ω k hC hk hT hV hU h hl (hcnt _ hl)
    exact ⟨h1, Or.inl ⟨h2, hl, h3, h4, h5, h6⟩⟩
theorem trZ (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ) :
    (stateAt I ω s₀ (t + 1)).Z = (stateAt I ω s₀ t).Z ∨
      ∃ p, p ∉ (stateAt I ω s₀ t).Z ∧
        (stateAt I ω s₀ (t + 1)).Z = insert p (stateAt I ω s₀ t).Z := by
  rcases stateAt_succ_cases I ω s₀ t with ⟨-, h⟩ | ⟨e, s', hs, h⟩
  · left; rw [h]
  · rw [h]
    obtain ⟨-, -, hc⟩ := step_cases I ω _ e s' hs
    rcases hc with ⟨-, hn, -, h1⟩ | ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · right; exact ⟨_, hn, by rw [h1]⟩
    · left; rw [h1]
    · left; rw [h1]
theorem trZ_sub (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ) :
    (stateAt I ω s₀ t).Z ⊆ (stateAt I ω s₀ (t + 1)).Z := by
  rcases trZ I ω s₀ t with h | ⟨p, -, h⟩
  · rw [h]
  · rw [h]; exact Finset.subset_insert _ _
theorem count_succ_le (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ)
    (q : Fin n × Fin m → Prop) [DecidablePred q] :
    ((stateAt I ω s₀ (t + 1)).Z.filter q).card ≤ ((stateAt I ω s₀ t).Z.filter q).card + 1 := by
  rcases trZ I ω s₀ t with h | ⟨p, -, h⟩
  · rw [h]; omega
  · rw [h]; exact filter_insert_card_le q _ p
theorem hasLike_of_count (I : Instance n m) (ω : ValueTable n m) (k : ℕ) (hk : 1 ≤ k)
    (hD : Alg1HappyApplicants I ω k) :
    ∀ t i, k ≤ appCount (stateAt I ω State.empty t).Z i →
      HasLike I ω (stateAt I ω State.empty t).Z i := by
  intro t
  induction t with
  | zero =>
    intro i h
    simp [stateAt, State.empty, appCount] at h; omega
  | succ t ih =>
    intro i h
    by_cases he : appCount (stateAt I ω State.empty (t + 1)).Z i = k
    · exact hD (t + 1) i he
    · have h2 := count_succ_le I ω State.empty t (fun p => p.1 = i)
      have h3 : k ≤ appCount (stateAt I ω State.empty t).Z i := by
        unfold appCount at h he ⊢; omega
      obtain ⟨j, hj, hl⟩ := ih i h3
      exact ⟨j, trZ_sub I ω State.empty t hj, hl⟩
theorem unmatched_succ (I : Instance n m) (ω : ValueTable n m) (s₀ : State n m) (t : ℕ) :
    unmatchedPositions (stateAt I ω s₀ t).μ ≤ unmatchedPositions (stateAt I ω s₀ (t + 1)).μ + 1 := by
  rcases stateAt_succ_cases I ω s₀ t with ⟨-, h⟩ | ⟨e, s', hs, h⟩
  · rw [h]; omega
  · rw [h]
    obtain ⟨-, -, hc⟩ := step_cases I ω _ e s' hs
    rcases hc with ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · rw [h1]; dsimp only; omega
    · rw [h1]; dsimp only; omega
    · rw [h1]; exact unmatched_acceptInto _ _ _
theorem unmatched_empty : unmatchedPositions (State.empty : State n m).μ = m := by
  unfold unmatchedPositions
  have : (Finset.univ.filter fun j : Fin m => partner (State.empty : State n m).μ j = none) =
      Finset.univ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [partner_eq_none_iff]; intro i; simp [State.empty, Matching.empty]
  rw [this, Finset.card_univ, Fintype.card_fin]
theorem R_of_ne (I : Instance n m) (ω : ValueTable n m) (k : ℕ) (hkm : k ≤ m + 1) (T : ℕ)
    (h : ∀ t < T, unmatchedPositions (stateAt I ω State.empty t).μ ≠ k - 1) :
    ∀ t < T, k ≤ unmatchedPositions (stateAt I ω State.empty t).μ := by
  intro t
  induction t with
  | zero =>
    intro hT
    have := h 0 hT
    simp only [stateAt] at this ⊢
    rw [unmatched_empty] at this ⊢; omega
  | succ t ih =>
    intro hT
    have h1 := ih (by omega)
    have h2 := h (t + 1) hT
    have h3 := unmatched_succ I ω State.empty t
    omega
theorem C_trace (I : Instance n m) (ω : ValueTable n m) (k : ℕ) (hk : 1 ≤ k) (hT : NoTie I ω)
    (hV : ∀ i j j', I.V i j = I.V i j') (hD : Alg1HappyApplicants I ω k) :
    ∀ t, (∀ t' < t, k ≤ unmatchedPositions (stateAt I ω State.empty t').μ) →
      C I ω k (stateAt I ω State.empty t) := by
  intro t
  induction t with
  | zero => intro _; exact C_empty I ω k
  | succ t ih =>
    intro hR
    have hC := ih (fun t' ht' => hR t' (by omega))
    rcases stateAt_succ_cases I ω State.empty t with ⟨-, h⟩ | ⟨e, s', hs, h⟩
    · rw [h]; exact hC
    · rw [h]
      refine (stepC I ω k hC hk hT hV (hR t (by omega)) ?_ hs).1
      intro i hi
      by_contra hc
      exact hi (hasLike_of_count I ω k hk hD t i (by omega))
theorem trace_step (I : Instance n m) (ω : ValueTable n m) (k : ℕ) (hk : 1 ≤ k) (hT : NoTie I ω)
    (hV : ∀ i j j', I.V i j = I.V i j') (hD : Alg1HappyApplicants I ω k) (t : ℕ)
    (hR : ∀ t' < t + 1, k ≤ unmatchedPositions (stateAt I ω State.empty t').μ) :
    stateAt I ω State.empty (t + 1) = stateAt I ω State.empty t ∨
    (∃ e : StepInfo n m, e.act = Act.interview ∧
      ¬ HasLike I ω (stateAt I ω State.empty t).Z e.app ∧
      (∀ i', ¬ LikesApp I ω (stateAt I ω State.empty t).Z i' e.pos) ∧
      (e.app, e.pos) ∉ (stateAt I ω State.empty t).Z ∧
      (stateAt I ω State.empty (t + 1)).Z = insert (e.app, e.pos) (stateAt I ω State.empty t).Z ∧
      (stateAt I ω State.empty (t + 1)).μ = (stateAt I ω State.empty t).μ) ∨
    ((stateAt I ω State.empty (t + 1)).Z = (stateAt I ω State.empty t).Z ∧
      ∀ i j, (stateAt I ω State.empty (t + 1)).μ i = none →
        (i, j) ∉ (stateAt I ω State.empty (t + 1)).Z) := by
  have hC := C_trace I ω k hk hT hV hD t (fun t' ht' => hR t' (by omega))
  rcases stateAt_succ_cases I ω State.empty t with ⟨-, h⟩ | ⟨e, s', hs, h⟩
  · left; exact h
  · right
    rw [h]
    have hcnt : ∀ i, ¬ HasLike I ω (stateAt I ω State.empty t).Z i →
        appCount (stateAt I ω State.empty t).Z i < k := by
      intro i hi
      by_contra hc
      exact hi (hasLike_of_count I ω k hk hD t i (by omega))
    rcases (stepC I ω k hC hk hT hV (hR t (by omega)) hcnt hs).2 with
      ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨-, h2, h3⟩
    · left; exact ⟨e, h1, h2, h3, h4, h5, h6⟩
    · right; exact ⟨h2, h3⟩
theorem posCount_trace (I : Instance n m) (ω : ValueTable n m) (k : ℕ) (hk : 1 ≤ k)
    (hT : NoTie I ω) (hV : ∀ i j j', I.V i j = I.V i j') (hD : Alg1HappyApplicants I ω k)
    (j : Fin m) (hj : PosMutualHappyAt I ω (alg1Trace I ω) k j) :
    ∀ t, (∀ t' < t, k ≤ unmatchedPositions (stateAt I ω State.empty t').μ) →
      posCount (stateAt I ω State.empty t).Z j ≤ k := by
  intro t
  induction t with
  | zero => intro _; simp [stateAt, State.empty, posCount]
  | succ t ih =>
    intro hR
    have h0 := ih (fun t' ht' => hR t' (by omega))
    rcases trace_step I ω k hk hT hV hD t hR with h | ⟨e, -, -, hnl, -, hZ, -⟩ | ⟨hZ, -⟩
    · rw [h]; exact h0
    · rw [hZ]
      by_cases hej : e.pos = j
      · have hne : posCount (stateAt I ω State.empty t).Z j ≠ k := by
          intro hc
          obtain ⟨i, hl, -⟩ := hj t hc
          rw [← hej] at hl
          exact hnl i hl
        have := filter_insert_card_le (fun p : Fin n × Fin m => p.2 = j)
          (stateAt I ω State.empty t).Z (e.app, e.pos)
        unfold posCount at h0 hne ⊢; omega
      · unfold posCount
        rw [filter_insert_card_of_not (fun p : Fin n × Fin m => p.2 = j) _ _ (by simpa using hej)]
        exact h0
    · rw [hZ]; exact h0
theorem T0_some (I : Instance n m) (ω : ValueTable n m) (k t1 : ℕ) (h : alg1T0 I ω k = some t1) :
    ∃ t, t1 = t + 1 ∧ t ≤ numIters I ω State.empty ∧
      unmatchedPositions (stateAt I ω State.empty t).μ = k - 1 ∧
      ∀ t' < t, unmatchedPositions (stateAt I ω State.empty t').μ ≠ k - 1 := by
  unfold alg1T0 transition at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨a, ha, rfl⟩ := h
  rw [List.find?_range_eq_some] at ha
  obtain ⟨h1, h2, h3⟩ := ha
  refine ⟨a, rfl, by simp at h2; omega, by simpa using h1, ?_⟩
  intro t' ht'
  simpa using h3 t' ht'
theorem T0_none (I : Instance n m) (ω : ValueTable n m) (k : ℕ) (h : alg1T0 I ω k = none) :
    ∀ t ≤ numIters I ω State.empty, unmatchedPositions (stateAt I ω State.empty t).μ ≠ k - 1 := by
  unfold alg1T0 transition at h
  rw [Option.map_eq_none_iff, List.find?_range_eq_none] at h
  intro t ht
  simpa using h t (by omega)
theorem all_matched (I : Instance n m) (ω : ValueTable n m) (k : ℕ) {s : State n m}
    (hC : C I ω k s) (h : step I ω s = none) (j0 : Fin m) : ∀ i, ∃ j, s.μ i = some j := by
  intro i
  rw [step_eq_none_iff] at h
  rcases hi : s.μ i with _ | j
  · exact absurd ⟨hi, j0, by rw [hC.rej]; simp⟩ (h i)
  · exact ⟨j, rfl⟩
theorem active_of_step (I : Instance n m) (ω : ValueTable n m) {s : State n m}
    (h : step I ω s ≠ none) : ∃ i, s.μ i = none := by
  rw [Ne, step_eq_none_iff] at h; push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.1⟩
theorem unmatched_le (μ : Matching n m) : unmatchedPositions μ ≤ m := by
  unfold unmatchedPositions
  calc _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = m := by simp
theorem exists_pos_of_unmatched (μ : Matching n m) (h : 1 ≤ unmatchedPositions μ) :
    Nonempty (Fin m) := by
  have := unmatched_le μ
  exact ⟨⟨0, by omega⟩⟩
end DetA
open DetA in
theorem alg1_before_t0 (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (hkm : k ≤ m + 1) (ω : ValueTable n m) (hT : NoTie I ω)
    (hD : Alg1HappyApplicants I ω k) :
    (∀ t p, BeforeT0 (alg1T0 I ω k) (t + 1) → p ∉ (alg1Trace I ω t).Z →
        (alg1Trace I ω (t + 1)).Z = insert p (alg1Trace I ω t).Z →
        ¬ HasLike I ω (alg1Trace I ω t).Z p.1) ∧
    (∀ t1, alg1T0 I ω k = some t1 →
        (∀ j : Fin m, PosMutualHappyAt I ω (alg1Trace I ω) k j) →
        P2Start I ω (alg1Trace I ω (t1 - 1)) k ∧
          unmatchedPositions (alg1Trace I ω (t1 - 1)).μ + 1 = k) ∧
    (m + 1 < n + k → (alg1T0 I ω k).isSome) ∧
    (n + k ≤ m + 1 → (∀ t1, alg1T0 I ω k = some t1 → alg1T I ω < t1) ∧
        (n + k ≤ m → alg1T0 I ω k = none) ∧
        (∀ i, ∃ j, (alg1 I ω).μ i = some j ∧ LikesApp I ω (alg1 I ω).Z i j) ∧
        (∀ i, appCount (alg1 I ω).Z i ≤ k) ∧
        (∀ i j, (i, j) ∈ (alg1 I ω).Z → j.val + 1 < n + k) ∧
        ((∀ j : Fin m, j.val + 1 < n + k → PosMutualHappyAt I ω (alg1Trace I ω) k j) →
          ∀ j, posCount (alg1 I ω).Z j ≤ k)) := by
  obtain ⟨⟨V0, hV0⟩, -⟩ := hI
  have hV : ∀ i j j', I.V i j = I.V i j' := by intro i j j'; rw [hV0, hV0]
  set N := numIters I ω State.empty with hN
  obtain ⟨-, hstopN, hrun⟩ := numIters_spec I ω (inv_empty I ω)
  have hfinal : alg1 I ω = stateAt I ω State.empty N :=
    (stateAt_eq_final I ω (inv_empty I ω) N le_rfl).symm
  have htr : ∀ t, alg1Trace I ω t = stateAt I ω State.empty t := fun t => rfl
  simp only [htr, hfinal]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t p hb hp hins
    have hR : ∀ t' < t + 1, k ≤ unmatchedPositions (stateAt I ω State.empty t').μ := by
      rcases ht0 : alg1T0 I ω k with _ | t1
      · by_cases htN : t < N
        · exact R_of_ne I ω k hkm (t + 1)
            (fun t' ht' => T0_none I ω k ht0 t' (by omega))
        · exfalso
          have h1 := stateAt_stop I ω State.empty N hstopN (t + 1) (by omega)
          have h2 := stateAt_stop I ω State.empty N hstopN t (by omega)
          rw [h1, ← h2] at hins
          exact hp (hins ▸ Finset.mem_insert_self p _)
      · obtain ⟨t0', rfl, -, -, hne⟩ := T0_some I ω k t1 ht0
        have := hb _ ht0
        exact R_of_ne I ω k hkm (t + 1) (fun t' ht' => hne t' (by omega))
    rcases trace_step I ω k hk hT hV hD t hR with h | ⟨e, -, hnl, -, hpZ, hZ, -⟩ | ⟨hZ, -⟩
    · rw [h] at hins; exact absurd (hins ▸ Finset.mem_insert_self p _) hp
    · rw [hZ] at hins
      have hpe : p = (e.app, e.pos) := by
        have : p ∈ insert (e.app, e.pos) (stateAt I ω State.empty t).Z :=
          hins ▸ Finset.mem_insert_self p _
        rcases Finset.mem_insert.1 this with h1 | h1
        · exact h1
        · exact absurd h1 hp
      rw [hpe]; exact hnl
    · rw [hZ] at hins; exact absurd (hins ▸ Finset.mem_insert_self p _) hp
  · intro t1 ht1 hpos
    obtain ⟨t, rfl, -, hk1, hne⟩ := T0_some I ω k t1 ht1
    simp only [Nat.add_sub_cancel]
    have hR := R_of_ne I ω k hkm t hne
    have hC := C_trace I ω k hk hT hV hD t hR
    have hset : ∀ i j, (stateAt I ω State.empty t).μ i = none →
        (i, j) ∉ (stateAt I ω State.empty t).Z := by
      cases t with
      | zero => intro i j _ h; simp [stateAt, State.empty] at h
      | succ t =>
        have hu := hR t (by omega)
        rcases trace_step I ω k hk hT hV hD t hR with h | ⟨e, -, -, -, -, -, hμ⟩ | ⟨-, h3⟩
        · rw [h] at hk1; omega
        · rw [hμ] at hk1; omega
        · exact h3
    refine ⟨⟨hC.inv, hC.rej, ?_, fun i h j => hset i j h, by omega, hC.appLe, ?_⟩, by omega⟩
    · intro i j hij
      constructor
      · intro hl
        rcases hC.liked i j hij hl with h1 | ⟨h1, -, -⟩
        · exact h1
        · exact absurd hij (hset i j h1)
      · intro h1; exact hC.matchedLiked i j h1
    · intro j; exact posCount_trace I ω k hk hT hV hD j (hpos j) t hR
  · intro hlt
    by_contra hns
    have ht0 : alg1T0 I ω k = none := Option.not_isSome_iff_eq_none.1 hns
    have hR := R_of_ne I ω k hkm (N + 1) (fun t' ht' => T0_none I ω k ht0 t' (by omega))
    have hC := C_trace I ω k hk hT hV hD N (fun t' ht' => hR t' (by omega))
    have hu := hR N (by omega)
    have hne := exists_pos_of_unmatched _ (le_trans hk hu)
    obtain ⟨j0⟩ := hne
    have hall := all_matched I ω k hC hstopN j0
    have := unmatched_all_matched _ hC.inv.matching (fun i => by
      obtain ⟨j, hj⟩ := hall i; rw [hj]; simp)
    omega
  · intro hnk
    have hR : ∀ t' < N, k ≤ unmatchedPositions (stateAt I ω State.empty t').μ := by
      intro t' ht'
      obtain ⟨i, hi⟩ := active_of_step I ω (hrun t' ht')
      have := unmatched_ge_of_unmatched _ (stateAt_inv I ω (inv_empty I ω) t').matching i hi
      have : 0 < n := Fin.pos i
      omega
    have hC := C_trace I ω k hk hT hV hD N hR
    have hallm : ∀ i, ∃ j, (stateAt I ω State.empty N).μ i = some j := by
      intro i
      have : 0 < n := Fin.pos i
      exact all_matched I ω k hC hstopN ⟨0, by omega⟩ i
    have hcount : unmatchedPositions (stateAt I ω State.empty N).μ + n = m :=
      unmatched_all_matched _ hC.inv.matching (fun i => by
        obtain ⟨j, hj⟩ := hallm i; rw [hj]; simp)
    refine ⟨?_, ?_, ?_, hC.appLe, hC.posIdx, ?_⟩
    · intro t1 ht1
      obtain ⟨t, rfl, htN, hk1, -⟩ := T0_some I ω k t1 ht1
      show N < t + 1
      by_contra hc
      have := hR t (by omega)
      omega
    · intro hlt
      by_contra hns
      obtain ⟨t1, ht1⟩ := Option.ne_none_iff_exists'.1 hns
      obtain ⟨t, rfl, htN, hk1, -⟩ := T0_some I ω k t1 ht1
      rcases Nat.lt_or_ge t N with h1 | h1
      · have := hR t h1; omega
      · have : t = N := by omega
        subst this; omega
    · intro i
      obtain ⟨j, hj⟩ := hallm i
      exact ⟨j, hj, hC.inv.matchedZ i j hj, hC.matchedLiked i j hj⟩
    · intro hpos j
      by_cases hj : j.val + 1 < n + k
      · exact posCount_trace I ω k hk hT hV hD j (hpos j hj) N hR
      · have : posCount (stateAt I ω State.empty N).Z j = 0 := by
          unfold posCount
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro ⟨i, j'⟩ hm rfl
          exact hj (hC.posIdx i j' hm)
        omega
end InterviewSched

end IS_DetA

section IS_DetB
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
namespace DetB
theorem posVal_matched (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    {i : Fin n} {j : Fin m} (h : s.μ i = some j) :
    posVal I ω s.Z s.μ j = ((ω.2 j i : ℝ) : WithBot ℝ) := by
  have hp : partner s.μ j = some i := (partner_eq_some_iff hs.matching i j).2 h
  have hz : (i, j) ∈ s.Z := hs.matchedZ i j h
  simp [posVal, hp, uZ, hz]
theorem partner_none_of_posVal_bot (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m)
    (μ : Matching n m) {j : Fin m} (h : posVal I ω Z μ j = ⊥) : partner μ j = none := by
  cases hp : partner μ j with
  | none => rfl
  | some i => simp [posVal, hp] at h
theorem posVal_lt_of_not_happy (I : Instance n m) (ω : ValueTable n m) {s : State n m}
    (hs : Inv I ω s) (hT : NoTie I ω) {U0 : ℝ} (hU : ∀ j i, I.U j i = U0) {j : Fin m}
    (h : ¬ ∃ i, partner s.μ j = some i ∧ LikesPos I ω s.Z j i) :
    posVal I ω s.Z s.μ j < ((U0 : ℝ) : WithBot ℝ) := by
  cases hp : partner s.μ j with
  | none => simp [posVal, hp]
  | some i =>
    have hμ : s.μ i = some j := (partner_eq_some_iff hs.matching i j).1 hp
    rw [posVal_matched I ω hs hμ]
    have hz := hs.matchedZ i j hμ
    have hnl : ¬ (U0 < ω.2 j i) := fun hl => h ⟨i, hp, hz, by rw [hU]; exact hl⟩
    have hne : ω.2 j i ≠ U0 := by have := (hT i j).2; rwa [hU] at this
    exact WithBot.coe_lt_coe.2 (lt_of_le_of_ne (not_lt.1 hnl) hne)
theorem posVal_insert (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    {i : Fin n} (_hi : s.μ i = none) (j j' : Fin m) :
    posVal I ω (insert (i, j) s.Z) s.μ j' = posVal I ω s.Z s.μ j' := by
  unfold posVal
  cases hp : partner s.μ j' with
  | none => rfl
  | some i' =>
    have hμ := (partner_eq_some_iff hs.matching i' j').1 hp
    have hz := hs.matchedZ i' j' hμ
    simp [uZ, hz]
theorem exists_unmatched_pos (hnm : n ≤ m) {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n}
    (hi : μ i = none) : ∃ j, partner μ j = none := by
  by_contra hcon
  have hsome : ∀ j, ∃ i', partner μ j = some i' := fun j =>
    Option.ne_none_iff_exists'.1 (fun h => hcon ⟨j, h⟩)
  choose f hf using hsome
  have hinj : Function.Injective f := by
    intro a b hab
    have ha := (partner_eq_some_iff hμ _ _).1 (hf a)
    have hb := (partner_eq_some_iff hμ _ _).1 (hf b)
    rw [hab] at ha; rw [ha] at hb; exact Option.some_injective _ hb
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hcard
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp only [Fintype.card_fin]; omega⟩
  obtain ⟨j, hj⟩ := hbij.2 i
  have := (partner_eq_some_iff hμ _ _).1 (hf j)
  rw [hj, hi] at this
  simp at this
theorem pick_after (I : Instance n m) (ω : ValueTable n m) (V0 : ℝ) (hV : ∀ i j, I.V i j = V0)
    {s : State n m} {i : Fin n} {j : Fin m}
    (hpick : pickPosition I ω s i = some j) (hnz : (i, j) ∉ s.Z) (hl : V0 < ω.1 i j) :
    pickPosition I ω { s with Z := insert (i, j) s.Z } i = some j := by
  have hspec := pickPosition_spec I ω s i j hpick
  cases h : pickPosition I ω { s with Z := insert (i, j) s.Z } i with
  | none =>
    have := (pickPosition_eq_none_iff I ω _ i).1 h j
    exact absurd this hspec.1
  | some j'' =>
    have h2 := pickPosition_spec I ω _ i j'' h
    by_contra hne
    have hne' : j'' ≠ j := fun h => hne (by rw [h])
    have hv : vZ I ω (insert (i, j) s.Z) i j'' = vZ I ω s.Z i j'' := by
      simp [vZ, Finset.mem_insert, hne']
    have hvj : vZ I ω (insert (i, j) s.Z) i j = ω.1 i j := by simp [vZ]
    have hvj0 : vZ I ω s.Z i j = V0 := by simp [vZ, hnz, hV]
    have a1 : vZ I ω (insert (i, j) s.Z) i j ≤ vZ I ω (insert (i, j) s.Z) i j'' :=
      h2.2.1 j hspec.1
    have a2 := hspec.2.1 j'' h2.1
    rw [hvj, hv] at a1
    rw [hvj0] at a2
    linarith
def Pend (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ) (s : State n m) (i : Fin n)
    (j : Fin m) : Prop :=
  selectApplicant s = some i ∧ pickPosition I ω s i = some j ∧ (i, j) ∈ s.Z ∧ s.μ i = none ∧
    posVal I ω s.Z s.μ j < ((U0 : ℝ) : WithBot ℝ) ∧ V0 < ω.1 i j
theorem Pend.unique {I : Instance n m} {ω : ValueTable n m} {V0 U0 : ℝ} {s : State n m}
    {i i' : Fin n} {j j' : Fin m} (h : Pend I ω V0 U0 s i j) (h' : Pend I ω V0 U0 s i' j') :
    i' = i ∧ j' = j := by
  have hii : i' = i := (Option.some_injective _ (h.1.symm.trans h'.1)).symm
  subst hii
  exact ⟨rfl, (Option.some_injective _ (h.2.1.symm.trans h'.2.1)).symm⟩
structure Good (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ) (s0 : State n m) (k : ℕ)
    (s : State n m) : Prop where
  inv : Inv I ω s
  z0 : s0.Z ⊆ s.Z
  pv0 : ∀ j, posVal I ω s0.Z s0.μ j ≤ posVal I ω s.Z s.μ j
  liked : ∀ i j, (i, j) ∈ s.Z → V0 < ω.1 i j →
    s.μ i = some j ∨ (i, j) ∈ s.rej ∨ Pend I ω V0 U0 s i j
  matchedLiked : ∀ i j, s.μ i = some j → V0 < ω.1 i j
  rejHappy : ∀ i j, (i, j) ∈ s.rej → (i, j) ∉ s.Z →
    ((U0 : ℝ) : WithBot ℝ) < posVal I ω s.Z s.μ j
  mutM : ∀ i j, LikeEachOther I ω s.Z i j → s.μ i = some j ∨ Pend I ω V0 U0 s i j
  newP0 : ∀ i j, (i, j) ∈ s.Z → (i, j) ∉ s0.Z → ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ s.Z
  posLe : ∀ j, posCount s.Z j ≤ k
  appLe : ∀ i, appCount s.Z i ≤ k
theorem good_init (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ) (hV : ∀ i j, I.V i j = V0)
    {s0 : State n m} {k : ℕ} (hs0 : P2Start I ω s0 k) : Good I ω V0 U0 s0 k s0 where
  inv := hs0.inv
  z0 := subset_rfl
  pv0 := fun _ => le_rfl
  liked := fun i j hz hl => Or.inl ((hs0.like_iff i j hz).1 (by rw [hV]; exact hl))
  matchedLiked := fun i j h => by
    have hz := hs0.inv.matchedZ i j h
    have := (hs0.like_iff i j hz).2 h
    rwa [hV] at this
  rejHappy := fun i j h _ => by rw [hs0.rej_empty] at h; simp at h
  mutM := fun i j h => Or.inl ((hs0.like_iff i j h.1.1).1 h.1.2)
  newP0 := fun _ _ h h' => absurd h h'
  posLe := hs0.pos_le
  appLe := hs0.app_le
theorem exists_fresh (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ) (hT : NoTie I ω)
    (hU : ∀ j i, I.U j i = U0) {s0 s : State n m} {k : ℕ} (hG : Good I ω V0 U0 s0 k s)
    (hunh : k ≤ unhappyPositions I ω s) {i : Fin n} (hlt : appCount s.Z i < k) :
    ∃ j1, (i, j1) ∉ s.Z ∧ (i, j1) ∉ s.rej ∧ posVal I ω s.Z s.μ j1 < ((U0 : ℝ) : WithBot ℝ) := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hsub : (Finset.univ.filter fun j : Fin m =>
      ¬ ∃ i', partner s.μ j = some i' ∧ LikesPos I ω s.Z j i') ⊆
      (s.Z.filter fun p => p.1 = i).image Prod.snd := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    have hlt' := posVal_lt_of_not_happy I ω hG.inv hT hU hj
    by_cases hz : (i, j) ∈ s.Z
    · exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨hz, rfl⟩, rfl⟩
    · exfalso
      by_cases hr : (i, j) ∈ s.rej
      · exact absurd (hG.rejHappy i j hr hz) (not_lt.2 hlt'.le)
      · exact hcon j hz hr hlt'
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := s.Z.filter fun p => p.1 = i) (f := Prod.snd)
  unfold unhappyPositions at hunh
  unfold appCount at hlt
  omega
theorem R_card (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ) {s0 s : State n m} {k : ℕ}
    (hs0 : P2Start I ω s0 k) (hG : Good I ω V0 U0 s0 k s) :
    (Finset.univ.filter fun i : Fin n => ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ s.Z).card ≤
      (k - 1) * k := by
  have hP0 : (Finset.univ.filter fun j : Fin m => partner s0.μ j = none).card + 1 ≤ k :=
    hs0.unmatched_pos
  have hsub : (Finset.univ.filter fun i : Fin n => ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ s.Z)
      ⊆ (Finset.univ.filter fun j : Fin m => partner s0.μ j = none).biUnion
        (fun j' => (s.Z.filter fun p => p.2 = j').image Prod.fst) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨j', h1, h2⟩ := hi
    exact Finset.mem_biUnion.2 ⟨j', by simp [h1],
      Finset.mem_image.2 ⟨(i, j'), Finset.mem_filter.2 ⟨h2, rfl⟩, rfl⟩⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j' ∈ (Finset.univ.filter fun j : Fin m => partner s0.μ j = none),
          ((s.Z.filter fun p => p.2 = j').image Prod.fst).card := Finset.card_biUnion_le
    _ ≤ ∑ j' ∈ (Finset.univ.filter fun j : Fin m => partner s0.μ j = none), k :=
          Finset.sum_le_sum (fun j' _ => (Finset.card_image_le).trans (hG.posLe j'))
    _ = (Finset.univ.filter fun j : Fin m => partner s0.μ j = none).card * k := by simp
    _ ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
theorem k_arith (k : ℕ) (hk : 1 ≤ k) : (k - 1) * k + k ≤ k ^ 3 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (k' * k' * k'), Nat.zero_le (k' * k')]
theorem unhappy_ge (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ) (hV : ∀ i j, I.V i j = V0)
    {s0 s : State n m} {k : ℕ} (hs0 : P2Start I ω s0 k) (hG : Good I ω V0 U0 s0 k s)
    (hk : 1 ≤ k) (hunh : k ^ 3 ≤ unhappyPositions I ω s0) : k ≤ unhappyPositions I ω s := by
  have hR := R_card I ω V0 U0 hs0 hG
  have hN : (s.Z.filter fun p => p ∉ s0.Z ∧ LikeEachOther I ω s.Z p.1 p.2).card ≤
      (Finset.univ.filter fun i : Fin n => ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ s.Z).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
      obtain ⟨hz, hz0, _⟩ := hp
      obtain ⟨j', h1, h2⟩ := hG.newP0 p.1 p.2 hz hz0
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨j', h1, h2⟩
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      have hpq' : p.1 = q.1 := hpq
      have h2 : p.2 = q.2 := by
        rcases hG.mutM p.1 p.2 hp.2.2 with h1 | h1 <;> rcases hG.mutM q.1 q.2 hq.2.2 with h2 | h2
        · rw [hpq'] at h1; exact Option.some_injective _ (h1.symm.trans h2)
        · rw [hpq', h2.2.2.2.1] at h1; simp at h1
        · rw [← hpq', h1.2.2.2.1] at h2; simp at h2
        · rw [hpq'] at h1; exact (h2.unique h1).2
      exact Prod.ext hpq' h2
  have hHsub : (Finset.univ.filter fun j : Fin m =>
      ∃ i, partner s.μ j = some i ∧ LikesPos I ω s.Z j i) ⊆
      (Finset.univ.filter fun j : Fin m => ∃ i, partner s0.μ j = some i ∧ LikesPos I ω s0.Z j i) ∪
      (s.Z.filter fun p => p ∉ s0.Z ∧ LikeEachOther I ω s.Z p.1 p.2).image Prod.snd := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨i, hp, hz, hl⟩ := hj
    by_cases h0 : ∃ i, partner s0.μ j = some i ∧ LikesPos I ω s0.Z j i
    · exact Finset.mem_union_left _ (by simpa using h0)
    · apply Finset.mem_union_right
      have hμ : s.μ i = some j := (partner_eq_some_iff hG.inv.matching i j).1 hp
      have hli : I.V i j < ω.1 i j := by rw [hV]; exact hG.matchedLiked i j hμ
      have hz0 : (i, j) ∉ s0.Z := by
        intro hz0
        have hμ0 := (hs0.like_iff i j hz0).1 hli
        exact h0 ⟨i, (partner_eq_some_iff hs0.inv.matching i j).2 hμ0, hz0, hl⟩
      exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨hz, hz0, ⟨hz, hli⟩, ⟨hz, hl⟩⟩, rfl⟩
  have hc1 := Finset.card_le_card hHsub
  have hc2 := Finset.card_union_le
    (Finset.univ.filter fun j : Fin m => ∃ i, partner s0.μ j = some i ∧ LikesPos I ω s0.Z j i)
    ((s.Z.filter fun p => p ∉ s0.Z ∧ LikeEachOther I ω s.Z p.1 p.2).image Prod.snd)
  have hc3 := Finset.card_image_le
    (s := s.Z.filter fun p => p ∉ s0.Z ∧ LikeEachOther I ω s.Z p.1 p.2) (f := Prod.snd)
  have e1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j : Fin m => ∃ i, partner s.μ j = some i ∧ LikesPos I ω s.Z j i)
  have e0 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j : Fin m => ∃ i, partner s0.μ j = some i ∧ LikesPos I ω s0.Z j i)
  have ha := k_arith k hk
  unfold unhappyPositions at hunh ⊢
  generalize (k - 1) * k = c at *
  generalize k ^ 3 = d at *
  omega
theorem good_interview (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ)
    (hV : ∀ i j, I.V i j = V0) {s0 s : State n m} {k : ℕ}
    (hG : Good I ω V0 U0 s0 k s) {i : Fin n} {j : Fin m}
    (hinv' : Inv I ω { s with Z := insert (i, j) s.Z })
    (hsel : selectApplicant s = some i) (hpick : pickPosition I ω s i = some j)
    (hnz : (i, j) ∉ s.Z) (hpv : posVal I ω s.Z s.μ j < ((U0 : ℝ) : WithBot ℝ))
    (hB : ∀ j', (i, j') ∈ s.Z → (i, j') ∉ s.rej → ω.1 i j' ≤ V0)
    (hP0 : ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ insert (i, j) s.Z)
    (happ : appCount s.Z i < k) (hpos : posCount s.Z j < k) :
    Good I ω V0 U0 s0 k { s with Z := insert (i, j) s.Z } := by
  have hi : s.μ i = none := ((selectApplicant_eq_some_iff s i).1 hsel).1.1
  have hpv' : ∀ j', posVal I ω (insert (i, j) s.Z) s.μ j' = posVal I ω s.Z s.μ j' :=
    posVal_insert I ω hG.inv hi j
  have hnoPend : ∀ i' j', ¬ Pend I ω V0 U0 s i' j' := by
    intro i' j' hP
    have hii : i' = i := Option.some_injective _ (hP.1.symm.trans hsel)
    subst hii
    exact absurd hP.2.2.2.2.2
      (not_lt.2 (hB j' hP.2.2.1 (pickPosition_spec I ω s i' j' hP.2.1).1))
  have hPend : V0 < ω.1 i j → Pend I ω V0 U0 { s with Z := insert (i, j) s.Z } i j := by
    intro hl
    refine ⟨hsel, pick_after I ω V0 hV hpick hnz hl, Finset.mem_insert_self _ _, hi, ?_, hl⟩
    show posVal I ω (insert (i, j) s.Z) s.μ j < _
    rw [hpv']; exact hpv
  refine ⟨hinv', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp => Finset.mem_insert_of_mem (hG.z0 hp)
  · intro j'
    show _ ≤ posVal I ω (insert (i, j) s.Z) s.μ j'
    rw [hpv']; exact hG.pv0 j'
  · intro i' j' hz hl
    change (i', j') ∈ insert (i, j) s.Z at hz
    rcases Finset.mem_insert.1 hz with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inr (Or.inr (hPend hl))
    · rcases hG.liked i' j' h hl with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact absurd h1 (hnoPend _ _)
  · exact fun i' j' h => hG.matchedLiked i' j' h
  · intro i' j' hr hz
    have hz' : (i', j') ∉ s.Z := fun h => hz (Finset.mem_insert_of_mem h)
    show _ < posVal I ω (insert (i, j) s.Z) s.μ j'
    rw [hpv']; exact hG.rejHappy i' j' hr hz'
  · intro i' j' hm
    by_cases hp : (i', j') = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact Or.inr (hPend (by have := hm.1.2; rwa [hV] at this))
    · have hz : (i', j') ∈ s.Z := by
        have := hm.1.1; change (i', j') ∈ insert (i, j) s.Z at this
        exact (Finset.mem_insert.1 this).resolve_left hp
      have hm' : LikeEachOther I ω s.Z i' j' := ⟨⟨hz, hm.1.2⟩, ⟨hz, hm.2.2⟩⟩
      rcases hG.mutM i' j' hm' with h1 | h1
      · exact Or.inl h1
      · exact absurd h1 (hnoPend _ _)
  · intro i' j' hz hz0
    change (i', j') ∈ insert (i, j) s.Z at hz
    by_cases hs : (i', j') ∈ s.Z
    · obtain ⟨j'', h1, h2⟩ := hG.newP0 i' j' hs hz0
      exact ⟨j'', h1, Finset.mem_insert_of_mem h2⟩
    · have := (Finset.mem_insert.1 hz).resolve_right hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      exact hP0
  · intro j'
    show posCount (insert (i, j) s.Z) j' ≤ k
    unfold posCount
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun h' => hnz (Finset.mem_filter.1 h').1)]
      have hjj : j = j' := h
      subst hjj; unfold posCount at hpos; omega
    · exact hG.posLe j'
  · intro i'
    show appCount (insert (i, j) s.Z) i' ≤ k
    unfold appCount
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun h' => hnz (Finset.mem_filter.1 h').1)]
      have hii : i = i' := h
      subst hii; unfold appCount at happ; omega
    · exact hG.appLe i'
theorem good_reject (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ)
    (hU : ∀ j i, I.U j i = U0) {s0 s : State n m} {k : ℕ}
    (hG : Good I ω V0 U0 s0 k s) {i : Fin n} {j : Fin m}
    (hinv' : Inv I ω { s with rej := insert (i, j) s.rej })
    (hP : Pend I ω V0 U0 s i j)
    (hle : ((uZ I ω s.Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω s.Z s.μ j) :
    Good I ω V0 U0 s0 k { s with rej := insert (i, j) s.rej } := by
  refine ⟨hinv', hG.z0, hG.pv0, ?_, hG.matchedLiked, ?_, ?_, hG.newP0, hG.posLe, hG.appLe⟩
  · intro i' j' hz hl
    rcases hG.liked i' j' hz hl with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Finset.mem_insert_of_mem h1))
    · obtain ⟨rfl, rfl⟩ := hP.unique h1
      exact Or.inr (Or.inl (Finset.mem_insert_self _ _))
  · intro i' j' hr hz
    change (i', j') ∈ insert (i, j) s.rej at hr
    rcases Finset.mem_insert.1 hr with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact absurd hP.2.2.1 hz
    · exact hG.rejHappy i' j' h hz
  · intro i' j' hm
    rcases hG.mutM i' j' hm with h1 | h1
    · exact Or.inl h1
    · exfalso
      obtain ⟨rfl, rfl⟩ := hP.unique h1
      have hu : uZ I ω s.Z j' i' = ω.2 j' i' := by simp [uZ, hP.2.2.1]
      rw [hu] at hle
      have h2 := lt_of_le_of_lt hle hP.2.2.2.2.1
      have h3 : U0 < ω.2 j' i' := by have := hm.2.2; rwa [hU] at this
      exact absurd (WithBot.coe_lt_coe.1 h2) (not_lt.2 h3.le)
theorem mem_acceptRej (I : Instance n m) (ω : ValueTable n m) {s : State n m} (hs : Inv I ω s)
    {j : Fin m} {i' : Fin n} {j' : Fin m}
    (hr : (i', j') ∈ (match partner s.μ j with
      | none => s.rej
      | some i0 => insert (i0, j) s.rej)) :
    (i', j') ∈ s.rej ∨ (s.μ i' = some j ∧ j' = j) := by
  revert hr
  cases hp : partner s.μ j with
  | none => exact fun h => Or.inl h
  | some i0 =>
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inr ⟨(partner_eq_some_iff hs.matching i' j').1 hp, rfl⟩
    · exact Or.inl h
theorem good_accept (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ)
    (hU : ∀ j i, I.U j i = U0) {s0 s : State n m} {k : ℕ}
    (hG : Good I ω V0 U0 s0 k s) {i : Fin n} {j : Fin m}
    (hinv' : Inv I ω { s with
          μ := acceptInto s.μ i j
          rej := match partner s.μ j with
            | none => s.rej
            | some i' => insert (i', j) s.rej })
    (hmono : ∀ j', posVal I ω s.Z s.μ j' ≤ posVal I ω s.Z (acceptInto s.μ i j) j')
    (hrej : s.rej ⊆ (match partner s.μ j with
            | none => s.rej
            | some i' => insert (i', j) s.rej))
    (hP : Pend I ω V0 U0 s i j) :
    Good I ω V0 U0 s0 k { s with
          μ := acceptInto s.μ i j
          rej := match partner s.μ j with
            | none => s.rej
            | some i' => insert (i', j) s.rej } := by
  have hi : s.μ i = none := hP.2.2.2.1
  refine ⟨hinv', hG.z0, fun j' => (hG.pv0 j').trans (hmono j'), ?_, ?_, ?_, ?_, hG.newP0,
    hG.posLe, hG.appLe⟩
  · intro i' j' hz hl
    show acceptInto s.μ i j i' = some j' ∨ _
    by_cases hii : i' = i
    · subst hii
      by_cases hjj : j' = j
      · subst hjj; left; simp [acceptInto]
      · rcases hG.liked i' j' hz hl with h1 | h1 | h1
        · rw [hi] at h1; simp at h1
        · exact Or.inr (Or.inl (hrej h1))
        · exact absurd (hP.unique h1).2 hjj
    · rcases hG.liked i' j' hz hl with h1 | h1 | h1
      · by_cases hjj : j' = j
        · subst hjj
          right; left
          show (i', j') ∈ (match partner s.μ j' with
            | none => s.rej
            | some i0 => insert (i0, j') s.rej)
          rw [(partner_eq_some_iff hG.inv.matching i' j').2 h1]
          exact Finset.mem_insert_self _ _
        · left
          have : s.μ i' ≠ some j := by rw [h1]; simpa using hjj
          simp [acceptInto, hii, h1, hjj]
      · exact Or.inr (Or.inl (hrej h1))
      · exact absurd (hP.unique h1).1 hii
  · intro i' j' h
    change acceptInto s.μ i j i' = some j' at h
    unfold acceptInto at h
    split_ifs at h with h1 h2
    · subst h1
      have : j = j' := Option.some_injective _ h
      subst this; exact hP.2.2.2.2.2
    · exact hG.matchedLiked i' j' h
  · intro i' j' hr hz
    rcases mem_acceptRej I ω hG.inv hr with h | ⟨h, rfl⟩
    · exact (hG.rejHappy i' j' h hz).trans_le (hmono j')
    · exact absurd (hG.inv.matchedZ i' j' h) hz
  · intro i' j' hm
    show acceptInto s.μ i j i' = some j' ∨ _
    rcases hG.mutM i' j' hm with h1 | h1
    · have hii : i' ≠ i := by rintro rfl; rw [hi] at h1; simp at h1
      by_cases hjj : j' = j
      · subst hjj
        exfalso
        have hpv := posVal_matched I ω hG.inv h1
        have h3 : U0 < ω.2 j' i' := by have := hm.2.2; rwa [hU] at this
        have h4 := hP.2.2.2.2.1
        rw [hpv] at h4
        exact absurd (WithBot.coe_lt_coe.1 h4) (not_lt.2 h3.le)
      · left
        have : s.μ i' ≠ some j := by rw [h1]; simpa using hjj
        simp [acceptInto, hii, h1, hjj]
    · obtain ⟨rfl, rfl⟩ := hP.unique h1
      left; simp [acceptInto]
theorem good_step (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ) (hT : NoTie I ω)
    (hV : ∀ i j, I.V i j = V0) (hU : ∀ j i, I.U j i = U0) (hnm : n ≤ m)
    {s0 s s' : State n m} {k : ℕ} {e : StepInfo n m}
    (hs0 : P2Start I ω s0 k) (hk : 1 ≤ k) (hunh0 : k ^ 3 ≤ unhappyPositions I ω s0)
    (hG : Good I ω V0 U0 s0 k s)
    (hmA : ∀ i, appCount s.Z i = k → ∃ j, LikeEachOther I ω s.Z i j)
    (hmP : ∀ j, posCount s.Z j = k → ∃ i, LikeEachOther I ω s.Z i j)
    (hstep : step I ω s = some (e, s')) : Good I ω V0 U0 s0 k s' := by
  have hunh := unhappy_ge I ω V0 U0 hV hs0 hG hk hunh0
  have hinv' := step_inv I ω hG.inv hstep
  have hmono := step_posVal_mono I ω hG.inv hstep
  have hsub := step_Z_sub I ω hstep
  obtain ⟨hsel, hpick, hcases⟩ := step_cases I ω s e s' hstep
  obtain ⟨i, j, act⟩ := e
  simp only at hsel hpick hcases
  have hact := ((selectApplicant_eq_some_iff s i).1 hsel).1
  have hspec := pickPosition_spec I ω s i j hpick
  by_cases hA : ∃ j', (i, j') ∈ s.Z ∧ (i, j') ∉ s.rej ∧ V0 < ω.1 i j'
  · obtain ⟨j', hz', hr', hl'⟩ := hA
    have hP' : Pend I ω V0 U0 s i j' := by
      rcases hG.liked i j' hz' hl' with h | h | h
      · rw [hact.1] at h; simp at h
      · exact absurd h hr'
      · exact h
    have hjj : j' = j := Option.some_injective _ (hP'.2.1.symm.trans hpick)
    subst hjj
    rcases hcases with ⟨_, hnz, _, _⟩ | ⟨_, hle, _, hs'⟩ | ⟨_, _, _, hs'⟩
    · exact absurd hP'.2.2.1 hnz
    · subst hs'; exact good_reject I ω V0 U0 hU hG hinv' hP' hle
    · subst hs'; exact good_accept I ω V0 U0 hU hG hinv' hmono hsub.2 hP'
  · have hB : ∀ j', (i, j') ∈ s.Z → (i, j') ∉ s.rej → ω.1 i j' ≤ V0 :=
      fun j' hz hr => not_lt.1 (fun hl => hA ⟨j', hz, hr, hl⟩)
    have hnoPend : ∀ i' j', ¬ Pend I ω V0 U0 s i' j' := by
      intro i' j' hP
      have hii : i' = i := Option.some_injective _ (hP.1.symm.trans hsel)
      subst hii
      exact absurd hP.2.2.2.2.2
        (not_lt.2 (hB j' hP.2.2.1 (pickPosition_spec I ω s i' j' hP.2.1).1))
    have hnomut : ∀ j', ¬ LikeEachOther I ω s.Z i j' := by
      intro j' hm
      rcases hG.mutM i j' hm with h | h
      · rw [hact.1] at h; simp at h
      · exact hnoPend _ _ h
    have hlt : appCount s.Z i < k := lt_of_le_of_ne (hG.appLe i)
      (fun h => by obtain ⟨j', hj'⟩ := hmA i h; exact hnomut j' hj')
    obtain ⟨j1, hz1, hr1, hpv1⟩ := exists_fresh I ω V0 U0 hT hU hG hunh hlt
    have hv1 : vZ I ω s.Z i j1 = V0 := by simp [vZ, hz1, hV]
    have htop := hspec.2.1 j1 hr1
    have hnz : (i, j) ∉ s.Z := by
      intro hz
      have h1 : vZ I ω s.Z i j = ω.1 i j := by simp [vZ, hz]
      have h2 := hB j hz hspec.1
      have h3 : ω.1 i j ≠ V0 := by have := (hT i j).1; rwa [hV] at this
      rw [hv1, h1] at htop
      exact h3 (le_antisymm h2 htop)
    have hvj : vZ I ω s.Z i j = V0 := by simp [vZ, hnz, hV]
    have hpvj : posVal I ω s.Z s.μ j < ((U0 : ℝ) : WithBot ℝ) :=
      lt_of_le_of_lt (hspec.2.2.1 j1 hr1 (hv1.trans hvj.symm)) hpv1
    have hpos : posCount s.Z j < k := by
      refine lt_of_le_of_ne (hG.posLe j) (fun h => ?_)
      obtain ⟨i', hi'⟩ := hmP j h
      rcases hG.mutM i' j hi' with h1 | h1
      · have hpv := posVal_matched I ω hG.inv h1
        have h3 : U0 < ω.2 j i' := by have := hi'.2.2; rwa [hU] at this
        rw [hpv] at hpvj
        exact absurd (WithBot.coe_lt_coe.1 hpvj) (not_lt.2 h3.le)
      · exact hnoPend _ _ h1
    have hP0 : ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ insert (i, j) s.Z := by
      by_cases hex : ∃ j', partner s.μ j' = none ∧ (i, j') ∉ s.Z
      · obtain ⟨j', hp', hz'⟩ := hex
        have hbot : posVal I ω s.Z s.μ j' = ⊥ := by simp [posVal, hp']
        have hr' : (i, j') ∉ s.rej := fun hr => by
          have := hG.rejHappy i j' hr hz'; rw [hbot] at this; exact absurd this not_lt_bot
        have hv' : vZ I ω s.Z i j' = V0 := by simp [vZ, hz', hV]
        have hle := hspec.2.2.1 j' hr' (hv'.trans hvj.symm)
        rw [hbot, le_bot_iff] at hle
        have hp0 := hG.pv0 j
        rw [hle, le_bot_iff] at hp0
        exact ⟨j, partner_none_of_posVal_bot I ω _ _ hp0, Finset.mem_insert_self _ _⟩
      · obtain ⟨j'', hj''⟩ := exists_unmatched_pos hnm hG.inv.matching hact.1
        have hz'' : (i, j'') ∈ s.Z := by by_contra h; exact hex ⟨j'', hj'', h⟩
        have hbot : posVal I ω s.Z s.μ j'' = ⊥ := by simp [posVal, hj'']
        have hp0 := hG.pv0 j''
        rw [hbot, le_bot_iff] at hp0
        exact ⟨j'', partner_none_of_posVal_bot I ω _ _ hp0, Finset.mem_insert_of_mem hz''⟩
    rcases hcases with ⟨_, _, _, hs'⟩ | ⟨_, hle, _, _⟩ | ⟨_, hz, _, _⟩
    · subst hs'
      exact good_interview I ω V0 U0 hV hG hinv' hsel hpick hnz hpvj hB hP0 hlt hpos
    · exfalso
      have hu : uZ I ω s.Z j i = U0 := by simp [uZ, hnz, hU]
      rw [hu] at hle
      exact absurd (lt_of_le_of_lt hle hpvj) (lt_irrefl _)
    · exact absurd hz hnz
theorem good_all (I : Instance n m) (ω : ValueTable n m) (V0 U0 : ℝ) (hT : NoTie I ω)
    (hV : ∀ i j, I.V i j = V0) (hU : ∀ j i, I.U j i = U0) (hnm : n ≤ m)
    {s0 : State n m} {k : ℕ} (hs0 : P2Start I ω s0 k) (hk : 1 ≤ k)
    (hunh0 : k ^ 3 ≤ unhappyPositions I ω s0)
    (hmut : EventualMutualHappy I ω (stateAt I ω s0) k) (t : ℕ) :
    Good I ω V0 U0 s0 k (stateAt I ω s0 t) := by
  induction t with
  | zero => exact good_init I ω V0 U0 hV hs0
  | succ t ih =>
    have hst : stateAt I ω s0 (t + 1) = match step I ω (stateAt I ω s0 t) with
        | none => stateAt I ω s0 t
        | some (_, s') => s' := rfl
    rw [hst]
    cases h : step I ω (stateAt I ω s0 t) with
    | none => exact ih
    | some p =>
      obtain ⟨e, s'⟩ := p
      exact good_step I ω V0 U0 hT hV hU hnm hs0 hk hunh0 ih (hmut.1 t) (hmut.2 t) h
end DetB
theorem alg1_after_t0 (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m) (k : ℕ)
    (hk : 1 ≤ k) (ω : ValueTable n m) (hT : NoTie I ω) (s0 : State n m) (hs0 : P2Start I ω s0 k)
    (hunh : k ^ 3 ≤ unhappyPositions I ω s0)
    (hmut : EventualMutualHappy I ω (stateAt I ω s0) k) :
    (finalState I ω s0).Z.card ≤ s0.Z.card + k ^ 2 * (k - 1) ∧
    (∀ i, appCount (finalState I ω s0).Z i ≤ k) ∧
    (∀ j, posCount (finalState I ω s0).Z j ≤ k) ∧
    (∀ i, ∃ j, (finalState I ω s0).μ i = some j ∧ LikesApp I ω (finalState I ω s0).Z i j) := by
  obtain ⟨⟨V0, hV⟩, ⟨U0, hU⟩⟩ := hI
  have hG := DetB.good_all I ω V0 U0 hT hV hU hnm hs0 hk hunh hmut (fuel1 n m)
  have hfin : finalState I ω s0 = stateAt I ω s0 (fuel1 n m) := rfl
  rw [hfin]
  have hunhF := DetB.unhappy_ge I ω V0 U0 hV hs0 hG hk hunh
  refine ⟨?_, hG.appLe, hG.posLe, ?_⟩
  · have hR := DetB.R_card I ω V0 U0 hs0 hG
    have hsub : (stateAt I ω s0 (fuel1 n m)).Z \ s0.Z ⊆
        (Finset.univ.filter fun i : Fin n =>
          ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ (stateAt I ω s0 (fuel1 n m)).Z).biUnion
          (fun i => (stateAt I ω s0 (fuel1 n m)).Z.filter fun p => p.1 = i) := by
      intro p hp
      obtain ⟨hz, hz0⟩ := Finset.mem_sdiff.1 hp
      obtain ⟨j', h1, h2⟩ := hG.newP0 p.1 p.2 hz hz0
      have hmem : p.1 ∈ (Finset.univ.filter fun i : Fin n =>
          ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ (stateAt I ω s0 (fuel1 n m)).Z) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, j', h1, h2⟩
      exact Finset.mem_biUnion.2 ⟨p.1, hmem, Finset.mem_filter.2 ⟨hz, rfl⟩⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hc2 : (∑ i ∈ (Finset.univ.filter fun i : Fin n =>
          ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ (stateAt I ω s0 (fuel1 n m)).Z),
          ((stateAt I ω s0 (fuel1 n m)).Z.filter fun p => p.1 = i).card) ≤
        (Finset.univ.filter fun i : Fin n =>
          ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ (stateAt I ω s0 (fuel1 n m)).Z).card * k := by
      calc _ ≤ ∑ i ∈ (Finset.univ.filter fun i : Fin n =>
              ∃ j', partner s0.μ j' = none ∧ (i, j') ∈ (stateAt I ω s0 (fuel1 n m)).Z), k :=
            Finset.sum_le_sum (fun i _ => hG.appLe i)
        _ = _ := by simp
    have he := Finset.card_sdiff_add_card_eq_card hG.z0
    have hk2 : (k - 1) * k * k = k ^ 2 * (k - 1) := by ring
    have h3 := Nat.mul_le_mul_right k hR
    have h4 : ((stateAt I ω s0 (fuel1 n m)).Z \ s0.Z).card ≤ k ^ 2 * (k - 1) := by
      rw [← hk2]; exact (hc.trans hc2).trans h3
    generalize k ^ 2 * (k - 1) = c at *
    omega
  · intro i
    have hstop : step I ω (stateAt I ω s0 (fuel1 n m)) = none := terminates_of_inv I ω hs0.inv
    have hna := (step_eq_none_iff I ω _).1 hstop i
    cases hμ : (stateAt I ω s0 (fuel1 n m)).μ i with
    | some j =>
      refine ⟨j, rfl, hG.inv.matchedZ i j hμ, ?_⟩
      rw [hV]; exact hG.matchedLiked i j hμ
    | none =>
      exfalso; apply hna; refine ⟨hμ, ?_⟩
      by_cases hm : ∃ j', LikeEachOther I ω (stateAt I ω s0 (fuel1 n m)).Z i j'
      · obtain ⟨j', hj'⟩ := hm
        rcases hG.mutM i j' hj' with h | h
        · rw [hμ] at h; simp at h
        · exact ⟨j', (pickPosition_spec I ω _ i j' h.2.1).1⟩
      · have hlt : appCount (stateAt I ω s0 (fuel1 n m)).Z i < k :=
          lt_of_le_of_ne (hG.appLe i) (fun h => hm (hmut.1 _ i h))
        obtain ⟨j1, -, hr1, -⟩ := DetB.exists_fresh I ω V0 U0 hT hU hG hunhF hlt
        exact ⟨j1, hr1⟩
end InterviewSched

end IS_DetB

section IS_DetC
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
namespace DetC
variable {n m : ℕ}
theorem card_filter_val_lt (c : ℕ) :
    (Finset.univ.filter fun i : Fin n => i.val < c).card = min n c := by
  have h : (Finset.univ.filter fun i : Fin n => i.val < c).map Fin.valEmbedding =
      Finset.range (min n c) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_range, lt_min_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨i.isLt, hi⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, Finset.card_range]
theorem card_parallel : (alg2Parallel n m).card = min n (m - (alg2K n m - 1)) := by
  unfold alg2Parallel
  rw [card_filter_val_lt]
  exact min_eq_right (min_le_left _ _)
theorem K_ge (n m : ℕ) : m - n + 1 ≤ alg2K n m := le_max_right _ _
theorem mem_matchingList {M : Finset (Fin n × Fin m)}
    (hM : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) (p : Fin n × Fin m) :
    p ∈ matchingList M ↔ p ∈ M := by
  unfold matchingList
  simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨i, j, hj, rfl⟩
    have := List.find?_some hj
    simpa using this
  · intro hp
    obtain ⟨i, j⟩ := p
    refine ⟨i, ?_⟩
    cases h : (List.finRange m).find? (fun j' => decide ((i, j') ∈ M)) with
    | none =>
      rw [List.find?_eq_none] at h
      exact absurd (by simpa using hp) (h j (List.mem_finRange j))
    | some j' =>
      have := List.find?_some h
      have hj' : (i, j') ∈ M := by simpa using this
      exact ⟨j', rfl, hM _ hj' _ hp rfl⟩
theorem nodup_matchingList (M : Finset (Fin n × Fin m)) : (matchingList M).Nodup := by
  unfold matchingList
  refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
  intro a a' b ha ha'
  simp only [Option.mem_def, Option.map_eq_some_iff] at ha ha'
  obtain ⟨j, -, rfl⟩ := ha
  obtain ⟨j', -, h⟩ := ha'
  exact (congrArg Prod.fst h).symm
theorem ie_cons (ph it : ℕ) (p : Fin n × Fin m) (ps : List (Fin n × Fin m)) (s : State n m) :
    interviewEntries ph it (p :: ps) s =
      (⟨⟨p.1, p.2, Act.interview⟩, s, { s with Z := insert p s.Z }, ph, it⟩ ::
        (interviewEntries ph it ps { s with Z := insert p s.Z }).1,
        (interviewEntries ph it ps { s with Z := insert p s.Z }).2) := rfl
theorem ie_final (ph it : ℕ) : ∀ (ps : List (Fin n × Fin m)) (s : State n m),
    (interviewEntries ph it ps s).2 = { s with Z := s.Z ∪ ps.toFinset }
  | [], s => by cases s; simp [interviewEntries]
  | p :: ps, s => by
    rw [ie_cons, ie_final ph it ps]
    cases s
    simp [Finset.insert_union, Finset.union_insert]
theorem ie_entries (ph it : ℕ) : ∀ (ps : List (Fin n × Fin m)) (s : State n m),
    ∀ e ∈ (interviewEntries ph it ps s).1, ∃ pre p post, ps = pre ++ p :: post ∧
      e.before = { s with Z := s.Z ∪ pre.toFinset } ∧
      e.after = { s with Z := insert p (s.Z ∪ pre.toFinset) }
  | [], s, e, he => by simp [interviewEntries] at he
  | p :: ps, s, e, he => by
    rw [ie_cons] at he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨[], p, ps, rfl, by cases s; simp, by cases s; simp⟩
    · obtain ⟨pre, q, post, hps, hb, ha⟩ := ie_entries ph it ps _ e he
      refine ⟨p :: pre, q, post, by simp [hps], ?_, ?_⟩
      · rw [hb]; cases s; simp [Finset.insert_union, Finset.union_insert]
      · rw [ha]; cases s; simp [Finset.insert_union, Finset.union_insert]
theorem ie_last (ph it : ℕ) : ∀ (ps : List (Fin n × Fin m)) (s : State n m), ps ≠ [] →
    ∃ e ∈ (interviewEntries ph it ps s).1, e.after = (interviewEntries ph it ps s).2
  | [], _, h => absurd rfl h
  | [p], s, _ => by rw [ie_cons]; simp [interviewEntries]
  | p :: q :: ps, s, _ => by
    obtain ⟨e, he, h⟩ := ie_last ph it (q :: ps) { s with Z := insert p s.Z } (List.cons_ne_nil _ _)
    rw [ie_cons]
    exact ⟨e, List.mem_cons_of_mem _ he, h⟩
theorem de_succ (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (ph it f : ℕ)
    (x : State n m) :
    daEntries I ω L ph it (f + 1) x =
      match daStep I ω L x with
      | none => ([], x)
      | some (e, x') =>
        (⟨e, x, x', ph, it⟩ :: (daEntries I ω L ph it f x').1, (daEntries I ω L ph it f x').2) :=
  rfl
theorem de_inv (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (ph it : ℕ)
    (R : State n m → Prop) (hR : ∀ x e x', R x → daStep I ω L x = some (e, x') → R x') :
    ∀ f x, R x → R (daEntries I ω L ph it f x).2 ∧
      ∀ e ∈ (daEntries I ω L ph it f x).1, R e.before ∧ R e.after
  | 0, x, hx => by simp [daEntries, hx]
  | f + 1, x, hx => by
    rw [de_succ]
    cases h : daStep I ω L x with
    | none => simp [hx]
    | some r =>
      obtain ⟨e, x'⟩ := r
      have hx' := hR x e x' hx h
      obtain ⟨h1, h2⟩ := de_inv I ω L ph it R hR f x' hx'
      refine ⟨h1, ?_⟩
      intro e' he'
      simp only [List.mem_cons] at he'
      rcases he' with rfl | he'
      · exact ⟨hx, hx'⟩
      · exact h2 e' he'
theorem de_term (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (ph it : ℕ)
    (R : State n m → Prop) (meas : State n m → ℕ)
    (hR : ∀ x e x', R x → daStep I ω L x = some (e, x') → R x' ∧ meas x' < meas x) :
    ∀ f x, R x → meas x ≤ f → daStep I ω L (daEntries I ω L ph it f x).2 = none
  | 0, x, hx, hm => by
    simp only [daEntries]
    cases h : daStep I ω L x with
    | none => rfl
    | some r =>
      obtain ⟨e, x'⟩ := r
      have := (hR x e x' hx h).2
      omega
  | f + 1, x, hx, hm => by
    rw [de_succ]
    cases h : daStep I ω L x with
    | none => simpa using h
    | some r =>
      obtain ⟨e, x'⟩ := r
      obtain ⟨hx', hlt⟩ := hR x e x' hx h
      exact de_term I ω L ph it R meas hR f x' hx' (by omega)
theorem de_last (I : Instance n m) (ω : ValueTable n m) (L : PrefLists n m) (ph it : ℕ) :
    ∀ f x, (daEntries I ω L ph it f x).2 = x ∨
      ∃ e ∈ (daEntries I ω L ph it f x).1, e.after = (daEntries I ω L ph it f x).2
  | 0, x => by simp [daEntries]
  | f + 1, x => by
    rw [de_succ]
    cases h : daStep I ω L x with
    | none => simp
    | some r =>
      obtain ⟨e, x'⟩ := r
      rcases de_last I ω L ph it f x' with h1 | ⟨e', he', h2⟩
      · right; exact ⟨_, List.mem_cons_self .., h1.symm⟩
      · right; exact ⟨e', List.mem_cons_of_mem _ he', h2⟩
structure Good (I : Instance n m) (ω : ValueTable n m) (s : State n m) (c : ℕ) : Prop where
  rej : s.rej = ∅
  matching : IsMatching s.μ
  matchedZ : ∀ i j, s.μ i = some j → (i, j) ∈ s.Z
  like_iff : ∀ i j, (i, j) ∈ s.Z → (I.V i j < ω.1 i j ↔ s.μ i = some j)
  nonA_mu : ∀ i, i ∉ alg2Parallel n m → s.μ i = none
  nonA_Z : ∀ i, i ∉ alg2Parallel n m → ∀ j, (i, j) ∉ s.Z
  cnt_le : ∀ i, appCount s.Z i ≤ c
  cnt_pend : ∀ i ∈ alg2Parallel n m, s.μ i = none → appCount s.Z i = c
  c_le : c ≤ alg2K n m
def PD (I : Instance n m) (ω : ValueTable n m) (x : State n m) : Prop :=
  ∀ i, appCount x.Z i = alg2K n m → HasLike I ω x.Z i
def Q (I : Instance n m) (ω : ValueTable n m) (e : Entry n m) : Prop :=
  (e.after.Z = e.before.Z ∨ ∃ p, p ∉ e.before.Z ∧ e.after.Z = insert p e.before.Z) ∧
  ∀ p, p ∉ e.before.Z → e.after.Z = insert p e.before.Z →
    ¬ HasLike I ω e.before.Z p.1 ∧ ∀ i, (i, p.2) ∈ e.before.Z → ¬ I.V i p.2 < ω.1 i p.2
theorem Good.noLike {I : Instance n m} {ω : ValueTable n m} {s : State n m} {c : ℕ}
    (hG : Good I ω s c) {i : Fin n} (h : s.μ i = none) : ¬ HasLike I ω s.Z i := by
  rintro ⟨j, hj, hl⟩
  simp [(hG.like_iff i j hj).1 hl] at h
theorem Good.dislike {I : Instance n m} {ω : ValueTable n m} {s : State n m} {c : ℕ}
    (hG : Good I ω s c) {i : Fin n} (h : s.μ i = none) {j : Fin m} (hj : (i, j) ∈ s.Z) :
    ¬ I.V i j < ω.1 i j := fun hl => hG.noLike h ⟨j, hj, hl⟩
theorem pos_m_of_mem {i : Fin n} (h : i ∈ alg2Parallel n m) : 0 < m := by
  unfold alg2Parallel at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff] at h
  omega
theorem K_le_m_of_mem {i : Fin n} (h : i ∈ alg2Parallel n m) : alg2K n m ≤ m := by
  have hK := K_ge n m
  unfold alg2Parallel at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff] at h
  omega
theorem mem_pending {s : State n m} (hr : s.rej = ∅) (i : Fin n) :
    i ∈ pendingApplicants s ↔ i ∈ alg2Parallel n m ∧ s.μ i = none := by
  unfold pendingApplicants IsActive
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hA, hμ, _⟩; exact ⟨hA, hμ⟩
  · rintro ⟨hA, hμ⟩
    exact ⟨hA, hμ, ⟨⟨0, pos_m_of_mem hA⟩, by simp [hr]⟩⟩
theorem mem_E (I : Instance n m) (ω : ValueTable n m) (s : State n m) (A : Finset (Fin n))
    (p : Fin n × Fin m) :
    p ∈ interviewGraph I ω s A ↔
      p.1 ∈ A ∧ partner s.μ p.2 = none ∧ p.2 ∈ topPositions I ω s p.1 ∧ p ∉ s.Z := by
  simp [interviewGraph]
theorem appCount_eq_card (Z : InterviewSet n m) (i : Fin n) :
    appCount Z i = (Finset.univ.filter fun j => (i, j) ∈ Z).card := by
  unfold appCount
  symm
  apply Finset.card_bij (fun j _ => (i, j))
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  · intro a _ b _ h; simpa using h
  · intro p hp
    simp only [Finset.mem_filter] at hp
    refine ⟨p.2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hp.2]; exact hp.1
    · rw [← hp.2]
theorem hall (I : Instance n m) (ω : ValueTable n m) (s : State n m) (c : ℕ) (V0 : ℝ)
    (hG : Good I ω s c) (hV : ∀ i j, I.V i j = V0) (hPs : PD I ω s)
    (hne : (pendingApplicants s).Nonempty) :
    ∃ M0, IsGraphMatching (interviewGraph I ω s (pendingApplicants s)) M0 ∧
      M0.card = (pendingApplicants s).card := by
  set P := pendingApplicants s with hPdef
  have hc : c < alg2K n m := by
    obtain ⟨i0, hi0⟩ := hne
    obtain ⟨hA, hμ⟩ := (mem_pending hG.rej i0).1 hi0
    have h1 := hG.cnt_pend i0 hA hμ
    rcases lt_or_eq_of_le hG.c_le with h | h
    · exact h
    · exact absurd (hPs i0 (by rw [h1, h])) (hG.noLike hμ)
  set N : Fin n → Finset (Fin m) := fun i =>
    Finset.univ.filter fun j => (i, j) ∈ interviewGraph I ω s P with hN
  have hdeg : ∀ i ∈ P, P.card ≤ (N i).card := by
    intro i hi
    obtain ⟨hA, hμ⟩ := (mem_pending hG.rej i).1 hi
    set U := Finset.univ.filter fun j : Fin m => partner s.μ j = none ∧ (i, j) ∉ s.Z
    have hUsub : U ⊆ N i := by
      intro j hj
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_E]
      refine ⟨hi, hj.1, ?_, hj.2⟩
      simp only [topPositions, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simp [hG.rej], fun j' _ => ?_⟩
      unfold vZ
      rw [if_neg hj.2]
      by_cases h' : (i, j') ∈ s.Z
      · rw [if_pos h']
        have := hG.dislike hμ h'
        rw [hV] at this; rw [hV]; exact not_lt.1 this
      · rw [if_neg h', hV, hV]
    set Free := Finset.univ.filter fun j : Fin m => partner s.μ j = none
    set Iv := Finset.univ.filter fun j : Fin m => (i, j) ∈ s.Z
    have h1 : Free.card ≤ U.card + Iv.card := by
      calc Free.card ≤ (U ∪ Iv).card := by
            apply Finset.card_le_card
            intro j hj
            simp only [Free, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            by_cases h' : (i, j) ∈ s.Z
            · exact Finset.mem_union_right _ (by simp [Iv, h'])
            · exact Finset.mem_union_left _ (by simp [U, hj, h'])
        _ ≤ U.card + Iv.card := Finset.card_union_le _ _
    have hIv : Iv.card = c := by
      rw [← hG.cnt_pend i hA hμ, appCount_eq_card]
    set Mp := Finset.univ.filter fun j : Fin m => ¬ partner s.μ j = none
    have hFM : Free.card + Mp.card = m := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    set MA := Finset.univ.filter fun i' : Fin n => s.μ i' ≠ none
    have hMp : Mp.card ≤ MA.card := by
      apply Finset.card_le_card_of_injOn (fun j => (partner s.μ j).getD i)
      · intro j hj
        simp only [Mp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hj
        simp only [MA, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, ha,
          Option.getD_some]
        rw [(partner_eq_some_iff hG.matching a j).1 ha]; simp
      · intro j1 hj1 j2 hj2 h
        simp only [Mp, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj1 hj2
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hj1
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hj2
        simp only [ha, hb, Option.getD_some] at h
        subst h
        have e1 := (partner_eq_some_iff hG.matching a j1).1 ha
        have e2 := (partner_eq_some_iff hG.matching a j2).1 hb
        rw [e1] at e2; exact Option.some_injective _ e2
    have hMA : MA.card + P.card ≤ (alg2Parallel n m).card := by
      rw [← Finset.card_union_of_disjoint]
      · apply Finset.card_le_card
        intro a ha
        rcases Finset.mem_union.1 ha with ha | ha
        · simp only [MA, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          by_contra hn; exact ha (hG.nonA_mu a hn)
        · exact ((mem_pending hG.rej a).1 ha).1
      · rw [Finset.disjoint_left]
        intro a ha hb
        simp only [MA, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha ((mem_pending hG.rej a).1 hb).2
    have hAc := card_parallel (n := n) (m := m)
    have hKm := K_le_m_of_mem hA
    have hP1 : 1 ≤ P.card := Finset.card_pos.2 ⟨i, hi⟩
    have hUN := Finset.card_le_card hUsub
    omega
  obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun x : P => N x.1)).1 (by
      intro S
      rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
      · simp
      · calc S.card ≤ (Finset.univ : Finset P).card := Finset.card_le_univ S
          _ = P.card := by simp
          _ ≤ (N x.1).card := hdeg x.1 x.2
          _ ≤ (S.biUnion fun x : P => N x.1).card :=
            Finset.card_le_card (Finset.subset_biUnion_of_mem (fun x : P => N x.1) hx))
  refine ⟨Finset.univ.image (fun x : P => (x.1, f x)), ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp
    obtain ⟨x, rfl⟩ := hp
    have := hfm x
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  · intro p hp q hq hpq
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp hq
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    have : x = y := by
      rcases hpq with h | h
      · exact Subtype.ext h
      · exact hf h
    rw [this]
  · rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_coe]
    intro x y h
    exact Subtype.ext (congrArg Prod.fst h)
theorem round_M (I : Instance n m) (ω : ValueTable n m) (s : State n m) (c : ℕ) (V0 : ℝ)
    (hG : Good I ω s c) (hV : ∀ i j, I.V i j = V0) (hPs : PD I ω s)
    (hne : (pendingApplicants s).Nonempty) (M : Finset (Fin n × Fin m))
    (hMg : IsGraphMatching (interviewGraph I ω s (pendingApplicants s)) M)
    (hMmax : ∀ M', IsGraphMatching (interviewGraph I ω s (pendingApplicants s)) M' →
      M'.card ≤ M.card) :
    M.card = (pendingApplicants s).card ∧
    (∀ p ∈ M, p.1 ∈ pendingApplicants s ∧ partner s.μ p.2 = none ∧ p ∉ s.Z) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) ∧
    (∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q) ∧
    (∀ i ∈ pendingApplicants s, ∃ j, (i, j) ∈ M) := by
  have hE : ∀ p ∈ M, p.1 ∈ pendingApplicants s ∧ partner s.μ p.2 = none ∧ p ∉ s.Z := by
    intro p hp
    have := (mem_E I ω s _ p).1 (hMg.1 hp)
    exact ⟨this.1, this.2.1, this.2.2.2⟩
  have h1 : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q := fun p hp q hq h => hMg.2 p hp q hq (Or.inl h)
  have h2 : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q := fun p hp q hq h => hMg.2 p hp q hq (Or.inr h)
  have hle : M.card ≤ (pendingApplicants s).card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro p hp; exact (hE p hp).1
    · intro p hp q hq h; exact h1 p hp q hq h
  obtain ⟨M0, hM0, hM0c⟩ := hall I ω s c V0 hG hV hPs hne
  have hcard : M.card = (pendingApplicants s).card := le_antisymm hle (hM0c ▸ hMmax M0 hM0)
  refine ⟨hcard, hE, h1, h2, ?_⟩
  have himg : M.image Prod.fst = pendingApplicants s := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
      exact (hE p hp).1
    · rw [Finset.card_image_of_injOn (fun p hp q hq h => h1 p hp q hq h), hcard]
  intro i hi
  rw [← himg] at hi
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hi
  exact ⟨p.2, hp⟩
def RI (I : Instance n m) (ω : ValueTable n m) (s : State n m) (M : Finset (Fin n × Fin m))
    (x : State n m) : Prop :=
  x.Z = s.Z ∪ M ∧ x.rej = ∅ ∧ ∀ i, x.μ i = s.μ i ∨
    (s.μ i = none ∧ ∃ j, (i, j) ∈ M ∧ I.V i j < ω.1 i j ∧ x.μ i = some j)
noncomputable def meas (I : Instance n m) (ω : ValueTable n m) (M : Finset (Fin n × Fin m))
    (x : State n m) : ℕ :=
  (Finset.univ.filter fun i => x.μ i = none ∧ ∃ j, (i, j) ∈ M ∧ I.V i j < ω.1 i j).card
theorem appCount_union_le (Z M : Finset (Fin n × Fin m)) (i : Fin n)
    (h1 : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) :
    appCount (Z ∪ M) i ≤ appCount Z i + 1 := by
  unfold appCount
  rw [Finset.filter_union]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  exact h1 a ha.1 b hb.1 (ha.2.trans hb.2.symm)
theorem da_step (I : Instance n m) (ω : ValueTable n m) (s : State n m) (c : ℕ) (V0 : ℝ)
    (hG : Good I ω s c) (hV : ∀ i j, I.V i j = V0) (hT : NoTie I ω) (hPs : PD I ω s)
    (M : Finset (Fin n × Fin m))
    (hE : ∀ p ∈ M, p.1 ∈ pendingApplicants s ∧ partner s.μ p.2 = none ∧ p ∉ s.Z)
    (h1 : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) (h2 : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)
    (hall : ∀ i ∈ pendingApplicants s, ∃ j, (i, j) ∈ M)
    (hP1 : PD I ω { s with Z := s.Z ∪ M }) :
    ∀ x e x', RI I ω s M x → daStep I ω (truncatedLists I ω (s.Z ∪ M)) x = some (e, x') →
      RI I ω s M x' ∧ meas I ω M x' < meas I ω M x := by
  intro x e x' hx h
  obtain ⟨hxZ, hxr, hxμ⟩ := hx
  have hc := daStep_cases I ω _ x e x' h
  rcases e with ⟨i, j, act⟩
  dsimp only at hc
  obtain ⟨hμi, hL, -, hmax, hbr⟩ := hc
  have hL' : (i, j) ∈ s.Z ∪ M ∧ ∀ j', (i, j') ∉ s.Z ∪ M → RanksAbove I ω (s.Z ∪ M) i j j' := by
    simpa [truncatedLists] using hL
  have hsi : s.μ i = none := by
    rcases hxμ i with h | ⟨h, _⟩
    · rw [← h]; exact hμi
    · exact h
  have hiA : i ∈ alg2Parallel n m := by
    by_contra hn
    rcases Finset.mem_union.1 hL'.1 with h | h
    · exact hG.nonA_Z i hn j h
    · exact hn ((mem_pending hG.rej i).1 (hE _ h).1).1
  have hiP : i ∈ pendingApplicants s := (mem_pending hG.rej i).2 ⟨hiA, hsi⟩
  obtain ⟨jn, hjn⟩ := hall i hiP
  have hci := hG.cnt_pend i hiA hsi
  have hcK : c < alg2K n m := by
    rcases lt_or_eq_of_le hG.c_le with h | h
    · exact h
    · exact absurd (hPs i (by rw [hci, h])) (hG.noLike hsi)
  have hKm := K_le_m_of_mem hiA
  have hcnt := appCount_union_le s.Z M i h1
  have hfull : (∀ j', (i, j') ∈ s.Z ∪ M) → HasLike I ω (s.Z ∪ M) i := by
    intro hall'
    have hm : m ≤ appCount (s.Z ∪ M) i := by
      rw [appCount_eq_card]
      have : (Finset.univ.filter fun j' => (i, j') ∈ s.Z ∪ M) = Finset.univ := by
        ext j'; simp [hall']
      rw [this, Finset.card_univ, Fintype.card_fin]
    exact hP1 i (show appCount (s.Z ∪ M) i = alg2K n m by omega)
  have hlike_jn : I.V i jn < ω.1 i jn := by
    by_contra hd
    have hno : ¬ HasLike I ω (s.Z ∪ M) i := by
      rintro ⟨j', hj', hl⟩
      rcases Finset.mem_union.1 hj' with h | h
      · exact hG.dislike hsi h hl
      · have := h1 _ h _ hjn rfl
        simp only [Prod.mk.injEq, true_and] at this
        exact hd (this ▸ hl)
    by_cases hex : ∃ j', (i, j') ∉ s.Z ∪ M
    · obtain ⟨j', hj'⟩ := hex
      have hr := hL'.2 j' hj'
      have hdj : ¬ I.V i j < ω.1 i j := fun hl => hno ⟨j, hL'.1, hl⟩
      have hne := (hT i j).1
      unfold RanksAbove vZ at hr
      rw [if_pos hL'.1, if_neg hj'] at hr
      rw [hV] at hdj hne hr
      rcases hr with h | ⟨h, _⟩
      · exact hdj h
      · exact hne h
    · push Not at hex
      exact hno (hfull hex)
  have hj : j = jn := by
    rcases Finset.mem_union.1 hL'.1 with hs | hm
    · exfalso
      have hjnL : (i, jn) ∈ truncatedLists I ω (s.Z ∪ M) := by
        simp only [truncatedLists, Finset.mem_filter]
        refine ⟨Finset.mem_union_right _ hjn, fun j' hj' => Or.inl ?_⟩
        unfold vZ
        rw [if_neg hj', if_pos (Finset.mem_union_right _ hjn), hV]
        rw [hV] at hlike_jn; exact hlike_jn
      have := hmax jn hjnL (by rw [hxr]; simp)
      rw [hxZ] at this
      unfold vZ at this
      rw [if_pos (Finset.mem_union_right _ hjn), if_pos hL'.1] at this
      have hd := hG.dislike hsi hs
      rw [hV] at hd hlike_jn
      linarith [not_lt.1 hd]
    · have := h1 _ hm _ hjn rfl
      exact congrArg Prod.snd this
  subst hj
  have hpn : partner x.μ j = none := by
    rw [partner_eq_none_iff]
    intro i' hi'
    rcases hxμ i' with hh | ⟨_, j'', hj'', _, hh⟩
    · rw [hh] at hi'
      exact (partner_eq_none_iff _ _).1 (hE _ hjn).2.1 i' hi'
    · rw [hh] at hi'
      obtain rfl := Option.some_injective _ hi'
      have := h2 _ hj'' _ hjn rfl
      have hi : i' = i := congrArg Prod.fst this
      subst hi
      rw [hμi] at hh
      cases hh
  have hpv : posVal I ω x.Z x.μ j = ⊥ := by
    unfold posVal; rw [hpn]
  rcases hbr with ⟨_, _, hx'⟩ | ⟨_, hle, _⟩
  · rw [hpn] at hx'
    have hx'μ : ∀ i', x'.μ i' = if i' = i then some j else x.μ i' := by
      intro i'
      rw [hx']
      simp only [acceptInto]
      by_cases hii : i' = i
      · rw [if_pos hii, if_pos hii]
      · rw [if_neg hii, if_neg hii, if_neg (fun h => (partner_eq_none_iff _ _).1 hpn i' h)]
    refine ⟨⟨by rw [hx']; exact hxZ, by rw [hx']; exact hxr, ?_⟩, ?_⟩
    · intro i'
      rw [hx'μ]
      by_cases hii : i' = i
      · subst hii
        right; rw [if_pos rfl]; exact ⟨hsi, j, hjn, hlike_jn, rfl⟩
      · rw [if_neg hii]; exact hxμ i'
    · unfold meas
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hμi, j, hjn, hlike_jn⟩
        · simp [hx'μ]
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [hx'μ] at ha
        by_cases hai : a = i
        · rw [if_pos hai] at ha; cases ha.1
        · rw [if_neg hai] at ha; exact ha
  · exfalso
    rw [hpv] at hle
    exact WithBot.coe_ne_bot (le_bot_iff.1 hle)
theorem Q_of_same (I : Instance n m) (ω : ValueTable n m) (e : Entry n m)
    (h : e.after.Z = e.before.Z) : Q I ω e := by
  refine ⟨Or.inl h, fun p hp hins => absurd ?_ hp⟩
  rw [← h, hins]; exact Finset.mem_insert_self _ _
theorem round_DA (I : Instance n m) (ω : ValueTable n m) (s : State n m) (c : ℕ) (V0 : ℝ)
    (hG : Good I ω s c) (hV : ∀ i j, I.V i j = V0) (hT : NoTie I ω) (hPs : PD I ω s)
    (hne : (pendingApplicants s).Nonempty) (M : Finset (Fin n × Fin m))
    (hE : ∀ p ∈ M, p.1 ∈ pendingApplicants s ∧ partner s.μ p.2 = none ∧ p ∉ s.Z)
    (h1 : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) (h2 : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)
    (hall : ∀ i ∈ pendingApplicants s, ∃ j, (i, j) ∈ M)
    (hP1 : PD I ω { s with Z := s.Z ∪ M }) (t : ℕ) (L : List (Entry n m)) (y : State n m)
    (hy : daEntries I ω (truncatedLists I ω (s.Z ∪ M)) 1 t (fuelDA n m)
      { s with Z := s.Z ∪ M } = (L, y)) :
    Good I ω y (c + 1) ∧ y.Z = s.Z ∪ M ∧ ∀ e ∈ L, Q I ω e := by
  have hR0 : RI I ω s M { s with Z := s.Z ∪ M } := ⟨rfl, hG.rej, fun i => Or.inl rfl⟩
  have hstep := da_step I ω s c V0 hG hV hT hPs M hE h1 h2 hall hP1
  have hinv := de_inv I ω (truncatedLists I ω (s.Z ∪ M)) 1 t (RI I ω s M)
    (fun x e x' hx h => (hstep x e x' hx h).1) (fuelDA n m) _ hR0
  obtain ⟨i0, hi0⟩ := hne
  have hm0 := pos_m_of_mem ((mem_pending hG.rej i0).1 hi0).1
  have hmeas : meas I ω M { s with Z := s.Z ∪ M } ≤ fuelDA n m := by
    unfold meas fuelDA
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_univ, Fintype.card_fin]
    have := Nat.le_mul_of_pos_right n hm0
    omega
  have hterm := de_term I ω (truncatedLists I ω (s.Z ∪ M)) 1 t (RI I ω s M) (meas I ω M) hstep
    (fuelDA n m) _ hR0 hmeas
  rw [hy] at hinv hterm
  obtain ⟨⟨hyZ, hyr, hyμ⟩, hent⟩ := hinv
  have hpend : ∀ i j, (i, j) ∈ M → s.μ i = none := fun i j h =>
    ((mem_pending hG.rej i).1 (hE _ h).1).2
  have hinA : ∀ i j, (i, j) ∈ M → i ∈ alg2Parallel n m := fun i j h =>
    ((mem_pending hG.rej i).1 (hE _ h).1).1
  have Y1 : ∀ i j, (i, j) ∈ M → I.V i j < ω.1 i j → y.μ i = some j := by
    intro i j hij hl
    rcases hyμ i with h | ⟨_, j', hj', _, h⟩
    · exfalso
      rw [hpend i j hij] at h
      have hmem : (i, j) ∈ truncatedLists I ω (s.Z ∪ M) := by
        simp only [truncatedLists, Finset.mem_filter]
        refine ⟨Finset.mem_union_right _ hij, fun j' hj' => Or.inl ?_⟩
        unfold vZ
        rw [if_neg hj', if_pos (Finset.mem_union_right _ hij), hV]
        rw [hV] at hl; exact hl
      have := (daStep_eq_none_iff I ω _ y).1 hterm i h j hmem
      rw [hyr] at this; simp at this
    · rw [h]
      have := h1 _ hj' _ hij rfl
      exact congrArg some (congrArg Prod.snd this)
  have hcK : c < alg2K n m := by
    obtain ⟨hA, hμ⟩ := (mem_pending hG.rej i0).1 hi0
    rcases lt_or_eq_of_le hG.c_le with h | h
    · exact h
    · exact absurd (hPs i0 (by rw [hG.cnt_pend i0 hA hμ, h])) (hG.noLike hμ)
  refine ⟨⟨hyr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, hyZ, ?_⟩
  · 
    intro a b j ha hb
    rcases hyμ a with ha' | ⟨hsa, ja, hja, _, ha'⟩ <;>
      rcases hyμ b with hb' | ⟨hsb, jb, hjb, _, hb'⟩
    · rw [ha'] at ha; rw [hb'] at hb; exact hG.matching a b j ha hb
    · rw [ha'] at ha; rw [hb'] at hb
      obtain rfl := Option.some_injective _ hb
      exact absurd ha ((partner_eq_none_iff _ _).1 (hE _ hjb).2.1 a)
    · rw [ha'] at ha; rw [hb'] at hb
      obtain rfl := Option.some_injective _ ha
      exact absurd hb ((partner_eq_none_iff _ _).1 (hE _ hja).2.1 b)
    · rw [ha'] at ha; rw [hb'] at hb
      obtain rfl := Option.some_injective _ ha
      obtain rfl := Option.some_injective _ hb
      exact congrArg Prod.fst (h2 _ hja _ hjb rfl)
  · 
    intro i j h
    rw [hyZ]
    rcases hyμ i with h' | ⟨_, j', hj', _, h'⟩
    · rw [h'] at h; exact Finset.mem_union_left _ (hG.matchedZ i j h)
    · rw [h'] at h; obtain rfl := Option.some_injective _ h
      exact Finset.mem_union_right _ hj'
  · 
    intro i j hij
    rw [hyZ] at hij
    by_cases hm : (i, j) ∈ M
    · constructor
      · exact Y1 i j hm
      · intro h
        rcases hyμ i with h' | ⟨_, j', hj', hl, h'⟩
        · rw [h', hpend i j hm] at h; cases h
        · rw [h'] at h; obtain rfl := Option.some_injective _ h; exact hl
    · have hs : (i, j) ∈ s.Z := by
        rcases Finset.mem_union.1 hij with h | h
        · exact h
        · exact absurd h hm
      constructor
      · intro hl
        have h0 := (hG.like_iff i j hs).1 hl
        rcases hyμ i with h' | ⟨h'', _, _, _, _⟩
        · rw [h', h0]
        · rw [h0] at h''; cases h''
      · intro h
        rcases hyμ i with h' | ⟨_, j', hj', _, h'⟩
        · rw [h'] at h; exact (hG.like_iff i j hs).2 h
        · rw [h'] at h; obtain rfl := Option.some_injective _ h; exact absurd hj' hm
  · 
    intro i hi
    rcases hyμ i with h' | ⟨_, j', hj', _, _⟩
    · rw [h']; exact hG.nonA_mu i hi
    · exact absurd (hinA i j' hj') hi
  · 
    intro i hi j hij
    rw [hyZ] at hij
    rcases Finset.mem_union.1 hij with h | h
    · exact hG.nonA_Z i hi j h
    · exact hi (hinA i j h)
  · 
    intro i
    rw [hyZ]
    have := appCount_union_le s.Z M i h1
    have := hG.cnt_le i
    omega
  · 
    intro i hi hyi
    rw [hyZ]
    rcases hyμ i with h' | ⟨_, j', _, _, h'⟩
    · rw [hyi] at h'
      have hiP : i ∈ pendingApplicants s := (mem_pending hG.rej i).2 ⟨hi, h'.symm⟩
      obtain ⟨jn, hjn⟩ := hall i hiP
      have hle := appCount_union_le s.Z M i h1
      have hc := hG.cnt_pend i hi h'.symm
      have hge : appCount s.Z i + 1 ≤ appCount (s.Z ∪ M) i := by
        unfold appCount
        have hnot : (i, jn) ∉ s.Z.filter (fun p => p.1 = i) := by
          simp only [Finset.mem_filter, not_and]; intro h; exact absurd h (hE _ hjn).2.2
        rw [← Finset.card_insert_of_notMem hnot]
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        · simp [hjn]
        · simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
          exact ⟨Or.inl hp.1, hp.2⟩
      omega
    · rw [hyi] at h'; cases h'
  · intro e he
    obtain ⟨hb, ha⟩ := hent e he
    exact Q_of_same I ω e (by rw [ha.1, hb.1])
theorem round_IE (I : Instance n m) (ω : ValueTable n m) (s : State n m) (c : ℕ)
    (hG : Good I ω s c) (M : Finset (Fin n × Fin m))
    (hE : ∀ p ∈ M, p.1 ∈ pendingApplicants s ∧ partner s.μ p.2 = none ∧ p ∉ s.Z)
    (h1 : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) (h2 : ∀ p ∈ M, ∀ q ∈ M, p.2 = q.2 → p = q)
    (t : ℕ) : ∀ e ∈ (interviewEntries 1 t (matchingList M) s).1, Q I ω e := by
  intro e he
  obtain ⟨pre, p, post, hps, hb, ha⟩ := ie_entries 1 t _ s e he
  have hnd := nodup_matchingList M
  rw [hps] at hnd
  have hpM : p ∈ M := (mem_matchingList h1 p).1 (by rw [hps]; simp)
  have hpreM : ∀ q ∈ pre, q ∈ M := fun q hq => (mem_matchingList h1 q).1 (by rw [hps]; simp [hq])
  have hpnot : p ∉ pre :=
    (List.nodup_cons.1 (List.nodup_middle.1 hnd)).1 ∘ List.mem_append_left _
  have hpB : p ∉ s.Z ∪ pre.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨(hE p hpM).2.2, hpnot⟩
  unfold Q; rw [hb, ha]
  refine ⟨Or.inr ⟨p, hpB, rfl⟩, ?_⟩
  intro p' hp' hins
  dsimp only at hp' hins
  obtain rfl : p' = p := by
    have : p' ∈ insert p (s.Z ∪ pre.toFinset) := by rw [hins]; exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact h
    · exact absurd h hp'
  have hsp := ((mem_pending hG.rej _).1 (hE p' hpM).1).2
  refine ⟨?_, ?_⟩
  · rintro ⟨j', hj', hl⟩
    rcases Finset.mem_union.1 hj' with h | h
    · exact hG.dislike hsp h hl
    · have hq := hpreM _ (List.mem_toFinset.1 h)
      have := h1 _ hq _ hpM rfl
      rw [this] at h
      exact hpnot (List.mem_toFinset.1 h)
  · intro i hi hl
    rcases Finset.mem_union.1 hi with h | h
    · have := (hG.like_iff i _ h).1 hl
      exact (partner_eq_none_iff _ _).1 (hE p' hpM).2.1 i this
    · have hq := hpreM _ (List.mem_toFinset.1 h)
      have := h2 _ hq _ hpM rfl
      rw [this] at h
      exact hpnot (List.mem_toFinset.1 h)
def LoopConcl (I : Instance n m) (ω : ValueTable n m) (c : ℕ) (s : State n m)
    (r : Phase1Result n m) : Prop :=
  r.fellBack = false ∧ pendingApplicants r.final = ∅ ∧ Good I ω r.final (c + r.iters.length) ∧
  (∀ e ∈ r.log, Q I ω e) ∧
  ∀ k (hk : k < r.iters.length),
    (∃ i, appCount (r.iters[k].start.Z) i = c + k ∧ ¬ HasLike I ω (r.iters[k].start.Z) i) ∧
    (r.iters[k].start = s ∨ ∃ e ∈ r.log, e.after = r.iters[k].start)
theorem toFinset_matchingList {M : Finset (Fin n × Fin m)}
    (h1 : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q) : (matchingList M).toFinset = M := by
  ext p; rw [List.mem_toFinset, mem_matchingList h1]
theorem loop (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) (V0 : ℝ)
    (hV : ∀ i j, I.V i j = V0) (hT : NoTie I ω) (hsel : IsMaxMatchingSelector sel) :
    ∀ (f t c : ℕ) (s : State n m), Good I ω s c → n * m + 1 ≤ s.Z.card + f → PD I ω s →
      (∀ e ∈ (phase1Loop I ω sel f t s).log, PD I ω e.after) →
      LoopConcl I ω c s (phase1Loop I ω sel f t s)
  | 0, t, c, s, hG, hf, hPs, hPlog => by
    exfalso
    have : s.Z.card ≤ n * m := by
      have := Finset.card_le_univ s.Z
      simpa using this
    omega
  | f + 1, t, c, s, hG, hf, hPs, hPlog => by
    by_cases h0 : (pendingApplicants s).card = 0
    · rw [phase1Loop]
      simp only [h0, if_true]
      refine ⟨rfl, Finset.card_eq_zero.1 h0, by simpa using hG, by simp, by simp⟩
    · have hne : (pendingApplicants s).Nonempty := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      obtain ⟨hMg, hMmax⟩ := hsel s (interviewGraph I ω s (pendingApplicants s))
      obtain ⟨hc, hE, h1, h2, hall⟩ := round_M I ω s c V0 hG hV hPs hne _ hMg hMmax
      rw [phase1Loop] at hPlog ⊢
      simp only [h0, hc, if_false, if_true] at hPlog ⊢
      set M := sel s (interviewGraph I ω s (pendingApplicants s)) with hMdef
      have hr1 : (interviewEntries 1 t (matchingList M) s).2 = { s with Z := s.Z ∪ M } := by
        rw [ie_final, toFinset_matchingList h1]
      rw [hr1] at hPlog ⊢
      dsimp only at hPlog ⊢
      generalize hDA : daEntries I ω (truncatedLists I ω (s.Z ∪ M)) 1 t (fuelDA n m)
        { s with Z := s.Z ∪ M } = r2 at hPlog ⊢
      obtain ⟨L2, y⟩ := r2
      dsimp only at hPlog ⊢
      obtain ⟨i0, hi0⟩ := hne
      obtain ⟨j0, hj0⟩ := hall i0 hi0
      have hml : matchingList M ≠ [] := by
        intro h
        have := (mem_matchingList h1 (i0, j0)).2 hj0
        rw [h] at this; simp at this
      obtain ⟨e1, he1, he1a⟩ := ie_last 1 t (matchingList M) s hml
      rw [hr1] at he1a
      have hP1 : PD I ω { s with Z := s.Z ∪ M } := by
        rw [← he1a]; exact hPlog e1 (by simp [he1])
      obtain ⟨hGy, hyZ, hQ2⟩ :=
        round_DA I ω s c V0 hG hV hT hPs ⟨i0, hi0⟩ M hE h1 h2 hall hP1 t L2 y hDA
      have hQ1 := round_IE I ω s c hG M hE h1 h2 t
      have hylast : ∃ e ∈ (interviewEntries 1 t (matchingList M) s).1 ++ L2, e.after = y := by
        rcases de_last I ω (truncatedLists I ω (s.Z ∪ M)) 1 t (fuelDA n m)
          { s with Z := s.Z ∪ M } with h | ⟨e, he, h⟩
        · rw [hDA] at h
          exact ⟨e1, List.mem_append_left _ he1, by rw [he1a, ← h]⟩
        · rw [hDA] at he h
          exact ⟨e, List.mem_append_right _ he, h⟩
      have hPy : PD I ω y := by
        obtain ⟨e, he, rfl⟩ := hylast
        exact hPlog e (List.mem_append_left _ he)
      have hcard : s.Z.card + 1 ≤ y.Z.card := by
        rw [hyZ, Finset.card_union_of_disjoint]
        · have : 1 ≤ M.card := Finset.card_pos.2 ⟨_, hj0⟩
          omega
        · rw [Finset.disjoint_left]; intro p hp hpM; exact (hE p hpM).2.2 hp
      have IH := loop I ω sel V0 hV hT hsel f (t + 1) (c + 1) y hGy (by omega) hPy
        (fun e he => hPlog e (List.mem_append_right _ he))
      obtain ⟨IH1, IH2, IH3, IH4, IH5⟩ := IH
      refine ⟨IH1, IH2, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        rw [show c + ((phase1Loop I ω sel f (t + 1) y).iters.length + 1) =
          c + 1 + (phase1Loop I ω sel f (t + 1) y).iters.length by omega]
        exact IH3
      · intro e he
        simp only [List.mem_append] at he
        rcases he with (he | he) | he
        · exact hQ1 e he
        · exact hQ2 e he
        · exact IH4 e he
      · intro k hk
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          obtain ⟨hA, hμ⟩ := (mem_pending hG.rej i0).1 hi0
          refine ⟨⟨i0, ?_, hG.noLike hμ⟩, ?_⟩
          · rw [hG.cnt_pend i0 hA hμ]; simp
          · simp
        | succ k =>
          simp only [List.getElem_cons_succ]
          simp only [List.length_cons] at hk
          obtain ⟨⟨i, hi1, hi2⟩, hst⟩ := IH5 k (by omega)
          refine ⟨⟨i, by rw [hi1]; omega, hi2⟩, Or.inr ?_⟩
          rcases hst with h | ⟨e, he, h⟩
          · obtain ⟨e, he', he''⟩ := hylast
            exact ⟨e, List.mem_append_left _ he', by rw [he'', h]⟩
          · exact ⟨e, List.mem_append_right _ he, h⟩
theorem alg2_phase1_eq (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    (alg2 I ω sel).phase1 = phase1Loop I ω sel (n * m + 1) 1 State.empty := by
  unfold alg2; dsimp only; split <;> rfl
theorem alg2_log_prefix (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    ∃ rest, (alg2 I ω sel).log = (alg2 I ω sel).phase1.log ++ rest := by
  unfold alg2; dsimp only; split
  · exact ⟨_, List.append_assoc _ _ _⟩
  · exact ⟨_, rfl⟩
theorem alg2_phase1Rounds_eq (I : Instance n m) (ω : ValueTable n m) (sel : Selector n m) :
    (alg2 I ω sel).phase1Rounds = (alg2 I ω sel).phase1.iters.length -
      (if (alg2 I ω sel).phase1.fellBack then 1 else 0) := by
  unfold alg2; dsimp only; split <;> rfl
theorem trace_zero (r : Alg2Run n m) : r.trace 0 = State.empty := by
  simp [Alg2Run.trace]
theorem pos_bound (Zs : ℕ → Finset (Fin n × Fin m)) (good : Fin n → Fin m → Prop) (L K : ℕ)
    (j : Fin m) (h0 : posCount (Zs 0) j = 0)
    (hstep : ∀ t < L, Zs (t + 1) = Zs t ∨
      ∃ p, p ∉ Zs t ∧ Zs (t + 1) = insert p (Zs t) ∧ ∀ i, (i, p.2) ∈ Zs t → ¬ good i p.2)
    (hK : ∀ t ≤ L, posCount (Zs t) j = K → ∃ i, (i, j) ∈ Zs t ∧ good i j) :
    ∀ t ≤ L, posCount (Zs t) j ≤ K := by
  intro t
  induction t with
  | zero => intro _; omega
  | succ t ih =>
    intro ht
    have hle := ih (by omega)
    rcases hstep t (by omega) with h | ⟨p, hp, h, hng⟩
    · rw [h]; exact hle
    · rw [h]
      have hpc : posCount (insert p (Zs t)) j =
          posCount (Zs t) j + if p.2 = j then 1 else 0 := by
        unfold posCount
        rw [Finset.filter_insert]
        split_ifs with hpj
        · rw [Finset.card_insert_of_notMem (by simp [hp])]
        · rfl
      rw [hpc]
      split_ifs with hpj
      · rcases lt_or_eq_of_le hle with hlt | heq
        · omega
        · obtain ⟨i, hi, hg⟩ := hK t (by omega) heq
          have := hng i (by rw [hpj]; exact hi)
          rw [hpj] at this
          exact absurd hg this
      · simpa using hle
theorem unmatched_eq (μ : Matching n m) (hμ : IsMatching μ) (A : Finset (Fin n))
    (hA : ∀ i, μ i ≠ none ↔ i ∈ A) : unmatchedPositions μ + A.card = m := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun j => partner μ j = none)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  have : (Finset.univ.filter fun j => ¬ partner μ j = none).card = A.card := by
    symm
    apply Finset.card_bij (fun i hi => (μ i).get (Option.isSome_iff_ne_none.2 ((hA i).2 hi)))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [partner_eq_none_iff]
      push Not
      exact ⟨i, (Option.some_get _).symm⟩
    · intro a ha b hb h
      exact hμ a b _ (Option.some_get _).symm (by rw [h]; exact (Option.some_get _).symm)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [partner_eq_none_iff] at hj
      push Not at hj
      obtain ⟨i, hi⟩ := hj
      refine ⟨i, (hA i).1 (by rw [hi]; simp), ?_⟩
      simp [hi]
  unfold unmatchedPositions
  omega
theorem main (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hT : NoTie I ω)
    (hD : Alg2HappyApplicants I ω sel (alg2K n m)) :
    (alg2 I ω sel).phase1.fellBack = false ∧
    (alg2 I ω sel).phase1Rounds ≤ alg2K n m ∧
    (∀ t p, t < (alg2 I ω sel).phase1.log.length → p ∉ ((alg2 I ω sel).trace t).Z →
        ((alg2 I ω sel).trace (t + 1)).Z = insert p ((alg2 I ω sel).trace t).Z →
        ¬ HasLike I ω ((alg2 I ω sel).trace t).Z p.1) ∧
    ((∀ j : Fin m, PosMutualHappyAt I ω (alg2 I ω sel).trace (alg2K n m) j) →
        P2Start I ω (alg2 I ω sel).phase1.final (alg2K n m)) ∧
    unmatchedPositions (alg2 I ω sel).phase1.final.μ + min n (m - (alg2K n m - 1)) = m ∧
    (∀ i : Fin n, i.val < min n (m - (alg2K n m - 1)) →
        ∃ j, (alg2 I ω sel).phase1.final.μ i = some j) ∧
    (∀ q, 1 ≤ q → q ≤ (alg2 I ω sel).phase1Rounds → ∃ i t,
        appCount ((alg2 I ω sel).trace t).Z i + 1 = q ∧
          ¬ HasLike I ω ((alg2 I ω sel).trace t).Z i) := by
  obtain ⟨⟨V0, hV⟩, -⟩ := hI
  have hp1 := alg2_phase1_eq I ω sel
  obtain ⟨rest, hlog⟩ := alg2_log_prefix I ω sel
  set R := alg2 I ω sel with hR
  have hentry : ∀ idx (h : idx < R.phase1.log.length),
      R.phase1.log[idx].before = R.trace idx ∧ R.phase1.log[idx].after = R.trace (idx + 1) := by
    intro idx h
    apply alg2_trace_log I sel ω idx h
    rw [← hR, hlog, List.getElem?_append_left h, List.getElem?_eq_getElem h]
  have hmemtr : ∀ e ∈ R.phase1.log, ∃ idx, e.after = R.trace (idx + 1) := by
    intro e he
    obtain ⟨idx, h, rfl⟩ := List.getElem_of_mem he
    exact ⟨idx, (hentry idx h).2⟩
  have hPD : ∀ t, PD I ω (R.trace t) := fun t i h => hD t i h
  have hG0 : Good I ω (State.empty : State n m) 0 := by
    refine ⟨rfl, ?_, ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_, Nat.zero_le _⟩
    · intro a b j ha; simp [State.empty, Matching.empty] at ha
    · intro i j h; simp [State.empty, Matching.empty] at h
    · intro i j h; simp [State.empty] at h
    · intro i _ j h; simp [State.empty] at h
    · intro i; simp [State.empty, appCount]
    · intro i _ _; simp [State.empty, appCount]
  have hL := loop I ω sel V0 hV hT hsel (n * m + 1) 1 0 State.empty hG0
    (by simp [State.empty]) (by rw [← trace_zero R]; exact hPD 0)
    (fun e he => by
      rw [← hp1] at he
      obtain ⟨idx, h⟩ := hmemtr e he
      rw [h]; exact hPD _)
  rw [← hp1] at hL
  obtain ⟨L1, L2, L3, L4, L5⟩ := hL
  have hK1 := K_ge n m
  have hrounds : R.phase1Rounds = R.phase1.iters.length := by
    rw [hR, alg2_phase1Rounds_eq, ← hR, L1]; simp
  have hAm : ∀ i, i ∈ alg2Parallel n m → R.phase1.final.μ i ≠ none := by
    intro i hi h
    have : i ∈ pendingApplicants R.phase1.final := (mem_pending L3.rej i).2 ⟨hi, h⟩
    rw [L2] at this; simp at this
  have hU : unmatchedPositions R.phase1.final.μ + min n (m - (alg2K n m - 1)) = m := by
    rw [← card_parallel]
    apply unmatched_eq _ L3.matching
    intro i
    constructor
    · intro h; by_contra hn; exact h (L3.nonA_mu i hn)
    · exact hAm i
  have hcK := L3.c_le
  simp only [zero_add] at hcK
  refine ⟨L1, by omega, ?_, ?_, hU, ?_, ?_⟩
  · intro t p ht hp hins
    obtain ⟨hb, ha⟩ := hentry t ht
    have hQ := L4 _ (List.getElem_mem ht)
    unfold Q at hQ; rw [hb, ha] at hQ
    exact (hQ.2 p hp hins).1
  · intro hpos
    refine ⟨alg2_inv_phase1 I sel hsel ω, L3.rej, L3.like_iff, ?_, ?_, ?_, ?_⟩
    · intro i hi j
      by_cases hA : i ∈ alg2Parallel n m
      · exact absurd hi (hAm i hA)
      · exact L3.nonA_Z i hA j
    · omega
    · intro i; have := L3.cnt_le i; omega
    · intro j
      have hfin := alg2_phase1_trace_final I sel ω
      rw [← hR] at hfin
      rw [← hfin]
      refine pos_bound (fun t => (R.trace t).Z) (fun i j => I.V i j < ω.1 i j)
        R.phase1.log.length (alg2K n m) j ?_ ?_ ?_ _ le_rfl
      · simp [trace_zero, State.empty, posCount]
      · intro t ht
        obtain ⟨hb, ha⟩ := hentry t ht
        have hQ := L4 _ (List.getElem_mem ht)
        unfold Q at hQ; rw [hb, ha] at hQ
        rcases hQ.1 with h | ⟨p, hp, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, hp, h, (hQ.2 p hp h).2⟩
      · intro t _ h
        obtain ⟨i, hi⟩ := hpos j t h
        exact ⟨i, hi.1.1, hi.1.2⟩
  · intro i hi
    have hA : i ∈ alg2Parallel n m := by
      unfold alg2Parallel; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
    exact Option.ne_none_iff_exists'.1 (hAm i hA)
  · intro q hq1 hq2
    rw [hrounds] at hq2
    obtain ⟨⟨i, hi1, hi2⟩, hst⟩ := L5 (q - 1) (by omega)
    rcases hst with h | ⟨e, he, h⟩
    · refine ⟨i, 0, ?_, ?_⟩
      · rw [trace_zero, ← h]; omega
      · rw [trace_zero, ← h]; exact hi2
    · obtain ⟨idx, hidx⟩ := hmemtr e he
      refine ⟨i, idx + 1, ?_, ?_⟩
      · rw [← hidx, h]; omega
      · rw [← hidx, h]; exact hi2
end DetC
theorem alg2_phase1 (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m) (hT : NoTie I ω)
    (hD : Alg2HappyApplicants I ω sel (alg2K n m)) :
    (alg2 I ω sel).phase1.fellBack = false ∧
    (alg2 I ω sel).phase1Rounds ≤ alg2K n m ∧
    (∀ t p, t < (alg2 I ω sel).phase1.log.length → p ∉ ((alg2 I ω sel).trace t).Z →
        ((alg2 I ω sel).trace (t + 1)).Z = insert p ((alg2 I ω sel).trace t).Z →
        ¬ HasLike I ω ((alg2 I ω sel).trace t).Z p.1) ∧
    ((∀ j : Fin m, PosMutualHappyAt I ω (alg2 I ω sel).trace (alg2K n m) j) →
        P2Start I ω (alg2 I ω sel).phase1.final (alg2K n m)) ∧
    unmatchedPositions (alg2 I ω sel).phase1.final.μ + min n (m - (alg2K n m - 1)) = m ∧
    (∀ i : Fin n, i.val < min n (m - (alg2K n m - 1)) →
        ∃ j, (alg2 I ω sel).phase1.final.μ i = some j) ∧
    (∀ q, 1 ≤ q → q ≤ (alg2 I ω sel).phase1Rounds → ∃ i t,
        appCount ((alg2 I ω sel).trace t).Z i + 1 = q ∧
          ¬ HasLike I ω ((alg2 I ω sel).trace t).Z i) :=
  DetC.main I hI hnm sel hsel ω hT hD
end InterviewSched

end IS_DetC

section IS_DA
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
variable {n m : ℕ}
namespace DA
structure J (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (μ₀ : Matching n m)
    (s : State n m) : Prop where
  Zeq : s.Z = Z
  matching : IsMatching s.μ
  matchedZ : ∀ i j, s.μ i = some j → (i, j) ∈ Z
  matchedNotRej : ∀ i j, s.μ i = some j → (i, j) ∉ s.rej
  rejValid : ∀ i j, (i, j) ∈ s.rej → ((uZ I ω Z j i : ℝ) : WithBot ℝ) ≤ posVal I ω Z s.μ j
  top : ∀ i j, s.μ i = some j → ∀ j', (i, j') ∈ Z → (i, j') ∉ s.rej →
    vZ I ω Z i j' ≤ vZ I ω Z i j
  opt : ∀ i j, μ₀ i = some j → (i, j) ∉ s.rej
def matched (μ : Matching n m) : Finset (Fin m) := Finset.univ.filter fun j => ∃ i, μ i = some j
def Φ (s : State n m) : ℕ := s.rej.card + (matched s.μ).card
theorem Φ_le (s : State n m) : Φ s ≤ n * m + m := by
  unfold Φ matched
  have h1 : s.rej.card ≤ n * m := by
    have := Finset.card_le_univ s.rej
    simpa using this
  have h2 : (Finset.univ.filter fun j : Fin m => ∃ i, s.μ i = some j).card ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j => ∃ i, s.μ i = some j)
    simpa using this
  omega
theorem isMatching_acceptInto {μ : Matching n m} (hμ : IsMatching μ) (i : Fin n) (j : Fin m) :
    IsMatching (acceptInto μ i j) := by
  intro x y k hx hy
  simp only [acceptInto] at hx hy
  by_cases hxi : x = i <;> by_cases hyi : y = i
  · rw [hxi, hyi]
  · simp only [hxi, if_true] at hx
    simp only [hyi, if_false] at hy
    cases hx
    split_ifs at hy with h <;> simp_all
  · simp only [hyi, if_true] at hy
    simp only [hxi, if_false] at hx
    cases hy
    split_ifs at hx with h <;> simp_all
  · simp only [hxi, hyi, if_false] at hx hy
    split_ifs at hx hy <;> simp_all
    exact hμ x y k hx hy
theorem partner_acceptInto_ne {μ : Matching n m} (hμ : IsMatching μ) {i : Fin n} (hi : μ i = none)
    {j y : Fin m} (hy : y ≠ j) : partner (acceptInto μ i j) y = partner μ y := by
  have hμ' := isMatching_acceptInto hμ i j
  rcases h : partner μ y with _ | x
  · rw [partner_eq_none_iff] at h ⊢
    intro x hx
    simp only [acceptInto] at hx
    split_ifs at hx with h1 h2
    · cases hx; exact hy rfl
    · exact h x hx
  · rw [partner_eq_some_iff hμ] at h
    rw [partner_eq_some_iff hμ']
    have hxi : x ≠ i := by rintro rfl; rw [hi] at h; cases h
    have hxj : μ x ≠ some j := by rw [h]; intro h'; cases h'; exact hy rfl
    simp [acceptInto, hxi, h, hy]
theorem partner_acceptInto_self {μ : Matching n m} (hμ : IsMatching μ) (i : Fin n) (j : Fin m) :
    partner (acceptInto μ i j) j = some i := by
  rw [partner_eq_some_iff (isMatching_acceptInto hμ i j)]
  simp [acceptInto]
theorem matched_acceptInto {μ : Matching n m} {i : Fin n} (hi : μ i = none) (j : Fin m) :
    matched μ ⊆ matched (acceptInto μ i j) ∧ j ∈ matched (acceptInto μ i j) := by
  constructor
  · intro y hy
    simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨x, hx⟩ := hy
    by_cases hyj : y = j
    · exact ⟨i, by simp [acceptInto, hyj]⟩
    · have hxi : x ≠ i := by rintro rfl; rw [hi] at hx; cases hx
      have hxj : μ x ≠ some j := by rw [hx]; intro h'; cases h'; exact hyj rfl
      exact ⟨x, by simp [acceptInto, hxi, hx, hyj]⟩
  · simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, by simp [acceptInto]⟩
variable (I : Instance n m) (ω : ValueTable n m) (Z : InterviewSet n m) (μ₀ : Matching n m)
theorem vZ_strict (hties : NoRealizedTies I ω Z) {a : Fin n} {b b' : Fin m} (hab : (a, b) ∈ Z)
    (hne : b' ≠ b) (hle : vZ I ω Z a b' ≤ vZ I ω Z a b) : vZ I ω Z a b' < vZ I ω Z a b := by
  refine lt_of_le_of_ne hle ?_
  have h := (hties a b hab).1 b' hne
  have : vZ I ω Z a b = ω.1 a b := by simp [vZ, hab]
  rw [this]; exact h
theorem uZ_strict (hties : NoRealizedTies I ω Z) {a a' : Fin n} {b : Fin m} (hab : (a, b) ∈ Z)
    (hne : a' ≠ a) (hle : uZ I ω Z b a' ≤ uZ I ω Z b a) : uZ I ω Z b a' < uZ I ω Z b a := by
  refine lt_of_le_of_ne hle ?_
  have h := (hties a b hab).2 a' hne
  have : uZ I ω Z b a = ω.2 b a := by simp [uZ, hab]
  rw [this]; exact h
theorem no_block (hμ : IsInterimStable I ω Z μ₀) {i i' : Fin n} {j j₀ : Fin m}
    (h0 : μ₀ i = some j₀) (h1 : μ₀ i' = some j) (hv : vZ I ω Z i j₀ < vZ I ω Z i j)
    (hu : uZ I ω Z j i' < uZ I ω Z j i) : False := by
  have hne : μ₀ i ≠ some j := by
    intro h; rw [h0] at h; cases h; exact lt_irrefl _ hv
  apply hμ.2.2 i j
  refine ⟨hne, ?_, ?_⟩
  · simp only [appVal, h0]; exact_mod_cast hv
  · have : partner μ₀ j = some i' := (partner_eq_some_iff hμ.1 i' j).2 h1
    simp only [posVal, this]; exact_mod_cast hu
theorem step_J (hties : NoRealizedTies I ω Z) (hμ : IsInterimStable I ω Z μ₀)
    (hdom : ∀ i, ∃ j, μ₀ i = some j) {s s' : State n m} {e : StepInfo n m}
    (hs : J I ω Z μ₀ s) (h : daStep I ω Z s = some (e, s')) : J I ω Z μ₀ s' ∧ Φ s < Φ s' := by
  obtain ⟨hun, hL, hnr, htop, hc⟩ := daStep_cases I ω Z s e s' h
  have hZ := hs.Zeq
  rw [hZ] at htop hc
  obtain ⟨i, j, act⟩ := e
  simp only at hun hL hnr htop hc
  rcases hc with ⟨-, hacc, rfl⟩ | ⟨-, hrej, rfl⟩
  · 
    rcases hp : partner s.μ j with _ | i'
    · simp only
      have hsub := matched_acceptInto hun j
      have hjn : j ∉ matched s.μ := by
        simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
        exact (partner_eq_none_iff _ _).1 hp
      refine ⟨⟨rfl, isMatching_acceptInto hs.matching i j, ?_, ?_, ?_, ?_, hs.opt⟩, ?_⟩
      · intro x y hxy
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; rw [h1]; exact hL
        · exact hs.matchedZ x y hxy
      · intro x y hxy
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; rw [h1]; exact hnr
        · exact hs.matchedNotRej x y hxy
      · intro x y hxy
        by_cases hyj : y = j
        · exfalso
          rw [hyj] at hxy
          have := hs.rejValid x j hxy
          rw [show posVal I ω Z s.μ j = ⊥ by simp [posVal, hp]] at this
          simp at this
        · rw [show posVal I ω Z (acceptInto s.μ i j) y = posVal I ω Z s.μ y by
            simp only [posVal, partner_acceptInto_ne hs.matching hun hyj]]
          exact hs.rejValid x y hxy
      · intro x y hxy y' hy' hr
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; subst h1; exact htop y' hy' hr
        · exact hs.top x y hxy y' hy' hr
      · unfold Φ
        have : (matched s.μ).card < (matched (acceptInto s.μ i j)).card :=
          Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub.1).2 ⟨j, hsub.2, hjn⟩)
        simp only
        omega
    · simp only
      have hi'j : s.μ i' = some j := (partner_eq_some_iff hs.matching i' j).1 hp
      have hii' : i ≠ i' := by rintro rfl; rw [hun] at hi'j; cases hi'j
      have hsub := matched_acceptInto hun j
      have hpv : posVal I ω Z s.μ j = ((uZ I ω Z j i' : ℝ) : WithBot ℝ) := by simp [posVal, hp]
      rw [hpv] at hacc
      have hacc' : uZ I ω Z j i' < uZ I ω Z j i := by exact_mod_cast hacc
      refine ⟨⟨rfl, isMatching_acceptInto hs.matching i j, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro x y hxy
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; rw [h1]; exact hL
        · exact hs.matchedZ x y hxy
      · intro x y hxy
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; rw [h1]; simp only [Finset.mem_insert, not_or]
          exact ⟨fun h => hii' (Prod.mk.inj h).1, hnr⟩
        · simp only [Finset.mem_insert, not_or]
          refine ⟨?_, hs.matchedNotRej x y hxy⟩
          intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact h2 hxy
      · have hnew : posVal I ω Z (acceptInto s.μ i j) j = ((uZ I ω Z j i : ℝ) : WithBot ℝ) := by
          simp [posVal, partner_acceptInto_self hs.matching i j]
        intro x y hxy
        simp only [Finset.mem_insert] at hxy
        by_cases hyj : y = j
        · subst hyj
          rw [hnew]
          rcases hxy with h | h
          · obtain ⟨rfl, -⟩ := Prod.mk.inj h; exact_mod_cast hacc'.le
          · have := hs.rejValid x y h
            rw [hpv] at this
            exact this.trans (by exact_mod_cast hacc'.le)
        · rcases hxy with h | h
          · exact absurd (Prod.mk.inj h).2 hyj
          · rw [show posVal I ω Z (acceptInto s.μ i j) y = posVal I ω Z s.μ y by
              simp only [posVal, partner_acceptInto_ne hs.matching hun hyj]]
            exact hs.rejValid x y h
      · intro x y hxy y' hy' hr
        simp only [Finset.mem_insert, not_or] at hr
        simp only [acceptInto] at hxy
        split_ifs at hxy with h1 h2
        · cases hxy; subst h1; exact htop y' hy' hr.2
        · exact hs.top x y hxy y' hy' hr.2
      · intro x y hxy
        simp only [Finset.mem_insert, not_or]
        refine ⟨?_, hs.opt x y hxy⟩
        intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2] at hxy
        obtain ⟨j₀, h0⟩ := hdom i
        have hij₀ : (i, j₀) ∈ Z := hμ.2.1 i j₀ h0
        have hj₀ : j₀ ≠ j := by
          rintro rfl; exact hii' (hμ.1 i i' j₀ h0 hxy)
        have hle := htop j₀ hij₀ (hs.opt i j₀ h0)
        have hlt := vZ_strict I ω Z hties hL hj₀ hle
        exact no_block I ω Z μ₀ hμ h0 hxy hlt hacc'
      · unfold Φ
        have hnot : (i', j) ∉ s.rej := hs.matchedNotRej i' j hi'j
        have h1 : (insert (i', j) s.rej).card = s.rej.card + 1 := Finset.card_insert_of_notMem hnot
        have h2 := Finset.card_le_card hsub.1
        simp only
        omega
  · 
    have hpos : ∃ i'', partner s.μ j = some i'' := by
      rcases hp : partner s.μ j with _ | i''
      · simp [posVal, hp] at hrej
      · exact ⟨i'', rfl⟩
    obtain ⟨i'', hp⟩ := hpos
    have hi''j : s.μ i'' = some j := (partner_eq_some_iff hs.matching i'' j).1 hp
    have hii'' : i ≠ i'' := by rintro rfl; rw [hun] at hi''j; cases hi''j
    have hpv : posVal I ω Z s.μ j = ((uZ I ω Z j i'' : ℝ) : WithBot ℝ) := by simp [posVal, hp]
    rw [hpv] at hrej
    have hrej' : uZ I ω Z j i ≤ uZ I ω Z j i'' := by exact_mod_cast hrej
    refine ⟨⟨rfl, hs.matching, hs.matchedZ, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x y hxy
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, hs.matchedNotRej x y hxy⟩
      intro h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hun] at hxy; cases hxy
    · intro x y hxy
      simp only [Finset.mem_insert] at hxy
      rcases hxy with h | h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rw [hpv]; exact_mod_cast hrej'
      · exact hs.rejValid x y h
    · intro x y hxy y' hy' hr
      simp only [Finset.mem_insert, not_or] at hr
      exact hs.top x y hxy y' hy' hr.2
    · intro x y hxy
      simp only [Finset.mem_insert, not_or]
      refine ⟨?_, hs.opt x y hxy⟩
      intro h; obtain ⟨h1, h2⟩ := Prod.mk.inj h; rw [h1, h2] at hxy
      obtain ⟨j₀, h0⟩ := hdom i''
      have hj₀ : j₀ ≠ j := by
        rintro rfl; exact hii'' (hμ.1 i i'' j₀ hxy h0)
      have hi''Z : (i'', j) ∈ Z := hs.matchedZ i'' j hi''j
      have hle := hs.top i'' j hi''j j₀ (hμ.2.1 i'' j₀ h0) (hs.opt i'' j₀ h0)
      have hlt := vZ_strict I ω Z hties hi''Z hj₀ hle
      have hult := uZ_strict I ω Z hties hi''Z hii'' hrej'
      exact no_block I ω Z μ₀ hμ h0 hxy hlt hult
    · unfold Φ
      have h1 : (insert (i, j) s.rej).card = s.rej.card + 1 := Finset.card_insert_of_notMem hnr
      simp only
      omega
theorem run_J (hties : NoRealizedTies I ω Z) (hμ : IsInterimStable I ω Z μ₀)
    (hdom : ∀ i, ∃ j, μ₀ i = some j) (f : ℕ) :
    ∀ s : State n m, J I ω Z μ₀ s → J I ω Z μ₀ (daLog I ω Z f s).2 ∧
      (daStep I ω Z (daLog I ω Z f s).2 = none ∨ Φ s + f ≤ Φ (daLog I ω Z f s).2) := by
  induction f with
  | zero => intro s hs; exact ⟨hs, Or.inr (by simp [daLog])⟩
  | succ f ih =>
    intro s hs
    rcases h : daStep I ω Z s with _ | ⟨e, s'⟩
    · simp [daLog, h, hs]
    · simp only [daLog, h]
      obtain ⟨hs', hlt⟩ := step_J I ω Z μ₀ hties hμ hdom hs h
      obtain ⟨h1, h2⟩ := ih s' hs'
      refine ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by omega)
end DA
theorem da_interviewed_stable (I : Instance n m) (hI : I.ApplicantsExAnteEquiv)
    (ω : ValueTable n m) (Z : InterviewSet n m) (hties : NoRealizedTies I ω Z) (μ : Matching n m)
    (hμ : IsInterimStable I ω Z μ) (hlike : ∀ i, ∃ j, μ i = some j ∧ LikesApp I ω Z i j) :
    IsInterimStable I ω Z (daFromEmpty I ω Z (interviewedLists Z)) := by
  obtain ⟨V0, hV0⟩ := hI
  have hdom : ∀ i, ∃ j, μ i = some j := fun i => by
    obtain ⟨j, h, -⟩ := hlike i; exact ⟨j, h⟩
  let s0 : State n m := ⟨Matching.empty, Z, ∅⟩
  have hJ0 : DA.J I ω Z μ s0 := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s0, Matching.empty, IsMatching]
  obtain ⟨hJ, hst⟩ := DA.run_J I ω Z μ hties hμ hdom (fuelDA n m) s0 hJ0
  set s := (daLog I ω Z (fuelDA n m) s0).2 with hsdef
  have hnone : daStep I ω Z s = none := by
    rcases hst with h | h
    · exact h
    · rcases h' : daStep I ω Z s with _ | ⟨e, s'⟩
      · rfl
      · exfalso
        have := (DA.step_J I ω Z μ hties hμ hdom hJ h').2
        have hb := DA.Φ_le s'
        unfold fuelDA at h
        omega
  have hall := (daStep_eq_none_iff I ω Z s).1 hnone
  have key : ∀ i, ∃ j₁, s.μ i = some j₁ ∧ V0 < vZ I ω Z i j₁ := by
    intro i
    obtain ⟨j₀, h0, hl⟩ := hlike i
    rcases hs : s.μ i with _ | j₁
    · exact absurd (hall i hs j₀ hl.1) (hJ.opt i j₀ h0)
    · refine ⟨j₁, rfl, ?_⟩
      have hle := hJ.top i j₁ hs j₀ hl.1 (hJ.opt i j₀ h0)
      have : vZ I ω Z i j₀ = ω.1 i j₀ := by simp [vZ, hl.1]
      rw [← hV0 i j₀]
      linarith [hl.2]
  show IsInterimStable I ω Z s.μ
  refine ⟨hJ.matching, hJ.matchedZ, ?_⟩
  rintro i j ⟨-, hb1, hb2⟩
  obtain ⟨j₁, h1, hv1⟩ := key i
  simp only [appVal, h1] at hb1
  have hb1' : vZ I ω Z i j₁ < vZ I ω Z i j := by exact_mod_cast hb1
  by_cases hz : (i, j) ∈ Z
  · by_cases hr : (i, j) ∈ s.rej
    · exact absurd (hJ.rejValid i j hr) (not_le.2 hb2)
    · exact absurd (hJ.top i j₁ h1 j hz hr) (not_le.2 hb1')
  · have : vZ I ω Z i j = V0 := by simp [vZ, hz, hV0]
    linarith
end InterviewSched

end IS_DA

section IS_Main2
set_option autoImplicit false
open Classical MeasureTheory
open scoped ENNReal
namespace InterviewSched
namespace Main2
variable {n m : ℕ}
noncomputable def tr (I : Instance n m) (sel : Selector n m) (t : ℕ) (ω : ValueTable n m) :
    State n m := (alg2 I ω sel).trace t
theorem proc (I : Instance n m) (sel : Selector n m) : Proc (tr I sel) := alg2_proc I sel
theorem tr_zero (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) :
    (tr I sel 0 ω).Z = ∅ := by
  simp [tr, Alg2Run.trace, State.empty]
theorem tr_final (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) (t : ℕ)
    (ht : alg2Bound n m ≤ t) : tr I sel t ω = (alg2 I ω sel).final :=
  alg2_trace_final I sel ω t ((alg2_log_length I sel ω).trans ht)
theorem tr_const (I : Instance n m) (sel : Selector n m) :
    ∀ ω t, alg2Bound n m ≤ t → tr I sel t ω = tr I sel (alg2Bound n m) ω := by
  intro ω t ht
  rw [tr_final I sel ω t ht, tr_final I sel ω _ le_rfl]
def SD (I : Instance n m) (sel : Selector n m) (K : ℕ) (i : Fin n) : Set (ValueTable n m) :=
  {ω | ¬ AppHappyAt I ω (fun t => tr I sel t ω) K i}
def SAM (I : Instance n m) (sel : Selector n m) (K : ℕ) (i : Fin n) : Set (ValueTable n m) :=
  {ω | ¬ AppMutualHappyAt I ω (fun t => tr I sel t ω) K i}
def SPM (I : Instance n m) (sel : Selector n m) (K : ℕ) (j : Fin m) : Set (ValueTable n m) :=
  {ω | ¬ PosMutualHappyAt I ω (fun t => tr I sel t ω) K j}
def SUP (I : Instance n m) (sel : Selector n m) (L d : ℕ) : Set (ValueTable n m) :=
  {ω | ∃ t ≤ alg2Bound n m, (likedCells I ω (tr I sel t ω).Z).card = L ∧
      (ldCells I ω (tr I sel t ω).Z).card < d}
def SS (I : Instance n m) (sel : Selector n m) (q : ℕ) (i : Fin n) : Set (ValueTable n m) :=
  {ω | ∃ t, appCount (tr I sel t ω).Z i = q ∧ ¬ HasLike I ω (tr I sel t ω).Z i}
def EQ (I : Instance n m) (sel : Selector n m) (q : ℕ) : Set (ValueTable n m) :=
  ⋃ i, SS I sel q i
def GcL (I : Instance n m) (sel : Selector n m) (K : ℕ) : Set (ValueTable n m) :=
  {ω | ¬ NoTie I ω} ∪ ⋃ i, SD I sel K i
def GcS (I : Instance n m) (sel : Selector n m) (K L : ℕ) : Set (ValueTable n m) :=
  ((GcL I sel K ∪ ⋃ i, SAM I sel K i) ∪ ⋃ j, SPM I sel K j) ∪ SUP I sel L (K ^ 3)
theorem law_iUnion_le {ι : Type} [Fintype ι] (I : Instance n m) (S : ι → Set (ValueTable n m))
    (c : ℝ≥0∞) (h : ∀ i, I.law (S i) ≤ c) : I.law (⋃ i, S i) ≤ (Fintype.card ι : ℝ≥0∞) * c := by
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ i, I.law (S i) ≤ ∑ _i : ι, c := Finset.sum_le_sum (fun i _ => h i)
    _ = (Fintype.card ι : ℝ≥0∞) * c := by simp [Finset.sum_const, nsmul_eq_mul]
theorem law_GcL (I : Instance n m) (sel : Selector n m) (K : ℕ) :
    I.law (GcL I sel K) ≤ (n : ℝ≥0∞) * (1 / 2) ^ K := by
  refine (measure_union_le _ _).trans ?_
  rw [noTie_ae I, zero_add]
  have := law_iUnion_le I (SD I sel K) _ (fun i =>
    (app_happy_bound I (proc I sel) (tr_zero I sel) K (alg2Bound n m) (tr_const I sel) i).2)
  simpa using this
theorem law_GcS (I : Instance n m) (sel : Selector n m) (K L : ℕ) :
    I.law (GcS I sel K L) ≤ (n : ℝ≥0∞) * (1 / 2) ^ K + (n : ℝ≥0∞) * (3 / 4) ^ K +
      (m : ℝ≥0∞) * (3 / 4) ^ K + 2 ^ (K ^ 3) * (3 / 4) ^ L := by
  have h1 := law_GcL I sel K
  have h2 : I.law (⋃ i, SAM I sel K i) ≤ (n : ℝ≥0∞) * (3 / 4) ^ K := by
    have := law_iUnion_le I (SAM I sel K) _ (fun i =>
      (app_mutual_bound I (proc I sel) (tr_zero I sel) K (alg2Bound n m) (tr_const I sel) i).2)
    simpa using this
  have h3 : I.law (⋃ j, SPM I sel K j) ≤ (m : ℝ≥0∞) * (3 / 4) ^ K := by
    have := law_iUnion_le I (SPM I sel K) _ (fun j =>
      (pos_mutual_bound I (proc I sel) (tr_zero I sel) K (alg2Bound n m) (tr_const I sel) j).2)
    simpa using this
  have h4 : I.law (SUP I sel L (K ^ 3)) ≤ 2 ^ (K ^ 3) * (3 / 4) ^ L :=
    ld_bound I (proc I sel) (tr_zero I sel) L (K ^ 3) (alg2Bound n m)
  unfold GcS
  refine (measure_union_le _ _).trans ?_
  refine add_le_add ?_ h4
  refine (measure_union_le _ _).trans ?_
  refine add_le_add ?_ h3
  refine (measure_union_le _ _).trans ?_
  exact add_le_add h1 h2
theorem meas_EQ (I : Instance n m) (sel : Selector n m) (q : ℕ) : MeasurableSet (EQ I sel q) :=
  MeasurableSet.iUnion fun i =>
    (app_streak_bound I (proc I sel) (tr_zero I sel) q (alg2Bound n m) (tr_const I sel) i).1
theorem law_EQ (I : Instance n m) (sel : Selector n m) (q : ℕ) :
    I.law (EQ I sel q) ≤ min 1 ((n : ℝ≥0∞) * (1 / 2) ^ q) := by
  refine le_min prob_le_one ?_
  have := law_iUnion_le I (SS I sel q) _ (fun i =>
    (app_streak_bound I (proc I sel) (tr_zero I sel) q (alg2Bound n m) (tr_const I sel) i).2)
  unfold EQ
  simpa using this
theorem hD_of (I : Instance n m) (sel : Selector n m) (ω : ValueTable n m) (K : ℕ)
    (hD : ∀ i, ω ∉ SD I sel K i) : Alg2HappyApplicants I ω sel K := by
  intro t i h
  have := hD i
  simp only [SD, Set.mem_ofPred_eq, not_not] at this
  exact this t h
theorem common (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m)
    (hT : NoTie I ω) (hD : ∀ i, ω ∉ SD I sel (alg2K n m) i) :
    (alg2 I ω sel).phase1.fellBack = false ∧ (alg2 I ω sel).phase3Rounds = 0 ∧
    (alg2 I ω sel).final = finalState I ω (alg2 I ω sel).phase1.final ∧
    (alg2 I ω sel).phase2Rounds + (alg2 I ω sel).phase1.final.Z.card =
      (alg2 I ω sel).final.Z.card ∧
    (alg2 I ω sel).phase1Rounds ≤
      ((Finset.range (alg2K n m)).filter fun q => ω ∈ EQ I sel q).card ∧
    happyReveals I (tr I sel) (alg2Bound n m) ω + (alg2 I ω sel).phase1.final.Z.card ≤
      (alg2 I ω sel).final.Z.card ∧
    tr I sel (min (alg2 I ω sel).phase1.log.length (alg2Bound n m)) ω =
      (alg2 I ω sel).phase1.final := by
  have hD' := hD_of I sel ω _ hD
  obtain ⟨hfb, hR, hun, _hP2, _hcnt, _hA, hq⟩ := alg2_phase1 I hI hnm sel hsel ω hT hD'
  obtain ⟨hfin, h3, h2⟩ := alg2_final_noFallback I sel ω hfb
  have ha : tr I sel (min (alg2 I ω sel).phase1.log.length (alg2Bound n m)) ω =
      (alg2 I ω sel).phase1.final := by
    rcases le_total (alg2 I ω sel).phase1.log.length (alg2Bound n m) with h | h
    · rw [min_eq_left h]; exact alg2_phase1_trace_final I sel ω
    · rw [min_eq_right h]
      rw [tr_final I sel ω _ le_rfl, ← alg2_phase1_trace_final I sel ω]
      exact (alg2_trace_final I sel ω _ ((alg2_log_length I sel ω).trans h)).symm
  refine ⟨hfb, h3, hfin, h2, ?_, ?_, ha⟩
  · have hsub : Finset.range (alg2 I ω sel).phase1Rounds ⊆
        (Finset.range (alg2K n m)).filter fun q => ω ∈ EQ I sel q := by
      intro q hq'
      rw [Finset.mem_range] at hq'
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨lt_of_lt_of_le hq' hR, ?_⟩
      obtain ⟨i, t, h1, h2⟩ := hq (q + 1) (by omega) (by omega)
      refine Set.mem_iUnion.2 ⟨i, t, ?_, h2⟩
      show appCount ((alg2 I ω sel).trace t).Z i = q
      omega
    simpa using Finset.card_le_card hsub
  · have := happyReveals_le I (proc I sel) (min (alg2 I ω sel).phase1.log.length (alg2Bound n m))
      (alg2Bound n m) ω (min_le_right _ _)
      (fun t ht p hp hins => hun t p (lt_of_lt_of_le ht (min_le_left _ _)) hp hins)
    rw [ha, tr_final I sel ω _ le_rfl] at this
    omega
theorem goodS (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m)
    (hK : 1 ≤ alg2K n m)
    (hω : ω ∉ GcS I sel (alg2K n m) (min n (m - (alg2K n m - 1)))) :
    (alg2 I ω sel).rounds ≤
      ((Finset.range (alg2K n m)).filter fun q => ω ∈ EQ I sel q).card + alg2K n m ^ 3 ∧
    happyReveals I (tr I sel) (alg2Bound n m) ω ≤ alg2K n m ^ 3 ∧
    (∀ i, appCount (alg2 I ω sel).final.Z i ≤ alg2K n m) ∧
    (∀ j, posCount (alg2 I ω sel).final.Z j ≤ alg2K n m) := by
  have hT : NoTie I ω := by
    by_contra h; exact hω (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hD : ∀ i, ω ∉ SD I sel (alg2K n m) i := fun i h =>
    hω (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)))))
  have hAM : ∀ i, AppMutualHappyAt I ω (fun t => tr I sel t ω) (alg2K n m) i := fun i => by
    by_contra h; exact hω (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))))
  have hPM : ∀ j, PosMutualHappyAt I ω (fun t => tr I sel t ω) (alg2K n m) j := fun j => by
    by_contra h; exact hω (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, h⟩)))
  have hD' := hD_of I sel ω _ hD
  obtain ⟨hfb, _hR, _hun, hP2, hcnt, _hA, _hq⟩ := alg2_phase1 I hI hnm sel hsel ω hT hD'
  obtain ⟨_, h3, hfin, h2, hr1, hhap, ha⟩ := common I hI hnm sel hsel ω hT hD
  have hP : P2Start I ω (alg2 I ω sel).phase1.final (alg2K n m) := hP2 hPM
  have hUP : alg2K n m ^ 3 ≤ unhappyPositions I ω (alg2 I ω sel).phase1.final := by
    by_contra hc
    push Not at hc
    apply hω
    right
    refine ⟨min (alg2 I ω sel).phase1.log.length (alg2Bound n m), min_le_right _ _, ?_, ?_⟩
    · rw [ha]
      have := liked_card I ω hP.inv hP.like_iff
      omega
    · rw [ha]
      exact lt_of_le_of_lt (ld_le_unhappy I ω hP.inv (fun i j h hv => (hP.like_iff i j h).1 hv)) hc
  have hEM : EventualMutualHappy I ω (stateAt I ω (alg2 I ω sel).phase1.final) (alg2K n m) := by
    constructor
    · intro t i h
      rw [← alg2_trace_phase2 I sel ω hfb t] at h ⊢
      exact hAM i _ h
    · intro t j h
      rw [← alg2_trace_phase2 I sel ω hfb t] at h ⊢
      exact hPM j _ h
  obtain ⟨hZ, happ, hpos, _⟩ := alg1_after_t0 I hI hnm (alg2K n m) hK ω hT _ hP hUP hEM
  rw [← hfin] at hZ happ hpos
  have hK3 : alg2K n m ^ 2 * (alg2K n m - 1) ≤ alg2K n m ^ 3 := by
    calc alg2K n m ^ 2 * (alg2K n m - 1) ≤ alg2K n m ^ 2 * alg2K n m :=
          Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = alg2K n m ^ 3 := by ring
  refine ⟨?_, by omega, happ, hpos⟩
  unfold Alg2Run.rounds
  omega
theorem goodL (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (ω : ValueTable n m)
    (hL : n ≤ m - (alg2K n m - 1)) (hω : ω ∉ GcL I sel (alg2K n m)) :
    (alg2 I ω sel).rounds ≤
      ((Finset.range (alg2K n m)).filter fun q => ω ∈ EQ I sel q).card ∧
    happyReveals I (tr I sel) (alg2Bound n m) ω = 0 := by
  have hT : NoTie I ω := by
    by_contra h; exact hω (Or.inl h)
  have hD : ∀ i, ω ∉ SD I sel (alg2K n m) i := fun i h =>
    hω (Or.inr (Set.mem_iUnion.2 ⟨i, h⟩))
  have hD' := hD_of I sel ω _ hD
  obtain ⟨_hfb, _hR, _hun, _hP2, _hcnt, hA, _hq⟩ := alg2_phase1 I hI hnm sel hsel ω hT hD'
  obtain ⟨_, h3, hfin, h2, hr1, hhap, _⟩ := common I hI hnm sel hsel ω hT hD
  have hstep : step I ω (alg2 I ω sel).phase1.final = none := by
    rw [step_eq_none_iff]
    intro i hi
    obtain ⟨j, hj⟩ := hA i (by have := i.isLt; omega)
    rw [hi.1] at hj
    exact absurd hj (by simp)
  have hfs : finalState I ω (alg2 I ω sel).phase1.final = (alg2 I ω sel).phase1.final := by
    unfold finalState
    rw [stateAt_stop I ω _ 0 hstep _ (Nat.zero_le _)]
    rfl
  rw [hfs] at hfin
  rw [hfin] at h2 hhap
  refine ⟨?_, by omega⟩
  unfold Alg2Run.rounds
  omega
theorem lint_rounds (I : Instance n m) (sel : Selector n m) (K B : ℕ)
    (Gc : Set (ValueTable n m))
    (h : ∀ ω, ω ∉ Gc → (alg2 I ω sel).rounds ≤
      ((Finset.range K).filter fun q => ω ∈ EQ I sel q).card + B) :
    ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤
      (∑ q ∈ Finset.range K, min 1 ((n : ℝ≥0∞) * (1 / 2) ^ q)) + B +
        ((2 * n * m + m : ℕ) : ℝ≥0∞) * I.law Gc := by
  have hpt : ∀ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ≤
      ((∑ q ∈ Finset.range K, (EQ I sel q).indicator (1 : ValueTable n m → ℝ≥0∞) ω) +
        (B : ℝ≥0∞)) + Gc.indicator (fun _ => ((2 * n * m + m : ℕ) : ℝ≥0∞)) ω := by
    intro ω
    by_cases hω : ω ∈ Gc
    · rw [Set.indicator_of_mem hω]
      exact le_add_left (by exact_mod_cast alg2_rounds_le I sel ω)
    · rw [Set.indicator_of_notMem hω, add_zero]
      have h1 := h ω hω
      have h2 : ((((Finset.range K).filter fun q => ω ∈ EQ I sel q).card : ℕ) : ℝ≥0∞) =
          ∑ q ∈ Finset.range K, (EQ I sel q).indicator (1 : ValueTable n m → ℝ≥0∞) ω := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq : ω ∈ EQ I sel q <;> simp [hq]
      rw [← h2]; exact_mod_cast h1
  have hmeas : Measurable fun ω =>
      (∑ q ∈ Finset.range K, (EQ I sel q).indicator (1 : ValueTable n m → ℝ≥0∞) ω) +
        (B : ℝ≥0∞) :=
    (Finset.measurable_sum _ fun q _ => measurable_one.indicator (meas_EQ I sel q)).add
      measurable_const
  calc ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law
      ≤ ∫⁻ ω, (((∑ q ∈ Finset.range K, (EQ I sel q).indicator (1 : ValueTable n m → ℝ≥0∞) ω) +
          (B : ℝ≥0∞)) + Gc.indicator (fun _ => ((2 * n * m + m : ℕ) : ℝ≥0∞)) ω) ∂I.law :=
        lintegral_mono hpt
    _ = ∫⁻ ω, ((∑ q ∈ Finset.range K, (EQ I sel q).indicator (1 : ValueTable n m → ℝ≥0∞) ω) +
          (B : ℝ≥0∞)) ∂I.law +
        ∫⁻ ω, Gc.indicator (fun _ => ((2 * n * m + m : ℕ) : ℝ≥0∞)) ω ∂I.law :=
        lintegral_add_left hmeas _
    _ ≤ _ := by
        gcongr ?_ + ?_
        · rw [lintegral_add_right _ measurable_const,
            lintegral_finsetSum _ (fun q _ => measurable_one.indicator (meas_EQ I sel q))]
          simp only [lintegral_const, measure_univ, mul_one]
          gcongr with q hq
          rw [lintegral_indicator_one (meas_EQ I sel q)]
          exact law_EQ I sel q
        · exact lintegral_indicator_const_le _ _
theorem lint_zcard (I : Instance n m) (sel : Selector n m) (B : ℕ) (Gc : Set (ValueTable n m))
    (h : ∀ ω, ω ∉ Gc → happyReveals I (tr I sel) (alg2Bound n m) ω ≤ B) :
    ∫⁻ ω, ((alg2 I ω sel).final.Z.card : ℝ≥0∞) ∂I.law ≤
      2 * (n : ℝ≥0∞) + B + ((n * m : ℕ) : ℝ≥0∞) * I.law Gc := by
  have hpt : ∀ ω, ((alg2 I ω sel).final.Z.card : ℝ≥0∞) ≤
      ((unhappyReveals I (tr I sel) (alg2Bound n m) ω : ℝ≥0∞) + (B : ℝ≥0∞)) +
        Gc.indicator (fun _ => ((n * m : ℕ) : ℝ≥0∞)) ω := by
    intro ω
    have hc := card_eq_reveals I (proc I sel) (alg2Bound n m) ω
    rw [tr_zero, tr_final I sel ω _ le_rfl, Finset.card_empty, zero_add] at hc
    by_cases hω : ω ∈ Gc
    · rw [Set.indicator_of_mem hω]
      refine le_add_left ?_
      have : (alg2 I ω sel).final.Z.card ≤ n * m := by
        simpa using Finset.card_le_univ (alg2 I ω sel).final.Z
      exact_mod_cast this
    · rw [Set.indicator_of_notMem hω, add_zero]
      have := h ω hω
      have h' : (alg2 I ω sel).final.Z.card ≤
          unhappyReveals I (tr I sel) (alg2Bound n m) ω + B := by omega
      exact_mod_cast h'
  have hmu : Measurable fun ω => (unhappyReveals I (tr I sel) (alg2Bound n m) ω : ℝ≥0∞) :=
    (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp
      (measurable_unhappyReveals I (proc I sel) _)
  calc ∫⁻ ω, ((alg2 I ω sel).final.Z.card : ℝ≥0∞) ∂I.law
      ≤ ∫⁻ ω, (((unhappyReveals I (tr I sel) (alg2Bound n m) ω : ℝ≥0∞) + (B : ℝ≥0∞)) +
        Gc.indicator (fun _ => ((n * m : ℕ) : ℝ≥0∞)) ω) ∂I.law := lintegral_mono hpt
    _ = ∫⁻ ω, ((unhappyReveals I (tr I sel) (alg2Bound n m) ω : ℝ≥0∞) + (B : ℝ≥0∞)) ∂I.law +
        ∫⁻ ω, Gc.indicator (fun _ => ((n * m : ℕ) : ℝ≥0∞)) ω ∂I.law :=
        lintegral_add_left (hmu.add measurable_const) _
    _ ≤ _ := by
        gcongr ?_ + ?_
        · rw [lintegral_add_right _ measurable_const]
          simp only [lintegral_const, measure_univ, mul_one]
          gcongr
          exact unhappy_bound I (proc I sel) (tr_zero I sel) _
        · exact lintegral_indicator_const_le _ _
theorem toE (a b c e k L : ℕ) :
    ((a : ℕ) : ℝ≥0∞) * ((b : ℝ≥0∞) * (1 / 2) ^ k + (b : ℝ≥0∞) * (3 / 4) ^ k +
      (c : ℝ≥0∞) * (3 / 4) ^ k + 2 ^ e * (3 / 4) ^ L) =
    ENNReal.ofReal ((a : ℝ) * ((b : ℝ) * (1 / 2) ^ k + (b : ℝ) * (3 / 4) ^ k +
      (c : ℝ) * (3 / 4) ^ k + 2 ^ e * (3 / 4) ^ L)) := by
  have h12 : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have h34 : ENNReal.ofReal (3 / 4 : ℝ) = 3 / 4 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num), h12, h34]
  simp
theorem asymp : ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n → 5400 * Real.logb 2 n ^ 3 ≤ n := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound
    (c := Real.log 2 ^ 3 / 5400) (by positivity)
  have h2 := tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h2
  refine ⟨max N 2, le_max_right _ _, fun n hn => ?_⟩
  have := hN n (le_trans (le_max_left _ _) hn)
  simp only [id, Real.norm_eq_abs] at this
  have hn0 : (0 : ℝ) ≤ n := by positivity
  rw [abs_of_nonneg hn0] at this
  have h3 : Real.log n ^ 3 ≤ Real.log 2 ^ 3 / 5400 * n :=
    le_trans (le_abs_self _) this
  rw [Real.logb, div_pow]
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith
theorem kLog_facts (n : ℕ) (hn : 1 ≤ n) :
    10 * Real.logb 2 n ≤ (kLog n : ℝ) ∧ (kLog n : ℝ) < 10 * Real.logb 2 n + 1 ∧
      0 ≤ Real.logb 2 n ∧ (n : ℝ) = (2 : ℝ) ^ Real.logb 2 n := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hl0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  refine ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity), hl0, ?_⟩
  rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
theorem pow10_le (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ 10 ≤ 2 ^ kLog n := by
  obtain ⟨h1, -, hl0, hn2⟩ := kLog_facts n hn
  calc (n : ℝ) ^ 10 = ((2 : ℝ) ^ Real.logb 2 n) ^ (10 : ℕ) := by rw [← hn2]
    _ = (2 : ℝ) ^ (Real.logb 2 n * (10 : ℕ)) := (Real.rpow_mul_natCast (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ ((kLog n : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ = 2 ^ kLog n := Real.rpow_natCast 2 _
theorem pow10_le_nat (n : ℕ) (hn : 1 ≤ n) : n ^ 10 ≤ 2 ^ kLog n := by
  have := pow10_le n hn
  exact_mod_cast this
theorem kLog_le (n : ℕ) (hn : 1 ≤ n) : kLog n ≤ 10 * n := by
  obtain ⟨-, h2, -, -⟩ := kLog_facts n hn
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : Real.logb 2 n < n := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hpos, Real.rpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self
  have : (kLog n : ℝ) < 10 * n + 1 := by linarith
  have : kLog n < 10 * n + 1 := by exact_mod_cast this
  omega
theorem log_ge_one (n : ℕ) (hn : 2 ≤ n) : 1 ≤ Real.logb 2 n := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  exact_mod_cast hn
theorem pow4_le (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ^ 4 ≤ (4 / 3) ^ kLog n := by
  obtain ⟨h1, -, hl0, hn2⟩ := kLog_facts n hn
  calc (n : ℝ) ^ 4 = ((2 : ℝ) ^ Real.logb 2 n) ^ (4 : ℕ) := by rw [← hn2]
    _ = (2 : ℝ) ^ (Real.logb 2 n * (4 : ℕ)) := (Real.rpow_mul_natCast (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ ((4 : ℕ) * Real.logb 2 n) := by rw [mul_comm]
    _ = ((2 : ℝ) ^ (4 : ℕ)) ^ Real.logb 2 n := Real.rpow_natCast_mul (by norm_num) _ _
    _ ≤ ((4 / 3 : ℝ) ^ (10 : ℕ)) ^ Real.logb 2 n :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) hl0
    _ = (4 / 3 : ℝ) ^ ((10 : ℕ) * Real.logb 2 n) := (Real.rpow_natCast_mul (by norm_num) _ _).symm
    _ ≤ (4 / 3 : ℝ) ^ ((kLog n : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ = (4 / 3) ^ kLog n := Real.rpow_natCast _ _
theorem quarter_pow (j : ℕ) : (2 : ℝ) ^ ((j : ℝ) / 4) ≤ (4 / 3) ^ j := by
  calc (2 : ℝ) ^ ((j : ℝ) / 4) ≤ ((4 / 3 : ℝ) ^ (4 : ℕ)) ^ ((j : ℝ) / 4) :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    _ = (4 / 3 : ℝ) ^ ((4 : ℕ) * ((j : ℝ) / 4)) := (Real.rpow_natCast_mul (by norm_num) _ _).symm
    _ = (4 / 3 : ℝ) ^ ((j : ℕ) : ℝ) := by congr 1; push_cast; ring
    _ = (4 / 3) ^ j := Real.rpow_natCast _ _
theorem up_le (n : ℕ) (hn : 2 ≤ n) (hA : 5400 * Real.logb 2 n ^ 3 ≤ n) (j : ℕ)
    (hj : (n : ℝ) - kLog n ≤ j) : 2 ^ (kLog n ^ 3) * (n : ℝ) ^ 6 ≤ (4 / 3) ^ j := by
  obtain ⟨h1, h2, hl0, hn2⟩ := kLog_facts n (by omega)
  have hl1 := log_ge_one n hn
  set l := Real.logb 2 n with hl
  set k := kLog n with hk
  have hk11 : (k : ℝ) ≤ 11 * l := by linarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk3 : (k : ℝ) ^ 3 ≤ (11 * l) ^ 3 := pow_le_pow_left₀ hk0 hk11 3
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
  have hll : l ≤ l ^ 3 := by nlinarith
  have hexp : (k : ℝ) ^ 3 + 6 * l ≤ (j : ℝ) / 4 := by nlinarith
  calc 2 ^ (k ^ 3) * (n : ℝ) ^ 6 = (2 : ℝ) ^ (((k ^ 3 : ℕ) : ℝ)) * ((2 : ℝ) ^ l) ^ (6 : ℕ) := by
        rw [Real.rpow_natCast, ← hn2]
    _ = (2 : ℝ) ^ (((k ^ 3 : ℕ) : ℝ) + l * (6 : ℕ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_mul_natCast (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((j : ℝ) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    _ ≤ (4 / 3) ^ j := quarter_pow j
theorem badS_real (n m : ℕ) (hn : 2 ≤ n) (hA : 5400 * Real.logb 2 n ^ 3 ≤ n) (hnm : n ≤ m)
    (hS : m - n + 1 ≤ kLog n) :
    ((2 * n * m + m : ℕ) : ℝ) * ((n : ℝ) * (1 / 2) ^ kLog n + (n : ℝ) * (3 / 4) ^ kLog n +
      (m : ℝ) * (3 / 4) ^ kLog n + 2 ^ (kLog n ^ 3) * (3 / 4) ^ (min n (m - (kLog n - 1)))) ≤ 1 := by
  obtain ⟨h1, h2, hl0, hn2⟩ := kLog_facts n (by omega)
  have hl1 := log_ge_one n hn
  set l := Real.logb 2 n with hl
  set k := kLog n with hk
  set L := min n (m - (k - 1)) with hL
  have hl2 : 1 ≤ l ^ 2 := one_le_pow₀ hl1
  have hl3 : 1 ≤ l ^ 3 := one_le_pow₀ hl1
  have hll : l ≤ l ^ 3 := by nlinarith
  have hn5400 : (5400 : ℝ) ≤ n := by nlinarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hmk : m ≤ n + k := by omega
  have hm : (m : ℝ) ≤ 2 * n := by
    have : (m : ℝ) ≤ n + k := by exact_mod_cast hmk
    linarith
  have hLk : n ≤ L + k := by omega
  have hLR : (n : ℝ) - k ≤ L := by
    have : (n : ℝ) ≤ L + k := by exact_mod_cast hLk
    linarith
  set u : ℝ := (1 / 2) ^ k with hu
  set v : ℝ := (3 / 4) ^ k with hv
  set w : ℝ := (3 / 4) ^ L with hw
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hu1 : u * (n : ℝ) ^ 10 ≤ 1 := by
    have e : u * 2 ^ k = 1 := by rw [hu, ← mul_pow]; norm_num
    calc u * (n : ℝ) ^ 10 ≤ u * 2 ^ k := mul_le_mul_of_nonneg_left (pow10_le n (by omega)) hu0
      _ = 1 := e
  have hv1 : v * (n : ℝ) ^ 4 ≤ 1 := by
    have e : v * (4 / 3) ^ k = 1 := by rw [hv, ← mul_pow]; norm_num
    calc v * (n : ℝ) ^ 4 ≤ v * (4 / 3) ^ k := mul_le_mul_of_nonneg_left (pow4_le n (by omega)) hv0
      _ = 1 := e
  have hw1 : w * (2 ^ (k ^ 3) * (n : ℝ) ^ 6) ≤ 1 := by
    have e : w * (4 / 3) ^ L = 1 := by rw [hw, ← mul_pow]; norm_num
    calc w * (2 ^ (k ^ 3) * (n : ℝ) ^ 6) ≤ w * (4 / 3) ^ L :=
          mul_le_mul_of_nonneg_left (up_le n hn hA L hLR) hw0
      _ = 1 := e
  have ha : ((2 * n * m + m : ℕ) : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by push_cast; nlinarith
  have ha0 : (0 : ℝ) ≤ ((2 * n * m + m : ℕ) : ℝ) := by positivity
  have hn7 : (128 : ℝ) ≤ (n : ℝ) ^ 7 := by
    calc (128 : ℝ) = 2 ^ 7 := by norm_num
      _ ≤ (n : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) hnR 7
  have hn4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hnR 4
  have hn3u : (n : ℝ) ^ 3 * u ≤ 1 / 128 := by
    have : 128 * ((n : ℝ) ^ 3 * u) ≤ (n : ℝ) ^ 7 * ((n : ℝ) ^ 3 * u) :=
      mul_le_mul_of_nonneg_right hn7 (by positivity)
    have e : (n : ℝ) ^ 7 * ((n : ℝ) ^ 3 * u) = u * (n : ℝ) ^ 10 := by ring
    linarith
  have hn3v : (n : ℝ) ^ 3 * v ≤ 1 / 5400 := by
    have : 5400 * ((n : ℝ) ^ 3 * v) ≤ (n : ℝ) * ((n : ℝ) ^ 3 * v) :=
      mul_le_mul_of_nonneg_right hn5400 (by positivity)
    have e : (n : ℝ) * ((n : ℝ) ^ 3 * v) = v * (n : ℝ) ^ 4 := by ring
    linarith
  have hn2w : (n : ℝ) ^ 2 * (2 ^ (k ^ 3) * w) ≤ 1 / 16 := by
    have : 16 * ((n : ℝ) ^ 2 * (2 ^ (k ^ 3) * w)) ≤ (n : ℝ) ^ 4 * ((n : ℝ) ^ 2 * (2 ^ (k ^ 3) * w)) :=
      mul_le_mul_of_nonneg_right hn4 (by positivity)
    have e : (n : ℝ) ^ 4 * ((n : ℝ) ^ 2 * (2 ^ (k ^ 3) * w)) = w * (2 ^ (k ^ 3) * (n : ℝ) ^ 6) := by
      ring
    linarith
  have t1 : ((2 * n * m + m : ℕ) : ℝ) * ((n : ℝ) * u) ≤ 6 / 128 := by
    calc ((2 * n * m + m : ℕ) : ℝ) * ((n : ℝ) * u) ≤ 6 * (n : ℝ) ^ 2 * ((n : ℝ) * u) :=
          mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 6 * ((n : ℝ) ^ 3 * u) := by ring
      _ ≤ 6 / 128 := by linarith
  have t2 : ((2 * n * m + m : ℕ) : ℝ) * (((n : ℝ) + m) * v) ≤ 18 / 5400 := by
    calc ((2 * n * m + m : ℕ) : ℝ) * (((n : ℝ) + m) * v) ≤ 6 * (n : ℝ) ^ 2 * (3 * (n : ℝ) * v) :=
          mul_le_mul ha (mul_le_mul_of_nonneg_right (by linarith) hv0) (by positivity)
            (by positivity)
      _ = 18 * ((n : ℝ) ^ 3 * v) := by ring
      _ ≤ 18 / 5400 := by linarith
  have t3 : ((2 * n * m + m : ℕ) : ℝ) * (2 ^ (k ^ 3) * w) ≤ 6 / 16 := by
    calc ((2 * n * m + m : ℕ) : ℝ) * (2 ^ (k ^ 3) * w) ≤ 6 * (n : ℝ) ^ 2 * (2 ^ (k ^ 3) * w) :=
          mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 6 * ((n : ℝ) ^ 2 * (2 ^ (k ^ 3) * w)) := by ring
      _ ≤ 6 / 16 := by linarith
  have e : ((2 * n * m + m : ℕ) : ℝ) * ((n : ℝ) * u + (n : ℝ) * v + (m : ℝ) * v + 2 ^ (k ^ 3) * w) =
      ((2 * n * m + m : ℕ) : ℝ) * ((n : ℝ) * u) + ((2 * n * m + m : ℕ) : ℝ) * (((n : ℝ) + m) * v) +
        ((2 * n * m + m : ℕ) : ℝ) * (2 ^ (k ^ 3) * w) := by ring
  rw [e]
  linarith
theorem probS_real (n : ℕ) (hn : 2 ≤ n) (hA : 5400 * Real.logb 2 n ^ 3 ≤ n) :
    (n : ℝ) * (1 / 2) ^ kLog n + (n : ℝ) * (3 / 4) ^ kLog n +
      (n : ℝ) * (3 / 4) ^ kLog n + 2 ^ (kLog n ^ 3) * (3 / 4) ^ (min n (n - (kLog n - 1))) ≤
      4 / (n : ℝ) ^ 3 := by
  obtain ⟨h1, h2, hl0, hn2⟩ := kLog_facts n (by omega)
  set k := kLog n with hk
  set L := min n (n - (k - 1)) with hL
  have hLk : n ≤ L + k := by omega
  have hLR : (n : ℝ) - k ≤ L := by
    have : (n : ℝ) ≤ L + k := by exact_mod_cast hLk
    linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set u : ℝ := (1 / 2) ^ k with hu
  set v : ℝ := (3 / 4) ^ k with hv
  set w : ℝ := (3 / 4) ^ L with hw
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hu1 : u * (n : ℝ) ^ 10 ≤ 1 := by
    have e : u * 2 ^ k = 1 := by rw [hu, ← mul_pow]; norm_num
    calc u * (n : ℝ) ^ 10 ≤ u * 2 ^ k := mul_le_mul_of_nonneg_left (pow10_le n (by omega)) hu0
      _ = 1 := e
  have hv1 : v * (n : ℝ) ^ 4 ≤ 1 := by
    have e : v * (4 / 3) ^ k = 1 := by rw [hv, ← mul_pow]; norm_num
    calc v * (n : ℝ) ^ 4 ≤ v * (4 / 3) ^ k := mul_le_mul_of_nonneg_left (pow4_le n (by omega)) hv0
      _ = 1 := e
  have hw1 : w * (2 ^ (k ^ 3) * (n : ℝ) ^ 6) ≤ 1 := by
    have e : w * (4 / 3) ^ L = 1 := by rw [hw, ← mul_pow]; norm_num
    calc w * (2 ^ (k ^ 3) * (n : ℝ) ^ 6) ≤ w * (4 / 3) ^ L :=
          mul_le_mul_of_nonneg_left (up_le n hn hA L hLR) hw0
      _ = 1 := e
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have p6 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 10 := pow_le_pow_right₀ hn1 (by norm_num)
  have p3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by norm_num)
  have a1 : (n : ℝ) ^ 4 * u ≤ 1 := by nlinarith
  have a3 : (n : ℝ) ^ 3 * (2 ^ (k ^ 3) * w) ≤ 1 := by
    have : (n : ℝ) ^ 3 * (2 ^ (k ^ 3) * w) ≤ (n : ℝ) ^ 6 * (2 ^ (k ^ 3) * w) :=
      mul_le_mul_of_nonneg_right p3 (by positivity)
    nlinarith
  have hn3 : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  rw [le_div_iff₀ hn3]
  nlinarith
theorem regL_nat (n m : ℕ) (hn : 2 ≤ n) (hnm : n ≤ m) (hL : kLog n < m - n + 1) :
    (2 * n * m + m) * n ≤ 2 ^ (m - n + 1) := by
  have hk10 := pow10_le_nat n (by omega)
  have hk := kLog_le n (by omega)
  set k := kLog n with hkk
  obtain ⟨y, hy⟩ : ∃ y, m - n + 1 = k + 1 + y := ⟨m - n + 1 - (k + 1), by omega⟩
  have hm : m = n + k + y := by omega
  rw [hy, pow_add]
  have hy2 : y + 1 ≤ 2 ^ y := Nat.lt_two_pow_self
  have hmy : m ≤ (n + k) * 2 ^ y := by
    rw [hm]; nlinarith
  have hn7 : 128 ≤ n ^ 7 := by
    calc 128 = 2 ^ 7 := by norm_num
      _ ≤ n ^ 7 := Nat.pow_le_pow_left hn 7
  have h10 : n ^ 10 = n ^ 3 * n ^ 7 := by ring
  have hpoly : (2 * n + 1) * n * (n + k) ≤ 2 ^ (k + 1) := by
    have : (2 * n + 1) * n * (n + k) ≤ 33 * n ^ 3 := by
      calc (2 * n + 1) * n * (n + k) ≤ (3 * n) * n * (11 * n) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) (by omega)
        _ = 33 * n ^ 3 := by ring
    have : 33 * n ^ 3 ≤ 2 * n ^ 10 := by
      rw [h10]
      have h33 : 33 ≤ 2 * n ^ 7 := by omega
      calc 33 * n ^ 3 = n ^ 3 * 33 := by ring
        _ ≤ n ^ 3 * (2 * n ^ 7) := Nat.mul_le_mul_left _ h33
        _ = 2 * (n ^ 3 * n ^ 7) := by ring
    rw [pow_succ]; omega
  calc (2 * n * m + m) * n = (2 * n + 1) * n * m := by ring
    _ ≤ (2 * n + 1) * n * ((n + k) * 2 ^ y) := Nat.mul_le_mul_left _ hmy
    _ = (2 * n + 1) * n * (n + k) * 2 ^ y := by ring
    _ ≤ 2 ^ (k + 1) * 2 ^ y := Nat.mul_le_mul_right _ hpoly
theorem natlog_le (n : ℕ) (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hn), Real.rpow_natCast]
  exact_mod_cast Nat.pow_log_le_self 2 (by omega)
theorem enn_half (a K : ℕ) (c : ℝ≥0∞) (h : (a : ℝ≥0∞) ≤ c * 2 ^ K) :
    (a : ℝ≥0∞) * (1 / 2) ^ K ≤ c := by
  calc (a : ℝ≥0∞) * (1 / 2) ^ K ≤ c * 2 ^ K * (1 / 2) ^ K := by gcongr
    _ = c * (2 * (1 / 2)) ^ K := by rw [mul_pow, mul_assoc]
    _ = c := by rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]; simp
theorem sum_min_le (n K : ℕ) :
    ∑ q ∈ Finset.range K, min 1 ((n : ℝ≥0∞) * (1 / 2) ^ q) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ≥0∞) + 2 * ((n : ℝ≥0∞) * (1 / 2) ^ (Nat.log 2 n + 1)) := by
  set L := Nat.log 2 n + 1 with hL
  calc ∑ q ∈ Finset.range K, min 1 ((n : ℝ≥0∞) * (1 / 2) ^ q)
      ≤ ∑ q ∈ Finset.range (L + K), min 1 ((n : ℝ≥0∞) * (1 / 2) ^ q) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    _ = ∑ q ∈ Finset.range L, min 1 ((n : ℝ≥0∞) * (1 / 2) ^ q) +
        ∑ j ∈ Finset.range K, min 1 ((n : ℝ≥0∞) * (1 / 2) ^ (L + j)) := Finset.sum_range_add _ _ _
    _ ≤ ∑ q ∈ Finset.range L, (1 : ℝ≥0∞) +
        ∑ j ∈ Finset.range K, ((n : ℝ≥0∞) * (1 / 2) ^ L) * (1 / 2) ^ j := by
        gcongr with q hq j hj
        · exact min_le_left _ _
        · rw [pow_add, ← mul_assoc]; exact min_le_right _ _
    _ ≤ (L : ℝ≥0∞) + ((n : ℝ≥0∞) * (1 / 2) ^ L) * 2 := by
        rw [← Finset.mul_sum]
        gcongr
        · simp
        · calc ∑ j ∈ Finset.range K, (1 / 2 : ℝ≥0∞) ^ j ≤ ∑' j, (1 / 2 : ℝ≥0∞) ^ j :=
                ENNReal.sum_le_tsum _
            _ = 2 := by rw [ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two, inv_inv]
    _ = _ := by ring
theorem half_pow_le (n : ℕ) : (n : ℝ≥0∞) * (1 / 2) ^ (Nat.log 2 n + 1) ≤ 1 := by
  refine enn_half n _ 1 ?_
  rw [one_mul]
  exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
theorem kLog_ge_ten (n : ℕ) (hn : 2 ≤ n) : 10 ≤ kLog n := by
  obtain ⟨h1, -, -, -⟩ := kLog_facts n (by omega)
  have := log_ge_one n hn
  have : (10 : ℝ) ≤ kLog n := by linarith
  exact_mod_cast this
theorem kLog_le_11 (n : ℕ) (hn : 2 ≤ n) : (kLog n : ℝ) ≤ 11 * Real.logb 2 n := by
  obtain ⟨-, h2, -, -⟩ := kLog_facts n (by omega)
  have := log_ge_one n hn
  linarith
theorem poly_le (n : ℕ) (hn : 2 ≤ n) :
    ((Nat.log 2 n + 4 + kLog n ^ 3 : ℕ) : ℝ) ≤ 1400 * Real.logb 2 n ^ 3 := by
  have hl1 := log_ge_one n hn
  have hnl := natlog_le n (by omega)
  have hk := kLog_le_11 n hn
  have hk3 : (kLog n : ℝ) ^ 3 ≤ (11 * Real.logb 2 n) ^ 3 := pow_le_pow_left₀ (by positivity) hk 3
  have hl2 : 1 ≤ Real.logb 2 n ^ 2 := one_le_pow₀ hl1
  have hl3 : 1 ≤ Real.logb 2 n ^ 3 := one_le_pow₀ hl1
  have hll : Real.logb 2 n ≤ Real.logb 2 n ^ 3 := by nlinarith
  push_cast
  nlinarith
theorem sum_le_two (n K : ℕ) :
    ∑ q ∈ Finset.range K, min 1 ((n : ℝ≥0∞) * (1 / 2) ^ q) ≤
      ((Nat.log 2 n + 1 : ℕ) : ℝ≥0∞) + 2 := by
  refine (sum_min_le n K).trans (add_le_add le_rfl ?_)
  calc 2 * ((n : ℝ≥0∞) * (1 / 2) ^ (Nat.log 2 n + 1)) ≤ 2 * 1 := by gcongr; exact half_pow_le n
    _ = 2 := mul_one 2
theorem bad_le_one (I : Instance n m) (_hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (_hsel : IsMaxMatchingSelector sel) (hn : 2 ≤ n)
    (hA : 5400 * Real.logb 2 n ^ 3 ≤ n) (hS : m - n + 1 ≤ kLog n) :
    ((2 * n * m + m : ℕ) : ℝ≥0∞) *
      I.law (GcS I sel (alg2K n m) (min n (m - (alg2K n m - 1)))) ≤ 1 := by
  have hK : alg2K n m = kLog n := max_eq_left hS
  rw [hK]
  calc ((2 * n * m + m : ℕ) : ℝ≥0∞) * I.law (GcS I sel (kLog n) (min n (m - (kLog n - 1))))
      ≤ ((2 * n * m + m : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * (1 / 2) ^ kLog n +
          (n : ℝ≥0∞) * (3 / 4) ^ kLog n + (m : ℝ≥0∞) * (3 / 4) ^ kLog n +
          2 ^ (kLog n ^ 3) * (3 / 4) ^ (min n (m - (kLog n - 1)))) := by
        gcongr; exact law_GcS I sel _ _
    _ = ENNReal.ofReal (((2 * n * m + m : ℕ) : ℝ) * ((n : ℝ) * (1 / 2) ^ kLog n +
          (n : ℝ) * (3 / 4) ^ kLog n + (m : ℝ) * (3 / 4) ^ kLog n +
          2 ^ (kLog n ^ 3) * (3 / 4) ^ (min n (m - (kLog n - 1))))) := toE _ _ _ _ _ _
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (badS_real n m hn hA hnm hS)
    _ = 1 := ENNReal.ofReal_one
theorem badL_le_one (I : Instance n m) (sel : Selector n m) (hnm : n ≤ m) (hn : 2 ≤ n)
    (hL : kLog n < m - n + 1) :
    ((2 * n * m + m : ℕ) : ℝ≥0∞) * I.law (GcL I sel (alg2K n m)) ≤ 1 := by
  have hK : alg2K n m = m - n + 1 := max_eq_right hL.le
  calc ((2 * n * m + m : ℕ) : ℝ≥0∞) * I.law (GcL I sel (alg2K n m))
      ≤ ((2 * n * m + m : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * (1 / 2) ^ alg2K n m) := by
        gcongr; exact law_GcL I sel _
    _ = (((2 * n * m + m) * n : ℕ) : ℝ≥0∞) * (1 / 2) ^ alg2K n m := by push_cast; ring
    _ ≤ 1 := enn_half _ _ 1 (by rw [one_mul, hK]; exact_mod_cast regL_nat n m hn hnm hL)
theorem rounds_main (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (hn : 2 ≤ n)
    (hA : 5400 * Real.logb 2 n ^ 3 ≤ n) :
    ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ((Nat.log 2 n + 4 + kLog n ^ 3 : ℕ) : ℝ≥0∞) := by
  have hsum := sum_le_two n (alg2K n m)
  rcases le_or_gt (m - n + 1) (kLog n) with hS | hL
  · have hK : alg2K n m = kLog n := max_eq_left hS
    have hK1 : 1 ≤ alg2K n m := by rw [hK]; have := kLog_ge_ten n hn; omega
    have h := lint_rounds I sel (alg2K n m) (alg2K n m ^ 3)
      (GcS I sel (alg2K n m) (min n (m - (alg2K n m - 1))))
      (fun ω hω => (goodS I hI hnm sel hsel ω hK1 hω).1)
    have hb := bad_le_one I hI hnm sel hsel hn hA hS
    calc _ ≤ _ := h
      _ ≤ (((Nat.log 2 n + 1 : ℕ) : ℝ≥0∞) + 2) + ((alg2K n m ^ 3 : ℕ) : ℝ≥0∞) + 1 :=
          add_le_add (add_le_add hsum le_rfl) hb
      _ = ((Nat.log 2 n + 4 + kLog n ^ 3 : ℕ) : ℝ≥0∞) := by rw [hK]; push_cast; ring
  · have hK : alg2K n m = m - n + 1 := max_eq_right hL.le
    have hLp : n ≤ m - (alg2K n m - 1) := by rw [hK]; omega
    have h := lint_rounds I sel (alg2K n m) 0 (GcL I sel (alg2K n m))
      (fun ω hω => by simpa using (goodL I hI hnm sel hsel ω hLp hω).1)
    have hb := badL_le_one I sel hnm hn hL
    calc _ ≤ _ := h
      _ ≤ (((Nat.log 2 n + 1 : ℕ) : ℝ≥0∞) + 2) + ((0 : ℕ) : ℝ≥0∞) + 1 :=
          add_le_add (add_le_add hsum le_rfl) hb
      _ ≤ ((Nat.log 2 n + 4 + kLog n ^ 3 : ℕ) : ℝ≥0∞) := by
          rw [show (((Nat.log 2 n + 1 : ℕ) : ℝ≥0∞) + 2) + ((0 : ℕ) : ℝ≥0∞) + 1 =
            ((Nat.log 2 n + 4 : ℕ) : ℝ≥0∞) by push_cast; ring]
          exact_mod_cast (by omega : Nat.log 2 n + 4 ≤ Nat.log 2 n + 4 + kLog n ^ 3)
theorem zcard_main (I : Instance n m) (hI : I.BilaterallyExAnteEquiv) (hnm : n ≤ m)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) (hn : 2 ≤ n)
    (hA : 5400 * Real.logb 2 n ^ 3 ≤ n) :
    ∫⁻ ω, ((alg2 I ω sel).final.Z.card : ℝ≥0∞) ∂I.law ≤
      ((2 * n + kLog n ^ 3 + 1 : ℕ) : ℝ≥0∞) := by
  have hnm' : ((n * m : ℕ) : ℝ≥0∞) ≤ ((2 * n * m + m : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by nlinarith : n * m ≤ 2 * n * m + m)
  rcases le_or_gt (m - n + 1) (kLog n) with hS | hL
  · have hK : alg2K n m = kLog n := max_eq_left hS
    have hK1 : 1 ≤ alg2K n m := by rw [hK]; have := kLog_ge_ten n hn; omega
    have h := lint_zcard I sel (alg2K n m ^ 3)
      (GcS I sel (alg2K n m) (min n (m - (alg2K n m - 1))))
      (fun ω hω => (goodS I hI hnm sel hsel ω hK1 hω).2.1)
    have hb := (mul_le_mul_of_nonneg_right hnm' (zero_le)).trans (bad_le_one I hI hnm sel hsel hn hA hS)
    calc _ ≤ _ := h
      _ ≤ 2 * (n : ℝ≥0∞) + ((alg2K n m ^ 3 : ℕ) : ℝ≥0∞) + 1 := add_le_add le_rfl hb
      _ = ((2 * n + kLog n ^ 3 + 1 : ℕ) : ℝ≥0∞) := by rw [hK]; push_cast; ring
  · have hK : alg2K n m = m - n + 1 := max_eq_right hL.le
    have hLp : n ≤ m - (alg2K n m - 1) := by rw [hK]; omega
    have h := lint_zcard I sel 0 (GcL I sel (alg2K n m))
      (fun ω hω => by simp [(goodL I hI hnm sel hsel ω hLp hω).2])
    have hb := (mul_le_mul_of_nonneg_right hnm' (zero_le)).trans (badL_le_one I sel hnm hn hL)
    calc _ ≤ _ := h
      _ ≤ 2 * (n : ℝ≥0∞) + ((0 : ℕ) : ℝ≥0∞) + 1 := add_le_add le_rfl hb
      _ ≤ ((2 * n + kLog n ^ 3 + 1 : ℕ) : ℝ≥0∞) := by
          rw [show 2 * (n : ℝ≥0∞) + ((0 : ℕ) : ℝ≥0∞) + 1 = ((2 * n + 1 : ℕ) : ℝ≥0∞) by
            push_cast; ring]
          exact_mod_cast (by omega : 2 * n + 1 ≤ 2 * n + kLog n ^ 3 + 1)
theorem three_m (m : ℕ) : 3 * m ≤ 2 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      rw [pow_succ]; omega
theorem partv (hm : n + kLog n ≤ m) (I : Instance n m) (hI : I.BilaterallyExAnteEquiv)
    (sel : Selector n m) (hsel : IsMaxMatchingSelector sel) :
    ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (4 + Real.logb 2 n) := by
  have hnm : n ≤ m := by omega
  have hL : kLog n < m - n + 1 := by omega
  have hK : alg2K n m = m - n + 1 := max_eq_right hL.le
  have hLp : n ≤ m - (alg2K n m - 1) := by rw [hK]; omega
  have h := lint_rounds I sel (alg2K n m) 0 (GcL I sel (alg2K n m))
    (fun ω hω => by simpa using (goodL I hI hnm sel hsel ω hLp hω).1)
  have hsum := sum_min_le n (alg2K n m)
  have hlaw : ((2 * n * m + m : ℕ) : ℝ≥0∞) * I.law (GcL I sel (alg2K n m)) ≤
      (((2 * n * m + m) * n : ℕ) : ℝ≥0∞) * (1 / 2) ^ alg2K n m := by
    calc ((2 * n * m + m : ℕ) : ℝ≥0∞) * I.law (GcL I sel (alg2K n m))
        ≤ ((2 * n * m + m : ℕ) : ℝ≥0∞) * ((n : ℝ≥0∞) * (1 / 2) ^ alg2K n m) := by
          gcongr; exact law_GcL I sel _
      _ = (((2 * n * m + m) * n : ℕ) : ℝ≥0∞) * (1 / 2) ^ alg2K n m := by push_cast; ring
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · 
      have hs0 : ∑ q ∈ Finset.range (alg2K 0 m), min 1 (((0 : ℕ) : ℝ≥0∞) * (1 / 2) ^ q) = 0 := by
        simp
      have hb0 : ((2 * 0 * m + m : ℕ) : ℝ≥0∞) * I.law (GcL I sel (alg2K 0 m)) ≤ 0 :=
        hlaw.trans (by simp)
      calc _ ≤ _ := h
        _ ≤ 0 + ((0 : ℕ) : ℝ≥0∞) + 0 := by rw [hs0]; exact add_le_add le_rfl hb0
        _ ≤ _ := by simp
    · 
      have hs1 : ∑ q ∈ Finset.range (alg2K 1 m), min 1 (((1 : ℕ) : ℝ≥0∞) * (1 / 2) ^ q) ≤ 2 := by
        refine hsum.trans ?_
        simp only [Nat.log_one_right, zero_add, Nat.cast_one, one_mul, pow_one]
        rw [ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
        norm_num
      have hb1 : ((2 * 1 * m + m : ℕ) : ℝ≥0∞) * I.law (GcL I sel (alg2K 1 m)) ≤ 2 := by
        refine hlaw.trans (enn_half _ _ 2 ?_)
        rw [hK]
        have h3 := three_m m
        have : (2 * 1 * m + m) * 1 ≤ 2 * 2 ^ (m - 1 + 1) := by
          rw [show m - 1 + 1 = m by omega]; omega
        exact_mod_cast this
      calc _ ≤ _ := h
        _ ≤ 2 + ((0 : ℕ) : ℝ≥0∞) + 2 := add_le_add (add_le_add hs1 le_rfl) hb1
        _ = ENNReal.ofReal (4 + Real.logb 2 ((1 : ℕ) : ℝ)) := by
          simp only [Nat.cast_one, Real.logb_one, add_zero, Nat.cast_zero]
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ENNReal.ofReal_natCast]
          norm_num
  · have hb := badL_le_one I sel hnm hn hL
    have hs2 := sum_le_two n (alg2K n m)
    calc _ ≤ _ := h
      _ ≤ (((Nat.log 2 n + 1 : ℕ) : ℝ≥0∞) + 2) + ((0 : ℕ) : ℝ≥0∞) + 1 :=
          add_le_add (add_le_add hs2 le_rfl) hb
      _ = ENNReal.ofReal ((Nat.log 2 n + 4 : ℕ) : ℝ) := by
          rw [ENNReal.ofReal_natCast]; push_cast; ring
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have := natlog_le n (by omega)
          push_cast; linarith
theorem partiv (n : ℕ) (hn : 2 ≤ n) (hA : 5400 * Real.logb 2 n ^ 3 ≤ n) (I : Instance n n)
    (hI : I.BilaterallyExAnteEquiv) (sel : Selector n n) (hsel : IsMaxMatchingSelector sel) :
    MeasurableSet {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤
        11 * Real.logb 2 n) ∧
        ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ 11 * Real.logb 2 n} ∧
      ENNReal.ofReal (1 - 4 / (n : ℝ) ^ 3) ≤
        I.law {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤
          11 * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ 11 * Real.logb 2 n} := by
  set Sev := {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤
        11 * Real.logb 2 n) ∧
        ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ 11 * Real.logb 2 n} with hSev
  have hS : n - n + 1 ≤ kLog n := by have := kLog_ge_ten n hn; omega
  have hK : alg2K n n = kLog n := max_eq_left hS
  have hK1 : 1 ≤ alg2K n n := by rw [hK]; have := kLog_ge_ten n hn; omega
  have hk11 := kLog_le_11 n hn
  refine ⟨(measurable_alg2 I sel) (DiscreteMeasurableSpace.forall_measurableSet
    {r : Alg2Run n n | (∀ i : Fin n, (appCount r.final.Z i : ℝ) ≤ 11 * Real.logb 2 n) ∧
      ∀ j : Fin n, (posCount r.final.Z j : ℝ) ≤ 11 * Real.logb 2 n}), ?_⟩
  set Gc := GcS I sel (alg2K n n) (min n (n - (alg2K n n - 1))) with hGc
  have hcover : Set.univ ⊆ Sev ∪ Gc := by
    intro ω _
    by_cases hω : ω ∈ Gc
    · exact Or.inr hω
    · left
      obtain ⟨-, -, happ, hpos⟩ := goodS I hI le_rfl sel hsel ω hK1 hω
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have : (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ alg2K n n := by exact_mod_cast happ i
        rw [hK] at this; linarith
      · have : (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ alg2K n n := by exact_mod_cast hpos j
        rw [hK] at this; linarith
  have hlaw : I.law Gc ≤ ENNReal.ofReal (4 / (n : ℝ) ^ 3) := by
    rw [hGc, hK]
    have e := toE 1 n n (kLog n ^ 3) (kLog n) (min n (n - (kLog n - 1)))
    simp only [Nat.cast_one, one_mul] at e
    calc I.law (GcS I sel (kLog n) (min n (n - (kLog n - 1)))) ≤ _ := law_GcS I sel _ _
      _ = _ := e
      _ ≤ _ := ENNReal.ofReal_le_ofReal (probS_real n hn hA)
  have h1 : 1 ≤ I.law Sev + I.law Gc :=
    calc (1 : ℝ≥0∞) = I.law Set.univ := measure_univ.symm
      _ ≤ I.law (Sev ∪ Gc) := measure_mono hcover
      _ ≤ _ := measure_union_le _ _
  rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
  exact (tsub_le_tsub_left hlaw 1).trans (tsub_le_iff_right.2 h1)
end Main2
theorem theorem_2_main :
    (∀ (n m : ℕ) (I : Instance n m), n ≤ m → ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      ∀ ω : ValueTable n m, Alg2Run.Terminated I ω (alg2 I ω sel) ∧
        IsInterimStable I ω (alg2 I ω sel).final.Z (alg2 I ω sel).final.μ) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (C * Real.logb 2 n ^ 3)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).final.Z.card) ∧
        ∫⁻ ω, ((alg2 I ω sel).final.Z.card : ℝ≥0∞) ∂I.law ≤
          ENNReal.ofReal (2 * n + C * Real.logb 2 n ^ 3)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ I : Instance n n, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n n, IsMaxMatchingSelector sel →
      MeasurableSet {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ C₁ * Real.logb 2 n} ∧
        ENNReal.ofReal (1 - C₂ / (n : ℝ) ^ 3) ≤ I.law {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ C₁ * Real.logb 2 n}) ∧
    (∀ (n m : ℕ), n + kLog n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (4 + Real.logb 2 n)) := by
  obtain ⟨N0, hN0, hA⟩ := Main2.asymp
  refine ⟨fun n m I hnm sel hsel ω => lemma12 I hnm sel hsel ω, ⟨1400, by norm_num, N0, ?_⟩,
    ⟨1400, by norm_num, N0, ?_⟩, ⟨11, 4, by norm_num, by norm_num, N0, ?_⟩, ?_⟩
  · intro n hn m hnm I hI sel hsel
    refine ⟨(Measurable.of_discrete (f := fun r : Alg2Run n m => r.rounds)).comp
      (measurable_alg2 I sel), ?_⟩
    calc _ ≤ _ := Main2.rounds_main I hI hnm sel hsel (by omega) (hA n hn)
      _ = ENNReal.ofReal ((Nat.log 2 n + 4 + kLog n ^ 3 : ℕ) : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Main2.poly_le n (by omega))
  · intro n hn m hnm I hI sel hsel
    refine ⟨(Measurable.of_discrete (f := fun r : Alg2Run n m => r.final.Z.card)).comp
      (measurable_alg2 I sel), ?_⟩
    calc _ ≤ _ := Main2.zcard_main I hI hnm sel hsel (by omega) (hA n hn)
      _ = ENNReal.ofReal ((2 * n + kLog n ^ 3 + 1 : ℕ) : ℝ) :=
          (ENNReal.ofReal_natCast _).symm
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have := Main2.poly_le n (by omega)
          push_cast at this ⊢
          have : (0 : ℝ) ≤ Nat.log 2 n := by positivity
          linarith
  · intro n hn I hI sel hsel
    exact Main2.partiv n (by omega) (hA n hn) I hI sel hsel
  · intro n m hm I hI sel hsel
    exact ⟨(Measurable.of_discrete (f := fun r : Alg2Run n m => r.rounds)).comp
      (measurable_alg2 I sel), Main2.partv hm I hI sel hsel⟩
end InterviewSched

end IS_Main2
open Classical MeasureTheory
open scoped ENNReal
open InterviewSched in
theorem solution :
    (∀ (n m : ℕ) (I : Instance n m), n ≤ m → ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      ∀ ω : ValueTable n m, Alg2Run.Terminated I ω (alg2 I ω sel) ∧
        IsInterimStable I ω (alg2 I ω sel).final.Z (alg2 I ω sel).final.μ) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (C * Real.logb 2 n ^ 3)) ∧
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).final.Z.card) ∧
        ∫⁻ ω, ((alg2 I ω sel).final.Z.card : ℝ≥0∞) ∂I.law ≤
          ENNReal.ofReal (2 * n + C * Real.logb 2 n ^ 3)) ∧
    (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∀ I : Instance n n, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n n, IsMaxMatchingSelector sel →
      MeasurableSet {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ C₁ * Real.logb 2 n} ∧
        ENNReal.ofReal (1 - C₂ / (n : ℝ) ^ 3) ≤ I.law {ω | (∀ i : Fin n, (appCount (alg2 I ω sel).final.Z i : ℝ) ≤ C₁ * Real.logb 2 n) ∧
          ∀ j : Fin n, (posCount (alg2 I ω sel).final.Z j : ℝ) ≤ C₁ * Real.logb 2 n}) ∧
    (∀ (n m : ℕ), n + kLog n ≤ m →
      ∀ I : Instance n m, I.BilaterallyExAnteEquiv →
      ∀ sel : Selector n m, IsMaxMatchingSelector sel →
      Measurable (fun ω => (alg2 I ω sel).rounds) ∧
        ∫⁻ ω, ((alg2 I ω sel).rounds : ℝ≥0∞) ∂I.law ≤ ENNReal.ofReal (4 + Real.logb 2 n)) :=
  InterviewSched.theorem_2_main
