-- Prove2me | solution 1 for SemanticVariableIndependenceFrege.fixing_implies_polybounded
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-01T10:06:48.571725+00:00
-- url     : https://prove2.me/submissions/5b0af1db-76a9-4b1d-8e35-ee3e92d8be7a

import Definitions.hex_26.hex_05.Def_Def_SemanticVariableIndependenceFrege
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

-- Source module: ProofComposition
namespace SemanticVariableIndependenceFrege

 private theorem get_append_left_fin {p q : List Formula} (i : Fin p.length) :
    (p ++ q).get ⟨i.val, by simp only [List.length_append]; omega⟩ = p.get i := by
  simp [List.get_eq_getElem]

 private theorem get_append_right_fin {p q : List Formula} (i : Fin q.length) :
    (p ++ q).get ⟨p.length + i.val, by simp only [List.length_append]; omega⟩ = q.get i := by
  simp [List.get_eq_getElem, List.getElem_append_right]

 theorem isProof_append {p q : List Formula}
    (hp : IsProof p) (hq : IsProof q) : IsProof (p ++ q) := by
  intro i
  by_cases hi : i.val < p.length
  · let ip : Fin p.length := ⟨i.val, hi⟩
    have hget : (p ++ q).get i = p.get ip := by
      have heq : i = ⟨ip.val, by simp only [List.length_append]; omega⟩ := by
        apply Fin.ext
        change i.val = ip.val
        rfl
      rw [heq]
      exact get_append_left_fin ip
    rcases hp ip with hax | ⟨j, k, hj, hk, hmp⟩
    · exact Or.inl (hget ▸ hax)
    · apply Or.inr
      refine ⟨⟨j.val, by simp only [List.length_append]; omega⟩,
        ⟨k.val, by simp only [List.length_append]; omega⟩, ?_, ?_, ?_⟩
      · change j.val < i.val at hj
        exact hj
      · change k.val < i.val at hk
        exact hk
      · have hjget : (p ++ q).get ⟨j.val, by simp only [List.length_append]; omega⟩ = p.get j := by
          exact get_append_left_fin j
        have hkget : (p ++ q).get ⟨k.val, by simp only [List.length_append]; omega⟩ = p.get k := by
          exact get_append_left_fin k
        rw [hjget, hkget, hget]
        exact hmp
  · have htail : i.val - p.length < q.length := by
      have := i.isLt
      simp only [List.length_append] at this
      omega
    have hi' : p.length ≤ i.val := by omega
    let iq : Fin q.length := ⟨i.val - p.length, htail⟩
    have hi_eq : p.length + iq.val = i.val := by
      dsimp [iq]
      omega
    have hget : (p ++ q).get i = q.get iq := by
      have h' := get_append_right_fin (p := p) (q := q) iq
      have heq : i = ⟨p.length + iq.val, by simp only [List.length_append]; omega⟩ := by
        apply Fin.ext
        exact hi_eq.symm
      rw [heq]
      exact h'
    rcases hq iq with hax | ⟨j, k, hj, hk, hmp⟩
    · exact Or.inl (hget ▸ hax)
    · apply Or.inr
      have hj' : j.val < iq.val := hj
      have hk' : k.val < iq.val := hk
      have hjpos : p.length + j.val < i.val := by omega
      have hkpos : p.length + k.val < i.val := by omega
      refine ⟨⟨p.length + j.val, by simp only [List.length_append]; omega⟩,
        ⟨p.length + k.val, by simp only [List.length_append]; omega⟩, ?_, ?_, ?_⟩
      · change p.length + j.val < i.val
        exact hjpos
      · change p.length + k.val < i.val
        exact hkpos
      · have hjget : (p ++ q).get ⟨p.length + j.val, by
            simp only [List.length_append]; omega⟩ = q.get j :=
          get_append_right_fin j
        have hkget : (p ++ q).get ⟨p.length + k.val, by
            simp only [List.length_append]; omega⟩ = q.get k :=
          get_append_right_fin k
        rw [hjget, hkget, hget]
        exact hmp

 theorem mem_append_left {p q : List Formula} {f : Formula}
    (h : f ∈ p) : f ∈ p ++ q := by
  exact List.mem_append.mpr (Or.inl h)

 theorem mem_append_right {p q : List Formula} {f : Formula}
    (h : f ∈ q) : f ∈ p ++ q := by
  exact List.mem_append.mpr (Or.inr h)

 private theorem foldl_formulaBits_add (p : List Formula) (n : Nat) :
    p.foldl (fun bits f => bits + formulaBits f) n =
      n + p.foldl (fun bits f => bits + formulaBits f) 0 := by
  induction p generalizing n with
  | nil => simp
  | cons f p ih =>
    calc
      p.foldl (fun bits f => bits + formulaBits f) (n + formulaBits f) =
          (n + formulaBits f) + p.foldl (fun bits f => bits + formulaBits f) 0 := ih _
      _ = n + (formulaBits f + p.foldl (fun bits f => bits + formulaBits f) 0) := by omega
      _ = n + (f :: p).foldl (fun bits f => bits + formulaBits f) 0 := by
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (formulaBits f)]

 theorem proofBits_append_upper (p q : List Formula) :
    proofBits (p ++ q) ≤
      (p.foldl (fun bits f => bits + formulaBits f) 0) +
      (q.foldl (fun bits f => bits + formulaBits f) 0) +
      10 * (p.length + q.length) * (Nat.log2 (p.length + q.length + 1) + 1) := by
  unfold proofBits
  rw [List.length_append, List.foldl_append, foldl_formulaBits_add]


 def substitute (σ : Nat → Formula) : Formula → Formula
  | .var i => σ i
  | .neg a => .neg (substitute σ a)
  | .imp a b => .imp (substitute σ a) (substitute σ b)

 theorem axiom_substitute {f : Formula} (hf : Axiom f) (σ : Nat → Formula) :
    Axiom (substitute σ f) := by
  rcases hf with ⟨a, b, rfl⟩ | ⟨a, b, c, rfl⟩ | ⟨a, b, rfl⟩
  · exact Or.inl ⟨substitute σ a, substitute σ b, rfl⟩
  · exact Or.inr (Or.inl ⟨substitute σ a, substitute σ b, substitute σ c, rfl⟩)
  · exact Or.inr (Or.inr ⟨substitute σ a, substitute σ b, rfl⟩)

 theorem isProof_substitute {p : List Formula} (hp : IsProof p)
    (σ : Nat → Formula) : IsProof (p.map (substitute σ)) := by
  intro i
  let ip : Fin p.length := ⟨i.val, by simpa using i.isLt⟩
  rcases hp ip with hax | ⟨j, k, hj, hk, hmp⟩
  · apply Or.inl
    simpa [ip] using axiom_substitute hax σ
  · apply Or.inr
    refine ⟨⟨j.val, by simpa using j.isLt⟩,
      ⟨k.val, by simpa using k.isLt⟩, ?_, ?_, ?_⟩
    · simpa [ip] using hj
    · simpa [ip] using hk
    · simpa [ip, substitute] using congrArg (substitute σ) hmp

 theorem mem_map_substitute {p : List Formula} {f : Formula}
    (hf : f ∈ p) (σ : Nat → Formula) :
    substitute σ f ∈ p.map (substitute σ) := by
  exact List.mem_map.mpr ⟨f, hf, rfl⟩

end SemanticVariableIndependenceFrege

-- Source module: IndependenceFinish
namespace SemanticVariableIndependenceFrege

/-- Fixing a variable to false evaluates the original formula under the
assignment with that variable set to false. -/
theorem evaluate_fixFalse (x : Nat) (f : Formula) (assignment : Nat → Bool) :
    evaluate assignment (fixFalse x f) =
      evaluate (Function.update assignment x false) f := by
  induction f with
  | var i =>
      by_cases h : i = x
      · subst i
        simp [fixFalse, falseFormula, evaluate, Function.update]
      · simp [fixFalse, h, evaluate, Function.update, h]
  | neg a ih =>
      simp [fixFalse, evaluate, ih]
  | imp a b iha ihb =>
      simp [fixFalse, evaluate, iha, ihb]

/-- A tautology remains a tautology after any collection of assignments is
replaced by the fixed-false interpretation of a variable. -/
theorem tautology_fixFalse (f : Formula) (x : Nat) (hf : Tautology f) :
    Tautology (fixFalse x f) := by
  intro assignment
  rw [evaluate_fixFalse]
  exact hf (Function.update assignment x false)

/-- If a formula is semantically independent of a variable, fixing it to
false preserves its value for every assignment. -/
theorem independent_fixFalse_value (f : Formula) (x : Nat)
    (hind : Independent f x) (assignment : Nat → Bool) :
    evaluate assignment (fixFalse x f) = evaluate assignment f := by
  rw [evaluate_fixFalse]
  have hs : Function.update assignment x (assignment x) = assignment := by
    funext i
    by_cases hi : i = x
    · subst i; simp
    · simp [Function.update_of_ne hi]
  cases he : assignment x with
  | false =>
    rw [he] at hs
    rw [hs]
  | true =>
    rw [he] at hs
    exact (hind assignment).trans (congrArg (fun v => evaluate v f) hs)

end SemanticVariableIndependenceFrege

-- Source module: HilbertCore
namespace HilbertCore

inductive Term where
  | atom (i : Nat)
  | neg (a : Term)
  | imp (a b : Term)
  deriving DecidableEq

namespace Term

def conj (a b : Term) : Term := .neg (.imp a (.neg b))
def disj (a b : Term) : Term := .imp (.neg a) b
def iff (a b : Term) : Term := conj (.imp a b) (.imp b a)

def eval (v : Nat → Bool) : Term → Bool
  | .atom i => v i
  | .neg a => !(eval v a)
  | .imp a b => !(eval v a) || eval v b

def atoms : Term → Finset Nat
  | .atom i => {i}
  | .neg a => atoms a
  | .imp a b => atoms a ∪ atoms b

def lit (v : Nat → Bool) (i : Nat) : Term := if v i then .atom i else .neg (.atom i)
def truthLit (v : Nat → Bool) (a : Term) : Term := if eval v a then a else .neg a

end Term

inductive Derives (P : Term → Prop) : Term → Prop
  | axK (a b) : Derives P (.imp a (.imp b a))
  | axS (a b c) : Derives P (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | axC (a b) : Derives P (.imp (.imp (.neg b) (.neg a)) (.imp a b))
  | hyp {a} : P a → Derives P a
  | mp {a b} : Derives P (.imp a b) → Derives P a → Derives P b

namespace Derives

variable {P Q : Term → Prop} {a b c : Term}

theorem weakening (h : ∀ x, P x → Q x) (d : Derives P a) : Derives Q a := by
  induction d with
  | axK a b => exact axK a b
  | axS a b c => exact axS a b c
  | axC a b => exact axC a b
  | hyp ha => exact hyp (h _ ha)
  | mp _ _ hab ha => exact hab.mp ha

theorem self (P : Term → Prop) (a : Term) : Derives P (.imp a a) :=
  ((axS a (.imp a a) a).mp (axK a (.imp a a))).mp (axK a a)

theorem liftRight (d : Derives P b) (a : Term) : Derives P (.imp a b) :=
  (axK b a).mp d

def Add (P : Term → Prop) (a : Term) : Term → Prop := fun x => P x ∨ x = a

theorem added (P : Term → Prop) (a : Term) : Derives (Add P a) a := hyp (Or.inr rfl)

theorem inAdded (d : Derives P b) (a : Term) : Derives (Add P a) b :=
  d.weakening (fun _ => Or.inl)

theorem discharge (d : Derives (Add P a) b) : Derives P (.imp a b) := by
  induction d with
  | axK x y => exact (axK x y : Derives P _).liftRight a
  | axS x y z => exact (axS x y z : Derives P _).liftRight a
  | axC x y => exact (axC x y : Derives P _).liftRight a
  | @hyp x hx =>
    rcases hx with hx | rfl
    · exact (hyp hx).liftRight a
    · exact self P x
  | @mp x y _ _ hx hy => exact ((axS a x y).mp hx).mp hy

theorem explode (hn : Derives P (.neg a)) (hp : Derives P a) (b : Term) : Derives P b :=
  ((axC a b).mp (hn.liftRight (.neg b))).mp hp

theorem contradiction (hn : Derives (Add P (.neg a)) (.neg b))
    (hp : Derives (Add P (.neg a)) b) : Derives P a :=
  let I := Term.imp (.atom 0) (.atom 0)
  ((axC I a).mp (explode hn hp (.neg I)).discharge).mp (self P (.atom 0))

theorem doubleElim (h : Derives P (.neg (.neg a))) : Derives P a :=
  contradiction (h.inAdded (.neg a)) (added P (.neg a))

theorem doubleIntro (h : Derives P a) : Derives P (.neg (.neg a)) :=
  ((axC a (.neg (.neg a))).mp
    (doubleElim (added P (.neg (.neg (.neg a))))).discharge).mp h

theorem byCases (hp : Derives (Add P a) b) (hn : Derives (Add P (.neg a)) b) :
    Derives P b := by
  let R := Add P (.neg b)
  have hnb : Derives R (.neg b) := added P _
  have hab : Derives R (.imp a b) := hp.discharge.inAdded _
  have hnot : Derives R (.neg a) :=
    contradiction (hnb.inAdded _) ((hab.inAdded _).mp (doubleElim (added R _)))
  exact contradiction (added P _) ((hn.discharge.inAdded _).mp hnot)

end Derives

open Term Derives

private theorem evaluated (P : Term → Prop) (v : Nat → Bool) (f : Term)
    (h : ∀ i ∈ f.atoms, Derives P (lit v i)) : Derives P (truthLit v f) := by
  induction f with
  | atom i => exact h i (Finset.mem_singleton_self i)
  | neg f ih =>
    have hf := ih h
    cases he : eval v f with
    | false => simpa [truthLit, eval, he] using hf
    | true =>
      have hp : Derives P f := by simpa [truthLit, he] using hf
      simpa [truthLit, eval, he] using doubleIntro hp
  | imp f g ihf ihg =>
    have hf := ihf (fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)))
    have hg := ihg (fun i hi => h i (Finset.mem_union.mpr (Or.inr hi)))
    cases he : eval v f with
    | false =>
      have hn : Derives P (.neg f) := by simpa [truthLit, he] using hf
      have hp : Derives P (.imp f g) := (explode (hn.inAdded f) (added P f) g).discharge
      simpa [truthLit, eval, he] using hp
    | true =>
      cases hgval : eval v g with
      | true =>
        have hp : Derives P g := by simpa [truthLit, hgval] using hg
        simpa [truthLit, eval, he, hgval] using hp.liftRight f
      | false =>
        have hp : Derives P f := by simpa [truthLit, he] using hf
        have hn : Derives P (.neg g) := by simpa [truthLit, hgval] using hg
        have hng : Derives P (.neg (.imp f g)) :=
          contradiction (hn.inAdded _) ((doubleElim (added P _)).mp (hp.inAdded _))
        simpa [truthLit, eval, he, hgval] using hng

private def withLits (s : Finset Nat) (v : Nat → Bool) (g : Term) : Prop :=
  ∃ i ∈ s, g = lit v i

private theorem dischargeLits (s : Finset Nat) (f : Term)
    (h : ∀ v, Derives (withLits s v) f) : Derives (fun _ => False) f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (h (fun _ => false)).weakening (by simp [withLits])
  | @insert i s his ih =>
    apply ih
    intro v
    have transfer (bit : Bool) : Derives (Derives.Add (withLits s v)
        (if bit then Term.atom i else Term.neg (Term.atom i))) f := by
      apply (h (Function.update v i bit)).weakening
      rintro g ⟨j, hj, rfl⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr (by simp [lit])
      · have hji : j ≠ i := fun e => his (e ▸ hj)
        exact Or.inl ⟨j, hj, by simp [lit, Function.update_of_ne hji]⟩
    exact byCases (transfer true) (transfer false)

/-- Every tautological finite template has a derivation in the three stated axiom schemes. -/
theorem complete (f : Term) (h : ∀ v, eval v f = true) :
    Derives (fun _ => False) f := by
  apply dischargeLits f.atoms
  intro v
  have h₁ := evaluated (withLits f.atoms v) v f (fun i hi => hyp ⟨i, hi, rfl⟩)
  simpa [truthLit, h v] using h₁

end HilbertCore

-- Source module: IndependentList
namespace SemanticVariableIndependenceFrege

def records (p : List Formula) : Nat :=
  p.length + (p.map formulaBits).sum

@[simp] theorem records_append (p q : List Formula) : records (p ++ q) = records p + records q := by
  simp [records, List.sum_append]; omega

@[simp] theorem records_single (f : Formula) : records [f] = 1 + formulaBits f := by simp [records]

private theorem fold_bits_eq (p : List Formula) (acc : Nat) :
    p.foldl (fun b f => b + formulaBits f) acc = acc + (p.map formulaBits).sum := by
  induction p generalizing acc with
  | nil => simp
  | cons f p ih => simp [ih, Nat.add_assoc]

theorem records_le_bits (p : List Formula) : records p ≤ proofBits p := by
  unfold records proofBits
  rw [fold_bits_eq]
  simp only [Nat.zero_add]
  have h : p.length ≤ 10 * p.length * (Nat.log2 (p.length + 1) + 1) := by
    calc
      p.length = 1 * p.length * 1 := by simp
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (by omega)
  omega

theorem bits_le_records (p : List Formula) : proofBits p ≤ 31 * (records p + 1) ^ 2 := by
  have hl : p.length ≤ records p := Nat.le_add_right _ _
  have hw : (p.map formulaBits).sum ≤ records p := Nat.le_add_left _ _
  have hr : Nat.log2 (p.length + 1) + 1 ≤ 2 * (records p + 1) := by
    have h := Nat.log2_le_self (p.length + 1)
    omega
  have hp : records p ≤ (records p + 1) ^ 2 := by
    rw [pow_two]
    exact (Nat.le_succ _).trans (by simpa using Nat.mul_le_mul_left (records p + 1) (show 1 ≤ records p + 1 by omega))
  unfold proofBits
  rw [fold_bits_eq, Nat.zero_add]
  calc
    _ ≤ (records p + 1) ^ 2 + 10 * (records p + 1) * (2 * (records p + 1)) :=
      Nat.add_le_add (hw.trans hp) (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) hr)
    _ ≤ 31 * (records p + 1) ^ 2 := by
      rw [show (records p + 1) ^ 2 + 10 * (records p + 1) * (2 * (records p + 1)) =
        21 * (records p + 1) ^ 2 by ring]
      exact Nat.mul_le_mul_right _ (by decide)

private theorem proof_singleton {a : Formula} (ha : Axiom a) : IsProof [a] := by
  intro i
  exact Or.inl (by simpa [List.get_eq_getElem] using ha)

theorem independent_snoc_mp {p : List Formula} {a b : Formula} (hp : IsProof p)
    (ha : a ∈ p) (hab : (.imp a b) ∈ p) : IsProof (p ++ [b]) := by
  intro i
  by_cases hi : i.val < p.length
  · let u : Fin p.length := ⟨i.val, hi⟩
    have hu : (p ++ [b]).get i = p.get u := by simp [u, List.get_eq_getElem, List.getElem_append_left hi]
    rw [hu]
    rcases hp u with h | ⟨j, k, hj, hk, h⟩
    · exact Or.inl h
    · right
      refine ⟨⟨j.val, by simpa using Nat.lt_succ_of_lt j.isLt⟩,
        ⟨k.val, by simpa using Nat.lt_succ_of_lt k.isLt⟩, hj, hk, ?_⟩
      simpa [List.get_eq_getElem, List.getElem_append_left j.isLt, List.getElem_append_left k.isLt] using h
  · have hlt := i.isLt
    simp only [List.length_append, List.length_singleton] at hlt
    have he : i.val = p.length := by omega
    have hb : (p ++ [b]).get i = b := by simp [List.get_eq_getElem, he]
    obtain ⟨j, hj, hjval⟩ := List.getElem_of_mem ha
    obtain ⟨k, hk, hkval⟩ := List.getElem_of_mem hab
    rw [hb]
    right
    refine ⟨⟨j, by simpa using Nat.lt_succ_of_lt hj⟩, ⟨k, by simpa using Nat.lt_succ_of_lt hk⟩,
      by simpa [he] using hj, by simpa [he] using hk, ?_⟩
    simpa [List.get_eq_getElem, List.getElem_append_left hj, List.getElem_append_left hk, hjval] using hkval

def render : HilbertCore.Term → Formula
  | .atom i => .var i
  | .neg a => .neg (render a)
  | .imp a b => .imp (render a) (render b)

theorem derive_independent_list {f : HilbertCore.Term} (h : HilbertCore.Derives (fun _ => False) f) :
    ∃ p, IsProof p ∧ render f ∈ p := by
  induction h with
  | axK a b => exact ⟨[_], proof_singleton (Or.inl ⟨render a, render b, rfl⟩), by simp [render]⟩
  | axS a b c => exact ⟨[_], proof_singleton (Or.inr (Or.inl ⟨render a, render b, render c, rfl⟩)), by simp [render]⟩
  | axC a b => exact ⟨[_], proof_singleton (Or.inr (Or.inr ⟨render a, render b, rfl⟩)), by simp [render]⟩
  | hyp h => exact h.elim
  | @mp a b _ _ hImp hArg =>
    obtain ⟨p, hp, himp⟩ := hImp
    obtain ⟨q, hq, ha⟩ := hArg
    refine ⟨p ++ q ++ [render b], independent_snoc_mp (a := render a) (isProof_append hp hq) ?_ ?_, by simp⟩
    · exact List.mem_append.mpr (Or.inr ha)
    · exact List.mem_append.mpr (Or.inl himp)

private theorem formulaBits_substitute (σ : Nat → Formula) (B : Nat) (hB : 0 < B)
    (hσ : ∀ i, formulaBits (σ i) ≤ B) (f : Formula) :
    formulaBits (substitute σ f) ≤ formulaBits f * B := by
  induction f with
  | var i =>
    apply (hσ i).trans
    simpa using Nat.mul_le_mul_right B (show 1 ≤ formulaBits (.var i) by
      simp only [formulaBits]; omega)
  | neg f ih =>
    simp only [substitute, formulaBits, Nat.add_mul]
    exact Nat.add_le_add (by omega) ih
  | imp f g ihf ihg =>
    simp only [substitute, formulaBits, Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (by omega) ihf) ihg

theorem records_substitute (σ : Nat → Formula) (B : Nat) (hB : 0 < B)
    (hσ : ∀ i, formulaBits (σ i) ≤ B) (p : List Formula) :
    records (p.map (substitute σ)) ≤ records p * B := by
  induction p with
  | nil => simp [records]
  | cons f p ih =>
    change records ([substitute σ f] ++ p.map (substitute σ)) ≤ records ([f] ++ p) * B
    simp only [records_append, records_single, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add hB (formulaBits_substitute σ B hB hσ f)) ih

end SemanticVariableIndependenceFrege

-- Source module: IndependentGround
open scoped BigOperators
namespace SemanticVariableIndependenceFrege

open HilbertCore (Term)

private def aAtom : Term := .atom 0
private def bAtom : Term := .atom 1
private def ruleTerm (r : Fin 6) : Term :=
  match r.val with
  | 0 => .neg (.neg (.imp aAtom aAtom))
  | 1 => .imp aAtom (.neg (.neg aAtom))
  | 2 => .imp (.neg aAtom) (.imp aAtom bAtom)
  | 3 => .imp bAtom (.imp aAtom bAtom)
  | 4 => .imp aAtom (.imp (.neg bAtom) (.neg (.imp aAtom bAtom)))
  | _ => .imp (Term.iff aAtom bAtom) (.imp bAtom aAtom)

private def pairSub (a b : Formula) (i : Nat) : Formula := if i = 0 then a else b

def ruleInstance (r : Fin 6) (a b : Formula) : Formula := substitute (pairSub a b) (render (ruleTerm r))

def HasRules (C : Nat) : Prop := ∀ (r : Fin 6) (a b : Formula) (B : Nat), 0 < B →
  formulaBits a ≤ B → formulaBits b ≤ B →
  ∃ p, IsProof p ∧ ruleInstance r a b ∈ p ∧ records p ≤ C * B

theorem proving_rules : ∃ C, HasRules C := by
  classical
  have h (r : Fin 6) : ∃ p, IsProof p ∧ render (ruleTerm r) ∈ p := by
    apply derive_independent_list (HilbertCore.complete (ruleTerm r) ?_)
    intro v
    fin_cases r <;> cases h₀ : v 0 <;> cases h₁ : v 1 <;>
      simp [ruleTerm, aAtom, bAtom, Term.iff, Term.conj, Term.eval, h₀, h₁]
  choose ps h₁ h₂ using h
  let C := ∑ r : Fin 6, records (ps r)
  refine ⟨C, fun r a b B hB ha hb => ?_⟩
  let σ := pairSub a b
  refine ⟨(ps r).map (substitute σ), isProof_substitute (h₁ r) σ,
    mem_map_substitute (h₂ r) σ, ?_⟩
  have hσ (i : Nat) : formulaBits (σ i) ≤ B := by
    by_cases hi : i = 0 <;> simp [σ, pairSub, hi, ha, hb]
  exact (records_substitute σ B hB hσ (ps r)).trans (Nat.mul_le_mul_right _
    (Finset.single_le_sum (fun r _ => Nat.zero_le (records (ps r))) (Finset.mem_univ r)))

def grounded : Formula → Formula
  | .var _ => falseFormula
  | .neg f => .neg (grounded f)
  | .imp f g => .imp (grounded f) (grounded g)

theorem grounded_bits (f : Formula) : formulaBits (grounded f) ≤ 3 * formulaBits f := by
  induction f with
  | var i =>
    change 14 ≤ 3 * (3 + 2 * (Nat.log2 (i + 1) + 1))
    omega
  | neg f ih => simp only [grounded, formulaBits]; omega
  | imp f g hf hg => simp only [grounded, formulaBits]; omega

private def falseValue (f : Formula) : Bool := evaluate (fun _ => false) f
private def signedGround (f : Formula) : Formula := if falseValue f then grounded f else .neg (grounded f)

private theorem combine_one {p t : List Formula} {a b : Formula} (hp : IsProof p) (ht : IsProof t)
    (ha : a ∈ p) (hi : Formula.imp a b ∈ t) :
    IsProof (p ++ t ++ [b]) ∧ b ∈ p ++ t ++ [b] :=
  ⟨independent_snoc_mp (a := a) (isProof_append hp ht)
    (List.mem_append.mpr (Or.inl ha)) (List.mem_append.mpr (Or.inr hi)), by simp⟩

private theorem unary_cost (C a tail : Nat) (h : tail ≤ (3 * C + 26) * (a + 3)) :
    (3 * C + 26) * a ^ 2 + tail ≤ (3 * C + 26) * (a + 2) ^ 2 := by
  calc
    _ ≤ (3 * C + 26) * a ^ 2 + (3 * C + 26) * (a + 3) := Nat.add_le_add_left h _
    _ ≤ _ := by rw [← Nat.mul_add]; apply Nat.mul_le_mul_left; nlinarith

private theorem binary_cost (C a b tail : Nat) (h : tail ≤ (3 * C + 26) * (a + b + 3)) :
    (3 * C + 26) * a ^ 2 + (3 * C + 26) * b ^ 2 + tail ≤
      (3 * C + 26) * (2 + a + b) ^ 2 := by
  calc
    _ ≤ (3 * C + 26) * a ^ 2 + (3 * C + 26) * b ^ 2 + (3 * C + 26) * (a + b + 3) :=
      Nat.add_le_add_left h _
    _ ≤ _ := by rw [← Nat.mul_add, ← Nat.mul_add]; apply Nat.mul_le_mul_left; nlinarith

private theorem ground_signed_proof {C : Nat} (h : HasRules C) (f : Formula) :
    ∃ p, IsProof p ∧ signedGround f ∈ p ∧ records p ≤ (3 * C + 26) * formulaBits f ^ 2 := by
  induction f with
  | var i =>
    obtain ⟨p, hp, hm, hc⟩ := h 0 (.var 0) (.var 0) 5 (by decide) (by decide) (by decide)
    refine ⟨p, hp, hm, hc.trans ?_⟩
    have hi : 2 ≤ formulaBits (.var i) := by simp only [formulaBits]; omega
    calc
      C * 5 ≤ (3 * C + 26) * 4 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 2)
  | neg f ih =>
    obtain ⟨p, hp, hm, hc⟩ := ih
    have hb := grounded_bits f
    cases hv : falseValue f
    · refine ⟨p, hp, ?_, hc.trans ?_⟩
      · simpa [signedGround, falseValue, evaluate, grounded, show evaluate (fun _ => false) f = false from hv]
          using hm
      · simp only [formulaBits]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    · let A := grounded f
      let b := Formula.neg (.neg A)
      let B := 3 * (formulaBits f + 3)
      obtain ⟨t, ht, hstep, hcost⟩ := h 1 A A B (by dsimp [B]; omega)
        (by dsimp [A, B]; omega) (by dsimp [A, B]; omega)
      have hA : A ∈ p := by simpa [signedGround, hv, A] using hm
      have hImp : Formula.imp A b ∈ t := hstep
      obtain ⟨hq, hqb⟩ := combine_one hp ht hA hImp
      refine ⟨p ++ t ++ [b], hq, ?_, ?_⟩
      · simpa [signedGround, falseValue, evaluate, grounded, show evaluate (fun _ => false) f = true from hv, b, A]
          using hqb
      · have hextra : records t + records [b] ≤ (3 * C + 26) * (formulaBits f + 3) := by
          have hr : records [b] ≤ 26 * (formulaBits f + 3) := by
            simp only [records_single, b, A, formulaBits]; omega
          rw [Nat.add_mul]
          exact Nat.add_le_add (hcost.trans_eq (by dsimp [B]; ring)) hr
        simp only [records_append, formulaBits]
        rw [Nat.add_assoc, Nat.add_comm 2]
        exact (Nat.add_le_add_right hc _).trans (unary_cost C (formulaBits f) _ hextra)
  | imp f g ihf ihg =>
    obtain ⟨p, hp, hpf, hpc⟩ := ihf
    obtain ⟨q, hq, hqg, hqc⟩ := ihg
    let A := grounded f
    let B := grounded g
    let z := Formula.imp A B
    let H := 3 * (formulaBits f + formulaBits g + 3)
    have ha := grounded_bits f
    have hb := grounded_bits g
    have hpos : 0 < H := by dsimp [H]; omega
    have haH : formulaBits A ≤ H := by dsimp [A,H]; omega
    have hbH : formulaBits B ≤ H := by dsimp [B,H]; omega
    have hpq := isProof_append hp hq
    have finish (s : List Formula) (hs : records s ≤ (3 * C + 26) * (formulaBits f + formulaBits g + 3)) :
        records (p ++ q ++ s) ≤ (3 * C + 26) * formulaBits (.imp f g) ^ 2 := by
      simp only [records_append, formulaBits]
      exact (Nat.add_le_add_right (Nat.add_le_add hpc hqc) _).trans (binary_cost C _ _ _ hs)
    have tailBound {t s : List Formula} (ht : records t ≤ C * H)
        (hs : records s ≤ 26 * (formulaBits f + formulaBits g + 3)) :
        records (t ++ s) ≤ (3 * C + 26) * (formulaBits f + formulaBits g + 3) := by
      rw [records_append, Nat.add_mul]
      exact Nat.add_le_add (ht.trans_eq (by dsimp [H]; ring)) hs
    have hzCost : records [z] ≤ 26 * (formulaBits f + formulaBits g + 3) := by
      simp only [records_single, z, A, B, formulaBits]; omega
    cases hv : falseValue f
    · obtain ⟨t, ht, hImp, hcost⟩ := h 2 A B H hpos haH hbH
      have hneg : Formula.neg A ∈ p ++ q :=
        List.mem_append.mpr (Or.inl (by simpa [signedGround, hv, A] using hpf))
      obtain ⟨hs, hm⟩ := combine_one hpq ht hneg (show Formula.imp (.neg A) z ∈ t from hImp)
      refine ⟨p ++ q ++ t ++ [z], hs, ?_, ?_⟩
      · simpa [signedGround, falseValue, evaluate, grounded, show evaluate (fun _ => false) f = false from hv,
          z, A, B] using hm
      · simpa only [List.append_assoc] using finish (t ++ [z]) (tailBound hcost hzCost)
    · cases hw : falseValue g
      · obtain ⟨t, ht, hImp, hcost⟩ := h 4 A B H hpos haH hbH
        let nz := Formula.neg z
        let mid := Formula.imp (.neg B) nz
        have hArg : A ∈ p ++ q := List.mem_append.mpr (Or.inl (by simpa [A, signedGround, hv] using hpf))
        obtain ⟨hs, hmid⟩ := combine_one hpq ht hArg (show Formula.imp A mid ∈ t from hImp)
        have hnb : Formula.neg B ∈ p ++ q ++ t ++ [mid] := by
          have hx : Formula.neg B ∈ q := by simpa [B, signedGround, hw] using hqg
          simp [hx]
        have hr := independent_snoc_mp hs hnb hmid
        refine ⟨p ++ q ++ t ++ [mid] ++ [nz], hr, ?_, ?_⟩
        · have hm : nz ∈ p ++ q ++ t ++ [mid] ++ [nz] := by simp
          simpa [signedGround, falseValue, evaluate, grounded, show evaluate (fun _ => false) f = true from hv,
            show evaluate (fun _ => false) g = false from hw, nz, z, A, B] using hm
        · have he : records ([mid] ++ [nz]) ≤ 26 * (formulaBits f + formulaBits g + 3) := by
            simp only [records_append, records_single, mid, nz, z, A, B, formulaBits]; omega
          simpa only [List.append_assoc] using finish (t ++ ([mid] ++ [nz])) (tailBound hcost he)
      · obtain ⟨t, ht, hImp, hcost⟩ := h 3 A B H hpos haH hbH
        have hArg : B ∈ p ++ q := List.mem_append.mpr (Or.inr (by simpa [B, signedGround, hw] using hqg))
        obtain ⟨hs, hm⟩ := combine_one hpq ht hArg (show Formula.imp B z ∈ t from hImp)
        refine ⟨p ++ q ++ t ++ [z], hs, ?_, ?_⟩
        · simpa [signedGround, falseValue, evaluate, grounded, show evaluate (fun _ => false) f = true from hv,
            show evaluate (fun _ => false) g = true from hw, z, A, B] using hm
        · simpa only [List.append_assoc] using finish (t ++ [z]) (tailBound hcost hzCost)

theorem grounded_proof {C : Nat} (h : HasRules C) {f : Formula} (hf : Tautology f) :
    ∃ p, IsProof p ∧ grounded f ∈ p ∧ records p ≤ (3 * C + 26) * formulaBits f ^ 2 := by
  obtain ⟨p, hp, hm, hc⟩ := ground_signed_proof h f
  exact ⟨p, hp, by simpa [signedGround, falseValue, hf _] using hm, hc⟩

theorem iff_reverse_proof {C : Nat} (h : HasRules C) {f g : Formula} (B : Nat)
    (hB : 0 < B) (hf : formulaBits f ≤ B) (hg : formulaBits g ≤ B) :
    ∃ p, IsProof p ∧ Formula.imp (iff f g) (.imp g f) ∈ p ∧ records p ≤ C * B :=
  h 5 f g B hB hf hg

end SemanticVariableIndependenceFrege

-- Source module: IndependentRestore
namespace SemanticVariableIndependenceFrege

private def variableList : Formula → List Nat
  | .var i => [i]
  | .neg f => variableList f
  | .imp f g => variableList f ++ variableList g

private theorem variables_count (f : Formula) : (variableList f).length ≤ formulaBits f := by
  induction f with
  | var i => simp only [variableList, List.length_singleton, formulaBits]; omega
  | neg f hf => simp only [variableList, formulaBits]; omega
  | imp f g hf hg => simp only [variableList, formulaBits, List.length_append]; omega

private theorem variable_charge {f : Formula} {i : Nat} (hi : i ∈ variableList f) :
    Nat.log2 (i + 1) ≤ formulaBits f := by
  induction f with
  | var j =>
    have h : i = j := List.mem_singleton.mp hi
    subst j
    simp only [formulaBits]; omega
  | neg f ih =>
    have h := ih hi
    simp only [formulaBits]; omega
  | imp f g ihf ihg =>
    rcases List.mem_append.mp hi with hi | hi
    · have h := ihf hi
      simp only [formulaBits]; omega
    · have h := ihg hi
      simp only [formulaBits]; omega

private def masked (S : List Nat) : Formula → Formula
  | .var i => if i ∈ S then falseFormula else .var i
  | .neg f => .neg (masked S f)
  | .imp f g => .imp (masked S f) (masked S g)

private theorem masked_bits (S : List Nat) (f : Formula) : formulaBits (masked S f) ≤ 3 * formulaBits f := by
  induction f with
  | var i =>
    by_cases hi : i ∈ S
    · rw [masked, if_pos hi]
      exact grounded_bits (.var i)
    · rw [masked, if_neg hi]; omega
  | neg f hf => simp only [masked, formulaBits]; omega
  | imp f g hf hg => simp only [masked, formulaBits]; omega

private theorem evaluate_masked (S : List Nat) (v : Nat → Bool) (f : Formula) :
    evaluate v (masked S f) = evaluate (fun i => if i ∈ S then false else v i) f := by
  induction f with
  | var i =>
    by_cases hi : i ∈ S <;> simp [masked, hi, evaluate, falseFormula]
  | neg f hf => simp only [masked, evaluate, hf]
  | imp f g hf hg => simp only [masked, evaluate, hf, hg]

private theorem masked_tautological {f : Formula} (hf : Tautology f) (S : List Nat) :
    Tautology (masked S f) := by
  intro v
  rw [evaluate_masked]
  exact hf _

private theorem masked_to_ground (S : List Nat) (f : Formula) (h : ∀ i ∈ variableList f, i ∈ S) :
    masked S f = grounded f := by
  induction f with
  | var i => simp [masked, grounded, h i (by simp [variableList])]
  | neg f ih => exact congrArg Formula.neg (ih h)
  | imp f g ihf ihg =>
    simp only [masked, grounded]
    rw [ihf (fun i hi => h i (List.mem_append.mpr (Or.inl hi))),
      ihg (fun i hi => h i (List.mem_append.mpr (Or.inr hi)))]

private theorem mask_zero (f : Formula) : masked [0] f = fixFalse 0 f := by
  induction f with
  | var i => simp [masked, fixFalse]
  | neg f hf => simp only [masked, fixFalse, hf]
  | imp f g hf hg => simp only [masked, fixFalse, hf, hg]

private theorem mask_next (S : List Nat) (f : Formula) {x : Nat} (hx : x ≠ 0) :
    masked (x :: S) f = fixFalse x (masked S f) := by
  have hz : fixFalse x falseFormula = falseFormula := by simp [fixFalse, falseFormula, Ne.symm hx]
  induction f with
  | var i =>
    by_cases hi : i ∈ S
    · have hnew : i ∈ x :: S := List.mem_cons.mpr (Or.inr hi)
      simp [masked, hnew, hi, hz]
    · simp [masked, fixFalse, hi]
  | neg f hf => simp only [masked, fixFalse, hf]
  | imp f g hf hg => simp only [masked, fixFalse, hf, hg]

private def FixWitness (a : Nat) : Prop := ∀ (f : Formula) (x : Nat), Independent f x →
  ∃ p, IsProof p ∧ iff f (fixFalse x f) ∈ p ∧
    proofBits p ≤ (formulaBits f + Nat.log2 (x + 1) + 2) ^ a

private def restoreCost (C a N : Nat) : Nat := N ^ (3 * a) + C * (3 * N) + 14 * N

private theorem restore_one {C a N : Nat} (hC : HasRules C) (hFix : FixWitness a)
    (hN : 3 ≤ N) {f g : Formula} {x : Nat} (hf : Tautology f) (he : g = fixFalse x f)
    (hfBits : formulaBits f ≤ 3 * N) (hgBits : formulaBits g ≤ 3 * N)
    (hxBits : Nat.log2 (x + 1) ≤ N) {p : List Formula} (hp : IsProof p) (hgp : g ∈ p) :
    ∃ q, IsProof q ∧ f ∈ q ∧ records q ≤ records p + restoreCost C a N := by
  have hind : Independent f x := by intro v; rw [hf _, hf _]
  obtain ⟨pf, hpf, hiff, hpfB⟩ := hFix f x hind
  rw [← he] at hiff
  obtain ⟨t, ht, hImp, htB⟩ := iff_reverse_proof hC (3 * N) (by omega) hfBits hgBits
  let w := Formula.imp g f
  have hbase := isProof_append (isProof_append hp hpf) ht
  have hiffMem : iff f g ∈ p ++ pf ++ t :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hiff)))
  have hmBase : Formula.imp (iff f g) w ∈ p ++ pf ++ t := List.mem_append.mpr (Or.inr hImp)
  have hmid := independent_snoc_mp hbase hiffMem hmBase
  have hfP : IsProof (p ++ pf ++ t ++ [w] ++ [f]) :=
    independent_snoc_mp (a := g) hmid (by simp [hgp]) (by simp [w])
  refine ⟨_, hfP, by simp, ?_⟩
  have hbaseBits : formulaBits f + Nat.log2 (x + 1) + 2 ≤ N ^ 3 := by
    calc
      _ ≤ 9 * N := by omega
      _ ≤ N ^ 2 * N := Nat.mul_le_mul_right N (by simpa using Nat.pow_le_pow_left hN 2)
      _ = _ := by ring
  have hcost : records pf ≤ N ^ (3 * a) :=
    (records_le_bits pf).trans (hpfB.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hbaseBits a))
  have hend : records [w] + records [f] ≤ 14 * N := by simp only [records_single, w, formulaBits]; omega
  simp only [records_append, restoreCost]
  omega

private theorem restore_all_nonzero {C a N : Nat} (hC : HasRules C) (hFix : FixWitness a)
    (hN : 3 ≤ N) {f : Formula} (hf : Tautology f) (hB : formulaBits f ≤ N)
    {p0 : List Formula} (hp0 : IsProof p0) (hGround : grounded f ∈ p0) (todo S : List Nat)
    (hCoverage : ∀ i ∈ variableList f, i ∈ S ++ todo)
    (hFresh : ∀ i ∈ todo, i ≠ 0 ∧ i ∈ variableList f) :
    ∃ p, IsProof p ∧ masked S f ∈ p ∧ records p ≤ records p0 + todo.length * restoreCost C a N := by
  induction todo generalizing S with
  | nil =>
    refine ⟨p0, hp0, ?_, by simp⟩
    rw [masked_to_ground S f (by simpa using hCoverage)]
    exact hGround
  | cons x todo ih =>
    have hX := hFresh x (by simp)
    have hRest : ∀ i ∈ todo, i ≠ 0 ∧ i ∈ variableList f := fun i hi => hFresh i (by simp [hi])
    have hCover : ∀ i ∈ variableList f, i ∈ (x :: S) ++ todo := by
      intro i hi
      rcases List.mem_append.mp (hCoverage i hi) with h | h
      · exact List.mem_append.mpr (Or.inl (by simp [h]))
      · rcases List.mem_cons.mp h with rfl | h
        · simp
        · simp [h]
    obtain ⟨p, hp, hMask, hCost⟩ := ih (x :: S) hCover hRest
    obtain ⟨q, hq, hm, hc⟩ := restore_one hC hFix hN (masked_tautological hf S) (mask_next S f hX.1)
      ((masked_bits S f).trans (Nat.mul_le_mul_left _ hB))
      ((masked_bits (x :: S) f).trans (Nat.mul_le_mul_left _ hB))
      ((variable_charge hX.2).trans hB) hp hMask
    refine ⟨q, hq, hm, ?_⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem restore_bound {C a N : Nat} (hN : 3 ≤ N) :
    restoreCost C a N ≤ (3 * C + 15) * N ^ (3 * a + 2) := by
  have hp : N ^ (3 * a) ≤ N ^ (3 * a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : N ≤ N ^ (3 * a + 2) := by
    conv_lhs => rw [← pow_one N]
    apply Nat.pow_le_pow_right (by omega)
    omega
  calc
    _ = N ^ (3 * a) + (3 * C + 14) * N := by unfold restoreCost; ring
    _ ≤ N ^ (3 * a + 2) + (3 * C + 14) * N ^ (3 * a + 2) :=
      Nat.add_le_add hp (Nat.mul_le_mul_left _ hn)
    _ = _ := by ring

private theorem exponent_absorbs (N j : Nat) (hN : 2 ≤ N) : j ≤ N ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hp : 0 < N ^ j := Nat.pow_pos (by omega)
    rw [pow_succ]
    calc
      j + 1 ≤ 2 * N ^ j := by omega
      _ ≤ N ^ j * N := by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hN

private theorem proof_cost_power (p : List Formula) {M K N : Nat} (hN : 2 ≤ N)
    (h : records p ≤ M * N ^ K) : proofBits p ≤ N ^ (2 * K + 31 * (M + 1) ^ 2) := by
  have hOne : 1 ≤ N ^ K := Nat.pow_pos (by omega)
  have hRec : records p + 1 ≤ (M + 1) * N ^ K := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    _ ≤ 31 * (records p + 1) ^ 2 := bits_le_records p
    _ ≤ 31 * ((M + 1) * N ^ K) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hRec 2)
    _ = N ^ (2 * K) * (31 * (M + 1) ^ 2) := by rw [mul_pow, ← pow_mul, Nat.mul_comm K 2]; ring
    _ ≤ N ^ (2 * K) * N ^ (31 * (M + 1) ^ 2) := Nat.mul_le_mul_left _ (exponent_absorbs _ _ hN)
    _ = _ := by rw [pow_add]

theorem independence_full_proof : FullClaim := by
  intro hShort
  obtain ⟨a, hFix⟩ := hShort
  obtain ⟨C, hC⟩ := proving_rules
  let M := 6 * C + 41
  let K := 3 * a + 3
  refine ⟨2 * K + 31 * (M + 1) ^ 2, fun f hf => ?_⟩
  let N := formulaBits f + 2
  have hN : 3 ≤ N := by cases f <;> simp only [N, formulaBits] <;> omega
  have hB : formulaBits f ≤ N := by dsimp [N]; omega
  obtain ⟨p0, hp0, hGround, hCost0⟩ := grounded_proof hC hf
  let todo := (variableList f).filter (fun i => i != 0)
  have hCover : ∀ i ∈ variableList f, i ∈ [0] ++ todo := by
    intro i hi
    by_cases hz : i = 0 <;> simp [todo, hi, hz]
  have hFresh : ∀ i ∈ todo, i ≠ 0 ∧ i ∈ variableList f := by
    intro i hi
    simpa [todo, and_comm] using hi
  obtain ⟨p1, hp1, h1, hCost1⟩ := restore_all_nonzero hC hFix hN hf hB hp0 hGround todo [0] hCover hFresh
  obtain ⟨p, hp, hm, hc⟩ := restore_one hC hFix hN hf (mask_zero f)
    (hB.trans (by omega)) ((masked_bits [0] f).trans (Nat.mul_le_mul_left _ hB))
    (by change 0 ≤ N; exact Nat.zero_le N) hp1 h1
  refine ⟨p, hp, hm, proof_cost_power (M := M) (K := K) p (by omega : 2 ≤ N) ?_⟩
  have hLen : todo.length + 1 ≤ N := by
    have h := List.length_filter_le (fun i => i != 0) (variableList f)
    have hc' := variables_count f
    dsimp [todo, N]; omega
  have hb0 : records p0 ≤ (3 * C + 26) * N ^ K := by
    apply hCost0.trans (Nat.mul_le_mul_left _ _)
    exact (Nat.pow_le_pow_left hB 2).trans (Nat.pow_le_pow_right (by omega) (by dsimp [K]; omega))
  have hAll : records p ≤ records p0 + (todo.length + 1) * restoreCost C a N := by
    unfold restoreCost at hc hCost1 ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    _ ≤ records p0 + N * ((3 * C + 15) * N ^ (3 * a + 2)) :=
      hAll.trans (Nat.add_le_add_left (Nat.mul_le_mul hLen (restore_bound hN)) _)
    _ ≤ (3 * C + 26) * N ^ K + N * ((3 * C + 15) * N ^ (3 * a + 2)) :=
      Nat.add_le_add_right hb0 _
    _ = _ := by dsimp [M, K]; rw [pow_succ]; ring

end SemanticVariableIndependenceFrege

theorem solution : SemanticVariableIndependenceFrege.FullClaim :=
  SemanticVariableIndependenceFrege.independence_full_proof

#print axioms solution
