-- Prove2me | Definitions.hex_ac.hex_3a.Def_ZF209Chunk00_g2
-- name    : ZF209Chunk00_g2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:19:47.809022+00:00
-- url     : https://prove2.me/theorems/ac3a8936-a240-53e0-affc-4c9ce7411057
-- title:
--   ZF209Chunk00_g2
-- statement:
--   ZF209Chunk00_g2 is the first chunk of the ZF209 development, transformed from the original Chunk00 by deleting syntax/macro registrations and expanding the affected notations inline, while keeping notation/infix declarations. It provides the foundational multiset, option, nat, fin, matrix, list and logic-symbol preliminaries for the ZF209 chain.
-- source:
--   Local v4.33.1 port; see handoffs/zf209/ZF209Chunk00_g2/chunk.lean (gate run181).

module

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.Group.Multiset
public import Mathlib.Data.Option.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic.Cases
public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.TautoSet
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.TypeStar
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Finite.Basic

set_option autoImplicit false
set_option linter.unreachableTactic false
@[expose] public section

section
/-! unit: Foundation.Vorspiel.Multiset (from Vendor/Foundation/Vorspiel/Multiset.lean) -/


section

namespace Multiset

variable {α β : Type*}

/-- Function to avoid reducing `{a} + s` to `a ::ₘ s` -/
def atom (a : α) : Multiset α := {a}

/-- `(atom x + atom y + atom z + atom (...))` form for `kpair` -/



lemma atom_eq_singleton (a : α) : (atom a) = {a} := rfl

lemma add_atom_eq_cons (a : α) (s : Multiset α) : s + (atom a) = a ::ₘ s := by
  rw [atom_eq_singleton, add_comm]; simp

@[simp] lemma mem_atom_iff {a b : α} : a ∈ (atom b) ↔ a = b := by simp [atom_eq_singleton]

@[simp] lemma atom_le_iff {a : α} {s : Multiset α} : (atom a) ≤ s ↔ a ∈ s := by simp [atom_eq_singleton]

@[simp] lemma atom_subset_iff {a : α} {s : Multiset α} : (atom a) ⊆ s ↔ a ∈ s := by
  simp [atom_eq_singleton]

@[simp] lemma map_atom (f : α → β) (a : α) : (atom a).map f = (atom (f a)) := by
  simp [atom_eq_singleton]

/-- Universal membership over a sum splits into the two summands. This is a routine
property of multiset membership. -/
@[simp] lemma forall_mem_add {p : α → Prop} {s t : Multiset α} :
    (∀ a ∈ s + t, p a) ↔ (∀ a ∈ s, p a) ∧ ∀ a ∈ t, p a := by
  simp only [mem_add, or_imp, forall_and]

/-- Universal membership over an atom reduces to its unique member. This is a routine
property of multiset membership. -/
@[simp] lemma forall_mem_atom {p : α → Prop} {a : α} : (∀ b ∈ (atom a), p b) ↔ p a := by
  simp only [mem_atom_iff, forall_eq]

/-- After filtering out `a`, adjoining `f a` recovers every mapped member.
This is a routine technical property of multiset membership. -/
lemma add_map_subset_map_filter_add_atom [DecidableEq α]
    (s : Multiset α) (t : Multiset β) (f : α → β) (a : α) :
    t + s.map f ⊆ (s.filter (· ≠ a)).map f + (atom (f a)) + t := by
  intro b hb
  rcases mem_add.mp hb with hb | hb
  · exact mem_add.mpr (Or.inr hb)
  · obtain ⟨c, hc, rfl⟩ := mem_map.mp hb
    by_cases h : c = a
    · subst c
      exact mem_add.mpr <| Or.inl <| mem_add.mpr <| Or.inr <| by simp
    · exact mem_add.mpr <| Or.inl <| mem_add.mpr <| Or.inl <|
        mem_map.mpr ⟨c, mem_filter.mpr ⟨hc, h⟩, rfl⟩

lemma map_subset_iff {s₁ s₂ : Multiset α} (f : α → β) (hf : Function.Injective f) :
    map f s₁ ⊆ map f s₂ ↔ s₁ ⊆ s₂ := by
  constructor
  · intro h a ha
    have : f a ∈ map f s₁ := by simp; grind
    have : ∃ a' ∈ s₂, f a' = f a := by simpa using h this
    obtain ⟨a', ha', heq⟩ := this
    rcases hf heq
    assumption
  · exact map_subset_map

inductive Traversal {α : Type*} : Multiset α → Type _ where
  | zero : Traversal 0
  | succ {s : Multiset α} (a : α) : Traversal s → Traversal (s + (Multiset.atom a))

namespace Traversal

def cast {s t : Multiset α} (h : s = t) : Traversal s → Traversal t := fun t ↦ h ▸ t

def atom (a : α) : Traversal (Multiset.atom a) := zero.succ a

def add {s₁ s₂ : Multiset α} (t₁ : Traversal s₁) (t₂ : Traversal s₂) : Traversal (s₁ + s₂) :=
  match t₂ with
  |     zero => t₁.cast (by simp)
  | succ a t => (add t₁ t).succ a |>.cast (by abel)

def toList {s : Multiset α} : Traversal s → List α
  |     zero => []
  | succ a t => a :: t.toList

lemma toList_cast {s t : Multiset α} (h : s = t) (u : Traversal s) :
    (u.cast h).toList = u.toList := by
  cases h
  rfl

@[simp] lemma coe_toList {s : Multiset α} (t : Traversal s) : (t.toList : Multiset α) = s :=
  match t with
  |     zero => rfl
  | succ a t => by
    simp [toList, coe_toList t, add_atom_eq_cons, ←Multiset.cons_coe]

def ofList : (l : List α) → Traversal (l : Multiset α)
  |     [] => zero
  | a :: t => (ofList t).succ a |>.cast (by simp [add_atom_eq_cons, ←Multiset.cons_coe])

lemma toList_ofList (l : List α) : (ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (cast _ (succ a (ofList l))).toList = _
    rw [toList_cast]
    exact congrArg (List.cons a) ih

private lemma cast_cast {s t u : Multiset α} (d : Traversal s) (h : s = t) (h' : t = u) :
    (d.cast h).cast h' = d.cast (h.trans h') := by
  cases h;
  cases h';
  rfl;

private lemma cast_succ {s t : Multiset α} (d : Traversal s) (a : α) (h : s = t) :
    (d.succ a).cast (congrArg (· + (Multiset.atom a)) h) = (d.cast h).succ a := by
  cases h;
  rfl;

-- Unfold traversal indices when transporting the list reconstruction.
set_option backward.isDefEq.respectTransparency false in
lemma ofList_toList {s : Multiset α} (t : Traversal s) :
    (ofList t.toList).cast (by simp) = t := by
  induction t with
  | zero => rfl
  | succ a t ih =>
    simp only [toList, ofList];
    rw [cast_cast];
    exact (cast_succ (ofList t.toList) a t.coe_toList).trans (congrArg (succ a) ih);

def equiv {s : Multiset α} : Traversal s ≃ {l : List α // (l : Multiset α) = s} where
  toFun t := ⟨t.toList, by simp⟩
  invFun l := ofList l.1 |>.cast (by simp [l.2])
  left_inv t := ofList_toList t
  right_inv s := by
    apply Subtype.ext
    simp [toList_cast, toList_ofList]

/-- Construct a traversal after applying a function to every element. -/
def map (f : α → β) {s : Multiset α} (t : Traversal s) : Traversal (s.map f) :=
  (ofList (t.toList.map f)).cast (by
    simpa only [Multiset.map_coe] using congrArg (Multiset.map f) t.coe_toList)

/-- Construct a traversal of the elements satisfying a decidable predicate. -/
def filter (p : α → Prop) [DecidablePred p] {s : Multiset α} (t : Traversal s) :
    Traversal (s.filter p) :=
  (ofList (t.toList.filter p)).cast (by
    simpa only [Multiset.filter_coe] using congrArg (Multiset.filter p) t.coe_toList)

/-- Construct a traversal after removing one occurrence of an element. -/
def erase [DecidableEq α] (a : α) {s : Multiset α} (t : Traversal s) :
    Traversal (s.erase a) :=
  (ofList (t.toList.erase a)).cast (by
    simpa only [Multiset.coe_erase] using congrArg (fun u ↦ u.erase a) t.coe_toList)

/-- Remove the distinguished occurrence from a traversal of an adjoined atom. -/
def remove [DecidableEq α] {a : α} {s : Multiset α}
    (t : Traversal (s + (Multiset.atom a))) : Traversal s :=
  (erase a t).cast (by
    rw [atom_eq_singleton, erase_add_right_pos s (mem_singleton_self a)]
    rw [erase_singleton, add_zero]
    )

/-- Constructively extract a preimage from a mapped traversal. -/
def getPreimage [DecidableEq β] {f : α → β} {s : Multiset α}
    (t : Traversal s) {b : β} (h : b ∈ s.map f) :
    {a : α // a ∈ s ∧ f a = b} := by
  have hex : ∃ a ∈ t.toList, f a = b := by
    have h' : b ∈ Multiset.map f (t.toList : Multiset α) := by
      rw [t.coe_toList]
      exact h
    obtain ⟨a, ha, hab⟩ := mem_map.mp h'
    exact ⟨a, ha, hab⟩
  let w : {a : α // a ∈ t.toList ∧ f a = b} :=
    List.chooseX (fun a ↦ f a = b) t.toList hex
  have hs : w.1 ∈ s := by
    have hc := t.coe_toList
    exact Eq.mp (congrArg (fun m : Multiset α => w.1 ∈ m) hc) w.2.1
  exact ⟨w.1, hs, w.2.2⟩

noncomputable instance inhabited {s : Multiset α} : Inhabited (Traversal s) :=
  ⟨ofList (s.toList) |>.cast (by simp)⟩

end Traversal

end Multiset
end

section
/-! unit: Foundation.Vorspiel.Option (from Vendor/Foundation/Vorspiel/Option.lean) -/


section

namespace Option

variable {α : Type*}

inductive IsSubsetOf : Option α → Option α → Prop
| none {o : Option α} : IsSubsetOf none o
| some (a : α) : IsSubsetOf (some a) (some a)

instance : HasSubset (Option α) := ⟨IsSubsetOf⟩

@[simp] lemma none_subset (o : Option α) : none ⊆ o := IsSubsetOf.none

@[simp] lemma some_subset_some_self (a : α) : some a ⊆ some a := IsSubsetOf.some a

@[simp] lemma subset_none_iff (o : Option α) : o ⊆ none ↔ o = none := by
  cases o
  · simp
  · simp only [reduceCtorEq, iff_false]; rintro ⟨⟩

@[simp] lemma some_subset_some {a b : α} :
    some a ⊆ some b ↔ a = b := by
  constructor
  · rintro ⟨⟩; rfl
  · rintro rfl; exact IsSubsetOf.some a

lemma subset_iff (o₁ o₂ : Option α) : o₁ ⊆ o₂ ↔ ∀ a, a ∈ o₁ → a ∈ o₂ := by
  cases o₁
  · simp
  · cases o₂
    · simp
    · simp; grind

end Option
end

section
/-! unit: Foundation.Vorspiel.Nat.Basic (from Vendor/Foundation/Vorspiel/Nat/Basic.lean) -/


section

namespace Nat
variable {α : ℕ → Sort*}

def cases (hzero : α 0) (hsucc : ∀ n, α (n + 1)) : ∀ n, α n
  | 0     => hzero
  | n + 1 => hsucc n

infixr:70 " :>ₙ " => cases

@[simp] lemma cases_zero (hzero : α 0) (hsucc : ∀ n, α (n + 1)) :
    (hzero :>ₙ hsucc) 0 = hzero := rfl

@[simp] lemma cases_succ (hzero : α 0) (hsucc : ∀ n, α (n + 1)) (n : ℕ) :
    (hzero :>ₙ hsucc) (n + 1) = hsucc n := rfl

@[simp] lemma ne_step_max (n m : ℕ) : n ≠ max n m + 1 :=
  ne_of_lt <| Nat.lt_succ_of_le <| by simp

@[simp] lemma ne_step_max' (n m : ℕ) : n ≠ max m n + 1 :=
  ne_of_lt <| Nat.lt_succ_of_le <| by simp

lemma rec_eq {α : Sort*} (a : α) (f₁ f₂ : ℕ → α → α) (n : ℕ) (H : ∀ m < n, ∀ a, f₁ m a = f₂ m a) :
    (n.rec a f₁ : α) = n.rec a f₂ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : (n.rec a f₁ : α) = n.rec a f₂ := ih (fun m hm a => H m (Nat.lt_succ_of_lt hm) a)
    simpa [this] using H n (Nat.lt_add_one n) (n.rec a f₂)

lemma least_number (P : ℕ → Prop) (hP : ∃ x, P x) : ∃ x, P x ∧ ∀ z < x, ¬P z := by
  rcases hP with ⟨n, hn⟩
  induction n using Nat.strongRec with
  | ind n ih =>
  by_cases H : ∃ m < n, P m
  · rcases H with ⟨m, hm, hPm⟩
    exact ih m hm hPm
  · exact ⟨n, hn, by simpa using H⟩

def toFin (n : ℕ) : ℕ → Option (Fin n) := fun x => if hx : x < n then some ⟨x, hx⟩ else none


@[grind =>]
lemma zero_lt_of_not_zero {n : ℕ} (hn : n ≠ 0) : 0 < n := by omega;


lemma one_le_of_bodd {n : ℕ} (h : n.bodd = true) : 1 ≤ n :=
  by induction n <;> simp at h ⊢

lemma pair_le_pair_of_le {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.pair b₁ ≤ a₂.pair b₂ := by
  rcases lt_or_eq_of_le ha with (ha | rfl) <;> rcases lt_or_eq_of_le hb with (hb | rfl)
  · exact le_of_lt (lt_trans (Nat.pair_lt_pair_left b₁ ha) (Nat.pair_lt_pair_right a₂ hb))
  · exact le_of_lt (Nat.pair_lt_pair_left b₁ ha)
  · exact le_of_lt (Nat.pair_lt_pair_right a₁ hb)
  · rfl

end Nat
end

section
/-! unit: Foundation.Vorspiel.Fin.Basic (from Vendor/Foundation/Vorspiel/Fin/Basic.lean) -/



section

lemma eq_finZeroElim {α : Sort*} (x : Fin 0 → α) : x = finZeroElim :=
  funext (by rintro ⟨_, _⟩; contradiction)


@[simp, grind .]
lemma Nat.sub_one_lt' {n : ℕ} [NeZero n] : n - 1 < n := sub_one_lt <| NeZero.ne n


namespace Fin

variable {n : ℕ} {i : Fin n}

lemma isEmpty_embedding_lt {m : ℕ} (hn : n > m) : IsEmpty (Fin n ↪ Fin m) := by
  apply Function.Embedding.isEmpty_of_card_lt;
  simpa;

@[simp, grind .]
lemma lt_last : n < Fin.last (n + 1) := by
  induction n with
  | zero => simp;
  | succ n ih => simp;

@[grind <=]
lemma lt_sub_one_of_pos {a : Fin n} (hn : 0 < n) : a ≤ ⟨n - 1, by omega⟩ := by
  apply Nat.le_sub_one_of_lt;
  omega;


section last'

variable [NeZero n]

/-- The last element of `Fin n` when `n` is `NeZero`. -/
def last' : Fin n := ⟨n - 1, Nat.sub_one_lt'⟩

@[simp, grind .]
lemma lt_last' : i ≤ Fin.last' := by
  apply Nat.le_sub_one_of_lt;
  apply Fin.is_lt;

end last'


section

lemma pos_of_coe_ne_zero {i : Fin (n + 1)} (h : (i : ℕ) ≠ 0) : 0 < i := Nat.pos_of_ne_zero h

@[simp] lemma one_pos'' : (0 : Fin (n + 2)) < 1 := pos_of_coe_ne_zero (Nat.succ_ne_zero 0)

@[simp] lemma two_pos : (0 : Fin (n + 3)) < 2 := pos_of_coe_ne_zero (Nat.succ_ne_zero 1)

@[simp] lemma three_pos : (0 : Fin (n + 4)) < 3 := pos_of_coe_ne_zero (Nat.succ_ne_zero 2)

@[simp] lemma four_pos : (0 : Fin (n + 5)) < 4 := pos_of_coe_ne_zero (Nat.succ_ne_zero 3)

@[simp] lemma five_pos : (0 : Fin (n + 6)) < 5 := pos_of_coe_ne_zero (Nat.succ_ne_zero 4)

end


lemma forall_fin_iff_zero_and_forall_succ {k : ℕ} {P : Fin (k + 1) → Prop} :
    (∀ i, P i) ↔ P 0 ∧ ∀ i : Fin k, P i.succ :=
  ⟨fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩, by
    rintro ⟨hz, hs⟩ i
    cases i using Fin.cases with
    | zero => exact hz
    | succ i => exact hs i⟩

lemma exists_fin_iff_zero_or_exists_succ {k : ℕ} {P : Fin (k + 1) → Prop} :
    (∃ i, P i) ↔ P 0 ∨ ∃ i : Fin k, P i.succ :=
  ⟨by rintro ⟨i, hi⟩
      cases i using Fin.cases
      · left; exact hi
      · right; exact ⟨_, hi⟩,
   by rintro (hz | ⟨i, h⟩)
      · exact ⟨0, hz⟩
      · exact ⟨_, h⟩⟩

lemma funext_two {k : ℕ} {α : Type*} {f g : Fin (k + 2) → α}
    (h0 : f 0 = g 0) (h1 : f (Fin.succ 0) = g (Fin.succ 0))
    (hs : ∀ i : Fin k, f i.succ.succ = g i.succ.succ) : f = g := by
  funext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ i =>
    cases i using Fin.cases with
    | zero => exact h1
    | succ i => exact hs i



@[inline] def addCast (m : ℕ) : Fin n → Fin (m + n) := castLE <| Nat.le_add_left n m

@[simp] lemma addCast_val {m : ℕ} (i : Fin n) : (i.addCast m : ℕ) = i := rfl


namespace Fin1

variable {n : Fin 1}

-- `n` is intentionally kept as a global simp lemma (every `Fin 1` element is `0`);
-- scoping it would break implicit uses elsewhere.
set_option warning.simp.varHead false in
@[simp] lemma eq_one : n = 0 := by cases n; omega;
@[simp] lemma not_lt_zero : ¬0 < n := by simp [eq_one];

end Fin1


end Fin

end
end

section
/-! unit: Foundation.Vorspiel.Matrix (from Vendor/Foundation/Vorspiel/Matrix.lean) -/

section

namespace Matrix

open _root_.Fin

section
variable {n : ℕ} {α β γ C : Type*}

infixr:70 " :> " => vecCons

@[simp] lemma vecCons_zero {a : α} {s : Fin n → α} :
    (a :> s) 0 = a := by simp

@[simp] lemma vecCons_succ {a : α} {s : Fin n → α} (i : Fin n) :
    (a :> s) (Fin.succ i) = s i := by simp

@[simp] lemma vecCons_last (a : C) (s : Fin (n + 1) → C) :
    (a :> s) (Fin.last (n + 1)) = s (Fin.last n) := vecCons_succ (Fin.last n)

def vecConsLast {n : ℕ} (t : Fin n → α) (h : α) : Fin n.succ → α :=
  Fin.lastCases h t

@[simp] lemma cons_app_one {n : ℕ} (a : α) (s : Fin n.succ → α) : (a :> s) 1 = s 0 := rfl

@[simp] lemma cons_app_two {n : ℕ} (a : α) (s : Fin n.succ.succ → α) : (a :> s) 2 = s 1 := rfl

@[simp] lemma cons_app_three {n : ℕ} (a : α) (s : Fin n.succ.succ.succ → α) :
    (a :> s) 3 = s 2 := rfl

@[simp] lemma cons_app_four {n : ℕ} (a : α) (s : Fin n.succ.succ.succ.succ → α) :
    (a :> s) 4 = s 3 := rfl

@[simp] lemma cons_app_five {n : ℕ} (a : α) (s : Fin n.succ.succ.succ.succ.succ → α) :
    (a :> s) 5 = s 4 := rfl

@[simp] lemma cons_app_six {n : ℕ} (a : α) (s : Fin n.succ.succ.succ.succ.succ.succ → α) :
    (a :> s) 6 = s 5 := rfl

@[simp] lemma cons_app_seven {n : ℕ} (a : α) (s : Fin n.succ.succ.succ.succ.succ.succ.succ → α) :
    (a :> s) 7 = s 6 := rfl

@[simp] lemma cons_app_eight {n : ℕ} (a : α)
    (s : Fin n.succ.succ.succ.succ.succ.succ.succ.succ → α) : (a :> s) 8 = s 7 := rfl


infixl:70 " <: " => vecConsLast

@[simp] lemma rightConcat_last {s : Fin n → α} {a : α} :
    (s <: a) (Fin.last n) = a := by simp [vecConsLast]

@[simp] lemma rightConcat_castSucc {s : Fin n → α} {a : α} (i : Fin n) :
    (s <: a) (Fin.castSucc i) = s i := by simp [vecConsLast]

@[simp] lemma rightConcat_zero (a : α) (s : Fin n.succ → α) :
    (s <: a) 0 = s 0 := rightConcat_castSucc 0

@[simp] lemma zero_succ_eq_id {n} : (0 : Fin (n + 1)) :> Fin.succ = id :=
  funext <| Fin.cases (by simp) (by simp)

@[simp] lemma zero_cons_succ_eq_self (f : Fin (n + 1) → α) :
    (f 0 :> (f ·.succ) : Fin (n + 1) → α) = f := by
    funext x; cases x using Fin.cases <;> simp

lemma eq_vecCons (s : Fin (n + 1) → C) : s 0 :> s ∘ Fin.succ = s :=
   funext <| Fin.cases (by simp) (by simp)

lemma eq_vecCons' (s : Fin (n + 1) → C) : s 0 :> (s ·.succ) = s :=
   funext <| Fin.cases (by simp) (by simp)

@[simp] lemma vecCons_ext (a₁ a₂ : α) (s₁ s₂ : Fin n → α) :
    a₁ :> s₁ = a₂ :> s₂ ↔ a₁ = a₂ ∧ s₁ = s₂ :=
  ⟨by intros h
      constructor
      · exact congrFun h 0
      · exact funext (fun i => by simpa using congrFun h (Fin.castSucc i + 1)),
   by intros h; simp [h]⟩

lemma vecCons_assoc (a b : α) (s : Fin n → α) :
    a :> (s <: b) = (a :> s) <: b := by
  funext x; cases x using Fin.cases with
  | zero => simp
  | succ x =>
    cases x using Fin.lastCases
    · simp
    case cast i =>
      simp; simp only [rightConcat_castSucc, Fin.succ_castSucc i, cons_val_succ]

def decVec {α : Type _} :
    {n : ℕ} → (v w : Fin n → α) → (∀ i, Decidable (v i = w i)) → Decidable (v = w)
  | 0,     _, _, _ => by simpa [Matrix.empty_eq] using isTrue trivial
  | n + 1, v, w, d => by
      rw [←eq_vecCons v, ←eq_vecCons w, vecCons_ext]
      haveI : Decidable (v ∘ Fin.succ = w ∘ Fin.succ) := decVec _ _ (by intros i; simpa using d _)
      refine instDecidableAnd

lemma comp_vecCons (f : α → β) (a : α) (s : Fin n → α) :
    (fun x ↦ f <| (a :> s) x) = f a :> f ∘ s :=
  funext (fun i => Fin.cases (by simp) (by simp) i)

lemma comp_vecCons' (f : α → β) (a : α) (s : Fin n → α) :
    (fun x ↦ f <| (a :> s) x) = f a :> fun i ↦ f (s i) :=
  comp_vecCons f a s

lemma comp_vecCons'' (f : α → β) (a : α) (s : Fin n → α) : f ∘ (a :> s) = f a :> f ∘ s :=
  comp_vecCons f a s

lemma comp_vecCons₂' (g : β → γ) (f : α → β) (a : α) (s : Fin n → α) :
    (fun x ↦ g <| f <| (a :> s) x) = (g (f a) :> fun i ↦ g <| f <| s i) := by
  funext x
  cases x using Fin.cases <;> simp

@[simp] lemma comp₀ {f : α → β} : f ∘ (![] : Fin 0 → α) = ![] := by simp [Matrix.empty_eq]

@[simp] lemma comp₁ {f : α → β} (a : α) : f ∘ ![a] = ![f a] := by simp [comp_vecCons'']

@[simp] lemma comp₂ {f : α → β} (a₁ a₂ : α) :
    f ∘ ![a₁, a₂] = ![f a₁, f a₂] := by simp [comp_vecCons'']

@[simp] lemma comp₃ {f : α → β} (a₁ a₂ a₃ : α) :
    f ∘ ![a₁, a₂, a₃] = ![f a₁, f a₂, f a₃] := by simp [comp_vecCons'']

@[simp] lemma comp₄ {f : α → β} (a₁ a₂ a₃ a₄ : α) :
    f ∘ ![a₁, a₂, a₃, a₄] = ![f a₁, f a₂, f a₃, f a₄] := by simp [comp_vecCons'']

lemma comp_vecConsLast (f : α → β) (a : α) (s : Fin n → α) :
    (fun x => f <| (s <: a) x) = f ∘ s <: f a :=
funext (fun i => Fin.lastCases (by simp) (by simp) i)

@[simp] lemma vecHead_comp (f : α → β) (v : Fin (n + 1) → α) : vecHead (f ∘ v) = f (vecHead v) :=
  by simp [vecHead]

@[simp] lemma vecTail_comp (f : α → β) (v : Fin (n + 1) → α) :
    vecTail (f ∘ v) = f ∘ (vecTail v) := by
  simp [vecTail, Function.comp_assoc]

lemma vecConsLast_vecEmpty {s : Fin 0 → α} (a : α) : s <: a = ![a] :=
  funext (fun x => by
    have : 0 = Fin.last 0 := by rfl
    cases x using Fin.cases with
    | zero => rw [this, rightConcat_last, cons_val_fin_one]
    | succ i => have := i.isLt; contradiction)

lemma constant_eq_singleton {a : α} : (fun _ ↦ a) = ![a] := by funext x; simp

lemma fun_eq_vec_one (v : Fin 1 → α) : v = ![v 0] := by funext x; simp

lemma constant_eq_vec₂ {a : α} : (fun _ ↦ a) = ![a, a] := by
  funext x; cases x using Fin.cases <;> simp

lemma fun_eq_vec_two (v : Fin 2 → α) : v = ![v 0, v 1] := by
  funext x;
  cases x using Fin.cases <;> simp

lemma fun_eq_vec_three (v : Fin 3 → α) : v = ![v 0, v 1, v 2] := by
  funext x
  cases x using Fin.cases with
  | zero => simp
  | succ x =>
    cases x using Fin.cases with
    | zero => simp
    | succ x =>
      cases x using Fin.cases with
      | zero => simp
      | succ x => exact x.elim0

lemma fun_eq_vec_four (v : Fin 4 → α) : v = ![v 0, v 1, v 2, v 3] := by
  funext x
  cases x using Fin.cases with
  | zero => simp
  | succ x =>
    cases x using Fin.cases with
    | zero => simp
    | succ x =>
      cases x using Fin.cases with
      | zero => simp
      | succ x =>
        cases x using Fin.cases with
        | zero => simp
        | succ x => exact x.elim0

lemma fun_eq_vec_four' (f : α → β) (v : Fin 4 → α) :
    f ∘ v = ![f (v 0), f (v 1), f (v 2), f (v 3)] := by
  rw [fun_eq_vec_four v]; simp

lemma injective_vecCons {f : Fin n → α} (h : Function.Injective f) {a} (ha : ∀ i, a ≠ f i) :
    Function.Injective (a :> f) := by
  have : ∀ i, f i ≠ a := fun i => (ha i).symm
  intro i j; cases i using Fin.cases <;> cases j using Fin.cases
  · simp
  · simp [*]
  · simp [*]
  · simpa using @h _ _

@[simp] lemma vecCons_empty_eq_singleton (v : Fin 0 → α) (x : α) : x :> v = ![x] := by
  ext i
  rcases Fin.fin_one_eq_zero i
  simp

@[simp] lemma vecConsLast_empty_eq_singleton (v : Fin 0 → α) (x : α) : v <: x = ![x] := by
  ext i
  rcases Fin.fin_one_eq_zero i
  simp [vecConsLast]
  rfl

end

variable {n : ℕ} {α : Type _}

def toList : {n : ℕ} → (Fin n → α) → List α
  | 0,     _ => []
  | _ + 1, v => v 0 :: toList (v ∘ Fin.succ)

@[simp] lemma toList_zero (v : Fin 0 → α) : toList v = [] := rfl

@[simp] lemma toList_succ (v : Fin (n + 1) → α) : toList v = v 0 :: toList (v ∘ Fin.succ) := rfl

@[simp] lemma toList_length (v : Fin n → α) : (toList v).length = n :=
  by induction n <;> simp [*]

@[simp] lemma mem_toList_iff {v : Fin n → α} {a} : a ∈ toList v ↔ ∃ i, v i = a := by
  induction n
  · simp [*]
  · suffices (a = v 0 ∨ ∃ i : Fin _, v i.succ = a) ↔ ∃ i, v i = a by simp [*]
    constructor
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
    · rintro ⟨i, rfl⟩; cases i using Fin.cases <;> simp

universe u v w

variable {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}

def getM : {n : ℕ} → {β : Fin n → Type u} → ((i : Fin n) → m (β i)) → m ((i : Fin n) → β i)
  | 0,     _, _ => pure finZeroElim
  | _ + 1, _, f => Fin.cases <$> f 0 <*> getM (f ·.succ)

lemma getM_pure [LawfulMonad m] {n} {β : Fin n → Type u} (v : (i : Fin n) → β i) :
    getM (fun i => (pure (v i) : m (β i))) = pure v := by
  induction n with
  | zero => unfold getM; congr; funext x; exact x.elim0
  | succ n ih =>
    simp only [getM, map_pure, ih, seq_pure]
    exact congr_arg _ (funext <| Fin.cases rfl fun i ↦ rfl)

@[simp] lemma getM_some {n} {β : Fin n → Type u} (v : (i : Fin n) → β i) :
    getM (fun i => (some (v i) : Option (β i))) = some v := getM_pure v

def appendr {n m} (v : Fin n → α) (w : Fin m → α) : Fin (m + n) → α :=
  Matrix.vecAppend (add_comm m n) v w

@[simp] lemma appendr_nil {m} (w : Fin m → α) : appendr ![] w = w := by funext i; simp [appendr]

@[simp] lemma appendr_cons {m n} (x : α) (v : Fin n → α) (w : Fin m → α) :
    appendr (x :> v) w = x :> appendr v w := by funext i; simp [appendr]

-- Renamed from `Matrix.forall_iff` to `Matrix.vecForall_iff` to avoid clashing with
-- Mathlib's `Matrix.forall_iff` (Mathlib.Data.Matrix.Reflection), which otherwise makes
-- Foundation unimportable alongside that module.
lemma vecForall_iff {n : ℕ} (φ : (Fin (n + 1) → α) → Prop) :
    (∀ v, φ v) ↔ (∀ a, ∀ v, φ (a :> v)) :=
  ⟨fun h a v ↦ h (a :> v), fun h v ↦ by simpa [eq_vecCons v] using h (v 0) (v ∘ Fin.succ)⟩

-- Renamed from `Matrix.exists_iff` to `Matrix.vecExists_iff`; see `vecForall_iff` above.
lemma vecExists_iff {n : ℕ} (φ : (Fin (n + 1) → α) → Prop) :
    (∃ v, φ v) ↔ (∃ a, ∃ v, φ (a :> v)) :=
  ⟨by rintro ⟨v, hv⟩; exact ⟨v 0, v ∘ Fin.succ, by simpa [eq_vecCons] using hv⟩,
   by rintro ⟨a, v, hv⟩; exact ⟨_, hv⟩⟩

def foldr (f : α → β → β) (init : β) : {k : ℕ} → (Fin k → α) → β
  |     0, _ => init
  | _ + 1, v => f (vecHead v) (Matrix.foldr f init (vecTail v))

-- Renamed from `Matrix.map` to `Matrix.vecMap` to avoid clashing with Mathlib's
-- `Matrix.map`: both auto-generate `Matrix.map.eq_1`, which makes Foundation
-- unimportable alongside Mathlib matrix/analysis theory (e.g. Bochner integration).
def vecMap {k : ℕ} (f : α → β) : (Fin k → α) → (Fin k → β) := fun v ↦ f ∘ v

section vecMap

postfix:max "⨟" => vecMap

variable {k : ℕ} {γ : Type*} (f : α → β)

@[simp] lemma vecMap_nil (v : Fin 0 → α) : f⨟ v = ![] := empty_eq (f⨟ v)

@[simp] lemma vecMap_cons (a : α) (v : Fin k → α) : f⨟ (a :> v) = f a :> f⨟ v := by
  ext i
  cases i using Fin.cases <;> simp [vecMap]

@[simp] lemma vecMap_cons' (v : Fin (k + 1) → α) : f⨟ v = f (vecHead v) :> f⨟ (vecTail v) := by
  ext i
  cases i using Fin.cases <;> { simp [vecMap]; rfl }

@[simp] lemma vecMap_app (v : Fin k → α) (i : Fin k) : (f⨟ v) i = f (v i) := rfl

lemma vecMap_vecMap_comp (g : β → γ) (f : α → β) (v : Fin k → α) :
    g⨟ (f⨟ v) = (g ∘ f)⨟ v := by ext x; simp

lemma vecMap_vecMap_comp' (g : β → γ) (f : α → β) (v : Fin k → α) :
    g⨟ (f⨟ v) = (fun x ↦ g (f x))⨟ v := by ext x; simp

end vecMap
section foldr

variable {k : ℕ} (f : α → β → β) (init : β)

@[simp] lemma foldr_zero (v : Fin 0 → α) : foldr f init v = init := rfl

@[simp] lemma foldr_succ (v : Fin (k + 1) → α) :
    foldr f init v = f (vecHead v) (foldr f init (vecTail v)) := rfl

end foldr

def foldl (f : α → β → α) : (init : α) → {k : ℕ} → (Fin k → β) → α
  | a,     0, _ => a
  | a, _ + 1, v => Matrix.foldl f (f a (vecHead v)) (vecTail v)

section foldl

variable {k : ℕ} (f : α → β → α) (init : α)

@[simp] lemma foldl_zero (v : Fin 0 → β) : foldl f init v = init := rfl

@[simp] lemma foldl_succ (v : Fin (k + 1) → β) :
    foldl f init v = foldl f (f init (vecHead v)) (vecTail v) := rfl

end foldl

lemma eq_iff_eq_vecHead_of_eq_vecTail {n : ℕ} {v₁ v₂ : Fin (n + 1) → α} :
    Matrix.vecHead v₁ = Matrix.vecHead v₂ ∧ Matrix.vecTail v₁ = Matrix.vecTail v₂ ↔ v₁ = v₂ := by
  constructor
  · rintro ⟨h, t⟩
    ext i; cases i using Fin.cases
    · exact h
    · exact congr_fun t _
  · rintro rfl; simp

section vecToNat

def vecToNat {n : ℕ} (v : Fin n → ℕ) : ℕ := foldr (fun x ih ↦ Nat.pair x ih + 1) 0 v

@[simp] lemma vecToNat_empty (v : Fin 0 → ℕ) : vecToNat v = 0 := by rfl

@[simp] lemma encode_succ {n} (x : ℕ) (v : Fin n → ℕ) :
    vecToNat (x :> v) = Nat.pair x (vecToNat v) + 1 := by
  simp [vecToNat]

end vecToNat


section

variable {m n : ℕ}

@[simp] lemma appeendr_addCast (u : Fin m → α) (v : Fin n → α) (i : Fin m) :
    appendr u v (i.addCast n) = u i := by simp [appendr, vecAppend_eq_ite]

@[simp] lemma appeendr_addNat (u : Fin m → α) (v : Fin n → α) (i : Fin n) :
    appendr u v (i.addNat m) = v i := by simp [appendr, vecAppend_eq_ite]

end

end Matrix

end
end

section
/-! unit: Foundation.Vorspiel.List.Basic (from Vendor/Foundation/Vorspiel/List/Basic.lean) -/

section

/-- Compatibility shim: mathlib v4.31 removed the named `Finset.toSet` that used to back the
`Finset → Set` coercion (the coercion is now an inline lambda). Re-introduce the name as a
reducible alias for the coercion so existing `.toSet` call-sites keep elaborating and the
`Finset.coe_*` simp lemmas continue to fire through it. -/
@[reducible] def _root_.Finset.toSet {α : Type*} (s : Finset α) : Set α := (s : Set α)

namespace List

variable {α β : Type*} {l : List α}

lemma getI_map_range [Inhabited α] (f : ℕ → α) {i n : ℕ} (h : i < n) :
    ((List.range n).map f).getI i = f i := by
  simpa [h] using List.getI_eq_getElem ((List.range n).map f) (n := i) (by simpa using h)

def subsetSet (l : List α) (s : Set α) [DecidablePred s] : Bool :=
  l.foldr (fun a ih => s a && ih) true

def upper : List ℕ → ℕ
  | []      => 0
  | n :: ns => max (n + 1) ns.upper

@[simp] lemma upper_nil : upper [] = 0 := rfl

@[simp] lemma upper_cons (n : ℕ) (ns : List ℕ) : upper (n :: ns) = max (n + 1) ns.upper := rfl

lemma lt_upper (l : List ℕ) {n} (h : n ∈ l) : n < l.upper := by
  induction l with
  | nil => simp at h
  | cons m ns ih =>
    suffices n < m + 1 ∨ n < ns.upper by simpa
    rcases show n = m ∨ n ∈ ns by simpa using h with (rfl | h)
    · exact Or.inl (Nat.lt_succ_self _)
    · exact Or.inr (ih h)

section finset

variable [DecidableEq α] [DecidableEq β]

lemma toFinset_map {f : α → β} (l : List α) : (l.map f).toFinset = Finset.image f l.toFinset := by
  induction l <;> simp [*]

lemma toFinset_mono {l l' : List α} (h : l ⊆ l') : l.toFinset ⊆ l'.toFinset := by
  intro a; simp only [mem_toFinset]; intro ha; exact h ha

end finset

section sup

variable [SemilatticeSup α] [OrderBot α]

def sup : List α → α
  |      [] => ⊥
  | a :: as => a ⊔ as.sup

@[simp] lemma sup_nil : ([] : List α).sup = ⊥ := rfl

@[simp] lemma sup_cons (a : α) (as : List α) : (a :: as).sup = a ⊔ as.sup := rfl

lemma le_sup {a : α} {l : List α} : a ∈ l → a ≤ l.sup := by
  induction l with
  | nil => simp
  | cons c l ih =>
    intro h
    rcases show a = c ∨ a ∈ l by simpa using h with (rfl | h)
    · simp
    · exact le_sup_of_le_right (ih h)

lemma sup_ofFn {n : ℕ} (f : Fin n → α) : (ofFn f).sup = Finset.sup Finset.univ f := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ : (Finset.univ : Finset (Fin (n + 1))) =
        insert 0 ((Finset.univ : Finset (Fin n)).image Fin.succ) := by
      ext i; simp
    have h₂ : Finset.sup Finset.univ (fun i ↦ f (Fin.succ i)) = Finset.sup {0}ᶜ f := by
      simpa [Function.comp] using!
        Eq.symm <| Finset.sup_image (Finset.univ : Finset (Fin n)) Fin.succ f
    calc
      (ofFn f).sup = (f 0 ⊔ Finset.univ.sup fun i : Fin _ ↦ f i.succ) := by simp [ih]
      _            = f 0 ⊔ Finset.sup {0}ᶜ f                          := by rw [h₂]
      _            = Finset.univ.sup f                                := by
        rw [h₁, Finset.sup_insert]; simp

end sup

lemma ofFn_get_eq_map_cast {n : ℕ} (g : α → β) (as : List α) {h : n = as.length} :
    ofFn (fun i => g (as.get (i.cast h)) : Fin n → β) = as.map g := by
  ext i b; simp
  by_cases hi : i < n
  · simp [hi, List.getElem?_eq_getElem (h ▸ hi)]
  · simp [hi, List.getElem?_eq_none (le_of_not_gt <| h ▸ hi)]

variable {m : Type _ → Type _} {α : Type _} {β : Type _} [Monad m]

lemma append_subset_append {l₁ l₂ l : List α} (h : l₁ ⊆ l₂) : l₁ ++ l ⊆ l₂ ++ l :=
  List.append_subset.mpr ⟨List.subset_append_of_subset_left _ h, subset_append_right l₂ l⟩

lemma subset_of_eq {l₁ l₂ : List α} (e : l₁ = l₂) : l₁ ⊆ l₂ := by simp [e]

section remove

def remove [DecidableEq α] (a : α) : List α → List α := List.filter (· ≠ a)

variable [DecidableEq α]

@[simp]
lemma remove_nil (a : α) : [].remove a = [] := by simp [List.remove]

@[simp]
lemma eq_remove_cons {ψ : α} {l : List α} : (ψ :: l).remove ψ = l.remove ψ := by
  induction l <;> simp_all [List.remove]

@[simp]
lemma remove_singleton_of_ne {φ ψ : α} (h : φ ≠ ψ) : [φ].remove ψ = [φ] := by
  simp_all [List.remove]

lemma mem_remove_iff {a b : α} {l : List α} : b ∈ l.remove a ↔ b ∈ l ∧ b ≠ a := by
  simp [List.remove]

lemma mem_of_mem_remove {a b : α} {l : List α} (h : b ∈ l.remove a) : b ∈ l := by
  rw [mem_remove_iff] at h; exact h.1

@[simp] lemma remove_cons_self (l : List α) (a) :
  (a :: l).remove a = l.remove a := by simp [remove]

lemma remove_cons_of_ne (l : List α) {a b} (ne : a ≠ b) :
  (a :: l).remove b = a :: l.remove b := by simp_all [remove];

@[simp] lemma remove_subset (a) (l : List α) :
    l.remove a ⊆ l := by
  simp only [subset_def, mem_remove_iff, ne_eq, and_imp]
  intros; simp [*]

@[simp] lemma subset_cons_remove (a) (l : List α) :
    l ⊆ a :: l.remove a := by
  simp only [subset_def, mem_cons, mem_remove_iff, ne_eq]
  intro b; tauto

lemma remove_subset_remove (a) {l₁ l₂ : List α} (h : l₁ ⊆ l₂) :
    l₁.remove a ⊆ l₂.remove a := by
  simp only [subset_def, mem_remove_iff, ne_eq, and_imp]
  intros
  simpa [*] using h (by assumption)

lemma remove_cons_subset_cons_remove (a b) (l : List α) :
    (a :: l).remove b ⊆ a :: l.remove b := by
  intro x
  simp only [mem_remove_iff, mem_cons, ne_eq, and_imp]
  rintro (rfl | hx) nex <;> simp [*]

lemma remove_map_subset_map_remove [DecidableEq β] (f : α → β) (l : List α) (a) :
    (l.map f).remove (f a) ⊆ (l.remove a).map f := by
  simp only [subset_def, mem_remove_iff, mem_map, ne_eq, and_imp, forall_exists_index,
    forall_apply_eq_imp_iff₂]
  intro b hb neb;
  exact ⟨b, ⟨hb, by rintro rfl; exact neb rfl⟩, rfl⟩

end remove

-- transformed _g2: dropped attribute
lemma induction_with_singleton
  {F : Type*} {motive : List F → Prop}
  (hnil : motive [])
  (hsingle : ∀ a, motive [a])
  (hcons : ∀ a as, as ≠ [] → motive as → motive (a :: as)) : ∀ as, motive as := by
  intro as;
  induction as with
  | nil => exact hnil;
  | cons a as ih => cases as with
    | nil => exact hsingle a;
    | cons b bs => exact hcons a (b :: bs) (by simp) ih;

-- transformed _g2: dropped attribute
def induction_with_singleton'
  {motive : List α → Sort*}
  (hnil : motive [])
  (hsingle : ∀ a, motive [a])
  (hcons : ∀ a b as, motive (b :: as) → motive (a :: b :: as)) : ∀ as, motive as
  |           [] => hnil
  |          [a] => hsingle a
  | a :: b :: as => hcons a b as (induction_with_singleton' hnil hsingle hcons (b :: as))

instance Nodup.finite [Finite α] : Finite {l : List α // l.Nodup} := by
  have : Fintype α := Fintype.ofFinite α
  let N := Fintype.card α + 1
  have : Fintype ((i : Fin N) × Vector α i) := Sigma.instFintype
  let f : {l : List α // l.Nodup} → ((i : Fin N) × Vector α i) := fun l ↦
    ⟨⟨l.val.length, Nat.lt_add_one_of_le <| l.prop.length_le_card⟩, l, by simp⟩
  have : Function.Injective f := by
    intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ H
    simpa [f] using congrArg (fun p ↦ p.2.val) H
  exact Finite.of_injective f this

section suffix

lemma suffix_of_cons_suffix {l₁ l₂ : List α} {a} : a :: l₁ <:+ l₂ → l₁ <:+ l₂ := by
  rintro ⟨l₂, rfl⟩; exact ⟨l₂ ++ [a], by simp⟩

lemma suffix_cons_of {l₁ l₂ : List α} {a} : l₁ <:+ l₂ → l₁ <:+ a :: l₂ :=
  fun h ↦ suffix_cons_iff.mpr <| Or.inr h

lemma exists_of_not_suffix (l₁ l₂ : List α) :
    ¬l₁ <:+ l₂ → ∃ l a, a :: l <:+ l₁ ∧ l <:+ l₂ ∧ ¬a :: l <:+ l₂ :=
  match l₁ with
  |      [] => by simp
  | a :: l₁ => by
    intro h
    by_cases h₁₂ : l₁ <:+ l₂
    · exact ⟨l₁, a, by simp_all⟩
    · rcases exists_of_not_suffix l₁ l₂ h₁₂ with ⟨l, b, hb, hll₂, nh⟩
      exact ⟨l, b, suffix_cons_of hb, hll₂, nh⟩

lemma IsSuffix.eq_or_cons_suffix {l₁ l₂ : List α} : l₁ <:+ l₂ → l₁ = l₂ ∨ ∃ a, a :: l₁ <:+ l₂ := by
  rintro ⟨l, rfl⟩
  rcases eq_nil_or_concat' l with (rfl | ⟨l, a, rfl⟩)
  · simp
  · right; exact ⟨a, l, by simp⟩

lemma suffix_trichotomy {l₁ l₂ : List α} (h₁₂ : ¬l₁ <:+ l₂) (h₂₁ : ¬l₂ <:+ l₁) :
    ∃ l a b, a ≠ b ∧ a :: l <:+ l₁ ∧ b :: l <:+ l₂ := by
  rcases exists_of_not_suffix _ _ h₁₂ with ⟨l, a, ha, hkl, _⟩
  have : ∃ b, b :: l <:+ l₂ := by
    rcases hkl.eq_or_cons_suffix with (rfl | h)
    · have : l <:+ l₁ := suffix_of_cons_suffix ha
      contradiction
    exact h
  rcases this with ⟨b, hb⟩
  exact ⟨l, a, b, by rintro rfl; contradiction, ha, hb⟩

end suffix

namespace Vector

variable {α : Type*}

lemma get_mk_eq_get {n} (l : List α) (h : l.length = n) (i : Fin n) :
    List.Vector.get (⟨l, h⟩ : List.Vector α n) i = l.get (i.cast h.symm) := rfl

lemma get_one {α : Type*} {n} (v : Vector α (n + 2)) : v.get 1 = v.tail.head := by
  have : v.tail.get ⟨0, by omega⟩ = v.get 1 := Vector.get_tail_succ v 0;
  simp [←this];

lemma ofFn_vecCons {n : ℕ} (a : α) (v : Fin n → α) :
    ofFn (a :> v) = a ::ᵥ ofFn v := by
  ext i; cases i using Fin.cases <;> simp

lemma cons_get {k : ℕ} (a : α) (v : List.Vector α k) : (a ::ᵥ v).get = a :> v.get := by
  ext i; cases i using Fin.cases <;> simp

end Vector



lemma exists_of_not_nil (hl : l ≠ []) : ∃ a, a ∈ l := by
  match l with
  | [] => tauto;
  | a :: l => use a; simp only [mem_cons, true_or];

lemma iff_nil_forall : (l = []) ↔ (∀ a ∈ l, a ∈ []) := by
  constructor;
  · intro h;
    subst h;
    tauto;
  · contrapose!;
    rintro h;
    obtain ⟨a, ha⟩ := exists_of_not_nil h;
    use a;
    tauto;

/-- getElem version of `List.nodup_iff_getElem?_ne_getElem?` -/
lemma nodup_iff_get_ne_get : l.Nodup ↔ ∀ i j : Fin l.length, i < j → l[i] ≠ l[j] := by
  apply Iff.trans nodup_iff_getElem?_ne_getElem?;
  constructor;
  · rintro h ⟨i, _⟩ ⟨j, hj⟩ hij;
    have := h i j (by omega) hj;
    simp_all;
  · rintro h i j hij hj;
    rw [getElem?_eq_getElem, getElem?_eq_getElem];
    simpa [Option.some.injEq] using h ⟨i, by omega⟩ ⟨j, by omega⟩ hij;


lemma Nodup.infinite_of_infinite : Infinite {l : List α // l.Nodup} → Infinite α := by
  contrapose!;
  intro _;
  exact List.Nodup.finite;

lemma exists_of_range {a : α} {f : ℕ → α} {n : ℕ} (h : a ∈ List.map f (List.range n)) :
    ∃ i < n, a = f i := by
  obtain ⟨i, ⟨hi, rfl⟩⟩ := List.exists_of_mem_map h;
  use i;
  constructor;
  · simpa using hi;
  · simp;

lemma single_suffix_uniq {a b : α} {l : List α} (ha : [a] <:+ l) (hb : [b] <:+ l) : a = b := by
  rcases ha with ⟨la, rfl⟩
  rcases hb with ⟨lb, e⟩
  exact Eq.symm (List.concat_inj.mp <| by { simpa using e }).2

end List

end
end

section
/-! unit: Foundation.Vorspiel.NotationClass (from Vendor/Foundation/Vorspiel/NotationClass.lean) -/


/-!
# Supplemental symbol classes
-/

section

namespace FFL

/-! ## Heterogeneous symbol classes -/

class HTilde (α : Type*) (β : outParam Type*) where
  hTilde : α → β

prefix:75 "∼" => HTilde.hTilde

class HArrow (α β : Type*) (γ : outParam Type*) where
  hArrow : α → β → γ

infixr:60 " 🡒 " => HArrow.hArrow

class HWedge (α β : Type*) (γ : outParam Type*) where
  hWedge : α → β → γ

infixr:69 " ⋏ " => HWedge.hWedge

class HVee (α β : Type*) (γ : outParam Type*) where
  hVee : α → β → γ

infixr:68 " ⋎ " => HVee.hVee

attribute [match_pattern]
  HTilde.hTilde
  HArrow.hArrow
  HWedge.hWedge
  HVee.hVee

/-! ## Homogeneous symbol classes -/

class Tilde (α : Type*) where
  tilde : α → α

class Arrow (α : Type*) where
  arrow : α → α → α

class Wedge (α : Type*) where
  wedge : α → α → α

class Vee (α : Type*) where
  vee : α → α → α

attribute [match_pattern]
  Tilde.tilde
  Arrow.arrow
  Wedge.wedge
  Vee.vee

@[default_instance]
instance Tilde.instHTilde {α : Type*} [Tilde α] : HTilde α α := ⟨Tilde.tilde⟩

@[default_instance]
instance Arrow.instHArrow {α : Type*} [Arrow α] : HArrow α α α := ⟨Arrow.arrow⟩

@[default_instance]
instance Wedge.instHWedge {α : Type*} [Wedge α] : HWedge α α α := ⟨Wedge.wedge⟩

@[default_instance]
instance Vee.instHVee {α : Type*} [Vee α] : HVee α α α := ⟨Vee.vee⟩

class Box (α : Type*) where
  box : α → α

prefix:76 "□" => Box.box

class Dia (α : Type*) where
  dia : α → α

prefix:76 "◇" => Dia.dia

class Rhd (α : Type*) where
  rhd : α → α → α

infixl:70 " ▷ " => Rhd.rhd

attribute [match_pattern]
  Box.box
  Dia.dia
  Rhd.rhd

class Exp (α : Type*) where
  exp : α → α

class Superexp (α : Type*) where
  superexp : α → α

class Smash (α : Type*) where
  smash : α → α → α

infix:80 " ⨳ " => Smash.smash

class Length (α : Type*) where
  length : α → α

notation "‖" x "‖" => Length.length x

/-- Coding objects into syntactic objects (e.g. natural numbers, first-order terms) -/
class GödelQuote (α β : Sort*) where
  quote : α → β

notation:max "⌜" x "⌝" => GödelQuote.quote x

class SigmaSymbol (α : Type*) where
  sigma : α

class PiSymbol (α : Type*) where
  pi : α

class DeltaSymbol (α : Type*) where
  delta : α

notation "𝚺" => SigmaSymbol.sigma

notation "𝚷" => PiSymbol.pi

notation "𝚫" => DeltaSymbol.delta

attribute [match_pattern] SigmaSymbol.sigma PiSymbol.pi DeltaSymbol.delta

end FFL

end
end

section
/-! unit: Foundation.Logic.LogicSymbol (from Vendor/Foundation/Logic/LogicSymbol.lean) -/


section

/-!
# Logic Symbols

This file defines structure that has logical connectives $\top, \bot, \land, \lor, \to, \lnot$
and their homomorphisms.

## Main Definitions
* `FFL.LogicalConnective` is defined so that `FFL.LogicalConnective F` is a type that has logical
  connectives $\top, \bot, \land, \lor, \to, \lnot$.
* `FFL.LogicalConnective.Hom` is defined so that `f : F →ˡᶜ G` is a homomorphism from `F` to `G`,
  i.e., a function that preserves logical connectives.

-/

namespace FFL

/--
A class for types with logical connectives $\top, \bot, \land, \lor, \to, \lnot$.
-/
class LogicalConnective (α : Type*) extends Tilde α, Arrow α, Wedge α, Vee α

class LogicalNeutral (α : Type*) extends Top α, Bot α

class TildeInvolutive (F : Type*) [Tilde F] where
  tilde_involutive (φ : F) : ∼∼φ = φ

class LogicalConnective.DeMorgan (F : Type*) [LogicalConnective F] where
  imply (φ ψ : F) : φ 🡒 ψ = ∼φ ⋎ ψ
  and (φ ψ : F) : ∼(φ ⋏ ψ) = ∼φ ⋎ ∼ψ
  or (φ ψ : F) : ∼(φ ⋎ ψ) = ∼φ ⋏ ∼ψ

class LogicalNeutral.DeMorgan (F : Type*) [LogicalNeutral F] [Tilde F] where
  verum : ∼(⊤ : F) = ⊥
  falsum : ∼(⊥ : F) = ⊤

alias LogicalNeutral.DeMorgan.neg := TildeInvolutive.tilde_involutive

attribute [simp, grind =] TildeInvolutive.tilde_involutive
attribute [simp, grind =] LogicalNeutral.DeMorgan.verum LogicalNeutral.DeMorgan.falsum
  LogicalConnective.DeMorgan.and LogicalConnective.DeMorgan.or

/-- Introducing `∼φ` as an abbreviation of `φ 🡒 ⊥`. -/
class NegAbbrev (F : Type*) [Tilde F] [Arrow F] [Bot F] where
  protected neg {φ : F} : ∼φ = φ 🡒 ⊥

attribute [grind =] NegAbbrev.neg

/-- Introducing `∼φ`, `φ ⋎ ψ`, `φ ⋏ ψ`, `⊤` as abbreviation. -/
class ŁukasiewiczAbbrev (F : Type*) [LogicalNeutral F] [LogicalConnective F] extends
    NegAbbrev F where
  protected top : ⊤ = ∼(⊥ : F)
  protected or {φ ψ : F} : φ ⋎ ψ = ∼φ 🡒 ψ
  protected and {φ ψ : F} : φ ⋏ ψ = ∼(φ 🡒 ∼ψ)

attribute [grind =] ŁukasiewiczAbbrev.and ŁukasiewiczAbbrev.or ŁukasiewiczAbbrev.top

section tilde

variable {α : Type*} [Tilde α] [TildeInvolutive α]

@[simp] lemma TildeInvolutive.tilde_injective : Function.Injective (∼· : α → α) := by
  intro φ ψ h
  simpa using congr_arg (∼·) h

@[simp] lemma TildeInvolutive.tilde_eq_tilde_iff_eq {φ ψ : α} : ∼φ = ∼ψ ↔ φ = ψ :=
  Function.Injective.eq_iff TildeInvolutive.tilde_injective

def Tilde.invol : α ↪ α := ⟨(∼·), TildeInvolutive.tilde_injective⟩

@[simp] lemma Tilde.invol_app (φ : α) : Tilde.invol φ = ∼φ := rfl

end tilde

namespace LogicalConnective

section
variable {α : Type*} [LogicalConnective α]

@[match_pattern] def iff (a b : α) := (a 🡒 b) ⋏ (b 🡒 a)

/--
A defined logical connective for "iff", defined from the logical connectives `🡒` and `⋏`.
-/
infix:61 " 🡘 " => LogicalConnective.iff

end

@[reducible]
instance PropLogicSymbols : LogicalConnective Prop where
  arrow := fun P Q => (P → Q)
  wedge := And
  vee := Or
  tilde := Not

instance PropLogicalNeutral : LogicalNeutral Prop where
  top := True
  bot := False

@[simp] lemma Prop.top_eq : ⊤ = True := rfl

@[simp] lemma Prop.bot_eq : ⊥ = False := rfl

@[simp] lemma Prop.neg_eq (φ : Prop) : ∼φ = ¬φ := rfl

@[simp] lemma Prop.arrow_eq (φ ψ : Prop) : (φ 🡒 ψ) = (φ → ψ) := rfl

@[simp] lemma Prop.and_eq (φ ψ : Prop) : (φ ⋏ ψ) = (φ ∧ ψ) := rfl

@[simp] lemma Prop.or_eq (φ ψ : Prop) : (φ ⋎ ψ) = (φ ∨ ψ) := rfl

@[simp] lemma Prop.iff_eq (φ ψ : Prop) : (φ 🡘 ψ) = (φ ↔ ψ) := by
  simp [LogicalConnective.iff, iff_iff_implies_and_implies]

instance : TildeInvolutive Prop where
  tilde_involutive := fun _ => by simp

instance : LogicalConnective.DeMorgan Prop where
  imply := fun _ _ => by simp [imp_iff_not_or]
  and := fun _ _ => by simp [-not_and, not_and_or]
  or := fun _ _ => by simp [not_or]

instance : LogicalNeutral.DeMorgan Prop where
  verum := by simp
  falsum := by simp

/--
A class for a type `F` which contains homomorphisms (for logical connectives) from `α` to `β`.
-/
class HomClass (F : Type*) (α β : outParam Type*)
    [LogicalConnective α] [LogicalNeutral α] [LogicalConnective β] [LogicalNeutral β]
    [FunLike F α β] where
  map_top : ∀ (f : F), f ⊤ = ⊤
  map_bot : ∀ (f : F), f ⊥ = ⊥
  map_neg : ∀ (f : F) (φ : α), f (∼φ) = ∼f φ
  map_imply : ∀ (f : F) (φ ψ : α), f (φ 🡒 ψ) = f φ 🡒 f ψ
  map_and : ∀ (f : F) (φ ψ : α), f (φ ⋏ ψ) = f φ ⋏ f ψ
  map_or  : ∀ (f : F) (φ ψ : α), f (φ ⋎ ψ) = f φ ⋎ f ψ

attribute [simp, grind =] HomClass.map_top HomClass.map_bot HomClass.map_neg HomClass.map_imply
  HomClass.map_and HomClass.map_or

namespace HomClass

variable (F : Type*) (α β : outParam Type*)
  [LogicalConnective α] [LogicalNeutral α] [LogicalConnective β] [LogicalNeutral β] [FunLike F α β]
variable [HomClass F α β]
variable (f : F) (a b : α)

instance : CoeFun F (fun _ => α → β) := ⟨DFunLike.coe⟩

@[simp] lemma map_iff : f (a 🡘 b) = f a 🡘 f b := by simp [LogicalConnective.iff]

end HomClass

variable (α β γ : Type*)
  [LogicalConnective α] [LogicalConnective β] [LogicalConnective γ]
  [LogicalNeutral α] [LogicalNeutral β] [LogicalNeutral γ]

structure Hom where
  toTr : α → β
  map_top' : toTr ⊤ = ⊤
  map_bot' : toTr ⊥ = ⊥
  map_neg' : ∀ φ, toTr (∼φ) = ∼toTr φ
  map_imply' : ∀ φ ψ, toTr (φ 🡒 ψ) = toTr φ 🡒 toTr ψ
  map_and' : ∀ φ ψ, toTr (φ ⋏ ψ) = toTr φ ⋏ toTr ψ
  map_or'  : ∀ φ ψ, toTr (φ ⋎ ψ) = toTr φ ⋎ toTr ψ

/--
A structure for homomorphisms (for logical connectives) from `α` to `β`.
-/
infix:25 " →ˡᶜ " => Hom

namespace Hom
variable {α β γ}

instance : FunLike (α →ˡᶜ β) α β where
  coe := toTr
  coe_injective := by
    intro f g h; rcases f; rcases g; simpa using h

instance : CoeFun (α →ˡᶜ β) (fun _ => α → β) := DFunLike.toCoeFun

@[ext] lemma ext (f g : α →ˡᶜ β) (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

instance : HomClass (α →ˡᶜ β) α β where
  map_top := map_top'
  map_bot := map_bot'
  map_neg := map_neg'
  map_imply := map_imply'
  map_and := map_and'
  map_or := map_or'

variable (f : α →ˡᶜ β) (a b : α)

protected def id : α →ˡᶜ α where
  toTr := id
  map_top' := by simp
  map_bot' := by simp
  map_neg' := by simp
  map_imply' := by simp
  map_and' := by simp
  map_or' := by simp

@[simp] lemma app_id (a : α) : LogicalConnective.Hom.id a = a := rfl

def comp (g : β →ˡᶜ γ) (f : α →ˡᶜ β) : α →ˡᶜ γ where
  toTr := g ∘ f
  map_top' := by simp
  map_bot' := by simp
  map_neg' := by simp
  map_imply' := by simp
  map_and' := by simp
  map_or' := by simp

@[simp] lemma app_comp (g : β →ˡᶜ γ) (f : α →ˡᶜ β) (a : α) :
     g.comp f a = g (f a) := rfl

end Hom

class AndOrClosed {F} [LogicalConnective F] [LogicalNeutral F] (C : F → Prop) where
  verum : C ⊤
  falsum : C ⊥
  and {f g : F} : C f → C g → C (f ⋏ g)
  or  {f g : F} : C f → C g → C (f ⋎ g)

class Closed {F} [LogicalConnective F] [LogicalNeutral F] (C : F → Prop) extends AndOrClosed C where
  not {f : F} : C f → C (∼f)
  imply {f g : F} : C f → C g → C (f 🡒 g)

-- `AndOrClosed.verum`/`AndOrClosed.falsum` have `C` (a variable) as the simp LHS head symbol,
-- since `C` is the predicate being closed under `⊤`/`⊥`. They are intentionally kept as global
-- simp lemmas (`⊤`/`⊥` are always in any `AndOrClosed` predicate); scoping them would break
-- implicit uses elsewhere.
set_option warning.simp.varHead false in
attribute [simp] AndOrClosed.verum AndOrClosed.falsum

end LogicalConnective

/-
section Subclosed

class Tilde.Subclosed [Tilde F] (C : F → Prop) where
  tilde_closed : C (∼φ) → C φ

class Arrow.Subclosed [Arrow F] (C : F → Prop) where
  arrow_closed : C (φ 🡒 ψ) → C φ ∧ C ψ

class Wedge.Subclosed [Wedge F] (C : F → Prop) where
  wedge_closed : C (φ ⋏ ψ) → C φ ∧ C ψ

class Vee.Subclosed [Vee F] (C : F → Prop) where
  vee_closed : C (φ ⋎ ψ) → C φ ∧ C ψ

attribute [aesop safe 5 forward]
  Tilde.Subclosed.tilde_closed
  Arrow.Subclosed.arrow_closed
  Wedge.Subclosed.wedge_closed
  Vee.Subclosed.vee_closed

class LogicalConnective.Subclosed [LogicalConnective F] (C : F → Prop) extends
  Tilde.Subclosed C,
  Arrow.Subclosed C,
  Wedge.Subclosed C,
  Vee.Subclosed C

end Subclosed
-/

section conjdisj

variable {α β : Type*}
  [LogicalConnective α] [LogicalConnective β]
  [LogicalNeutral α] [LogicalNeutral β]

def conjLt (φ : ℕ → α) : ℕ → α
  | 0     => ⊤
  | k + 1 => φ k ⋏ conjLt φ k

@[simp] lemma conjLt_zero (φ : ℕ → α) : conjLt φ 0 = ⊤ := rfl

@[simp] lemma conjLt_succ (φ : ℕ → α) (k) : conjLt φ (k + 1) = φ k ⋏ conjLt φ k := rfl

/--
Homomorphisms commute with `k`-ary conjunctions.
-/
@[simp] lemma hom_conj_prop {F : Type*} {k : ℕ}
    [FunLike F α Prop] [LogicalConnective.HomClass F α Prop] (f : F) (φ : ℕ → α) :
    f (conjLt φ k) ↔ ∀ i < k, f (φ i) := by
  induction k with
  | zero => simp [*]
  | succ k ih =>
    suffices (f (φ k) ∧ ∀ i < k, f (φ i)) ↔ ∀ i < k + 1, f (φ i) by simp [*]
    constructor
    · rintro ⟨hk, h⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with (rfl | hi)
      · exact hk
      · exact h i hi
    · grind

def disjLt (φ : ℕ → α) : ℕ → α
  | 0     => ⊥
  | k + 1 => φ k ⋎ disjLt φ k

@[simp] lemma disjLt_zero (φ : ℕ → α) : disjLt φ 0 = ⊥ := rfl

@[simp] lemma disjLt_succ (φ : ℕ → α) (k) : disjLt φ (k + 1) = φ k ⋎ disjLt φ k := rfl

/--
Homomorphisms commute with `k`-ary disjunctions.
-/
@[simp] lemma hom_disj_prop {F : Type*} {k : ℕ}
    [FunLike F α Prop] [LogicalConnective.HomClass F α Prop] (f : F) (φ : ℕ → α) :
    f (disjLt φ k) ↔ ∃ i < k, f (φ i) := by
  induction k with
  | zero => simp [*]
  | succ k ih =>
    suffices (f (φ k) ∨ ∃ i < k, f (φ i)) ↔ ∃ i < k + 1, f (φ i) by simp [*]
    grind

end conjdisj

end FFL

open FFL

namespace Matrix

variable {α : Type*}

section conjunction

variable [Top α] [Wedge α]

/-- The conjunction of a vector of elements of type `α`, where `α` is a type with `Wedge α`. -/
def conj : {n : ℕ} → (Fin n → α) → α
  |     0, _ => ⊤
  | _ + 1, v => v 0 ⋏ conj (vecTail v)

@[simp] lemma conj_nil (v : Fin 0 → α) : conj v = ⊤ := rfl

@[simp] lemma conj_cons {n : ℕ} {a : α} {v : Fin n → α} : conj (a :> v) = a ⋏ conj v := rfl

end conjunction

section disjunction

variable [Bot α] [Vee α]

/-- The disjunction of a vector of elements of type `α`, where `α` is a type with `Vee α`. -/
def disj : {n : ℕ} → (Fin n → α) → α
  |     0, _ => ⊥
  | _ + 1, v => v 0 ⋎ disj (vecTail v)

@[simp] lemma disj_nil (v : Fin 0 → α) : disj v = ⊥ := rfl

@[simp] lemma disj_cons {n : ℕ} {a : α} {v : Fin n → α} : disj (a :> v) = a ⋎ disj v := rfl

end disjunction

variable {β : Type*}
  [LogicalConnective α] [LogicalConnective β]
  [LogicalNeutral α] [LogicalNeutral β]

/--
Homomorphisms commute with `k`-ary conjunctions (vector version).
-/
@[simp] lemma conj_hom_prop {F : Type*} {n : ℕ}
    [FunLike F α Prop] [LogicalConnective.HomClass F α Prop]
    (f : F) (v : Fin n → α) : f (conj v) = ∀ i, f (v i) := by
  induction n with
  | zero => simp [conj]
  | succ n ih =>
    suffices (f (v 0) ∧ ∀ (i : Fin n), f (vecTail v i)) ↔ ∀ (i : Fin (n + 1)), f (v i) by
      simpa [conj, ih]
    constructor
    · intro ⟨hz, hs⟩ i; cases i using Fin.cases; { exact hz }; { exact hs _ }
    · intro h; exact ⟨h 0, fun i => h _⟩

/--
Homomorphisms commute with `k`-ary disjunctions (vector version).
-/
@[simp] lemma disj_hom_prop {F : Type*} {n : ℕ}
    [FunLike F α Prop] [LogicalConnective.HomClass F α Prop]
    (f : F) (v : Fin n → α) : f (disj v) = ∃ i, f (v i) := by
  induction n with
  | zero => simp [disj]
  | succ n ih =>
    suffices (f (v 0) ∨ ∃ i, f (vecTail v i)) ↔ ∃ i, f (v i) by simpa [disj, ih]
    constructor
    · rintro (H | ⟨i, H⟩); { exact ⟨0, H⟩ }; { exact ⟨i.succ, H⟩ }
    · rintro ⟨i, h⟩
      cases i using Fin.cases; { left; exact h }; { right; exact ⟨_, h⟩ }

@[simp] lemma hom_conj {F : Type*} {n : ℕ} [FunLike F α β] [LogicalConnective.HomClass F α β]
    (f : F) (v : Fin n → α) : f (conj v) = conj (f ∘ v) := by
  induction n <;> simp [*, conj]

lemma hom_conj₂ {F : Type*} {n : ℕ} [FunLike F α β] [LogicalConnective.HomClass F α β]
    (f : F) (v : Fin n → α) : f (conj v) = conj fun i => f (v i) := hom_conj f v

@[simp] lemma hom_disj {F : Type*} {n : ℕ} [FunLike F α β] [LogicalConnective.HomClass F α β]
    (f : F) (v : Fin n → α) : f (disj v) = disj (f ∘ v) := by
  induction n <;> simp [*, disj]

lemma hom_disj' {F : Type*} {n : ℕ} [FunLike F α β] [LogicalConnective.HomClass F α β]
    (f : F) (v : Fin n → α) : f (disj v) = disj fun i => f (v i) := hom_disj f v

end Matrix

namespace List

variable {α : Type*}

variable {φ ψ : α}

section tilde

variable [Tilde α]

instance : Tilde (List α) := ⟨fun l ↦ l.map (∼·)⟩

lemma tilde_def (l : List α) : ∼l = l.map (∼·) := rfl

@[simp] lemma tilde_nil : ∼([] : List α) = [] := rfl

@[simp] lemma tilde_cons (a : α) (l : List α) : ∼(a :: l) = ∼a :: ∼l := rfl

@[simp] lemma tilde_append (l k : List α) : ∼(l ++ k) = ∼l ++ ∼k := by
  induction l with
  |          nil => simp [*]
  | cons a as ih => simp [*, List.cons_append]

@[simp] lemma mem_tilde_iff [TildeInvolutive α] {a : α} {l : List α} : a ∈ ∼l ↔ ∼a ∈ l := by
  induction l with
  |          nil => simp [*]
  | cons b bs ih =>
    suffices a = ∼b ↔ ∼a = b by
      simp [ih, this]
    constructor <;> {rintro rfl; simp}

instance [TildeInvolutive α] : TildeInvolutive (List α) where
  tilde_involutive l := by
    induction l with
    |          nil => simp [*]
    | cons a as ih =>
      simp [ih, TildeInvolutive.tilde_involutive a]

end tilde

section conjunction

variable [Top α] [Wedge α]

def conj : List α → α
  |      [] => ⊤
  | a :: as => a ⋏ as.conj

@[simp] lemma conj_nil : conj (α := α) [] = ⊤ := rfl

@[simp] lemma conj_cons {a : α} {as : List α} : conj (a :: as) = a ⋏ as.conj := rfl

/-- Remark: `[φ].conj₂ = φ ≠ φ ⋏ ⊤ = [φ].conj`. -/
def conj₂ : List α → α
|           [] => ⊤
|          [φ] => φ
| φ :: ψ :: rs => φ ⋏ (ψ :: rs).conj₂

/--
The conjunction of a list of members of type `α`.
-/
prefix:80 "⋀" => List.conj₂

@[simp] lemma conj₂_nil : ⋀[] = (⊤ : α) := rfl

@[simp] lemma conj₂_singleton : ⋀[φ] = φ := rfl

@[simp] lemma conj₂_doubleton : ⋀[φ, ψ] = φ ⋏ ψ := rfl

@[simp] lemma conj₂_cons_nonempty {a : α} {as : List α} (h : as ≠ [] := by assumption) :
    ⋀(a :: as) = a ⋏ ⋀as := by
  cases as with
  | nil => contradiction;
  | cons ψ rs => simp [List.conj₂]

variable {ι : Type*}

def conj' (f : ι → α) (l : List ι) : α := (l.map f).conj₂

@[simp] lemma conj'_nil (f : ι → α) : conj' f [] = ⊤ := rfl

@[simp] lemma conj'_singleton (f : ι → α) (i : ι) : conj' f [i] = f i := rfl

@[simp] lemma conj'_cons (f : ι → α) (i j : ι) (is : List ι) :
    conj' f (i :: j :: is) = f i ⋏ conj' f (j :: is) := rfl

end conjunction

section disjunction

variable [Bot α] [Vee α]

def disj : List α → α
  |      [] => ⊥
  | a :: as => a ⋎ as.disj

@[simp] lemma disj_nil : disj (α := α) [] = ⊥ := rfl

@[simp] lemma disj_cons {a : α} {as : List α} : disj (a :: as) = a ⋎ as.disj := rfl

/-- Remark: `[φ].disj₂ = φ ≠ φ ⋎ ⊥ = [φ].disj`. -/
def disj₂ : List α → α
|           [] => ⊥
|          [φ] => φ
| φ :: ψ :: rs => φ ⋎ (ψ :: rs).disj₂

/--
The disjunction of a list of members of type `α`.
-/
prefix:80 "⋁" => disj₂

@[simp] lemma disj₂_nil : ⋁[] = (⊥ : α) := rfl

@[simp] lemma disj₂_singleton : ⋁[φ] = φ := rfl

@[simp] lemma disj₂_doubleton : ⋁[φ, ψ] = φ ⋎ ψ := rfl

@[simp] lemma disj₂_cons_nonempty {a : α} {as : List α} (h : as ≠ [] := by assumption) :
    ⋁(a :: as) = a ⋎ ⋁as := by
  cases as with
  | nil => contradiction;
  | cons ψ rs => simp [disj₂]

variable {ι : Type*}

def disj' (f : ι → α) (l : List ι) : α := (l.map f).disj₂

@[simp] lemma disj'_nil (f : ι → α) : disj' f [] = ⊥ := rfl

@[simp] lemma disj'_singleton (f : ι → α) (i : ι) : disj' f [i] = f i := rfl

@[simp] lemma disj'_cons (f : ι → α) (i j : ι) (is : List ι) :
    disj' f (i :: j :: is) = f i ⋎ disj' f (j :: is) := rfl

end disjunction

section tilde

variable [LogicalConnective α] [LogicalNeutral α] [LogicalNeutral.DeMorgan α]
  [LogicalConnective.DeMorgan α]

/--
Variadic de Morgan's law for lists of elements of type `α`.
-/
@[simp] lemma tilde_conj (l : List α) : ∼l.disj = (∼l).conj := by
  match l with
  |     [] => simp
  | a :: l => simp [tilde_conj l]

/--
Variadic de Morgan's law for lists of elements of type `α`.
-/
@[simp] lemma tilde_disj (l : List α) : ∼l.conj = (∼l).disj := by
  match l with
  |     [] => simp
  | a :: l => simp [tilde_disj l]

/--
Variadic de Morgan's law for lists of elements of type `α`.
-/
@[simp] lemma tilde_conj₂ (l : List α) : ∼⋁l = ⋀(∼l) := by
  match l with
  |          [] => simp
  |         [a] => simp
  | a :: b :: l => simp [tilde_conj₂ (b :: l)]

/--
Variadic de Morgan's law for lists of elements of type `α`.
-/
@[simp] lemma tilde_disj₂ (l : List α) : ∼⋀l = ⋁(∼l) := by
  match l with
  |          [] => simp
  |         [a] => simp
  | a :: b :: l => simp [tilde_disj₂ (b :: l)]

end tilde

section

variable {ι β G : Type*}
  [LogicalConnective α] [LogicalNeutral α]
  [LogicalConnective β] [LogicalNeutral β]
  [FunLike G α β] [LogicalConnective.HomClass G α β]

lemma map_tilde (f : G) (l : List α) : (∼l : List α).map f = ∼(l.map f) := by
  induction l <;> simp [*]

lemma map_conj (f : G) (l : List α) : f l.conj = (l.map f).conj := by
  induction l <;> simp [*]

lemma map_conj₂ (f : G) (l : List α) : f l.conj₂ = (l.map f).conj₂ := by
  induction l using List.induction_with_singleton' <;> simp [*]

lemma map_conj' (F : G) (l : List ι) (f : ι → α) : F (l.conj' f) = l.conj' (F ∘ f) := by
  induction l using List.induction_with_singleton' <;> simp [*]

lemma map_disj (f : G) (l : List α) : f l.disj = (l.map f).disj := by
  induction l <;> simp [*]

lemma map_disj₂ (f : G) (l : List α) : f l.disj₂ = (l.map f).disj₂ := by
  induction l using List.induction_with_singleton' <;> simp [*]

lemma map_disj' (F : G) (l : List ι) (f : ι → α) : F (l.disj' f) = l.disj' (F ∘ f) := by
  induction l using List.induction_with_singleton' <;> simp [*]

end

section

variable {ι G : Type*} [LogicalConnective α] [LogicalNeutral α] [FunLike G α Prop]
  [LogicalConnective.HomClass G α Prop]

@[simp] lemma map_conj_prop {f : G} {l : List α} : f l.conj ↔ ∀ a ∈ l, f a := by
  induction l <;> simp [*]

@[simp] lemma map_conj₂_prop {f : G} {l : List α} : f l.conj₂ ↔ ∀ a ∈ l, f a := by
  induction l using List.induction_with_singleton' <;> simp [*]

lemma map_conj_append_prop
    (f : G) (l₁ l₂ : List α) : f (l₁ ++ l₂).conj ↔ f (l₁.conj ⋏ l₂.conj) := by
  induction l₁ <;> induction l₂ <;> aesop;

@[simp] lemma map_conj'_prop
    {F : G} {l : List ι} {f : ι → α} : F (l.conj' f) ↔ ∀ i ∈ l, F (f i) := by
  induction l using List.induction_with_singleton' <;> simp [*]

@[simp] lemma map_disj_prop
    {f : G} {l : List α} : f l.disj ↔ ∃ a ∈ l, f a := by
  induction l <;> simp [*]

@[simp] lemma map_disj₂_prop {f : G} {l : List α} : f l.disj₂ ↔ ∃ a ∈ l, f a := by
  induction l using List.induction_with_singleton' <;> simp [*]

lemma map_disj_append_prop (f : G) (l₁ l₂ : List α) :
    f (l₁ ++ l₂).disj ↔ f (l₁.disj ⋎ l₂.disj) := by
  induction l₁ <;> induction l₂ <;> aesop;

@[simp] lemma map_disj'_prop
    {F : G} {l : List ι} {f : ι → α} : F (l.disj' f) ↔ ∃ i ∈ l, F (f i) := by
  induction l using List.induction_with_singleton' <;> simp [*]

end

end List

namespace Multiset

section

variable {α : Type*} [Tilde α]

instance : Tilde (Multiset α) := ⟨fun Γ ↦ Γ.map (∼·)⟩

lemma tilde_def (Γ : Multiset α) : ∼Γ = Γ.map (∼·) := rfl

@[simp] lemma tilde_zero : ∼(0 : Multiset α) = 0 := rfl

@[simp] lemma tilde_add (Γ Δ : Multiset α) : ∼(Γ + Δ) = ∼Γ + ∼Δ := by
  simp [tilde_def]

@[simp] lemma tilde_atom (φ : α) : ∼((atom (φ)) : Multiset α) = (atom (∼φ)) := by
  simp [tilde_def]

@[simp] lemma mem_tilde_iff [TildeInvolutive α] {φ : α} {Γ : Multiset α} :
    φ ∈ ∼Γ ↔ ∼φ ∈ Γ := by
  rw [tilde_def]
  constructor
  · intro h
    rcases Multiset.mem_map.mp h with ⟨ψ, hψ, rfl⟩
    simpa using hψ
  · intro hφ
    simpa using Multiset.mem_map_of_mem (fun ψ ↦ ∼ψ) hφ

instance [TildeInvolutive α] : TildeInvolutive (Multiset α) where
  tilde_involutive Γ := by simp [tilde_def, Multiset.map_map]

end

lemma map_tilde_comm {α β : Type*} [LogicalNeutral α] [LogicalConnective α] [LogicalNeutral β]
    [LogicalConnective β] {Γ : Multiset α} (f : α →ˡᶜ β) :
    (∼Γ).map f = ∼Γ.map f := by simp [Multiset.tilde_def]

end Multiset

namespace Finset

-- Several `Finset`-indexed operations below (`Finset.map`/`insert`/`∪` and the noncomputable
-- `conj`/`disj` combinators) need ambient decidability instances that we do not want to thread
-- through every declaration; this makes them available classically.
attribute [local instance] Classical.propDecidable

variable {α ι : Type*}

section tilde

variable [Tilde α] [TildeInvolutive α]

instance : Tilde (Finset α) := ⟨fun l ↦ l.map Tilde.invol⟩

lemma tilde_def (s : Finset α) : ∼s = s.map Tilde.invol := rfl

@[simp] lemma mem_tilde_iff {a : α} {s : Finset α} : a ∈ ∼s ↔ ∼a ∈ s := by
  simp [tilde_def]; grind

instance : TildeInvolutive (Finset α) where
  tilde_involutive s := by ext a; simp

@[simp] lemma tilde_empty : ∼(∅ : Finset α) = ∅ := rfl

@[simp] lemma tilde_insert (a : α) (s : Finset α) : ∼(insert a s) = insert (∼a) (∼s) := by
  simp [tilde_def]

@[simp] lemma tilde_union (s t : Finset α) : ∼(s ∪ t) = ∼s ∪ ∼t := by
  simp [tilde_def, Finset.map_union]

end tilde

noncomputable def conj [Top α] [Wedge α] (s : Finset α) : α := s.toList.conj₂

noncomputable def conj' [Top α] [Wedge α] (s : Finset ι) (f : ι → α) : α := s.toList.conj' f

noncomputable def uconj [Top α] [Wedge α] [Fintype ι] (f : ι → α) : α :=
  (Finset.univ : Finset ι).conj' f

noncomputable def disj [Bot α] [Vee α] (s : Finset α) : α := s.toList.disj₂

noncomputable def disj' [Bot α] [Vee α] (s : Finset ι) (f : ι → α) : α := s.toList.disj' f

noncomputable def udisj [Bot α] [Vee α] [Fintype ι] (f : ι → α) : α :=
  (Finset.univ : Finset ι).disj' f

section










end

section conjunction

variable [Top α] [Wedge α]

@[simp] lemma conj_empty : conj (∅ : Finset α) = ⊤ := by simp [conj]

@[simp] lemma conj_singleton (a : α) : conj {a} = a := by simp [conj]

@[simp] lemma conj'_empty (f : ι → α) : (∅ : Finset ι).conj' f = ⊤ := by simp [conj']

@[simp] lemma conj'_singleton (f : ι → α) {i : ι} : ({i} : Finset ι).conj' f = f i := by
  simp [conj']

@[simp] lemma uconj_empty [Fintype ι] [IsEmpty ι] (f : ι → α) : uconj f = ⊤ := by simp [uconj]

@[simp] lemma uconj_singleton [Fintype ι] [Unique ι] (f : ι → α) : uconj f = f default := by
  simp [uconj]

end conjunction

section disjunction

variable [Bot α] [Vee α]

@[simp] lemma disj_empty : (∅ : Finset α).disj = ⊥ := by simp [disj]

@[simp] lemma disj_singleton (a : α) : ({a} : Finset α).disj = a := by simp [disj]

@[simp] lemma disj'_empty (f : ι → α) : (∅ : Finset ι).disj' f = ⊥ := by simp [disj']

@[simp] lemma disj'_singleton (f : ι → α) (i : ι) : ({i} : Finset ι).disj' f = f i := by
  simp [disj']

@[simp] lemma udisj_empty [Fintype ι] [IsEmpty ι] (f : ι → α) : udisj f = ⊥ := by simp [udisj]

@[simp] lemma udisj_singleton [Fintype ι] [Unique ι] (f : ι → α) : udisj f = f default := by
  simp [udisj]

end disjunction

variable {F β : Type*}
  [LogicalConnective α] [LogicalNeutral α]
  [LogicalConnective β] [LogicalNeutral β]

@[simp] lemma map_conj_prop [FunLike F α Prop] [LogicalConnective.HomClass F α Prop]
    {f : F} {s : Finset α} : f s.conj ↔ ∀ a ∈ s, f a := by
  simp [conj]

lemma map_conj_union [DecidableEq α] [FunLike F α Prop] [LogicalConnective.HomClass F α Prop]
    (f : F) (s₁ s₂ : Finset α) : f (s₁ ∪ s₂).conj ↔ f (s₁.conj ⋏ s₂.conj) := by
  suffices (∀ (a : α), a ∈ s₁ ∨ a ∈ s₂ → f a) ↔ (∀ a ∈ s₁, f a) ∧ ∀ a ∈ s₂, f a by simpa
  grind

lemma map_conj' [FunLike F α β] [LogicalConnective.HomClass F α β]
    (Φ : F) (s : Finset ι) (f : ι → α) : Φ ((Finset.conj' s fun i ↦ f i)) = (Finset.conj' s fun i ↦ Φ (f i)):= by
  simp [conj', Function.comp_def, List.map_conj']

@[simp] lemma map_conj'_prop [FunLike F α Prop] [LogicalConnective.HomClass F α Prop]
    {f : F} {s : Finset ι} {p : ι → α} : f (s.conj' p) ↔ ∀ i ∈ s, f (p i) := by simp [conj']

lemma map_uconj [FunLike F α β] [LogicalConnective.HomClass F α β]
    (Φ : F) [Fintype ι] (f : ι → α) : Φ ((uconj fun i ↦ f i)) = (uconj fun i ↦ Φ (f i)):= by
  simp [uconj, map_conj']

@[simp] lemma map_uconj_prop [FunLike F α Prop] [LogicalConnective.HomClass F α Prop] {Φ : F}
    [Fintype ι] {f : ι → α} : Φ (uconj f) ↔ ∀ i, Φ (f i) := by simp [uconj]

@[simp] lemma map_disj_prop [FunLike F α Prop] [LogicalConnective.HomClass F α Prop]
    (f : F) (s : Finset α) : f s.disj ↔ ∃ a ∈ s, f a := by
  simp [disj]

lemma map_disj_union [DecidableEq α] [FunLike F α Prop] [LogicalConnective.HomClass F α Prop]
    (f : F) (s₁ s₂ : Finset α) : f (s₁ ∪ s₂).disj ↔ f (s₁.disj ⋎ s₂.disj) := by
  suffices (∃ a, (a ∈ s₁ ∨ a ∈ s₂) ∧ f a) ↔ (∃ a ∈ s₁, f a) ∨ ∃ a ∈ s₂, f a by simpa [map_disj_prop]
  grind

lemma map_disj' [FunLike F α β] [LogicalConnective.HomClass F α β]
    (Φ : F) (s : Finset ι) (f : ι → α) : Φ ((Finset.disj' s fun i ↦ f i)) = (Finset.disj' s fun i ↦ Φ (f i)):= by
  simp [disj', List.map_disj', Function.comp_def]

@[simp] lemma map_disj'_prop [FunLike F α Prop] [LogicalConnective.HomClass F α Prop]
    {f : F} {s : Finset ι} {p : ι → α} : f (s.disj' p) ↔ ∃ i ∈ s, f (p i) := by simp [disj']

lemma map_udisj [FunLike F α β] [LogicalConnective.HomClass F α β]
    (Φ : F) [Fintype ι] (f : ι → α) : Φ ((udisj fun i ↦ f i)) = (udisj fun i ↦ Φ (f i)):= by
  simp [udisj, map_disj']

@[simp] lemma map_udisj_prop [FunLike F α Prop] [LogicalConnective.HomClass F α Prop] {Φ : F}
    [Fintype ι] {f : ι → α} : Φ (udisj f) ↔ ∃ i, Φ (f i) := by simp [udisj]

end Finset

end
end

section
/-! unit: Foundation.Logic.Semantics (from Vendor/Foundation/Logic/Semantics.lean) -/

/-!
# Basic definitions and properties of semantics-related notions

This file defines the semantics of formulas based on Tarski's truth definitions.
Also provides 𝓜 characterization of compactness.

## Main Definitions
* `FFL.Semantics`: The realization of 𝓜 formula.
* `FFL.Compact`: The semantic compactness of Foundation.

## Notation
* `𝓜 ⊧ φ`: a proposition that states `𝓜` satisfies `φ`.
* `𝓜 ⊧* T`: a proposition that states that `𝓜` satisfies each formulae in a set `T`.

-/

section

namespace FFL

/-- `Semantics M F` denotes semantics of formulae `F for models `M` -/
class Semantics (M : Type*) (F : outParam Type*) where
  Models : M → F → Prop

variable {M : Type*} {F : Type*} [𝓢 : Semantics M F]

namespace Semantics

infix:45 " ⊧ " => Models

/-- The negation of `𝓜 ⊧ φ` -/
abbrev NotModels (𝓜 : M) (φ : F) : Prop := ¬𝓜 ⊧ φ

infix:45 " ⊭ " => NotModels

/-! ### Tarski's truth definitions -/

section

variable [LogicalConnective F] [LogicalNeutral F] (M)

/-- Tarski's truth definition for `⊤`. -/
protected class Top where
  models_verum (𝓜 : M) : 𝓜 ⊧ (⊤ : F)

/-- Tarski's truth definition for `⊥`. -/
protected class Bot where
  models_falsum (𝓜 : M) : ¬𝓜 ⊧ (⊥ : F)

/-- Tarski's truth definition for `⋏`. -/
protected class And where
  models_and {𝓜 : M} {φ ψ : F} : 𝓜 ⊧ φ ⋏ ψ ↔ 𝓜 ⊧ φ ∧ 𝓜 ⊧ ψ

/-- Tarski's truth definition for `⋎`. -/
protected class Or where
  models_or {𝓜 : M} {φ ψ : F} : 𝓜 ⊧ φ ⋎ ψ ↔ 𝓜 ⊧ φ ∨ 𝓜 ⊧ ψ

/-- Tarski's truth definition for `🡒`. -/
protected class Imp where
  models_imply {𝓜 : M} {φ ψ : F} : 𝓜 ⊧ φ 🡒 ψ ↔ (𝓜 ⊧ φ → 𝓜 ⊧ ψ)

/-- Tarski's truth definition for `∼`. -/
protected class Not where
  models_not {𝓜 : M} {φ : F} : 𝓜 ⊧ ∼φ ↔ ¬𝓜 ⊧ φ

/-- Tarski's truth definitions. -/
class Tarski extends
  Semantics.Top M,
  Semantics.Bot M,
  Semantics.And M,
  Semantics.Or M,
  Semantics.Imp M,
  Semantics.Not M
  where

attribute [simp, grind .]
  Top.models_verum
  Bot.models_falsum

attribute [simp, grind =]
  Not.models_not
  And.models_and
  Or.models_or
  Imp.models_imply

variable {M}

variable [Tarski M]

variable {𝓜 : M} {α : Type*}

@[simp] lemma models_iff {φ ψ : F} :
    𝓜 ⊧ φ 🡘 ψ ↔ (𝓜 ⊧ φ ↔ 𝓜 ⊧ ψ) := by
  simp [LogicalConnective.iff, iff_iff_implies_and_implies]

@[simp] lemma models_list_conj {l : List F} :
    𝓜 ⊧ l.conj ↔ ∀ φ ∈ l, 𝓜 ⊧ φ := by induction l <;> simp [*]

@[simp] lemma models_list_conj₂ {l : List F} :
    𝓜 ⊧ ⋀l ↔ ∀ φ ∈ l, 𝓜 ⊧ φ := by induction l using List.induction_with_singleton <;> simp [*]

@[simp] lemma models_list_conj' {l : List α} {ι : α → F} :
    𝓜 ⊧ l.conj' ι ↔ ∀ i ∈ l, 𝓜 ⊧ ι i := by simp [List.conj']

@[simp] lemma models_finset_conj {s : Finset F} :
    𝓜 ⊧ s.conj ↔ ∀ φ ∈ s, 𝓜 ⊧ φ := by simp [Finset.conj]

@[simp] lemma models_finset_conj' {s : Finset α} {ι : α → F} :
    𝓜 ⊧ s.conj' ι ↔ ∀ i ∈ s, 𝓜 ⊧ ι i := by simp [Finset.conj']

@[simp] lemma models_list_disj {l : List F} :
    𝓜 ⊧ l.disj ↔ ∃ φ ∈ l, 𝓜 ⊧ φ := by induction l <;> simp [*]

@[simp] lemma models_list_disj₂ {l : List F} :
    𝓜 ⊧ ⋁l ↔ ∃ φ ∈ l, 𝓜 ⊧ φ := by induction l using List.induction_with_singleton <;> simp [*]

@[simp] lemma models_list_disj' {l : List α} {ι : α → F} :
    𝓜 ⊧ l.disj' ι ↔ ∃ i ∈ l, 𝓜 ⊧ ι i := by simp [List.disj']

@[simp] lemma models_finset_disj {s : Finset F} :
    𝓜 ⊧ s.disj ↔ ∃ φ ∈ s, 𝓜 ⊧ φ := by simp [Finset.disj]

@[simp] lemma models_finset_disj' {s : Finset α} {ι : α → F} :
    𝓜 ⊧ s.disj' ι ↔ ∃ i ∈ s, 𝓜 ⊧ ι i := by simp [Finset.disj']

end

/-! ### A semantics and satisfiability over a set of formulas -/

/-- `𝓜 ⊧* T` denotes `𝓜 ⊧ φ` for all `φ` in `T`. -/
class ModelsSet (𝓜 : M) (T : Set F) : Prop where
  models_set : ∀ ⦃φ⦄, φ ∈ T → Models 𝓜 φ

infix:45 " ⊧* " => ModelsSet

variable (M)

def Valid (φ : F) : Prop := ∀ 𝓜 : M, 𝓜 ⊧ φ

def Satisfiable (T : Set F) : Prop := ∃ 𝓜 : M, 𝓜 ⊧* T

/-- A set of models satisfies set of formulae `T`. -/
def models (T : Set F) : Set M := {𝓜 | 𝓜 ⊧* T}

variable {M}

/-- A set of formulae satisfied by model `𝓜`. -/
def theory (𝓜 : M) : Set F := {φ | 𝓜 ⊧ φ}

class Meaningful (𝓜 : M) : Prop where
  exists_unmodels : ∃ φ, 𝓜 ⊭ φ

instance [LogicalNeutral F] [Semantics.Bot M] (𝓜 : M) : Meaningful 𝓜 := ⟨⟨⊥, by grind⟩⟩

lemma meaningful_iff {𝓜 : M} : Meaningful 𝓜 ↔ ∃ φ, 𝓜 ⊭ φ :=
  ⟨by rintro ⟨h⟩; exact h, fun h ↦ ⟨h⟩⟩

lemma not_meaningful_iff (𝓜 : M) : ¬Meaningful 𝓜 ↔ ∀ φ, 𝓜 ⊧ φ := by simp [meaningful_iff]

lemma modelsSet_iff {𝓜 : M} {T : Set F} : 𝓜 ⊧* T ↔ ∀ ⦃φ⦄, φ ∈ T → Models 𝓜 φ :=
  ⟨by rintro ⟨h⟩ φ hf; exact h hf, by intro h; exact ⟨h⟩⟩

@[simp] lemma modelsTheory_theory (𝓜 : M) : 𝓜 ⊧* theory 𝓜 := ⟨by simp [theory]⟩

@[simp] lemma theory_satisfiable (𝓜 : M) : Satisfiable M (theory 𝓜) := ⟨𝓜, by simp⟩

lemma not_satisfiable_finset [LogicalConnective F] [LogicalNeutral F] [Tarski M] [DecidableEq F]
    (t : Finset F) :
    ¬Satisfiable M (t : Set F) ↔ Valid M (t.image (∼·)).disj := by
  simp [Satisfiable, modelsSet_iff, Valid];

@[simp] lemma satisfiable_conj₂ [LogicalConnective F] [LogicalNeutral F] [Tarski M]
    (l : List F) :
    Satisfiable M {⋀l} ↔ Satisfiable M {φ | φ ∈ l} := by
  simp [Satisfiable, modelsSet_iff]

@[simp] lemma satisfiable_fconj [LogicalConnective F] [LogicalNeutral F] [Tarski M]
    (s : Finset F) :
    Satisfiable M {s.conj} ↔ Satisfiable M {φ | φ ∈ s} := by
  simp [Satisfiable, modelsSet_iff]

lemma satisfiableSet_iff_models_nonempty {T : Set F} :
    Satisfiable M T ↔ (models M T).Nonempty :=
  ⟨by rintro ⟨𝓜, h𝓜⟩; exact ⟨𝓜, h𝓜⟩, by rintro ⟨𝓜, h𝓜⟩; exact ⟨𝓜, h𝓜⟩⟩

namespace ModelsSet

lemma models {T : Set F} {φ : F} (𝓜 : M) [𝓜 ⊧* T] (hf : φ ∈ T) : 𝓜 ⊧ φ :=
  models_set hf

lemma of_subset {T U : Set F} {𝓜 : M} (h : 𝓜 ⊧* U) (ss : T ⊆ U) : 𝓜 ⊧* T :=
  ⟨fun _ hf => h.models_set (ss hf)⟩

lemma of_subset' {T U : Set F} {𝓜 : M} [𝓜 ⊧* U] (ss : T ⊆ U) : 𝓜 ⊧* T :=
  of_subset (𝓜 := 𝓜) inferInstance ss

instance empty' (𝓜 : M) : 𝓜 ⊧* (∅ : Set F) := ⟨by simp⟩

@[simp] lemma empty (𝓜 : M) : 𝓜 ⊧* (∅ : Set F) := ⟨by simp⟩

@[simp] lemma singleton_iff {φ : F} {𝓜 : M} :
    𝓜 ⊧* {φ} ↔ 𝓜 ⊧ φ := by simp [modelsSet_iff]

@[simp] lemma insert_iff {T : Set F} {φ : F} {𝓜 : M} :
    𝓜 ⊧* insert φ T ↔ 𝓜 ⊧ φ ∧ 𝓜 ⊧* T := by
  simp [modelsSet_iff]

@[simp] lemma union_iff {T U : Set F} {𝓜 : M} :
    𝓜 ⊧* T ∪ U ↔ 𝓜 ⊧* T ∧ 𝓜 ⊧* U := by
  simp only [modelsSet_iff, Set.mem_union]
  constructor
  · intro h
    exact ⟨fun _ hf => h (Or.inl hf), fun _ hf => h (Or.inr hf)⟩
  · rintro ⟨h₁, h₂⟩ φ (h | h)
    · exact h₁ h
    · exact h₂ h

@[simp] lemma image_iff {ι} {φ : ι → F} {A : Set ι} {𝓜 : M} :
    𝓜 ⊧* φ '' A ↔ ∀ i ∈ A, 𝓜 ⊧ φ i := by simp [modelsSet_iff]

@[simp] lemma range_iff {ι} {φ : ι → F} {𝓜 : M} :
    𝓜 ⊧* Set.range φ ↔ ∀ i, 𝓜 ⊧ φ i := by simp [modelsSet_iff]

@[simp] lemma setOf_iff {P : F → Prop} {𝓜 : M} :
    𝓜 ⊧* Set.ofPred P ↔ ∀ φ, P φ → 𝓜 ⊧ φ := by
  rw [modelsSet_iff]
  exact Iff.rfl

end ModelsSet

lemma valid_neg_iff [LogicalConnective F] [LogicalNeutral F] [Tarski M] (φ : F) :
    Valid M (∼φ) ↔ ¬Satisfiable M {φ} := by
  simp [Valid, Satisfiable]

lemma Satisfiable.of_subset {T U : Set F} (h : Satisfiable M U) (ss : T ⊆ U) : Satisfiable M T := by
  rcases h with ⟨𝓜, h⟩; exact ⟨𝓜, ModelsSet.of_subset h ss⟩

variable (M)

instance : Semantics (Set M) F := ⟨fun s φ ↦ ∀ ⦃𝓜⦄, 𝓜 ∈ s → 𝓜 ⊧ φ⟩

@[simp] lemma empty_models (φ : F) : (∅ : Set M) ⊧ φ := by rintro h; simp

/-! Logical consequence -/

/-- The logical conseqence. -/
def Consequence (T : Set F) (φ : F) : Prop := models M T ⊧ φ

-- note that ⊨ (\vDash) is *NOT* ⊧ (\models)
notation T:45 " ⊨[" M "] " φ:46 => Consequence M T φ

variable {M}

lemma set_models_iff {s : Set M} {φ : F} : s ⊧ φ ↔ ∀ 𝓜 ∈ s, 𝓜 ⊧ φ := iff_of_eq rfl

instance [LogicalNeutral F] [Semantics.Top M] : Semantics.Top (Set M) :=
  ⟨fun s ↦ by simp [set_models_iff]⟩

lemma set_meaningful_iff_nonempty [∀ 𝓜 : M, Meaningful 𝓜] {s : Set M} :
    Meaningful s ↔ s.Nonempty := by
  constructor;
  · rintro ⟨φ, hf⟩;
    by_contra A;
    rcases Set.not_nonempty_iff_eq_empty.mp A; simp [NotModels] at hf;
  · rintro ⟨𝓜, h𝓜⟩;
    rcases Meaningful.exists_unmodels (self := by tauto) with ⟨φ, hf⟩;
    exact ⟨φ, by simpa [NotModels, set_models_iff] using ⟨𝓜, h𝓜, hf⟩⟩

lemma meaningful_iff_satisfiableSet [∀ 𝓜 : M, Meaningful 𝓜] {T : Set F} :
    Satisfiable M T ↔ Meaningful (models M T) := by
  simp [set_meaningful_iff_nonempty, satisfiableSet_iff_models_nonempty]

lemma consequence_iff {T : Set F} {φ} : T ⊨[M] φ ↔ ∀ {𝓜 : M}, 𝓜 ⊧* T → 𝓜 ⊧ φ := iff_of_eq rfl

lemma consequence_iff' {T : Set F} {φ : F} : T ⊨[M] φ ↔ (∀ (𝓜 : M) [𝓜 ⊧* T], 𝓜 ⊧ φ) :=
  ⟨fun h _ _ => consequence_iff.mp h inferInstance, fun H 𝓜 hs => @H 𝓜 hs⟩

lemma consequence_iff_not_satisfiable [LogicalConnective F] [LogicalNeutral F] [Tarski M]
    {T : Set F} {φ : F} :
    T ⊨[M] φ ↔ ¬Satisfiable M (insert (∼φ) T) := by
  suffices (∀ {𝓜 : M}, 𝓜 ⊧* T → 𝓜 ⊧ φ) ↔ ∀ (x : M), x ⊭ φ → ¬x ⊧* T by
    simpa [consequence_iff, Satisfiable]
  constructor
  · intro h 𝓜 hf hT; have : 𝓜 ⊧ φ := h hT; contradiction
  · intro h 𝓜; contrapose; exact h 𝓜

lemma weakening {T U : Set F} {φ} (h : T ⊨[M] φ) (ss : T ⊆ U) : U ⊨[M] φ :=
  consequence_iff.mpr fun hs => consequence_iff.mp h (ModelsSet.of_subset hs ss)

lemma of_mem {T : Set F} {φ} (h : φ ∈ T) : T ⊨[M] φ := fun _ hs => hs.models_set h

end Semantics

/-! Compactness -/

/-- A cumulative sequence of sets. -/
def Cumulative (T : ℕ → Set F) : Prop := ∀ s, T s ⊆ T (s + 1)

namespace Cumulative

lemma subset_of_le {T : ℕ → Set F} (H : Cumulative T)
    {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : T s₁ ⊆ T s₂ := by
  suffices ∀ s d, T s ⊆ T (s + d) by
    simpa [Nat.add_sub_of_le h] using this s₁ (s₂ - s₁)
  intro s d
  induction d with
  | zero => simp
  | succ d ih => simpa only [Nat.add_succ, add_zero] using subset_trans ih (H (s + d))

lemma finset_mem {T : ℕ → Set F}
    (H : Cumulative T) {u : Finset F} (hu : ↑u ⊆ ⋃ s, T s) : ∃ s, ↑u ⊆ T s := by
  have := Classical.decEq
  induction u using Finset.induction
  case empty => exact ⟨0, by simp⟩
  case insert φ u _ ih =>
    have hu : insert φ ↑u ⊆ ⋃ s, T s := by simpa using hu
    have : ∃ s, ↑u ⊆ T s := ih (subset_trans (Set.subset_insert _ _) hu)
    rcases this with ⟨s, hs⟩
    have : ∃ s', φ ∈ T s' := by simpa using (Set.insert_subset_iff.mp hu).1
    rcases this with ⟨s', hs'⟩
    exact ⟨max s s', by
      simpa using Set.insert_subset
        (subset_of_le H (Nat.le_max_right s s') hs')
        (subset_trans hs (subset_of_le H <| Nat.le_max_left s s'))⟩

end Cumulative

variable (M)

/-- A `Semantics M F` is compact if, for any set of formulas, the satisfiability of the set
is equivalent to the satisfiability of every finite subset of it. -/
class Compact : Prop where
  compact {T : Set F} :
    Semantics.Satisfiable M T ↔ (∀ u : Finset F, ↑u ⊆ T → Semantics.Satisfiable M (u : Set F))

variable {M}

namespace Compact

variable [Compact M]

variable {𝓜 : M}

lemma conseq_compact [LogicalConnective F] [LogicalNeutral F] [Semantics.Tarski M]
    {T : Set F} {φ : F} :
    T ⊨[M] φ ↔ ∃ u : Finset F, ↑u ⊆ T ∧ u ⊨[M] φ := by
  classical
  suffices
    (∃ x : Finset F, ↑x ⊆ insert (∼φ) T ∧ ¬Semantics.Satisfiable M ↑x) ↔
    ∃ u : Finset F, ↑u ⊆ T ∧ ¬Semantics.Satisfiable M (insert (∼φ) ↑u) by
    simpa [Semantics.consequence_iff_not_satisfiable, compact (T := insert (∼φ) T)]
  constructor
  · intro ⟨u, ss, hu⟩
    refine ⟨Finset.erase u (∼φ), by simp [ss],?_⟩
    simp only [Finset.coe_erase, Set.insert_sdiff_singleton]
    intro h; exact hu (Semantics.Satisfiable.of_subset h (by simp))
  · intro ⟨u, ss, hu⟩
    exact ⟨insert (∼φ) u,
      by simpa using Set.insert_subset_insert ss, by simpa using hu⟩

lemma compact_cumulative {T : ℕ → Set F} (hT : Cumulative T) :
    Semantics.Satisfiable M (⋃ s, T s) ↔ ∀ s, Semantics.Satisfiable M (T s) :=
  ⟨by intro H s
      exact H.of_subset (Set.subset_iUnion T s),
   by intro H
      apply compact.mpr
      intro u hu
      rcases hT.finset_mem hu with ⟨s, hs⟩
      exact (H s).of_subset hs ⟩

end Compact

end FFL

end
end

section
/-! unit: Foundation.Vorspiel.AdjunctiveSet (from Vendor/Foundation/Vorspiel/AdjunctiveSet.lean) -/


section

class Adjoin (β : outParam Type*) (α : Type*) where
  adjoin : β → α → α
export Adjoin (adjoin)

instance (α : Type*) : Adjoin α (Set α) := ⟨insert⟩

instance (α : Type*) : Adjoin α (List α) := ⟨List.cons⟩

instance (α : Type*) : Adjoin α (Multiset α) := ⟨Multiset.cons⟩

instance (α : Type*) [DecidableEq α] : Adjoin α (Finset α) := ⟨insert⟩

class AdjunctiveSet (β : outParam Type*) (α : Type*)
    extends Membership β α, HasSubset α, EmptyCollection α, Adjoin β α where
  subset_iff {a b : α} : a ⊆ b ↔ ∀ x ∈ a, x ∈ b
  not_mem_empty (x : β) : ¬x ∈ (∅ : α)
  mem_cons_iff {x z : β} {a : α} : x ∈ adjoin z a ↔ x = z ∨ x ∈ a

attribute [simp] AdjunctiveSet.not_mem_empty AdjunctiveSet.mem_cons_iff

variable {α : Type*}

instance Set.adjunctiveSet : AdjunctiveSet α (Set α) where
  Subset := (· ⊆ ·)
  subset_iff := iff_of_eq Set.subset_def
  not_mem_empty := by simp
  mem_cons_iff := by simp [Adjoin.adjoin]

instance List.adjunctiveSet : AdjunctiveSet α (List α) where
  subset_iff := List.subset_def
  not_mem_empty := by simp
  mem_cons_iff := by simp [Adjoin.adjoin]

instance Multiset.adjunctiveSet : AdjunctiveSet α (Multiset α) where
  subset_iff := Multiset.subset_iff
  not_mem_empty := by simp
  mem_cons_iff := by simp [Adjoin.adjoin]

instance Finset.adjunctiveSet [DecidableEq α] : AdjunctiveSet α (Finset α) where
  Subset := (· ⊆ ·)
  subset_iff := Finset.subset_iff
  not_mem_empty := by simp
  mem_cons_iff := by simp [Adjoin.adjoin]

namespace AdjunctiveSet

variable {β α : Type*} [AdjunctiveSet β α]

def set : α → Set β := fun a ↦ {x | x ∈ a}

@[simp] lemma mem_set_iff {x : β} {a : α} : x ∈ (set a : Set β) ↔ x ∈ a := by simp [set]

lemma subset_iff_set_subset_set {a b : α} : a ⊆ b ↔ set a ⊆ set b := by simp [subset_iff, set]

@[simp, refl] lemma subset_refl (a : α) : a ⊆ a := subset_iff_set_subset_set.mpr (Set.Subset.refl _)

@[trans] lemma subset_trans {a b c : α} (ha : a ⊆ b) (hb : b ⊆ c) : a ⊆ c :=
  subset_iff_set_subset_set.mpr
    (Set.Subset.trans (subset_iff_set_subset_set.mp ha) (subset_iff_set_subset_set.mp hb))

lemma subset_antisymm {a b : α} (ha : a ⊆ b) (hb : b ⊆ a) : set a = set b :=
  Set.Subset.antisymm (subset_iff_set_subset_set.mp ha) (subset_iff_set_subset_set.mp hb)

@[simp] lemma empty_subset (a : α) : ∅ ⊆ a := by simp [subset_iff]

@[simp] lemma mem_cons (a : α) (x : β) : x ∈ adjoin x a := by simp [mem_cons_iff]

@[simp] lemma subset_cons (a : α) (x : β) : a ⊆ adjoin x a := by
  simp [subset_iff, mem_cons_iff]; tauto

@[simp] lemma set_empty : set (∅ : α) = ∅ := by ext; simp [set]

@[simp] lemma set_cons (z : β) (a : α) : set (adjoin z a) = insert z (set a) := by ext; simp [set]

def Finite (a : α) : Prop := (set a).Finite

@[simp] lemma empty_finite : Finite (∅ : α) := by simp [Finite]

lemma Finite.of_subset {a b : α} (ha : Finite a) (h : b ⊆ a) : Finite b :=
  Set.Finite.subset ha (subset_iff_set_subset_set.mp h)

@[simp] lemma cons_finite_iff {z : β} {a : α} : Finite (adjoin z a) ↔ Finite a :=
  ⟨fun h ↦ h.of_subset (by simp), by simp [Finite]⟩

def addList (a : α) : List β → α
  | [] => a
  | x :: xs => adjoin x (addList a xs)

def _root_.List.toAdjunctiveSet : List β → α
  | [] => ∅
  | x :: xs => adjoin x xs.toAdjunctiveSet

noncomputable def _root_.Finset.toAdjunctiveSet : Finset β → α := fun s ↦ s.toList.toAdjunctiveSet

@[simp] lemma mem_list_toAdjunctiveSet {x : β} {l : List β} :
    x ∈ (l.toAdjunctiveSet : α) ↔ x ∈ l := by
  induction l <;> simp [List.toAdjunctiveSet, *]

@[simp] lemma mem_finset_toAdjunctiveSet {x : β} {s : Finset β} :
    x ∈ (s.toAdjunctiveSet : α) ↔ x ∈ s := by simp [Finset.toAdjunctiveSet]

@[simp] lemma list_toAdjunctiveSet_finite (l : List β) : Finite (l.toAdjunctiveSet : α) := by
  simp [Finite, set]

@[simp] lemma finset_toAdjunctiveSet_finite (s : Finset β) : Finite (s.toAdjunctiveSet : α) := by
  simp [Finite, set]

end AdjunctiveSet

namespace Set

variable {α : Type*}

lemma cons_eq (a : α) (s : Set α) : adjoin a s = insert a s := rfl

@[simp] lemma adjunctiveSet_set (s : Set α) : AdjunctiveSet.set s = s := rfl

@[simp] lemma adjunctiveSet_finite_iff (s : Set α) : AdjunctiveSet.Finite s ↔ s.Finite := by
  simp [AdjunctiveSet.Finite]

end Set

end
end


