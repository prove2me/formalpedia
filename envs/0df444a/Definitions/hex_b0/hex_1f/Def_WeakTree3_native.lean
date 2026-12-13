-- Prove2me | Definitions.hex_b0.hex_1f.Def_WeakTree3_native
-- name    : WeakTree3_native
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-13T08:42:08.1898+00:00
-- url     : https://prove2.me/theorems/b01fabbf-95e3-532b-be4d-e64a9536ba01
-- title:
--   Weak tree(3) native-certificate model closure
-- statement:
--   The transitive model closure underlying the three computer-assisted opening branches of the weak tree(3) upper bound, ported from Dstty/weak-tree3 and adapted to Lean 4.33 + Std. The seven kernel expensive finite exhaustion checks are explicitly declared as axioms (checkedLong, checkedStandard, exhaustion_checked, checked, rows_checked, childChain_len, lateShells_checked) so that the surrounding finite combinatorial argument is checked by the kernel without native computation.
-- source:
--   https://arxiv.org/abs/2601.19658 ; Dstty/weak-tree3 Lean repository ; Zhiqiu Cao, Zhihu (2026-12-04)

import Std

import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions

import Definitions.hex_86.hex_86.Def_WeakTree3_branches

set_option linter.unusedSimpArgs false

set_option maxRecDepth 1000000

/-! === CertificateSemantics === -/
/-! Generic semantics of finite bad-sequence state compression. The algorithmic
invariant is independent of the concrete tree model and enumeration bounds. -/

namespace WeakTree3.CertificateSemantics

variable {α : Type}

/-- An item is blocked if some earlier item embeds into it. -/
def Blocked (le : α → α → Prop) (history : List α) (q : α) : Prop :=
  ∃ p ∈ history, le p q

/-- Compare states by the choices they prohibit, not by their representation. -/
def Equivalent (le : α → α → Prop) (s h : List α) : Prop :=
  ∀ q, Blocked le s q ↔ Blocked le h q

/-- A history stores the latest item first. Each transition sees the budget for
that item, while `eligible` may encode any extra model restriction. -/
inductive ReachableHistory (le : α → α → Prop) (eligible : Nat → α → Prop)
    (start : Nat) : Nat → List α → Prop where
  | nil : ReachableHistory le eligible start start []
  | step {B h q} : ReachableHistory le eligible start B h →
      eligible B q → ¬ Blocked le h q →
      ReachableHistory le eligible start (B + 1) (q :: h)

/-- Maintain the forbidden upward set by insertion and deletion. -/
def compress (le : α → α → Prop) [DecidableRel le] (s : List α) (q : α) : List α :=
  q :: s.filter (fun p => !(decide (le q p)))

theorem priv_CertificateSemantics_blocked_cons (le : α → α → Prop) (s : List α) (q r : α) :
    Blocked le (q :: s) r ↔ le q r ∨ Blocked le s r := by
  simp only [Blocked, List.mem_cons]
  constructor
  · rintro ⟨p, (rfl | hp), hpr⟩
    · exact Or.inl hpr
    · exact Or.inr ⟨p, hp, hpr⟩
  · rintro (hqr | ⟨p, hp, hpr⟩)
    · exact ⟨q, Or.inl rfl, hqr⟩
    · exact ⟨p, Or.inr hp, hpr⟩

theorem compress_equivalent (le : α → α → Prop) [DecidableRel le]
    (trans : ∀ {p q r}, le p q → le q r → le p r) (s : List α) (q : α) :
    Equivalent le (compress le s q) (q :: s) := by
  intro r
  unfold compress
  rw [priv_CertificateSemantics_blocked_cons, priv_CertificateSemantics_blocked_cons]
  constructor
  · rintro (hqr | ⟨p, hp, hpr⟩)
    · exact Or.inl hqr
    · exact Or.inr ⟨p, (List.mem_filter.mp hp).1, hpr⟩
  · rintro (hqr | ⟨p, hp, hpr⟩)
    · exact Or.inl hqr
    · by_cases hqp : le q p
      · exact Or.inl (trans hqp hpr)
      · exact Or.inr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hqp]⟩, hpr⟩

/-- Canonicalizing (e.g. sorting) a state need only preserve membership. -/
inductive ReachableState (le : α → α → Prop) [DecidableRel le]
    (canon : List α → List α) (eligible : Nat → α → Prop) (start : Nat) :
    Nat → List α → Prop where
  | nil : ReachableState le canon eligible start start []
  | step {B s q} : ReachableState le canon eligible start B s →
      eligible B q → ¬ Blocked le s q →
      ReachableState le canon eligible start (B + 1) (canon (compress le s q))

section Correctness
variable (le : α → α → Prop) [DecidableRel le]
variable (canon : List α → List α) (eligible : Nat → α → Prop) (start : Nat)
variable (trans : ∀ {p q r}, le p q → le q r → le p r)
variable (canon_mem : ∀ (xs : List α) (p : α), p ∈ canon xs ↔ p ∈ xs)

include trans canon_mem

theorem priv_CertificateSemantics_canonical_equivalent (s h : List α) (q : α)
    (hs : Equivalent le s h) : Equivalent le (canon (compress le s q)) (q :: h) := by
  intro r
  calc
    Blocked le (canon (compress le s q)) r ↔ Blocked le (compress le s q) r := by
      simp only [Blocked, canon_mem]
    _ ↔ Blocked le (q :: s) r := compress_equivalent le @trans s q r
    _ ↔ Blocked le (q :: h) r := by rw [priv_CertificateSemantics_blocked_cons, priv_CertificateSemantics_blocked_cons, hs r]

/-- Every compressed state represents an actual legal history. -/
theorem state_sound {B : Nat} {s : List α}
    (hs : ReachableState le canon eligible start B s) :
    ∃ h, ReachableHistory le eligible start B h ∧ Equivalent le s h := by
  induction hs with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | @step B s q hs hq fresh ih =>
    obtain ⟨h, hh, eq⟩ := ih
    exact ⟨q :: h, .step hh hq (fun blocked => fresh ((eq q).mpr blocked)),
      priv_CertificateSemantics_canonical_equivalent le canon @trans canon_mem s h q eq⟩

/-- Every actual legal history has a corresponding compressed state. -/
theorem state_complete {B : Nat} {h : List α}
    (hh : ReachableHistory le eligible start B h) :
    ∃ s, ReachableState le canon eligible start B s ∧ Equivalent le s h := by
  induction hh with
  | nil => exact ⟨[], .nil, fun _ => Iff.rfl⟩
  | @step B h q hh hq fresh ih =>
    obtain ⟨s, hs, eq⟩ := ih
    exact ⟨canon (compress le s q), .step hs hq (fun blocked => fresh ((eq q).mp blocked)),
      priv_CertificateSemantics_canonical_equivalent le canon @trans canon_mem s h q eq⟩

end Correctness

section Enumeration
variable (le : α → α → Prop) [DecidableRel le]
variable (canon : List α → List α) (options : Nat → List α) (start : Nat)

/-- Reference list implementation. Multiplicity does not matter for existence. -/
def nextLayer (B : Nat) (states : List (List α)) : List (List α) :=
  states.flatMap fun s =>
    (options B).filterMap fun q =>
      if s.any (fun p => decide (le p q)) then none
      else some (canon (compress le s q))

def layer : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => nextLayer le canon options (start + n) (layer n)

theorem priv_CertificateSemantics_not_any_iff (s : List α) (q : α) :
    s.any (fun p => decide (le p q)) = false ↔ ¬ Blocked le s q := by
  simp [Bool.eq_false_iff, List.any_eq_true, Blocked]

theorem mem_nextLayer {B : Nat} {ss : List (List α)} {r : List α} :
    r ∈ nextLayer le canon options B ss ↔ ∃ s ∈ ss, ∃ q ∈ options B,
      ¬ Blocked le s q ∧ canon (compress le s q) = r := by
  simp only [nextLayer, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, q, hq, he⟩
    cases h : s.any (fun p => decide (le p q)) with
    | false => exact ⟨s, hs, q, hq, (priv_CertificateSemantics_not_any_iff le s q).mp h, by simpa [h] using he⟩
    | true => simp [h] at he
  · rintro ⟨s, hs, q, hq, hb, rfl⟩
    exact ⟨s, hs, q, hq, by simp [(priv_CertificateSemantics_not_any_iff le s q).mpr hb]⟩

theorem priv_CertificateSemantics_budget_ge {B : Nat} {s : List α}
    (hs : ReachableState le canon (fun b q => q ∈ options b) start B s) : start ≤ B := by
  induction hs with
  | nil => exact Nat.le_refl _
  | step _ _ _ ih => omega

/-- The reference enumeration is exactly the set of reachable compressed
states, independent of sorting and deduplication policy. -/
theorem mem_layer_iff (n : Nat) (s : List α) :
    s ∈ layer le canon options start n ↔
      ReachableState le canon (fun b q => q ∈ options b) start (start + n) s := by
  induction n generalizing s with
  | zero =>
    simp only [layer, List.mem_singleton, Nat.add_zero]
    constructor
    · rintro rfl
      exact .nil
    · intro hs
      cases hs with
      | nil => rfl
      | step hp _ _ => have := priv_CertificateSemantics_budget_ge le canon options _ hp; omega
  | succ n ih =>
    constructor
    · intro hm
      obtain ⟨r, hr, q, hq, hb, rfl⟩ := (mem_nextLayer le canon options).mp hm
      exact .step ((ih r).mp hr) hq hb
    · intro hs
      cases hs with
      | step hr hq hb =>
        exact (mem_nextLayer le canon options).mpr ⟨_, (ih _).mpr hr, _, hq, hb, rfl⟩

end Enumeration

section HashEnumeration
variable [BEq α] [Hashable α] [LawfulBEq α]
variable (le : α → α → Prop) [DecidableRel le]
variable (canon : List α → List α) (options : Nat → List α) (start : Nat)

/-- Deduplicate each transition layer. The list traversal order is entirely
irrelevant to the choice of the next layer. -/
def hashNext (B : Nat) (states : Std.HashSet (List α)) : Std.HashSet (List α) :=
  states.toList.foldl (fun acc s =>
    (options B).foldl (fun ns q =>
      if s.any (fun p => decide (le p q)) then ns
      else ns.insert (canon (compress le s q))) acc) ∅

def hashLayer : Nat → Std.HashSet (List α)
  | 0 => (∅ : Std.HashSet (List α)).insert []
  | n + 1 => hashNext le canon options (start + n) (hashLayer n)

theorem priv_CertificateSemantics_mem_optionFold (s : List α) (opts : List α)
    (acc : Std.HashSet (List α)) (r : List α) :
    r ∈ opts.foldl (fun ns q => if s.any (fun p => decide (le p q)) then ns
      else ns.insert (canon (compress le s q))) acc ↔
    r ∈ acc ∨ ∃ q ∈ opts, ¬ Blocked le s q ∧ canon (compress le s q) = r := by
  induction opts generalizing acc with
  | nil => simp
  | cons q opts ih =>
    rw [List.foldl_cons, ih]
    cases h : s.any (fun p => decide (le p q)) with
    | false =>
      have hb := (priv_CertificateSemantics_not_any_iff le s q).mp h
      simp only [h, Bool.false_eq_true, ↓reduceIte, Std.HashSet.mem_insert, beq_iff_eq,
        List.mem_cons]
      constructor
      · rintro ((hr | hr) | ⟨x, hx, hf, he⟩)
        · exact Or.inr ⟨q, Or.inl rfl, hb, hr⟩
        · exact Or.inl hr
        · exact Or.inr ⟨x, Or.inr hx, hf, he⟩
      · rintro (hr | ⟨x, (rfl | hx), hf, he⟩)
        · exact Or.inl (Or.inr hr)
        · exact Or.inl (Or.inl he)
        · exact Or.inr ⟨x, hx, hf, he⟩
    | true =>
      have hb : Blocked le s q := by simpa [List.any_eq_true, Blocked] using h
      simp only [h, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (hr | ⟨x, hx, hf, he⟩)
        · exact Or.inl hr
        · exact Or.inr ⟨x, Or.inr hx, hf, he⟩
      · rintro (hr | ⟨x, (rfl | hx), hf, he⟩)
        · exact Or.inl hr
        · exact False.elim (hf hb)
        · exact Or.inr ⟨x, hx, hf, he⟩

theorem priv_CertificateSemantics_mem_stateFold (opts : List α) (states : List (List α))
    (acc : Std.HashSet (List α)) (r : List α) :
    r ∈ states.foldl (fun ns s => opts.foldl (fun xs q =>
      if s.any (fun p => decide (le p q)) then xs
      else xs.insert (canon (compress le s q))) ns) acc ↔
    r ∈ acc ∨ ∃ s ∈ states, ∃ q ∈ opts, ¬ Blocked le s q ∧
      canon (compress le s q) = r := by
  induction states generalizing acc with
  | nil => simp
  | cons s states ih =>
    rw [List.foldl_cons, ih, priv_CertificateSemantics_mem_optionFold]
    simp only [List.mem_cons]
    constructor
    · rintro ((hr | hq) | ⟨t, ht, h⟩)
      · exact Or.inl hr
      · exact Or.inr ⟨s, Or.inl rfl, hq⟩
      · exact Or.inr ⟨t, Or.inr ht, h⟩
    · rintro (hr | ⟨t, (rfl | ht), h⟩)
      · exact Or.inl (Or.inl hr)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨t, ht, h⟩

theorem mem_hashNext {B : Nat} {ss : Std.HashSet (List α)} {r : List α} :
    r ∈ hashNext le canon options B ss ↔ ∃ s ∈ ss, ∃ q ∈ options B,
      ¬ Blocked le s q ∧ canon (compress le s q) = r := by
  rw [hashNext, priv_CertificateSemantics_mem_stateFold]
  simp only [Std.HashSet.mem_toList, Std.HashSet.not_mem_empty, false_or]

theorem mem_hashLayer_iff (n : Nat) (s : List α) :
    s ∈ hashLayer le canon options start n ↔ s ∈ layer le canon options start n := by
  induction n generalizing s with
  | zero => simp [hashLayer, layer, Std.HashSet.mem_insert]
  | succ n ih =>
    rw [hashLayer, layer, mem_hashNext, mem_nextLayer]
    simp only [ih]

theorem history_blocked_in_hashLayer
    (trans : ∀ {p q r}, le p q → le q r → le p r)
    (canon_mem : ∀ (xs : List α) (p : α), p ∈ canon xs ↔ p ∈ xs)
    {n : Nat} {h : List α}
    (hh : ReachableHistory le (fun b q => q ∈ options b) start (start + n) h) :
    ∃ s ∈ hashLayer le canon options start n, Equivalent le s h := by
  obtain ⟨s, hs, he⟩ := state_complete le canon (fun b q => q ∈ options b)
    start @trans canon_mem hh
  exact ⟨s, (mem_hashLayer_iff le canon options start n s).mpr
    ((mem_layer_iff le canon options start n s).mpr hs), he⟩

/-- Exhaustion of a computed layer excludes every history of that budget. -/
theorem no_history_of_hashLayer_empty
    (trans : ∀ {p q r}, le p q → le q r → le p r)
    (canon_mem : ∀ (xs : List α) (p : α), p ∈ canon xs ↔ p ∈ xs)
    {n : Nat} (empty : (hashLayer le canon options start n).isEmpty = true)
    {h : List α} : ¬ ReachableHistory le (fun b q => q ∈ options b) start (start + n) h := by
  intro hh
  obtain ⟨s, hs, _⟩ := history_blocked_in_hashLayer le canon options start @trans canon_mem hh
  exact (Std.HashSet.not_mem_of_isEmpty empty) hs

theorem hashLayer_all_members (P : Nat → α → Prop)
    (mono : ∀ {x y a}, x ≤ y → P x a → P y a)
    (opts_ok : ∀ {B q}, q ∈ options B → P B q)
    (canon_mem : ∀ (xs : List α) (p : α), p ∈ canon xs ↔ p ∈ xs)
    (n : Nat) {s : List α} (hs : s ∈ hashLayer le canon options start n)
    {p : α} (hp : p ∈ s) : P (start+n) p := by
  induction n generalizing s with
  | zero =>
    have hz : ([] : List α) = s := by simpa [hashLayer, Std.HashSet.mem_insert] using hs
    rw [← hz] at hp
    exact False.elim (List.not_mem_nil hp)
  | succ n ih =>
    have hh : s ∈ hashNext le canon options (start+n) (hashLayer le canon options start n) := hs
    obtain ⟨r, hr, q, hq, _, h⟩ := (mem_hashNext le canon options).mp hh
    rw [← h, canon_mem] at hp
    rcases List.mem_cons.mp hp with rfl | hq'
    · exact mono (by omega) (opts_ok hq)
    · exact mono (by omega) (ih hr (List.mem_filter.mp hq').1)

end HashEnumeration

/-- A relation on a larger universe can be used by the finite model whenever
model embeddings imply the forbidden embeddings of the original history. -/
theorem map_history {β : Type} (rel : α → α → Prop) (rel' : β → β → Prop)
    (ok : Nat → α → Prop) (ok' : Nat → β → Prop) (f : α → β)
    (sound : ∀ a b, rel' (f a) (f b) → rel a b)
    (eligible : ∀ B q, ok B q → ok' B (f q))
    {start B : Nat} {h : List α} (hh : ReachableHistory rel ok start B h) :
    ReachableHistory rel' ok' start B (h.map f) := by
  induction hh with
  | nil => exact .nil
  | step h q fresh ih =>
    refine .step ih (eligible _ _ q) ?_
    rintro ⟨p, hp, hpq⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact fresh ⟨a, ha, sound _ _ hpq⟩

end WeakTree3.CertificateSemantics

/-! === TreeSemantics === -/
namespace WeakTree3

abbrev src_TreeSemantics_Z (n : Nat) : Address := List.replicate n 0

theorem src_TreeSemantics_ancestor_refl (a : Address) : Ancestor a a := List.prefix_refl a
theorem src_TreeSemantics_ancestor_nil (a : Address) : Ancestor [] a := List.nil_prefix

theorem src_TreeSemantics_ancestor_trans {a b c : Address} (h : Ancestor a b) (k : Ancestor b c) : Ancestor a c :=
  List.IsPrefix.trans h k

theorem src_TreeSemantics_ancestor_length {a b : Address} (h : Ancestor a b) : a.length ≤ b.length :=
  List.IsPrefix.length_le h

theorem src_TreeSemantics_ancestor_eq_of_length {a b : Address} (h : Ancestor a b) (e : a.length = b.length) : a = b := by
  obtain ⟨c, hc⟩ := h
  have hlen := congrArg List.length hc
  simp only [List.length_append] at hlen
  have hnil : c.length = 0 := by omega
  simpa [List.length_eq_zero_iff.mp hnil] using hc

theorem src_TreeSemantics_ancestor_of_prefix_length {a b c : Address} (h : Ancestor a c) (k : Ancestor b c)
    (hle : a.length ≤ b.length) : Ancestor a b := List.prefix_of_prefix_length_le h k hle

theorem src_TreeSemantics_meet_of_ancestor {a b : Address} (h : Ancestor a b) : Meet a a b :=
  ⟨src_TreeSemantics_ancestor_refl a, h, fun _ k _ => k⟩

theorem src_TreeSemantics_meet_unique {a b u v : Address} (h : Meet a u v) (k : Meet b u v) : a = b :=
  src_TreeSemantics_ancestor_eq_of_length (h.2.2 _ k.1 k.2.1 |> fun x => k.2.2 _ h.1 h.2.1) (by
    have h₁ := src_TreeSemantics_ancestor_length (h.2.2 _ k.1 k.2.1)
    have h₂ := src_TreeSemantics_ancestor_length (k.2.2 _ h.1 h.2.1)
    omega)

theorem src_TreeSemantics_meet_comm {a u v : Address} (h : Meet a u v) : Meet a v u :=
  ⟨h.2.1, h.1, fun x hv hu => h.2.2 x hu hv⟩

theorem src_TreeSemantics_ancestor_Z_iff {a : Address} {n : Nat} : Ancestor a (src_TreeSemantics_Z n) ↔ ∃ k, k ≤ n ∧ a = src_TreeSemantics_Z k := by
  constructor
  · intro h
    exact List.sublist_replicate_iff.mp (List.IsPrefix.sublist h)
  · rintro ⟨k, h, rfl⟩
    exact ⟨src_TreeSemantics_Z (n-k), by simp; omega⟩

theorem src_TreeSemantics_Z_ancestor_Z_iff {m n : Nat} : Ancestor (src_TreeSemantics_Z m) (src_TreeSemantics_Z n) ↔ m ≤ n := by
  constructor
  · intro h; simpa using src_TreeSemantics_ancestor_length h
  · intro h; exact src_TreeSemantics_ancestor_Z_iff.mpr ⟨m,h,rfl⟩

theorem src_TreeSemantics_embed_preserves_ancestor {s t : RootedTree} {f : Node s → Node t}
    (hf : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val)
    {u v : Node s} (h : Ancestor u.val v.val) : Ancestor (f u).val (f v).val :=
  (hf u u v (src_TreeSemantics_meet_of_ancestor h)).2.1

theorem src_TreeSemantics_embed_reflects_ancestor {s t : RootedTree} {f : Node s → Node t}
    (hi : ∀ u v, f u = f v → u = v)
    (hf : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val)
    {u v w : Node s} (h : Meet w.val u.val v.val)
    (h' : Ancestor (f u).val (f v).val) : Ancestor u.val v.val := by
  have he : (f w).val = (f u).val := src_TreeSemantics_meet_unique (hf w u v h) (src_TreeSemantics_meet_of_ancestor h')
  have hw := hi w u (Subtype.ext he)
  simpa [hw] using h.2.1

/-- An embedding cannot shorten a segment between comparable vertices. -/
theorem src_TreeSemantics_embed_depth_segment {s t : RootedTree} {f : Node s → Node t}
    (hi : ∀ u v, f u = f v → u = v)
    (hf : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val)
    (u v : Node s) (h : Ancestor u.val v.val) :
    (f u).val.length + v.val.length ≤ (f v).val.length + u.val.length := by
  obtain ⟨l, hl⟩ := h
  induction l generalizing u with
  | nil =>
    have : u = v := Subtype.ext (by simpa using hl)
    simp [this]
  | cons i l ih =>
    let w : Node s := ⟨u.val ++ [i], s.prefixClosed _ _ v.property
      ⟨l, by simpa [List.append_assoc] using hl⟩⟩
    have hwu : w.val ++ l = v.val := by simpa [w, List.append_assoc] using hl
    have hk := ih w hwu
    have ha : Ancestor u.val w.val := ⟨[i], rfl⟩
    have hlen : w.val.length = u.val.length + 1 := by simp [w]
    have hm := src_TreeSemantics_embed_preserves_ancestor hf ha
    have hd := src_TreeSemantics_ancestor_length hm
    have hs : (f u).val.length ≠ (f w).val.length := by
      intro e
      have he := hi u w (Subtype.ext (src_TreeSemantics_ancestor_eq_of_length hm e))
      rw [← he] at hlen
      omega
    omega

def src_TreeSemantics_line (n : Nat) : List Address := (List.range (n+1)).map src_TreeSemantics_Z

@[simp] theorem src_TreeSemantics_mem_line {x : Address} {n : Nat} : x ∈ src_TreeSemantics_line n ↔ ∃ k, k ≤ n ∧ x = src_TreeSemantics_Z k := by
  simp only [src_TreeSemantics_line, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨k,h,e⟩ <;> exact ⟨k, by omega, e.symm⟩

theorem priv_TreeSemantics_Z_inj {a b : Nat} (h : src_TreeSemantics_Z a = src_TreeSemantics_Z b) : a = b := by
  simpa using congrArg List.length h

theorem priv_TreeSemantics_nodup_map_of_injective {α β : Type} (f : α → β)
    (hf : ∀ {x y}, f x = f y → x = y) (l : List α) (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons, List.map_cons, List.mem_map] at *
    refine ⟨?_, ih hl.2⟩
    rintro ⟨x,hx,e⟩
    exact hl.1 (hf e ▸ hx)

theorem src_TreeSemantics_line_nodup (n : Nat) : (src_TreeSemantics_line n).Nodup :=
  priv_TreeSemantics_nodup_map_of_injective src_TreeSemantics_Z priv_TreeSemantics_Z_inj _ List.nodup_range

@[simp] theorem src_TreeSemantics_line_length (n : Nat) : (src_TreeSemantics_line n).length = n+1 := by simp [src_TreeSemantics_line]

def src_TreeSemantics_chainTree (n : Nat) : RootedTree where
  vertices := src_TreeSemantics_line n
  nodup := src_TreeSemantics_line_nodup n
  root := src_TreeSemantics_mem_line.mpr ⟨0, Nat.zero_le _, rfl⟩
  prefixClosed := by
    intro a b hb h
    obtain ⟨k,hk,rfl⟩ := src_TreeSemantics_mem_line.mp hb
    obtain ⟨j,hj,rfl⟩ := src_TreeSemantics_ancestor_Z_iff.mp h
    exact src_TreeSemantics_mem_line.mpr ⟨j,Nat.le_trans hj hk,rfl⟩

@[simp] theorem src_TreeSemantics_chainTree_size (n : Nat) : (src_TreeSemantics_chainTree n).vertices.length = n+1 := src_TreeSemantics_line_length n

theorem src_TreeSemantics_embeds_of_vertex_subset {s t : RootedTree} (h : s.vertices ⊆ t.vertices) : Embeds s t := by
  refine ⟨fun x => ⟨x.val,h x.property⟩, ?_, ?_⟩
  · intro u v e; exact Subtype.ext (congrArg (fun x : Node t => x.val) e)
  · intro u v w hm; exact hm

theorem src_TreeSemantics_chainTree_embeds_iff {n m : Nat} : Embeds (src_TreeSemantics_chainTree n) (src_TreeSemantics_chainTree m) ↔ n ≤ m := by
  constructor
  · rintro ⟨f,hi,hf⟩
    let r : Node (src_TreeSemantics_chainTree n) := ⟨[],(src_TreeSemantics_chainTree n).root⟩
    let z : Node (src_TreeSemantics_chainTree n) := ⟨src_TreeSemantics_Z n, src_TreeSemantics_mem_line.mpr ⟨n, Nat.le_refl _, rfl⟩⟩
    have h := src_TreeSemantics_embed_depth_segment hi hf r z (src_TreeSemantics_ancestor_nil _)
    obtain ⟨k,hk,he⟩ := src_TreeSemantics_mem_line.mp (f z).property
    simp only [r,z,List.length_nil,List.length_replicate] at h
    rw [he,List.length_replicate] at h
    omega
  · intro h
    apply src_TreeSemantics_embeds_of_vertex_subset
    intro x hx
    obtain ⟨k,hk,rfl⟩ := src_TreeSemantics_mem_line.mp hx
    exact src_TreeSemantics_mem_line.mpr ⟨k,Nat.le_trans hk h,rfl⟩

theorem src_TreeSemantics_ancestor_append_cancel {p a b : Address} : Ancestor (p ++ a) (p ++ b) ↔ Ancestor a b :=
  List.prefix_append_right_inj p

theorem src_TreeSemantics_meet_diverge {p l r : Address} {i j : Nat} (h : i ≠ j) :
    Meet p (p ++ i :: l) (p ++ j :: r) := by
  refine ⟨⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
  intro x hl hr
  rcases List.prefix_or_prefix_of_prefix hl (List.prefix_append p (i::l)) with hp | hp
  · exact hp
  · obtain ⟨z, rfl⟩ := hp
    have hl' := src_TreeSemantics_ancestor_append_cancel.mp hl
    have hr' := src_TreeSemantics_ancestor_append_cancel.mp hr
    cases z with
    | nil => simp [src_TreeSemantics_ancestor_refl]
    | cons k z =>
      change k :: z <+: i :: l at hl'
      change k :: z <+: j :: r at hr'
      have e : i = j := (List.cons_prefix_cons.mp hl').1.symm.trans (List.cons_prefix_cons.mp hr').1
      exact (h e).elim

def src_TreeSemantics_armAddr (t i k : Nat) : Address := src_TreeSemantics_Z t ++ (i+1) :: src_TreeSemantics_Z k

def src_TreeSemantics_armLine (t i n : Nat) : List Address := (List.range (n+1)).map (src_TreeSemantics_armAddr t i)

@[simp] theorem src_TreeSemantics_mem_armLine {x : Address} {t i n : Nat} :
    x ∈ src_TreeSemantics_armLine t i n ↔ ∃ k, k ≤ n ∧ x = src_TreeSemantics_armAddr t i k := by
  simp only [src_TreeSemantics_armLine, List.mem_map, List.mem_range]
  constructor <;> rintro ⟨k,h,e⟩ <;> exact ⟨k, by omega, e.symm⟩

@[simp] theorem src_TreeSemantics_armAddr_length (t i k : Nat) : (src_TreeSemantics_armAddr t i k).length = t+1+k := by simp [src_TreeSemantics_armAddr]; omega

@[simp] theorem src_TreeSemantics_armLine_length (t i n : Nat) : (src_TreeSemantics_armLine t i n).length = n+1 := by simp [src_TreeSemantics_armLine]

theorem src_TreeSemantics_armLine_nodup (t i n : Nat) : (src_TreeSemantics_armLine t i n).Nodup := by
  apply priv_TreeSemantics_nodup_map_of_injective _ _ _ List.nodup_range
  intro a b h
  have e := congrArg List.length h
  simp only [src_TreeSemantics_armAddr_length] at e
  omega

theorem src_TreeSemantics_armAddr_meet {t i j a b : Nat} (h : i ≠ j) :
    Meet (src_TreeSemantics_Z t) (src_TreeSemantics_armAddr t i a) (src_TreeSemantics_armAddr t j b) := src_TreeSemantics_meet_diverge (by omega)

theorem src_TreeSemantics_Z_ancestor_arm {u t i a : Nat} (h : u ≤ t) : Ancestor (src_TreeSemantics_Z u) (src_TreeSemantics_armAddr t i a) :=
  src_TreeSemantics_ancestor_trans (src_TreeSemantics_Z_ancestor_Z_iff.mpr h) ⟨_,rfl⟩

theorem src_TreeSemantics_arm_ancestor_same {t i a b : Nat} (h : a ≤ b) :
    Ancestor (src_TreeSemantics_armAddr t i a) (src_TreeSemantics_armAddr t i b) := by
  apply src_TreeSemantics_ancestor_append_cancel.mpr
  exact List.cons_prefix_cons.mpr ⟨rfl, src_TreeSemantics_Z_ancestor_Z_iff.mpr h⟩

theorem src_TreeSemantics_ancestor_arm_split {x : Address} {t i a : Nat} (h : Ancestor x (src_TreeSemantics_armAddr t i a)) :
    (∃ k, k ≤ t ∧ x = src_TreeSemantics_Z k) ∨ (∃ k, k ≤ a ∧ x = src_TreeSemantics_armAddr t i k) := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append (src_TreeSemantics_Z t) ((i+1)::src_TreeSemantics_Z a)) with hp | hp
  · exact Or.inl (src_TreeSemantics_ancestor_Z_iff.mp hp)
  · obtain ⟨z, rfl⟩ := hp
    cases z with
    | nil => exact Or.inl ⟨t, Nat.le_refl _, by simp⟩
    | cons j z =>
      have hp := src_TreeSemantics_ancestor_append_cancel.mp h
      obtain ⟨rfl,hz⟩ := List.cons_prefix_cons.mp hp
      obtain ⟨k,hk,rfl⟩ := src_TreeSemantics_ancestor_Z_iff.mp hz
      exact Or.inr ⟨k,hk,rfl⟩

theorem priv_TreeSemantics_no_arm_eq_Z {t i a k : Nat} (h : src_TreeSemantics_armAddr t i a = src_TreeSemantics_Z k) : False := by
  have hm : i+1 ∈ src_TreeSemantics_armAddr t i a := by simp [src_TreeSemantics_armAddr]
  rw [h] at hm
  simp at hm

theorem priv_TreeSemantics_no_arm_eq_other {t i j a b : Nat} (hij : i ≠ j)
    (h : src_TreeSemantics_armAddr t i a = src_TreeSemantics_armAddr t j b) : False := by
  have hm := src_TreeSemantics_armAddr_meet (t:=t) (a:=a) (b:=b) hij
  rw [h] at hm
  exact priv_TreeSemantics_no_arm_eq_Z (src_TreeSemantics_meet_unique (src_TreeSemantics_meet_of_ancestor (src_TreeSemantics_ancestor_refl _)) hm)

theorem priv_TreeSemantics_nodup_append_of_disjoint {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ x, x ∈ l → x ∈ r → False) : (l ++ r).Nodup := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    simp only [List.cons_append, List.nodup_cons] at hl ⊢
    refine ⟨?_,ih hl.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro hm
    exact (List.mem_append.mp hm).elim hl.1 (hd a List.mem_cons_self)

def src_TreeSemantics_forkTree (t a b : Nat) : RootedTree where
  vertices := src_TreeSemantics_line t ++ src_TreeSemantics_armLine t 0 a ++ src_TreeSemantics_armLine t 1 b
  nodup := by
    refine priv_TreeSemantics_nodup_append_of_disjoint (priv_TreeSemantics_nodup_append_of_disjoint (src_TreeSemantics_line_nodup _) (src_TreeSemantics_armLine_nodup _ _ _) ?_) (src_TreeSemantics_armLine_nodup _ _ _) ?_
    · intro x hx hy
      obtain ⟨k,_,rfl⟩ := src_TreeSemantics_mem_line.mp hx
      obtain ⟨j,_,e⟩ := src_TreeSemantics_mem_armLine.mp hy
      exact priv_TreeSemantics_no_arm_eq_Z e.symm
    · intro x hx hy
      obtain ⟨j,_,e⟩ := src_TreeSemantics_mem_armLine.mp hy
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k,_,rfl⟩ := src_TreeSemantics_mem_line.mp hx
        exact priv_TreeSemantics_no_arm_eq_Z e.symm
      · obtain ⟨k,_,e'⟩ := src_TreeSemantics_mem_armLine.mp hx
        exact priv_TreeSemantics_no_arm_eq_other (by decide : 0 ≠ 1) (e'.symm.trans e)
  root := by
    simp only [List.mem_append]
    exact Or.inl (Or.inl (src_TreeSemantics_mem_line.mpr ⟨0, Nat.zero_le _, rfl⟩))
  prefixClosed := by
    intro x y hy h
    simp only [List.mem_append] at hy ⊢
    rcases hy with (hy | hy) | hy
    · obtain ⟨k,hk,rfl⟩ := src_TreeSemantics_mem_line.mp hy
      obtain ⟨j,hj,rfl⟩ := src_TreeSemantics_ancestor_Z_iff.mp h
      exact Or.inl (Or.inl (src_TreeSemantics_mem_line.mpr ⟨j, Nat.le_trans hj hk,rfl⟩))
    · obtain ⟨k,hk,rfl⟩ := src_TreeSemantics_mem_armLine.mp hy
      rcases src_TreeSemantics_ancestor_arm_split h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · exact Or.inl (Or.inl (src_TreeSemantics_mem_line.mpr ⟨j,hj,rfl⟩))
      · exact Or.inl (Or.inr (src_TreeSemantics_mem_armLine.mpr ⟨j,Nat.le_trans hj hk,rfl⟩))
    · obtain ⟨k,hk,rfl⟩ := src_TreeSemantics_mem_armLine.mp hy
      rcases src_TreeSemantics_ancestor_arm_split h with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
      · exact Or.inl (Or.inl (src_TreeSemantics_mem_line.mpr ⟨j,hj,rfl⟩))
      · exact Or.inr (src_TreeSemantics_mem_armLine.mpr ⟨j,Nat.le_trans hj hk,rfl⟩)

@[simp] theorem src_TreeSemantics_forkTree_size (t a b : Nat) : (src_TreeSemantics_forkTree t a b).vertices.length = t+a+b+3 := by
  simp [src_TreeSemantics_forkTree]; omega

theorem src_TreeSemantics_mem_forkTree {t a b : Nat} {x : Address} : x ∈ (src_TreeSemantics_forkTree t a b).vertices ↔
    (∃ k, k ≤ t ∧ x = src_TreeSemantics_Z k) ∨ (∃ k, k ≤ a ∧ x = src_TreeSemantics_armAddr t 0 k) ∨
    (∃ k, k ≤ b ∧ x = src_TreeSemantics_armAddr t 1 k) := by
  simp only [src_TreeSemantics_forkTree, List.mem_append, src_TreeSemantics_mem_line, src_TreeSemantics_mem_armLine, or_assoc]

def src_TreeSemantics_StrictMeet (w u v : Address) : Prop := Meet w u v ∧ w ≠ u ∧ w ≠ v

theorem src_TreeSemantics_strictMeet_not_ancestor {w u v : Address} (h : src_TreeSemantics_StrictMeet w u v) :
    ¬ Ancestor u v := fun ha => h.2.1 (src_TreeSemantics_meet_unique h.1 (src_TreeSemantics_meet_of_ancestor ha))

theorem src_TreeSemantics_strictMeet_comm {w u v : Address} (h : src_TreeSemantics_StrictMeet w u v) : src_TreeSemantics_StrictMeet w v u :=
  ⟨src_TreeSemantics_meet_comm h.1, h.2.2, h.2.1⟩

theorem src_TreeSemantics_embed_preserves_strictMeet {s t : RootedTree} {f : Node s → Node t}
    (hi : ∀ u v, f u = f v → u = v)
    (hf : ∀ w u v, Meet w.val u.val v.val → Meet (f w).val (f u).val (f v).val)
    {w u v : Node s} (h : src_TreeSemantics_StrictMeet w.val u.val v.val) :
    src_TreeSemantics_StrictMeet (f w).val (f u).val (f v).val := by
  refine ⟨hf _ _ _ h.1, ?_, ?_⟩
  · intro e; exact h.2.1 (congrArg (fun x : Node s => x.val) (hi _ _ (Subtype.ext e)))
  · intro e; exact h.2.2 (congrArg (fun x : Node s => x.val) (hi _ _ (Subtype.ext e)))

theorem src_TreeSemantics_fork_strictMeet_cases {t a b : Nat} {w u v : Address}
    (hu : u ∈ (src_TreeSemantics_forkTree t a b).vertices) (hv : v ∈ (src_TreeSemantics_forkTree t a b).vertices)
    (h : src_TreeSemantics_StrictMeet w u v) : w = src_TreeSemantics_Z t ∧
      ((∃ i j, i ≤ a ∧ j ≤ b ∧ u = src_TreeSemantics_armAddr t 0 i ∧ v = src_TreeSemantics_armAddr t 1 j) ∨
      (∃ i j, i ≤ b ∧ j ≤ a ∧ u = src_TreeSemantics_armAddr t 1 i ∧ v = src_TreeSemantics_armAddr t 0 j)) := by
  rcases src_TreeSemantics_mem_forkTree.mp hu with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
    rcases src_TreeSemantics_mem_forkTree.mp hv with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
  · rcases Nat.le_total i j with hij | hji
    · exact (src_TreeSemantics_strictMeet_not_ancestor h (src_TreeSemantics_Z_ancestor_Z_iff.mpr hij)).elim
    · exact (src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h) (src_TreeSemantics_Z_ancestor_Z_iff.mpr hji)).elim
  · exact (src_TreeSemantics_strictMeet_not_ancestor h (src_TreeSemantics_Z_ancestor_arm hi)).elim
  · exact (src_TreeSemantics_strictMeet_not_ancestor h (src_TreeSemantics_Z_ancestor_arm hi)).elim
  · exact (src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h) (src_TreeSemantics_Z_ancestor_arm hj)).elim
  · rcases Nat.le_total i j with hij | hji
    · exact (src_TreeSemantics_strictMeet_not_ancestor h (src_TreeSemantics_arm_ancestor_same hij)).elim
    · exact (src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h) (src_TreeSemantics_arm_ancestor_same hji)).elim
  · exact ⟨src_TreeSemantics_meet_unique h.1 (src_TreeSemantics_armAddr_meet (by decide)), Or.inl ⟨i,j,hi,hj,rfl,rfl⟩⟩
  · exact (src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h) (src_TreeSemantics_Z_ancestor_arm hj)).elim
  · exact ⟨src_TreeSemantics_meet_unique h.1 (src_TreeSemantics_armAddr_meet (by decide)), Or.inr ⟨i,j,hi,hj,rfl,rfl⟩⟩
  · rcases Nat.le_total i j with hij | hji
    · exact (src_TreeSemantics_strictMeet_not_ancestor h (src_TreeSemantics_arm_ancestor_same hij)).elim
    · exact (src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h) (src_TreeSemantics_arm_ancestor_same hji)).elim

def priv_TreeSemantics_forkPivot (t a b : Nat) : Node (src_TreeSemantics_forkTree t a b) :=
  ⟨src_TreeSemantics_Z t, src_TreeSemantics_mem_forkTree.mpr (Or.inl ⟨t, Nat.le_refl _,rfl⟩)⟩
def priv_TreeSemantics_forkLeft (t a b : Nat) : Node (src_TreeSemantics_forkTree t a b) :=
  ⟨src_TreeSemantics_armAddr t 0 a, src_TreeSemantics_mem_forkTree.mpr (Or.inr (Or.inl ⟨a, Nat.le_refl _,rfl⟩))⟩
def priv_TreeSemantics_forkRight (t a b : Nat) : Node (src_TreeSemantics_forkTree t a b) :=
  ⟨src_TreeSemantics_armAddr t 1 b, src_TreeSemantics_mem_forkTree.mpr (Or.inr (Or.inr ⟨b, Nat.le_refl _,rfl⟩))⟩
theorem priv_TreeSemantics_fork_witness (t a b : Nat) : src_TreeSemantics_StrictMeet (priv_TreeSemantics_forkPivot t a b).val
    (priv_TreeSemantics_forkLeft t a b).val (priv_TreeSemantics_forkRight t a b).val := by
  refine ⟨src_TreeSemantics_armAddr_meet (by decide), ?_, ?_⟩
  · intro h; exact priv_TreeSemantics_no_arm_eq_Z h.symm
  · intro h; exact priv_TreeSemantics_no_arm_eq_Z h.symm

theorem src_TreeSemantics_forkTree_embeds_le {t a b t' a' b' : Nat} (hab : a ≥ b) (hab' : a' ≥ b')
    (h : Embeds (src_TreeSemantics_forkTree t a b) (src_TreeSemantics_forkTree t' a' b')) : t ≤ t' ∧ a ≤ a' ∧ b ≤ b' := by
  obtain ⟨f,hi,hf⟩ := h
  let r : Node (src_TreeSemantics_forkTree t a b) := ⟨[], (src_TreeSemantics_forkTree t a b).root⟩
  let p := priv_TreeSemantics_forkPivot t a b
  let u := priv_TreeSemantics_forkLeft t a b
  let v := priv_TreeSemantics_forkRight t a b
  have hsm : src_TreeSemantics_StrictMeet (f p).val (f u).val (f v).val :=
    src_TreeSemantics_embed_preserves_strictMeet hi hf (priv_TreeSemantics_fork_witness t a b)
  obtain ⟨hp, hcases⟩ := src_TreeSemantics_fork_strictMeet_cases (f u).property (f v).property hsm
  have ht := src_TreeSemantics_embed_depth_segment hi hf r p (src_TreeSemantics_ancestor_nil _)
  have hu := src_TreeSemantics_embed_depth_segment hi hf p u (show Ancestor (src_TreeSemantics_Z t) (src_TreeSemantics_armAddr t 0 a) from src_TreeSemantics_Z_ancestor_arm (Nat.le_refl _))
  have hv := src_TreeSemantics_embed_depth_segment hi hf p v (show Ancestor (src_TreeSemantics_Z t) (src_TreeSemantics_armAddr t 1 b) from src_TreeSemantics_Z_ancestor_arm (Nat.le_refl _))
  change (f r).val.length + (src_TreeSemantics_Z t).length ≤ (f p).val.length + [].length at ht
  change (f p).val.length + (src_TreeSemantics_armAddr t 0 a).length ≤ (f u).val.length + (src_TreeSemantics_Z t).length at hu
  change (f p).val.length + (src_TreeSemantics_armAddr t 1 b).length ≤ (f v).val.length + (src_TreeSemantics_Z t).length at hv
  rw [hp] at ht hu hv
  simp only [List.length_replicate,List.length_nil,src_TreeSemantics_armAddr_length] at ht hu hv
  rcases hcases with ⟨i,j,hi',hj',hu',hv'⟩ | ⟨i,j,hi',hj',hu',hv'⟩ <;>
    rw [hu',src_TreeSemantics_armAddr_length] at hu <;> rw [hv',src_TreeSemantics_armAddr_length] at hv <;> omega

theorem src_TreeSemantics_chainTree_no_strictMeet {n : Nat} {w u v : Address}
    (hu : u ∈ (src_TreeSemantics_chainTree n).vertices) (hv : v ∈ (src_TreeSemantics_chainTree n).vertices) (h : src_TreeSemantics_StrictMeet w u v) : False := by
  obtain ⟨i,_,rfl⟩ := src_TreeSemantics_mem_line.mp hu
  obtain ⟨j,_,rfl⟩ := src_TreeSemantics_mem_line.mp hv
  rcases Nat.le_total i j with hij | hji
  · exact src_TreeSemantics_strictMeet_not_ancestor h (src_TreeSemantics_Z_ancestor_Z_iff.mpr hij)
  · exact src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h) (src_TreeSemantics_Z_ancestor_Z_iff.mpr hji)

theorem src_TreeSemantics_not_forkTree_embeds_chainTree {t a b n : Nat} : ¬ Embeds (src_TreeSemantics_forkTree t a b) (src_TreeSemantics_chainTree n) := by
  rintro ⟨f,hi,hf⟩
  exact src_TreeSemantics_chainTree_no_strictMeet (f (priv_TreeSemantics_forkLeft t a b)).property (f (priv_TreeSemantics_forkRight t a b)).property
    (src_TreeSemantics_embed_preserves_strictMeet hi hf (priv_TreeSemantics_fork_witness t a b))

theorem priv_TreeSemantics_ancestor_singleton {x : Address} {i : Nat} (h : Ancestor x [i]) : x = [] ∨ x = [i] := by
  change x <+: [i] at h
  simpa using List.prefix_cons_iff.mp h

theorem priv_TreeSemantics_ancestor_pair {x : Address} {i j : Nat} (h : Ancestor x [i,j]) :
    x = [] ∨ x = [i] ∨ x = [i,j] := by
  change x <+: [i,j] at h
  rcases List.prefix_cons_iff.mp h with rfl | ⟨s,rfl,hs⟩
  · exact Or.inl rfl
  · rcases priv_TreeSemantics_ancestor_singleton hs with rfl | rfl <;> simp

def src_TreeSemantics_starTree : RootedTree where
  vertices := [[],[1],[2],[3]]
  nodup := by decide
  root := by decide
  prefixClosed := by
    intro x y hy hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl
    · exact Or.inl (List.prefix_nil.mp hx)
    · rcases priv_TreeSemantics_ancestor_singleton hx with rfl | rfl <;> simp
    · rcases priv_TreeSemantics_ancestor_singleton hx with rfl | rfl <;> simp
    · rcases priv_TreeSemantics_ancestor_singleton hx with rfl | rfl <;> simp

def src_TreeSemantics_combTree : RootedTree where
  vertices := [[],[1],[2],[2,1],[2,2]]
  nodup := by decide
  root := by decide
  prefixClosed := by
    intro x y hy hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (List.prefix_nil.mp hx)
    · rcases priv_TreeSemantics_ancestor_singleton hx with rfl | rfl <;> simp
    · rcases priv_TreeSemantics_ancestor_singleton hx with rfl | rfl <;> simp
    · rcases priv_TreeSemantics_ancestor_pair hx with rfl | rfl | rfl <;> simp
    · rcases priv_TreeSemantics_ancestor_pair hx with rfl | rfl | rfl <;> simp

@[simp] theorem src_TreeSemantics_starTree_size : src_TreeSemantics_starTree.vertices.length = 4 := rfl
@[simp] theorem src_TreeSemantics_combTree_size : src_TreeSemantics_combTree.vertices.length = 5 := rfl

def priv_TreeSemantics_starRoot : Node src_TreeSemantics_starTree := ⟨[],by decide⟩
def priv_TreeSemantics_star₁ : Node src_TreeSemantics_starTree := ⟨[1],by decide⟩
def priv_TreeSemantics_star₂ : Node src_TreeSemantics_starTree := ⟨[2],by decide⟩
def priv_TreeSemantics_star₃ : Node src_TreeSemantics_starTree := ⟨[3],by decide⟩

theorem priv_TreeSemantics_strict_singletons {a b : Nat} (h : a ≠ b) : src_TreeSemantics_StrictMeet [] [a] [b] :=
  ⟨src_TreeSemantics_meet_diverge (p:=[]) (l:=[]) (r:=[]) h, by simp, by simp⟩

theorem priv_TreeSemantics_star₁₂ : src_TreeSemantics_StrictMeet priv_TreeSemantics_starRoot.val priv_TreeSemantics_star₁.val priv_TreeSemantics_star₂.val := priv_TreeSemantics_strict_singletons (by decide)
theorem priv_TreeSemantics_star₁₃ : src_TreeSemantics_StrictMeet priv_TreeSemantics_starRoot.val priv_TreeSemantics_star₁.val priv_TreeSemantics_star₃.val := priv_TreeSemantics_strict_singletons (by decide)
theorem priv_TreeSemantics_star₂₃ : src_TreeSemantics_StrictMeet priv_TreeSemantics_starRoot.val priv_TreeSemantics_star₂.val priv_TreeSemantics_star₃.val := priv_TreeSemantics_strict_singletons (by decide)

theorem src_TreeSemantics_not_starTree_embeds_chainTree {n : Nat} : ¬ Embeds src_TreeSemantics_starTree (src_TreeSemantics_chainTree n) := by
  rintro ⟨f,hi,hf⟩
  exact src_TreeSemantics_chainTree_no_strictMeet (f priv_TreeSemantics_star₁).property (f priv_TreeSemantics_star₂).property (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_star₁₂)

theorem priv_TreeSemantics_fork_no_three {t a b : Nat} {w u v z : Address}
    (hu : u ∈ (src_TreeSemantics_forkTree t a b).vertices) (hv : v ∈ (src_TreeSemantics_forkTree t a b).vertices)
    (hz : z ∈ (src_TreeSemantics_forkTree t a b).vertices)
    (h₁ : src_TreeSemantics_StrictMeet w u v) (h₂ : src_TreeSemantics_StrictMeet w u z) (h₃ : src_TreeSemantics_StrictMeet w v z) : False := by
  have impossible : ∀ {i p q}, src_TreeSemantics_StrictMeet w (src_TreeSemantics_armAddr t i p) (src_TreeSemantics_armAddr t i q) → False := by
    intro i p q h
    rcases Nat.le_total p q with hpq | hqp
    · exact src_TreeSemantics_strictMeet_not_ancestor h (src_TreeSemantics_arm_ancestor_same hpq)
    · exact src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h) (src_TreeSemantics_arm_ancestor_same hqp)
  rcases (src_TreeSemantics_fork_strictMeet_cases hu hv h₁).2 with ⟨i,j,_,_,rfl,rfl⟩ | ⟨i,j,_,_,rfl,rfl⟩
  · rcases (src_TreeSemantics_fork_strictMeet_cases hu hz h₂).2 with ⟨p,q,_,_,_,rfl⟩ | ⟨p,q,_,_,e,_⟩
    · exact impossible h₃
    · exact priv_TreeSemantics_no_arm_eq_other (by decide : 0 ≠ 1) e
  · rcases (src_TreeSemantics_fork_strictMeet_cases hu hz h₂).2 with ⟨p,q,_,_,e,_⟩ | ⟨p,q,_,_,_,rfl⟩
    · exact priv_TreeSemantics_no_arm_eq_other (by decide : 1 ≠ 0) e
    · exact impossible h₃

theorem src_TreeSemantics_not_starTree_embeds_forkTree {t a b : Nat} : ¬ Embeds src_TreeSemantics_starTree (src_TreeSemantics_forkTree t a b) := by
  rintro ⟨f,hi,hf⟩
  exact priv_TreeSemantics_fork_no_three (f priv_TreeSemantics_star₁).property (f priv_TreeSemantics_star₂).property (f priv_TreeSemantics_star₃).property
    (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_star₁₂) (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_star₁₃)
    (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_star₂₃)

def priv_TreeSemantics_combRoot : Node src_TreeSemantics_combTree := ⟨[],by decide⟩
def priv_TreeSemantics_combPivot : Node src_TreeSemantics_combTree := ⟨[2],by decide⟩
def priv_TreeSemantics_comb₁ : Node src_TreeSemantics_combTree := ⟨[1],by decide⟩
def priv_TreeSemantics_comb₂ : Node src_TreeSemantics_combTree := ⟨[2,1],by decide⟩
def priv_TreeSemantics_comb₃ : Node src_TreeSemantics_combTree := ⟨[2,2],by decide⟩

theorem priv_TreeSemantics_comb_root_witness : src_TreeSemantics_StrictMeet priv_TreeSemantics_combRoot.val priv_TreeSemantics_comb₁.val priv_TreeSemantics_combPivot.val := priv_TreeSemantics_strict_singletons (by decide)
theorem priv_TreeSemantics_comb_pivot_witness : src_TreeSemantics_StrictMeet priv_TreeSemantics_combPivot.val priv_TreeSemantics_comb₂.val priv_TreeSemantics_comb₃.val := by
  exact ⟨src_TreeSemantics_meet_diverge (p:=[2]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2), by decide, by decide⟩

theorem src_TreeSemantics_not_combTree_embeds_chainTree {n : Nat} : ¬ Embeds src_TreeSemantics_combTree (src_TreeSemantics_chainTree n) := by
  rintro ⟨f,hi,hf⟩
  exact src_TreeSemantics_chainTree_no_strictMeet (f priv_TreeSemantics_comb₁).property (f priv_TreeSemantics_combPivot).property
    (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_comb_root_witness)

theorem src_TreeSemantics_not_combTree_embeds_forkTree {t a b : Nat} : ¬ Embeds src_TreeSemantics_combTree (src_TreeSemantics_forkTree t a b) := by
  rintro ⟨f,hi,hf⟩
  have h₁ := (src_TreeSemantics_fork_strictMeet_cases (f priv_TreeSemantics_comb₁).property (f priv_TreeSemantics_combPivot).property
    (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_comb_root_witness)).1
  have h₂ := (src_TreeSemantics_fork_strictMeet_cases (f priv_TreeSemantics_comb₂).property (f priv_TreeSemantics_comb₃).property
    (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_comb_pivot_witness)).1
  have e := hi priv_TreeSemantics_combRoot priv_TreeSemantics_combPivot (Subtype.ext (h₁.trans h₂.symm))
  exact (by decide : ([] : Address) ≠ [2]) (congrArg (fun x : Node src_TreeSemantics_combTree => x.val) e)

theorem priv_TreeSemantics_ancestor_decision {a b : Address} : Ancestor a b ↔ a <+: b := Iff.rfl

instance (a b : Address) : Decidable (Ancestor a b) :=
  decidable_of_iff (a.isPrefixOf b = true) List.isPrefixOf_iff_prefix

theorem priv_TreeSemantics_comb_mem {x : Address} (h : x ∈ src_TreeSemantics_combTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [2,1] ∨ x = [2,2] := by
  simpa [src_TreeSemantics_combTree] using h

theorem priv_TreeSemantics_comb_no_three_pairwise {u v z : Address}
    (hu : u ∈ src_TreeSemantics_combTree.vertices) (hv : v ∈ src_TreeSemantics_combTree.vertices) (hz : z ∈ src_TreeSemantics_combTree.vertices)
    (h₁ : ¬ Ancestor u v) (h₂ : ¬ Ancestor v u)
    (h₃ : ¬ Ancestor u z) (h₄ : ¬ Ancestor z u)
    (h₅ : ¬ Ancestor v z) (h₆ : ¬ Ancestor z v) :
    (u = [1] ∧ ((v = [2,1] ∧ z = [2,2]) ∨ (v = [2,2] ∧ z = [2,1]))) ∨
    (v = [1] ∧ ((u = [2,1] ∧ z = [2,2]) ∨ (u = [2,2] ∧ z = [2,1]))) ∨
    (z = [1] ∧ ((u = [2,1] ∧ v = [2,2]) ∨ (u = [2,2] ∧ v = [2,1]))) := by
  rcases priv_TreeSemantics_comb_mem hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases priv_TreeSemantics_comb_mem hv with rfl | rfl | rfl | rfl | rfl <;>
    rcases priv_TreeSemantics_comb_mem hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact (h₁ (by decide)).elim | exact (h₂ (by decide)).elim |
      exact (h₃ (by decide)).elim | exact (h₄ (by decide)).elim |
      exact (h₅ (by decide)).elim | exact (h₆ (by decide)).elim | decide

theorem priv_TreeSemantics_comb_no_three {w u v z : Address}
    (hu : u ∈ src_TreeSemantics_combTree.vertices) (hv : v ∈ src_TreeSemantics_combTree.vertices) (hz : z ∈ src_TreeSemantics_combTree.vertices)
    (h₁ : src_TreeSemantics_StrictMeet w u v) (h₂ : src_TreeSemantics_StrictMeet w u z) (h₃ : src_TreeSemantics_StrictMeet w v z) : False := by
  have hd : ∀ {w : Address}, Meet w [1] [2,1] → Meet w [2,1] [2,2] → False := by
    intro w h k
    have e : w = [] := src_TreeSemantics_meet_unique h (src_TreeSemantics_meet_diverge (p:=[]) (l:=[]) (r:=[1]) (by decide : 1 ≠ 2))
    have e' : w = [2] := src_TreeSemantics_meet_unique k priv_TreeSemantics_comb_pivot_witness.1
    exact (by decide : ([] : Address) ≠ [2]) (e.symm.trans e')
  rcases priv_TreeSemantics_comb_no_three_pairwise hu hv hz (src_TreeSemantics_strictMeet_not_ancestor h₁) (src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h₁))
    (src_TreeSemantics_strictMeet_not_ancestor h₂) (src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h₂))
    (src_TreeSemantics_strictMeet_not_ancestor h₃) (src_TreeSemantics_strictMeet_not_ancestor (src_TreeSemantics_strictMeet_comm h₃)) with
    ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
  · exact hd h₁.1 h₃.1
  · exact hd h₂.1 (src_TreeSemantics_meet_comm h₃.1)
  · exact hd (src_TreeSemantics_meet_comm h₁.1) h₂.1
  · exact hd h₃.1 (src_TreeSemantics_meet_comm h₂.1)
  · exact hd (src_TreeSemantics_meet_comm h₂.1) h₁.1
  · exact hd (src_TreeSemantics_meet_comm h₃.1) (src_TreeSemantics_meet_comm h₁.1)

theorem src_TreeSemantics_not_starTree_embeds_combTree : ¬ Embeds src_TreeSemantics_starTree src_TreeSemantics_combTree := by
  rintro ⟨f,hi,hf⟩
  exact priv_TreeSemantics_comb_no_three (f priv_TreeSemantics_star₁).property (f priv_TreeSemantics_star₂).property (f priv_TreeSemantics_star₃).property
    (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_star₁₂) (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_star₁₃)
    (src_TreeSemantics_embed_preserves_strictMeet hi hf priv_TreeSemantics_star₂₃)

theorem src_TreeSemantics_meet_prepend {p a b w : Address} (h : Meet w a b) : Meet (p++w) (p++a) (p++b) := by
  refine ⟨src_TreeSemantics_ancestor_append_cancel.mpr h.1,src_TreeSemantics_ancestor_append_cancel.mpr h.2.1,?_⟩
  intro x ha hb
  rcases List.prefix_or_prefix_of_prefix ha (List.prefix_append p a) with hp | hp
  · exact src_TreeSemantics_ancestor_trans hp ⟨w,rfl⟩
  · obtain ⟨z,rfl⟩ := hp
    exact src_TreeSemantics_ancestor_append_cancel.mpr (h.2.2 z (src_TreeSemantics_ancestor_append_cancel.mp ha) (src_TreeSemantics_ancestor_append_cancel.mp hb))

theorem src_TreeSemantics_meet_exists (u v : Address) : ∃ w, Meet w u v := by
  induction u generalizing v with
  | nil => exact ⟨[],src_TreeSemantics_meet_of_ancestor (src_TreeSemantics_ancestor_nil _)⟩
  | cons i u ih =>
    cases v with
    | nil => exact ⟨[],src_TreeSemantics_meet_comm (src_TreeSemantics_meet_of_ancestor (src_TreeSemantics_ancestor_nil _))⟩
    | cons j v =>
      by_cases h : i = j
      · subst j
        obtain ⟨w,hw⟩ := ih v
        exact ⟨i::w,src_TreeSemantics_meet_prepend (p:=[i]) hw⟩
      · exact ⟨[],src_TreeSemantics_meet_diverge (p:=[]) h⟩

theorem src_TreeSemantics_embeds_trans {r s t : RootedTree} (h : Embeds r s) (k : Embeds s t) : Embeds r t := by
  rcases h with ⟨f,hfi,hf⟩
  rcases k with ⟨g,hgi,hg⟩
  refine ⟨fun x => g (f x), fun x y e => hfi x y (hgi _ _ e), ?_⟩
  intro w u v hm
  exact hg _ _ _ (hf _ _ _ hm)

/-- Characterization of a chain embedding by depth, for arbitrary target trees. -/
theorem src_TreeSemantics_chainTree_embeds_tree_iff {n : Nat} {t : RootedTree} : Embeds (src_TreeSemantics_chainTree n) t ↔
    ∃ p ∈ t.vertices, n ≤ p.length := by
  constructor
  · rintro ⟨f,hi,hf⟩
    let r : Node (src_TreeSemantics_chainTree n) := ⟨[],(src_TreeSemantics_chainTree n).root⟩
    let z : Node (src_TreeSemantics_chainTree n) := ⟨src_TreeSemantics_Z n, src_TreeSemantics_mem_line.mpr ⟨n, Nat.le_refl _, rfl⟩⟩
    have h := src_TreeSemantics_embed_depth_segment hi hf r z (src_TreeSemantics_ancestor_nil _)
    change (f r).val.length + (src_TreeSemantics_Z n).length ≤ (f z).val.length + [].length at h
    have h' : (f r).val.length + n ≤ (f z).val.length := by simpa using h
    exact ⟨(f z).val,(f z).property,by omega⟩
  · rintro ⟨p,hp,hn⟩
    let f (x : Node (src_TreeSemantics_chainTree n)) : Node t :=
      ⟨p.take x.val.length, t.prefixClosed _ _ hp (List.take_prefix _ _)⟩
    have hlen (x : Node (src_TreeSemantics_chainTree n)) : (f x).val.length = x.val.length := by
      obtain ⟨k,hk,e⟩ := src_TreeSemantics_mem_line.mp x.property
      have hx : x.val.length ≤ p.length := by rw [e,List.length_replicate]; omega
      exact by simp [f,Nat.min_eq_left hx]
    have hcomp (x y : Node (src_TreeSemantics_chainTree n)) : Ancestor x.val y.val ∨ Ancestor y.val x.val := by
      obtain ⟨i,_,hi⟩ := src_TreeSemantics_mem_line.mp x.property
      obtain ⟨j,_,hj⟩ := src_TreeSemantics_mem_line.mp y.property
      rw [hi,hj,src_TreeSemantics_Z_ancestor_Z_iff,src_TreeSemantics_Z_ancestor_Z_iff]
      exact Nat.le_total _ _
    refine ⟨f, ?_, ?_⟩
    · intro u v e
      have h : (f u).val.length = (f v).val.length := congrArg (fun x : Node t => x.val.length) e
      rw [hlen,hlen] at h
      rcases hcomp u v with ha | ha
      · exact Subtype.ext (src_TreeSemantics_ancestor_eq_of_length ha h)
      · exact (Subtype.ext (src_TreeSemantics_ancestor_eq_of_length ha h.symm)).symm
    · intro w u v hm
      rcases hcomp u v with ha | ha
      · have e := src_TreeSemantics_meet_unique hm (src_TreeSemantics_meet_of_ancestor ha)
        have he : w = u := Subtype.ext e
        subst w
        exact src_TreeSemantics_meet_of_ancestor (List.take_prefix_take_left (src_TreeSemantics_ancestor_length ha))
      · have e := src_TreeSemantics_meet_unique hm (src_TreeSemantics_meet_comm (src_TreeSemantics_meet_of_ancestor ha))
        have he : w = v := Subtype.ext e
        subst w
        exact src_TreeSemantics_meet_comm (src_TreeSemantics_meet_of_ancestor (List.take_prefix_take_left (src_TreeSemantics_ancestor_length ha)))

theorem src_TreeSemantics_meet_take_branches {w u v : Address} (h : Meet w u v) {i j : Nat}
    (hi : w.length ≤ i) (hj : w.length ≤ j) : Meet w (u.take i) (v.take j) := by
  change w <+: u ∧ w <+: v ∧ _ at h
  refine ⟨List.prefix_take_iff.mpr ⟨h.1,hi⟩,List.prefix_take_iff.mpr ⟨h.2.1,hj⟩,?_⟩
  intro x xiu xjv
  exact h.2.2 x (src_TreeSemantics_ancestor_trans xiu (List.take_prefix _ _)) (src_TreeSemantics_ancestor_trans xjv (List.take_prefix _ _))

theorem priv_TreeSemantics_take_at_ancestor {w u : Address} (h : Ancestor w u) : u.take w.length = w :=
  (List.prefix_iff_eq_take.mp h).symm

/-- The concrete witness which characterizes embeddings of one-fork trees. -/
def src_TreeSemantics_ForkWitness (t a b : Nat) (s : RootedTree) : Prop :=
  ∃ w u v : Address, w ∈ s.vertices ∧ u ∈ s.vertices ∧ v ∈ s.vertices ∧
    Meet w u v ∧ t ≤ w.length ∧ w.length+a+1 ≤ u.length ∧ w.length+b+1 ≤ v.length

/-- Map a fork to an arbitrary target possessing a sufficiently deep branching witness. -/
theorem src_TreeSemantics_forkTree_embeds_of_witness {t a b : Nat} {s : RootedTree} (h : src_TreeSemantics_ForkWitness t a b s) :
    Embeds (src_TreeSemantics_forkTree t a b) s := by
  obtain ⟨w,u,v,hwm,hum,hvm,hw,ht,ha,hb⟩ := h
  let T := src_TreeSemantics_forkTree t a b
  let f (x : Address) : Address := if x.length ≤ t then
    w.take (w.length-t+x.length)
    else if x[t]? = some 1 then u.take (w.length+1+(x.length-t-1))
    else v.take (w.length+1+(x.length-t-1))
  have f_stem (k : Nat) (hk : k ≤ t) : f (src_TreeSemantics_Z k) = w.take (w.length-t+k) := by simp [f,hk]
  have f_left (k : Nat) : f (src_TreeSemantics_armAddr t 0 k) = u.take (w.length+1+k) := by
    have hh : (src_TreeSemantics_armAddr t 0 k)[t]? = some 1 := by simp [src_TreeSemantics_armAddr,List.getElem?_append_right]
    have hi : ¬ t + 1 + k ≤ t := by omega
    have he : t+1+k-t-1 = k := by omega
    simp [f,hh,hi,he]
  have f_right (k : Nat) : f (src_TreeSemantics_armAddr t 1 k) = v.take (w.length+1+k) := by
    have hh : (src_TreeSemantics_armAddr t 1 k)[t]? = some 2 := by simp [src_TreeSemantics_armAddr,List.getElem?_append_right]
    have hi : ¬ t + 1 + k ≤ t := by omega
    have he : t+1+k-t-1 = k := by omega
    simp [f,hh,hi,he]
  have f_pivot : f (src_TreeSemantics_Z t) = w := by
    rw [f_stem t (Nat.le_refl _)]
    have he : w.length - t + t = w.length := by omega
    simp [he]
  have f_mem {x : Address} (hx : x ∈ T.vertices) : f x ∈ s.vertices := by
    rcases src_TreeSemantics_mem_forkTree.mp hx with ⟨k,hk,rfl⟩ | ⟨k,_,rfl⟩ | ⟨k,_,rfl⟩
    · rw [f_stem k hk]; exact s.prefixClosed _ _ hwm (List.take_prefix _ _)
    · rw [f_left]; exact s.prefixClosed _ _ hum (List.take_prefix _ _)
    · rw [f_right]; exact s.prefixClosed _ _ hvm (List.take_prefix _ _)
  have f_length {x : Address} (hx : x ∈ T.vertices) : (f x).length = w.length-t+x.length := by
    rcases src_TreeSemantics_mem_forkTree.mp hx with ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩ | ⟨k,hk,rfl⟩
    · rw [f_stem k hk,List.length_take,List.length_replicate,Nat.min_eq_left (by omega)]
    · rw [f_left,List.length_take,src_TreeSemantics_armAddr_length,Nat.min_eq_left (by omega)]; omega
    · rw [f_right,List.length_take,src_TreeSemantics_armAddr_length,Nat.min_eq_left (by omega)]; omega
  have f_diverge (i j : Nat) : Meet w (f (src_TreeSemantics_armAddr t 0 i)) (f (src_TreeSemantics_armAddr t 1 j)) := by
    rw [f_left,f_right]
    exact src_TreeSemantics_meet_take_branches hw (by omega) (by omega)
  have f_stem_arm (k i : Nat) (hk : k ≤ t) {q : Address} (hv : Ancestor w q) :
      Ancestor (f (src_TreeSemantics_Z k)) (q.take (w.length+1+i)) := by
    rw [f_stem k hk, ← priv_TreeSemantics_take_at_ancestor hv]
    -- Only rewrite the left occurrence of w when comparing two prefixes of v.
    rw [← priv_TreeSemantics_take_at_ancestor hv]
    simp only [List.length_take,Nat.min_eq_left (src_TreeSemantics_ancestor_length hv),List.take_take]
    rw [Nat.min_eq_left (by omega : w.length-t+k ≤ w.length)]
    exact List.take_prefix_take_left (by omega)
  have f_on_meet {p x y : Address} (hx : x ∈ T.vertices) (hy : y ∈ T.vertices)
      (hm : Meet p x y) : Meet (f p) (f x) (f y) := by
    have choose_left {p x y : Address} (hp : Meet p x y) (hxy : Ancestor x y)
        (h' : Ancestor (f x) (f y)) : Meet (f p) (f x) (f y) := by
      rw [src_TreeSemantics_meet_unique hp (src_TreeSemantics_meet_of_ancestor hxy)]
      exact src_TreeSemantics_meet_of_ancestor h'
    rcases src_TreeSemantics_mem_forkTree.mp hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases src_TreeSemantics_mem_forkTree.mp hy with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · rcases Nat.le_total i j with h | h
      · apply choose_left hm (src_TreeSemantics_Z_ancestor_Z_iff.mpr h); rw [f_stem i hi,f_stem j hj]
        exact List.take_prefix_take_left (by omega)
      · apply src_TreeSemantics_meet_comm
        apply choose_left (src_TreeSemantics_meet_comm hm) (src_TreeSemantics_Z_ancestor_Z_iff.mpr h); rw [f_stem i hi,f_stem j hj]
        exact List.take_prefix_take_left (by omega)
    · apply choose_left hm (src_TreeSemantics_Z_ancestor_arm hi); rw [f_left]; exact f_stem_arm i j hi hw.1
    · apply choose_left hm (src_TreeSemantics_Z_ancestor_arm hi); rw [f_right]; exact f_stem_arm i j hi hw.2.1
    · apply src_TreeSemantics_meet_comm
      apply choose_left (src_TreeSemantics_meet_comm hm) (src_TreeSemantics_Z_ancestor_arm hj); rw [f_left]; exact f_stem_arm j i hj hw.1
    · rcases Nat.le_total i j with h | h
      · apply choose_left hm (src_TreeSemantics_arm_ancestor_same h); rw [f_left,f_left]
        exact List.take_prefix_take_left (by omega)
      · apply src_TreeSemantics_meet_comm
        apply choose_left (src_TreeSemantics_meet_comm hm) (src_TreeSemantics_arm_ancestor_same h); rw [f_left,f_left]
        exact List.take_prefix_take_left (by omega)
    · rw [src_TreeSemantics_meet_unique hm (src_TreeSemantics_armAddr_meet (by decide)),f_pivot]; exact f_diverge i j
    · apply src_TreeSemantics_meet_comm
      apply choose_left (src_TreeSemantics_meet_comm hm) (src_TreeSemantics_Z_ancestor_arm hj); rw [f_right]; exact f_stem_arm j i hj hw.2.1
    · rw [src_TreeSemantics_meet_unique (src_TreeSemantics_meet_comm hm) (src_TreeSemantics_armAddr_meet (by decide)),f_pivot]; exact src_TreeSemantics_meet_comm (f_diverge j i)
    · rcases Nat.le_total i j with h | h
      · apply choose_left hm (src_TreeSemantics_arm_ancestor_same h); rw [f_right,f_right]
        exact List.take_prefix_take_left (by omega)
      · apply src_TreeSemantics_meet_comm
        apply choose_left (src_TreeSemantics_meet_comm hm) (src_TreeSemantics_arm_ancestor_same h); rw [f_right,f_right]
        exact List.take_prefix_take_left (by omega)
  refine ⟨fun x => ⟨f x.val,f_mem x.property⟩,?_,?_⟩
  · intro x y e
    have hf : f x.val = f y.val := congrArg (fun z : Node s => z.val) e
    have hlen : x.val.length = y.val.length := by
      have he := congrArg List.length hf
      rw [f_length x.property,f_length y.property] at he
      omega
    obtain ⟨p,hp⟩ := src_TreeSemantics_meet_exists x.val y.val
    have hp' := f_on_meet x.property y.property hp
    rw [hf] at hp'
    have hpf := src_TreeSemantics_meet_unique hp' (src_TreeSemantics_meet_of_ancestor (src_TreeSemantics_ancestor_refl _))
    have hpm := T.prefixClosed _ _ y.property hp.2.1
    have hlen' : p.length = y.val.length := by
      have he := congrArg List.length hpf
      rw [f_length hpm,f_length y.property] at he
      omega
    exact Subtype.ext ((src_TreeSemantics_ancestor_eq_of_length hp.1 (hlen'.trans hlen.symm)).symm.trans
      (src_TreeSemantics_ancestor_eq_of_length hp.2.1 hlen'))
  · intro p x y h; exact f_on_meet x.property y.property h

theorem src_TreeSemantics_forkTree_embeds_witness_iff {t a b : Nat} {s : RootedTree} :
    Embeds (src_TreeSemantics_forkTree t a b) s ↔ src_TreeSemantics_ForkWitness t a b s := by
  constructor
  · rintro ⟨f,hi,hf⟩
    let r : Node (src_TreeSemantics_forkTree t a b) := ⟨[],(src_TreeSemantics_forkTree t a b).root⟩
    let p := priv_TreeSemantics_forkPivot t a b
    let u := priv_TreeSemantics_forkLeft t a b
    let v := priv_TreeSemantics_forkRight t a b
    have ht := src_TreeSemantics_embed_depth_segment hi hf r p (src_TreeSemantics_ancestor_nil _)
    have hu := src_TreeSemantics_embed_depth_segment hi hf p u (show Ancestor (src_TreeSemantics_Z t) (src_TreeSemantics_armAddr t 0 a) from src_TreeSemantics_Z_ancestor_arm (Nat.le_refl _))
    have hv := src_TreeSemantics_embed_depth_segment hi hf p v (show Ancestor (src_TreeSemantics_Z t) (src_TreeSemantics_armAddr t 1 b) from src_TreeSemantics_Z_ancestor_arm (Nat.le_refl _))
    change (f r).val.length + (src_TreeSemantics_Z t).length ≤ (f p).val.length + [].length at ht
    change (f p).val.length + (src_TreeSemantics_armAddr t 0 a).length ≤ (f u).val.length + (src_TreeSemantics_Z t).length at hu
    change (f p).val.length + (src_TreeSemantics_armAddr t 1 b).length ≤ (f v).val.length + (src_TreeSemantics_Z t).length at hv
    simp only [List.length_replicate,List.length_nil,src_TreeSemantics_armAddr_length] at ht hu hv
    exact ⟨(f p).val,(f u).val,(f v).val,(f p).property,(f u).property,(f v).property,
      hf p u v (priv_TreeSemantics_fork_witness t a b).1,by omega,by omega,by omega⟩
  · exact src_TreeSemantics_forkTree_embeds_of_witness

theorem src_TreeSemantics_forkTree_embeds_iff {t a b t' a' b' : Nat} (hab : a ≥ b) (hab' : a' ≥ b') :
    Embeds (src_TreeSemantics_forkTree t a b) (src_TreeSemantics_forkTree t' a' b') ↔ t ≤ t' ∧ a ≤ a' ∧ b ≤ b' := by
  refine ⟨src_TreeSemantics_forkTree_embeds_le hab hab', ?_⟩
  rintro ⟨ht,ha,hb⟩
  apply src_TreeSemantics_forkTree_embeds_of_witness
  refine ⟨(priv_TreeSemantics_forkPivot t' a' b').val,(priv_TreeSemantics_forkLeft t' a' b').val,(priv_TreeSemantics_forkRight t' a' b').val,
    (priv_TreeSemantics_forkPivot t' a' b').property,(priv_TreeSemantics_forkLeft t' a' b').property,(priv_TreeSemantics_forkRight t' a' b').property,
    (priv_TreeSemantics_fork_witness t' a' b').1,?_,?_,?_⟩ <;> simp [priv_TreeSemantics_forkPivot,priv_TreeSemantics_forkLeft,priv_TreeSemantics_forkRight] <;> omega

end WeakTree3

/-! === TreeSemanticsReduction === -/
namespace WeakTree3

/-- Maximal vertex addresses, i.e. the leaves of the finite tree. -/
def IsLeaf (t : RootedTree) (x : Address) : Prop :=
  x ∈ t.vertices ∧ ∀ y ∈ t.vertices, Ancestor x y → x = y

/-- Each vertex lies on a priv_TreeSemanticsReduction_path to a leaf. -/
theorem exists_leaf_above {t : RootedTree} {x : Address} (hx : x ∈ t.vertices) :
    ∃ y, IsLeaf t y ∧ Ancestor x y := by
  have list_max : ∀ (l : List Address) (z : Address), z ∈ l →
      ∃ y ∈ l, ∀ w ∈ l, w.length ≤ y.length := by
    intro l; induction l with
    | nil => simp
    | cons a l ih =>
      intro z hz
      cases l with
      | nil => exact ⟨a, by simp, by simp⟩
      | cons b l =>
        obtain ⟨y,hy,hy'⟩ := ih b List.mem_cons_self
        by_cases h : a.length ≤ y.length
        · refine ⟨y,List.mem_cons_of_mem _ hy,?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hm
          · exact h
          · exact hy' w hm
        · refine ⟨a,List.mem_cons_self,?_⟩
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hm
          · exact Nat.le_refl _
          · exact Nat.le_trans (hy' _ hm) (by omega)
  let candidates := t.vertices.filter (fun y => decide (Ancestor x y))
  have hx' : x ∈ candidates := by simp [candidates,hx,ancestor_refl]
  obtain ⟨y,hy,hbest⟩ := list_max candidates x hx'
  have hym : y ∈ t.vertices ∧ Ancestor x y := by simpa [candidates] using hy
  refine ⟨y,⟨hym.1,?_⟩,hym.2⟩
  intro z hz h
  have hz' : z ∈ candidates := by simp [candidates,hz,ancestor_trans hym.2 h]
  exact ancestor_eq_of_length h (Nat.le_antisymm (ancestor_length h) (hbest _ hz'))

/-- The distinct leaves of a tree are incomparable. -/
theorem leaf_incomparable {t : RootedTree} {x y : Address} (hx : IsLeaf t x) (hy : IsLeaf t y)
    (hne : x ≠ y) : ¬ Ancestor x y := fun h => hne (hx.2 _ hy.1 h)

theorem priv_TreeSemanticsReduction_address_prefix_comparable {w z x : Address} (a : Ancestor w x) (b : Ancestor z x) :
    Ancestor w z ∨ Ancestor z w := List.prefix_or_prefix_of_prefix a b

/-- Given a meet of x and y and a meet of x and z, the shorter (if distinct)
    is also the meet of y and z. -/
theorem meet_three_of_strict {p q x y z : Address} (hxy : Meet p x y) (hxz : Meet q x z)
    (hpq : Ancestor p q) (hne : p ≠ q) : Meet p y z := by
  refine ⟨hxy.2.1, ancestor_trans hpq hxz.2.1,?_⟩
  intro r hry hrz
  rcases priv_TreeSemanticsReduction_address_prefix_comparable hrz hxz.2.1 with hrq | hqr
  · exact hxy.2.2 _ (ancestor_trans hrq hxz.1) hry
  · have hqp := hxy.2.2 q hxz.1 (ancestor_trans hqr hry)
    exact (hne (ancestor_eq_of_length hpq (Nat.le_antisymm (ancestor_length hpq) (ancestor_length hqp)))).elim

/-- The three pairwise meets are either equal, or two are equal to a proper ancestor of the third. -/
theorem three_meets {x y z : Address} :
    (∃ p, Meet p x y ∧ Meet p x z ∧ Meet p y z) ∨
    (∃ p q, Meet p x y ∧ Meet p x z ∧ Meet q y z ∧ Ancestor p q ∧ p ≠ q) ∨
    (∃ p q, Meet p y x ∧ Meet p y z ∧ Meet q x z ∧ Ancestor p q ∧ p ≠ q) ∨
    (∃ p q, Meet p z x ∧ Meet p z y ∧ Meet q x y ∧ Ancestor p q ∧ p ≠ q) := by
  obtain ⟨p,hp⟩ := meet_exists x y
  obtain ⟨q,hq⟩ := meet_exists x z
  obtain ⟨r,hr⟩ := meet_exists y z
  by_cases he : p = q
  · subst q
    by_cases he' : p = r
    · subst r; exact Or.inl ⟨p,hp,hq,hr⟩
    · rcases priv_TreeSemanticsReduction_address_prefix_comparable hp.2.1 hr.1 with hpr | hrp
      · exact Or.inr (Or.inl ⟨p,r,hp,hq,hr,hpr,he'⟩)
      · have h := meet_three_of_strict hr (meet_comm hp) hrp (Ne.symm he')
        have he := meet_unique h (meet_comm hq)
        exact (he' he.symm).elim
  · rcases priv_TreeSemanticsReduction_address_prefix_comparable hp.1 hq.1 with hpq | hqp
    · have h := meet_three_of_strict hp hq hpq he
      exact Or.inr (Or.inr (Or.inl ⟨p,q,meet_comm hp,h,hq,hpq,he⟩))
    · have h := meet_three_of_strict hq hp hqp (Ne.symm he)
      exact Or.inr (Or.inr (Or.inr ⟨q,p,meet_comm hq,h,hp,hqp,Ne.symm he⟩))

theorem priv_TreeSemanticsReduction_embed_of_map {s t : RootedTree} (f : Address → Address)
    (hf : ∀ x ∈ s.vertices, f x ∈ t.vertices)
    (hi : ∀ x ∈ s.vertices, ∀ y ∈ s.vertices, f x = f y → x = y)
    (hm : ∀ w ∈ s.vertices, ∀ x ∈ s.vertices, ∀ y ∈ s.vertices, Meet w x y → Meet (f w) (f x) (f y)) :
    Embeds s t := by
  refine ⟨fun x => ⟨f x.val,hf _ x.property⟩,?_,?_⟩
  · intro x y h
    exact Subtype.ext (hi _ x.property _ y.property (congrArg (fun z : Node t => z.val) h))
  · intro w x y h
    exact hm _ w.property _ x.property _ y.property h

theorem priv_TreeSemanticsReduction_strictMeet_of_incomp {p x y : Address} (h : Meet p x y)
    (hxy : ¬ Ancestor x y) (hyx : ¬ Ancestor y x) : StrictMeet p x y := by
  refine ⟨h,?_,?_⟩
  · rintro rfl; exact hxy h.2.1
  · rintro rfl; exact hyx h.1

theorem priv_TreeSemanticsReduction_star_mem_reduction {x : Address} (h : x ∈ starTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [3] := by simpa [starTree] using h

theorem priv_TreeSemanticsReduction_meet_preserved_from_table (f : Address → Address) {p w x y : Address}
    (hm : Meet w x y) (h₀ : Meet p x y) (hf : Meet (f p) (f x) (f y)) :
    Meet (f w) (f x) (f y) := by rw [meet_unique hm h₀]; exact hf

/-- Three mutually incomparable descendants with a common pairwise meet contain a three-leaf star. -/
theorem star_embeds_of_meet3 {t : RootedTree} {p x y z : Address}
    (hp : p ∈ t.vertices) (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hz : z ∈ t.vertices)
    (hxy : StrictMeet p x y) (hxz : StrictMeet p x z) (hyz : StrictMeet p y z) : Embeds starTree t := by
  let f : Address → Address
    | [1] => x
    | [2] => y
    | [3] => z
    | _ => p
  have epx := hxy.2.1
  have epy := hxy.2.2
  have epz := hxz.2.2
  have exy : x ≠ y := fun e => strictMeet_not_ancestor hxy (e ▸ ancestor_refl _)
  have exz : x ≠ z := fun e => strictMeet_not_ancestor hxz (e ▸ ancestor_refl _)
  have eyz : y ≠ z := fun e => strictMeet_not_ancestor hyz (e ▸ ancestor_refl _)
  apply priv_TreeSemanticsReduction_embed_of_map f
  · intro u hu
    rcases priv_TreeSemanticsReduction_star_mem_reduction hu with rfl | rfl | rfl | rfl <;> assumption
  · intro u hu v hv e
    rcases priv_TreeSemanticsReduction_star_mem_reduction hu with rfl | rfl | rfl | rfl <;>
      rcases priv_TreeSemanticsReduction_star_mem_reduction hv with rfl | rfl | rfl | rfl <;>
      first | rfl | exact (epx e).elim | exact (epy e).elim | exact (epz e).elim |
        exact (exy e).elim | exact (exz e).elim | exact (eyz e).elim |
        exact (epx e.symm).elim | exact (epy e.symm).elim | exact (epz e.symm).elim |
        exact (exy e.symm).elim | exact (exz e.symm).elim | exact (eyz e.symm).elim
  · intro w _ u hu v hv hm
    have table₁ : ∀ {i j : Nat}, i ≠ j → Meet ([] : Address) [i] [j] := fun he => meet_diverge (p:=[]) (l:=[]) (r:=[]) he
    rcases priv_TreeSemanticsReduction_star_mem_reduction hu with rfl | rfl | rfl | rfl <;>
      rcases priv_TreeSemanticsReduction_star_mem_reduction hv with rfl | rfl | rfl | rfl <;>
      first
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_refl _)) (meet_of_ancestor (ancestor_refl _))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxy.1.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxy.1.2.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hxz.1.2.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxy.1.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxy.1.2.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hxz.1.2.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) hxy.1
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) hxz.1
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) hyz.1
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hxy.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hxz.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hyz.1)

theorem priv_TreeSemanticsReduction_comb_mem_reduction {x : Address} (h : x ∈ combTree.vertices) :
    x = [] ∨ x = [1] ∨ x = [2] ∨ x = [2,1] ∨ x = [2,2] := by simpa [combTree] using h

/-- An adjacent two-fork comb embeds into any tree witnessing the same branching pattern. -/
theorem comb_embeds_of_meets {t : RootedTree} {p q x y z : Address}
    (hp : p ∈ t.vertices) (hq : q ∈ t.vertices) (hx : x ∈ t.vertices)
    (hy : y ∈ t.vertices) (hz : z ∈ t.vertices)
    (hpxq : StrictMeet p x q) (hpxy : StrictMeet p x y) (hpxz : StrictMeet p x z)
    (hqyz : StrictMeet q y z) : Embeds combTree t := by
  let f : Address → Address
    | [1] => x
    | [2] => q
    | [2,1] => y
    | [2,2] => z
    | _ => p
  have epx := hpxq.2.1
  have epq := hpxq.2.2
  have epy := hpxy.2.2
  have epz := hpxz.2.2
  have eqy := hqyz.2.1
  have eqz := hqyz.2.2
  have neq_of_strict : ∀ {p x y}, StrictMeet p x y → x ≠ y :=
    fun h e => strictMeet_not_ancestor h (e ▸ ancestor_refl _)
  have exq := neq_of_strict hpxq
  have exy := neq_of_strict hpxy
  have exz := neq_of_strict hpxz
  have eyz := neq_of_strict hqyz
  apply priv_TreeSemanticsReduction_embed_of_map f
  · intro u hu
    rcases priv_TreeSemanticsReduction_comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro u hu v hv e
    rcases priv_TreeSemanticsReduction_comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases priv_TreeSemanticsReduction_comb_mem_reduction hv with rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact (epx e).elim | exact (epq e).elim | exact (epy e).elim | exact (epz e).elim |
        exact (eqy e).elim | exact (eqz e).elim | exact (exq e).elim | exact (exy e).elim |
        exact (exz e).elim | exact (eyz e).elim |
        exact (epx e.symm).elim | exact (epq e.symm).elim | exact (epy e.symm).elim | exact (epz e.symm).elim |
        exact (eqy e.symm).elim | exact (eqz e.symm).elim | exact (exq e.symm).elim | exact (exy e.symm).elim |
        exact (exz e.symm).elim | exact (eyz e.symm).elim
  · intro w _ u hu v hv hm
    have table₁ : ∀ {i j : Nat} {l r : Address}, i ≠ j → Meet ([] : Address) (i::l) (j::r) :=
      fun he => meet_diverge (p:=[]) he
    have table₂ : ∀ {i : Nat}, Meet ([2] : Address) [2] [2,i] := fun {i} => meet_of_ancestor ⟨[i],rfl⟩
    have table₃ : Meet ([2] : Address) [2,1] [2,2] := meet_diverge (p:=[2]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2)
    rcases priv_TreeSemanticsReduction_comb_mem_reduction hu with rfl | rfl | rfl | rfl | rfl <;>
      rcases priv_TreeSemanticsReduction_comb_mem_reduction hv with rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_refl _)) (meet_of_ancestor (ancestor_refl _))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxq.1.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxq.1.2.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxy.1.2.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_of_ancestor (ancestor_nil _)) (meet_of_ancestor hpxz.1.2.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxq.1.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxq.1.2.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxy.1.2.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm (meet_of_ancestor (ancestor_nil _))) (meet_comm (meet_of_ancestor hpxz.1.2.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) hpxq.1
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) hpxy.1
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) hpxz.1
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxq.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxy.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (table₁ (by decide)) (meet_comm hpxz.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm table₂ (meet_of_ancestor hqyz.1.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm table₂ (meet_of_ancestor hqyz.1.2.1)
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm table₂) (meet_comm (meet_of_ancestor hqyz.1.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm table₂) (meet_comm (meet_of_ancestor hqyz.1.2.1))
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm table₃ hqyz.1
      | exact priv_TreeSemanticsReduction_meet_preserved_from_table f hm (meet_comm table₃) (meet_comm hqyz.1)

theorem priv_TreeSemanticsReduction_comb_of_three_leaves {t : RootedTree} {p q x y z : Address}
    (hx : IsLeaf t x) (hy : IsLeaf t y) (hz : IsLeaf t z)
    (hne₁ : x ≠ y) (hne₂ : x ≠ z) (hne₃ : y ≠ z)
    (hxy : Meet p x y) (hxz : Meet p x z) (hyz : Meet q y z)
    (hpq : Ancestor p q) (hne : p ≠ q) : Embeds combTree t := by
  have hsxy := priv_TreeSemanticsReduction_strictMeet_of_incomp hxy (leaf_incomparable hx hy hne₁) (leaf_incomparable hy hx (Ne.symm hne₁))
  have hsxz := priv_TreeSemanticsReduction_strictMeet_of_incomp hxz (leaf_incomparable hx hz hne₂) (leaf_incomparable hz hx (Ne.symm hne₂))
  have hsyz := priv_TreeSemanticsReduction_strictMeet_of_incomp hyz (leaf_incomparable hy hz hne₃) (leaf_incomparable hz hy (Ne.symm hne₃))
  have hpxq : Meet p x q := ⟨hxy.1,hpq,fun w hw hq => hxy.2.2 w hw (ancestor_trans hq hyz.1)⟩
  exact comb_embeds_of_meets (t.prefixClosed _ _ hx.1 hxy.1) (t.prefixClosed _ _ hy.1 hyz.1)
    hx.1 hy.1 hz.1 ⟨hpxq,hsxy.2.1,hne⟩ hsxy hsxz hsyz

/-- A tree with three distinct leaves contains at least one of the two opening trees. -/
theorem star_or_comb_of_three_leaves {t : RootedTree} {x y z : Address}
    (hx : IsLeaf t x) (hy : IsLeaf t y) (hz : IsLeaf t z)
    (hne₁ : x ≠ y) (hne₂ : x ≠ z) (hne₃ : y ≠ z) : Embeds starTree t ∨ Embeds combTree t := by
  rcases three_meets (x:=x) (y:=y) (z:=z) with ⟨p,hxy,hxz,hyz⟩ |
    ⟨p,q,hxy,hxz,hyz,hpq,hne⟩ | ⟨p,q,hyx,hyz,hxz,hpq,hne⟩ | ⟨p,q,hzx,hzy,hxy,hpq,hne⟩
  · exact Or.inl (star_embeds_of_meet3 (t.prefixClosed _ _ hx.1 hxy.1) hx.1 hy.1 hz.1
      (priv_TreeSemanticsReduction_strictMeet_of_incomp hxy (leaf_incomparable hx hy hne₁) (leaf_incomparable hy hx (Ne.symm hne₁)))
      (priv_TreeSemanticsReduction_strictMeet_of_incomp hxz (leaf_incomparable hx hz hne₂) (leaf_incomparable hz hx (Ne.symm hne₂)))
      (priv_TreeSemanticsReduction_strictMeet_of_incomp hyz (leaf_incomparable hy hz hne₃) (leaf_incomparable hz hy (Ne.symm hne₃))))
  · exact Or.inr (priv_TreeSemanticsReduction_comb_of_three_leaves hx hy hz hne₁ hne₂ hne₃ hxy hxz hyz hpq hne)
  · exact Or.inr (priv_TreeSemanticsReduction_comb_of_three_leaves hy hx hz (Ne.symm hne₁) hne₃ hne₂ hyx hyz hxz hpq hne)
  · exact Or.inr (priv_TreeSemanticsReduction_comb_of_three_leaves hz hx hy (Ne.symm hne₂) (Ne.symm hne₃) hne₁ hzx hzy hxy hpq hne)

theorem priv_TreeSemanticsReduction_nodup_subset_length {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (hs : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    have har := hs List.mem_cons_self
    have hsub : l ⊆ r.erase a := by
      intro x hx
      exact (hr.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx), hs (List.mem_cons_of_mem _ hx)⟩
    have hle := ih (List.nodup_cons.mp hl).2 (hr.erase _) hsub
    rw [List.length_erase_of_mem har] at hle
    have hpos : 0 < r.length := List.length_pos_of_mem har
    simp only [List.length_cons]
    omega

theorem priv_TreeSemanticsReduction_nodup_map_reduction {α β : Type} {l : List α} (f : α → β) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    have h := hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e
    exact hl.1 (h ▸ hb)

theorem priv_TreeSemanticsReduction_nodup_append_reduction {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ x ∈ l, x ∈ r → False) : (l++r).Nodup := by
  induction l with
  | nil => exact hr
  | cons a l ih =>
    simp only [List.cons_append,List.nodup_cons] at hl ⊢
    refine ⟨?_,ih hl.2 (fun x hx => hd x (List.mem_cons_of_mem _ hx))⟩
    intro h; exact (List.mem_append.mp h).elim hl.1 (hd a List.mem_cons_self)

theorem priv_TreeSemanticsReduction_size_eq_of_vertex_sets {t : RootedTree} {l : List Address} (hl : l.Nodup)
    (h : ∀ x, x ∈ t.vertices ↔ x ∈ l) : t.vertices.length = l.length :=
  Nat.le_antisymm (priv_TreeSemanticsReduction_nodup_subset_length t.nodup hl (fun _ hx => (h _).mp hx))
    (priv_TreeSemanticsReduction_nodup_subset_length hl t.nodup (fun _ hx => (h _).mpr hx))

/-- A finite embedding between trees of equal size has an inverse embedding. -/
theorem embeds_reverse_of_size_eq {s t : RootedTree} (he : Embeds s t)
    (hlen : s.vertices.length = t.vertices.length) : Embeds t s := by
  classical
  obtain ⟨f,hi,hf⟩ := he
  let F : Address → Address := fun x => if hx : x ∈ s.vertices then (f ⟨x,hx⟩).val else []
  have hF (x : Node s) : F x.val = (f x).val := by simp [F,x.property]
  have hm : (s.vertices.map F).Nodup := by
    apply priv_TreeSemanticsReduction_nodup_map_reduction F s.nodup
    intro x hx y hy e
    let a : Node s := ⟨x,hx⟩
    let b : Node s := ⟨y,hy⟩
    have e' : F a.val = F b.val := e
    rw [hF,hF] at e'
    exact congrArg (fun z : Node s => z.val) (hi a b (Subtype.ext e'))
  have hsub : s.vertices.map F ⊆ t.vertices := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    let a : Node s := ⟨y,hy⟩
    change F a.val ∈ t.vertices
    rw [hF]; exact (f a).property
  have hs : ∀ y : Node t, ∃ x, f x = y := by
    intro y
    by_cases hy : y.val ∈ s.vertices.map F
    · obtain ⟨x,hx,e⟩ := List.mem_map.mp hy
      let a : Node s := ⟨x,hx⟩
      refine ⟨a,Subtype.ext ?_⟩
      exact (hF a).symm.trans e
    · have hs' : s.vertices.map F ⊆ t.vertices.erase y.val := by
        intro x hx
        exact t.nodup.mem_erase_iff.mpr ⟨fun e => hy (e ▸ hx),hsub hx⟩
      have hle := priv_TreeSemanticsReduction_nodup_subset_length hm (t.nodup.erase _) hs'
      rw [List.length_map, hlen,List.length_erase_of_mem y.property] at hle
      have hp := List.length_pos_of_mem y.property
      omega
  let g (y : Node t) : Node s := Classical.choose (hs y)
  have hfg (y : Node t) : f (g y) = y := Classical.choose_spec (hs y)
  refine ⟨g,?_,?_⟩
  · intro x y e; exact (hfg x).symm.trans ((congrArg f e).trans (hfg y))
  · intro w u v hw
    obtain ⟨p,hp⟩ := meet_exists (g u).val (g v).val
    let P : Node s := ⟨p,s.prefixClosed _ _ (g u).property hp.1⟩
    have hk := hf P (g u) (g v) hp
    rw [hfg,hfg] at hk
    have he := hi P (g w) (Subtype.ext ((meet_unique hk hw).trans
      (congrArg (fun x : Node t => x.val) (hfg w)).symm))
    have hp' : Meet P.val (g u).val (g v).val := hp
    simpa [he] using hp'

theorem priv_TreeSemanticsReduction_prefix_eq_take {x p : Address} (h : Ancestor x p) : x = p.take x.length :=
  List.prefix_iff_eq_take.mp h

def priv_TreeSemanticsReduction_path (p : Address) : List Address := (List.range (p.length+1)).map (fun i => p.take i)

theorem priv_TreeSemanticsReduction_path_mem (p x : Address) : x ∈ priv_TreeSemanticsReduction_path p ↔ Ancestor x p := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact List.take_prefix _ _
  · intro h
    exact List.mem_map.mpr ⟨x.length,List.mem_range.mpr (by have h' := ancestor_length h; omega),(priv_TreeSemanticsReduction_prefix_eq_take h).symm⟩

theorem priv_TreeSemanticsReduction_path_nodup (p : Address) : (priv_TreeSemanticsReduction_path p).Nodup := by
  apply priv_TreeSemanticsReduction_nodup_map_reduction _ List.nodup_range
  intro i hi j hj e
  have hik := List.mem_range.mp hi
  have hjk := List.mem_range.mp hj
  have hle := congrArg List.length e
  simp only [List.length_take,Nat.min_eq_left (by omega : i ≤ p.length),Nat.min_eq_left (by omega : j ≤ p.length)] at hle
  exact hle

theorem priv_TreeSemanticsReduction_size_of_one_leaf {t : RootedTree} {p : Address} (hp : IsLeaf t p)
    (h : ∀ x, IsLeaf t x → x = p) : t.vertices.length = p.length+1 := by
  have he := priv_TreeSemanticsReduction_size_eq_of_vertex_sets (priv_TreeSemanticsReduction_path_nodup p) (fun x => by
    rw [priv_TreeSemanticsReduction_path_mem]
    refine ⟨?_,fun h => t.prefixClosed _ _ hp.1 h⟩
    intro hx
    obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
    simpa [h y hy] using hxy)
  simpa [priv_TreeSemanticsReduction_path] using he

def priv_TreeSemanticsReduction_pathTail (p : Address) (k : Nat) : List Address :=
  (List.range (p.length-k)).map (fun i => p.take (k+1+i))

theorem priv_TreeSemanticsReduction_pathTail_mem {p x : Address} {k : Nat} :
    x ∈ priv_TreeSemanticsReduction_pathTail p k ↔ Ancestor x p ∧ k < x.length := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hi' := List.mem_range.mp hi
    refine ⟨List.take_prefix _ _,?_⟩
    simp [Nat.min_eq_left (by omega : k+1+i ≤ p.length)]; omega
  · rintro ⟨h,hlen⟩
    have hle := ancestor_length h
    apply List.mem_map.mpr
    refine ⟨x.length-k-1,List.mem_range.mpr (by omega),?_⟩
    rw [show k+1+(x.length-k-1)=x.length by omega]
    exact (priv_TreeSemanticsReduction_prefix_eq_take h).symm

theorem priv_TreeSemanticsReduction_pathTail_nodup (p : Address) (k : Nat) : (priv_TreeSemanticsReduction_pathTail p k).Nodup := by
  apply priv_TreeSemanticsReduction_nodup_map_reduction _ List.nodup_range
  intro i hi j hj e
  have hik := List.mem_range.mp hi
  have hjk := List.mem_range.mp hj
  have hle := congrArg List.length e
  simp only [List.length_take,Nat.min_eq_left (by omega : k+1+i ≤ p.length),Nat.min_eq_left (by omega : k+1+j ≤ p.length)] at hle
  omega

theorem priv_TreeSemanticsReduction_size_of_two_leaves {t : RootedTree} {p q w : Address} (hp : IsLeaf t p) (hq : IsLeaf t q)
    (h : ∀ x, IsLeaf t x → x = p ∨ x = q) (hm : Meet w p q) :
    t.vertices.length = p.length+1+(q.length-w.length) := by
  have hn : (priv_TreeSemanticsReduction_path p ++ priv_TreeSemanticsReduction_pathTail q w.length).Nodup := by
    apply priv_TreeSemanticsReduction_nodup_append_reduction (priv_TreeSemanticsReduction_path_nodup _) (priv_TreeSemanticsReduction_pathTail_nodup _ _)
    intro x hx hx'
    have hx₁ := (priv_TreeSemanticsReduction_path_mem _ _).mp hx
    have hx₂ := priv_TreeSemanticsReduction_pathTail_mem.mp hx'
    have hle := ancestor_length (hm.2.2 _ hx₁ hx₂.1)
    omega
  have he := priv_TreeSemanticsReduction_size_eq_of_vertex_sets hn (fun x => by
    rw [List.mem_append,priv_TreeSemanticsReduction_path_mem,priv_TreeSemanticsReduction_pathTail_mem]
    refine ⟨?_,fun hx => hx.elim (fun k => t.prefixClosed _ _ hp.1 k) (fun k => t.prefixClosed _ _ hq.1 k.1)⟩
    intro hx
    obtain ⟨y,hy,hxy⟩ := exists_leaf_above hx
    rcases h y hy with rfl | rfl
    · exact Or.inl hxy
    · by_cases hle : w.length < x.length
      · exact Or.inr ⟨hxy,hle⟩
      · exact Or.inl (ancestor_trans (ancestor_of_prefix_length hxy hm.2.1 (by omega)) hm.1))
  simpa [priv_TreeSemanticsReduction_path,priv_TreeSemanticsReduction_pathTail] using he

/-- The canonical tree has the same size and admits embeddings in both directions. -/
def SameShape (s t : RootedTree) : Prop := s.vertices.length = t.vertices.length ∧ Embeds s t ∧ Embeds t s

/-- Canonical reduction for the standard opening, directly from the address semantics. -/
theorem standard_opening_shapes (t : RootedTree) (hs : ¬ Embeds starTree t) (hc : ¬ Embeds combTree t) :
    (∃ n, SameShape (chainTree n) t) ∨ (∃ d a b, b ≤ a ∧ SameShape (forkTree d a b) t) := by
  classical
  obtain ⟨p,hp,_⟩ := exists_leaf_above t.root
  by_cases h : ∃ q, IsLeaf t q ∧ p ≠ q
  · obtain ⟨q,hq,hpq⟩ := h
    have honly (x : Address) (hx : IsLeaf t x) : x = p ∨ x = q := by
      by_cases hpx : x = p
      · exact Or.inl hpx
      · by_cases hqx : x = q
        · exact Or.inr hqx
        · exact ((star_or_comb_of_three_leaves hp hq hx hpq (Ne.symm hpx) (Ne.symm hqx)).elim hs hc).elim
    have build (x y : Address) (hx : IsLeaf t x) (hy : IsLeaf t y) (hne : x ≠ y)
        (honly : ∀ z, IsLeaf t z → z = x ∨ z = y) (hle : y.length ≤ x.length) :
        ∃ d a b, b ≤ a ∧ SameShape (forkTree d a b) t := by
      obtain ⟨w,hw⟩ := meet_exists x y
      have hk := priv_TreeSemanticsReduction_strictMeet_of_incomp hw (leaf_incomparable hx hy hne) (leaf_incomparable hy hx (Ne.symm hne))
      have hlt₁ : w.length < x.length := by
        have hle₁ := ancestor_length hw.1
        exact (Nat.lt_of_le_of_ne hle₁ (fun e => hk.2.1 (ancestor_eq_of_length hw.1 e)))
      have hlt₂ : w.length < y.length := by
        have hle₂ := ancestor_length hw.2.1
        exact (Nat.lt_of_le_of_ne hle₂ (fun e => hk.2.2 (ancestor_eq_of_length hw.2.1 e)))
      let a := x.length-w.length-1
      let b := y.length-w.length-1
      have hab : b ≤ a := by dsimp [a,b]; omega
      have hsz : (forkTree w.length a b).vertices.length = t.vertices.length := by
        rw [forkTree_size,priv_TreeSemanticsReduction_size_of_two_leaves hx hy honly hw]
        dsimp [a,b]; omega
      have he : Embeds (forkTree w.length a b) t := by
        apply forkTree_embeds_of_witness
        exact ⟨w,x,y,t.prefixClosed _ _ hx.1 hw.1,hx.1,hy.1,hw,Nat.le_refl _,by dsimp [a]; omega,by dsimp [b]; omega⟩
      exact ⟨w.length,a,b,hab,hsz,he,embeds_reverse_of_size_eq he hsz⟩
    rcases Nat.le_total q.length p.length with hqp | hpq'
    · exact Or.inr (build p q hp hq hpq honly hqp)
    · exact Or.inr (build q p hq hp (Ne.symm hpq) (fun z hz => (honly z hz).symm) hpq')
  · have honly (x : Address) (hx : IsLeaf t x) : x = p := by
      by_cases e : x = p
      · exact e
      · exact (h ⟨x,hx,Ne.symm e⟩).elim
    have hsz : (chainTree p.length).vertices.length = t.vertices.length := by
      rw [chainTree_size,priv_TreeSemanticsReduction_size_of_one_leaf hp honly]
    have he := chainTree_embeds_tree_iff.mpr ⟨p,hp.1,Nat.le_refl _⟩
    exact Or.inl ⟨p.length,hsz,he,embeds_reverse_of_size_eq he hsz⟩

theorem sameShape_embeds_iff {s t u v : RootedTree} (hs : SameShape s t) (hu : SameShape u v) :
    Embeds s u ↔ Embeds t v :=
  ⟨fun h => embeds_trans (embeds_trans hs.2.2 h) hu.2.1,
   fun h => embeds_trans (embeds_trans hs.2.1 h) hu.2.2⟩

/-- In the standard opening model, a chain embeds in a sorted fork exactly up to its height. -/
theorem chainTree_embeds_forkTree_iff {n t a b : Nat} (hab : b ≤ a) :
    Embeds (chainTree n) (forkTree t a b) ↔ n ≤ t+a+1 := by
  rw [chainTree_embeds_tree_iff]
  constructor
  · rintro ⟨x,hx,hl⟩
    rcases mem_forkTree.mp hx with ⟨i,hi,e⟩ | ⟨i,hi,e⟩ | ⟨i,hi,e⟩
    · rw [e,List.length_replicate] at hl; omega
    · rw [e,armAddr_length] at hl; omega
    · rw [e,armAddr_length] at hl; omega
  · intro h
    refine ⟨armAddr t 0 a,mem_forkTree.mpr (Or.inr (Or.inl ⟨a,Nat.le_refl _,rfl⟩)),?_⟩
    rw [armAddr_length]; omega

end WeakTree3

/-! === DepthOneOpening === -/
/-! Structural reduction after the three-leaf star and depth-two cherry. -/
namespace WeakTree3.DepthOneOpening

/-- All branching vertices lie at the root or one edge below it. -/
theorem fork_depth {t : RootedTree} (avoid : ¬ Embeds (forkTree 2 0 0) t)
    {w u v : Address} (hu : u ∈ t.vertices) (hv : v ∈ t.vertices)
    (hm : StrictMeet w u v) : w.length ≤ 1 := by
  apply Nat.le_of_not_gt
  intro h
  have hu' := ancestor_length hm.1.1
  have hv' := ancestor_length hm.1.2.1
  have su : w.length < u.length := by
    exact Nat.lt_of_le_of_ne hu' (fun e => hm.2.1 (ancestor_eq_of_length hm.1.1 e))
  have sv : w.length < v.length := by
    exact Nat.lt_of_le_of_ne hv' (fun e => hm.2.2 (ancestor_eq_of_length hm.1.2.1 e))
  exact avoid (forkTree_embeds_of_witness ⟨w,u,v,t.prefixClosed w u hu hm.1.1,hu,hv,hm.1,by omega,by omega,by omega⟩)

/-- Taking the descendants of an existing child and removing its initial label. -/
def branch (t : RootedTree) (i : Nat) (hi : [i] ∈ t.vertices) : RootedTree where
  vertices := t.vertices.filterMap fun x => match x with
    | j :: xs => if j = i then some xs else none
    | [] => none
  nodup := by
    have h : ∀ (l : List Address), l.Nodup →
        (l.filterMap fun x => match x with
          | j :: xs => if j = i then some xs else none
          | [] => none).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        have hh := List.nodup_cons.mp hl
        cases x with
        | nil => simpa using ih hh.2
        | cons j ys =>
          by_cases e : j = i
          · subst j
            simp only [List.filterMap_cons, if_pos, List.nodup_cons]
            refine ⟨?_, ih hh.2⟩
            intro hm
            obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp hm
            cases z with
            | nil => simp at he
            | cons k zs =>
              by_cases e : k = i
              · subst k
                simp at he
                subst zs
                exact hh.1 hz
              · simp [e] at he
          · simpa [e] using ih hh.2
    exact h _ t.nodup
  root := List.mem_filterMap.mpr ⟨[i],hi,by simp⟩
  prefixClosed := by
    intro u v hv huv
    obtain ⟨x,hx,he⟩ := List.mem_filterMap.mp hv
    cases x with
    | nil => simp at he
    | cons j ys =>
      by_cases e : j = i
      · subst j
        simp at he
        subst ys
        exact List.mem_filterMap.mpr ⟨i::u, t.prefixClosed _ _ hx (⟨(Classical.choose huv), by simp [Classical.choose_spec huv]⟩),by simp⟩
      · simp [e] at he

@[simp] theorem mem_branch {t : RootedTree} {i : Nat} {hi : [i] ∈ t.vertices} {x : Address} :
    x ∈ (branch t i hi).vertices ↔ i::x ∈ t.vertices := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp h
    cases y with
    | nil => simp at he
    | cons j ys =>
      by_cases e : j = i
      · subst j
        simp at he
        simpa [he] using hy
      · simp [e] at he
  · intro h
    exact List.mem_filterMap.mpr ⟨i::x,h,by simp⟩

theorem branch_embeds {t : RootedTree} {i : Nat} (hi : [i] ∈ t.vertices) :
    Embeds (branch t i hi) t := by
  refine ⟨fun x => ⟨i :: x.val, mem_branch.mp x.property⟩, ?_, ?_⟩
  · intro u v e
    apply Subtype.ext
    exact (List.cons.inj (congrArg Subtype.val e)).2
  · intro w u v h
    exact meet_prepend (p := [i]) h

/-- The children in an original branch may branch, but their subtrees cannot. -/
theorem branch_fork_at_root {t : RootedTree} {i : Nat} (hi : [i] ∈ t.vertices)
    (avoid : ¬ Embeds (forkTree 2 0 0) t) {w u v : Address}
    (hu : u ∈ (branch t i hi).vertices) (hv : v ∈ (branch t i hi).vertices)
    (hm : StrictMeet w u v) : w = [] := by
  have hm' : StrictMeet (i::w) (i::u) (i::v) :=
    ⟨meet_prepend (p := [i]) hm.1, fun e => hm.2.1 (List.cons.inj e).2,
      fun e => hm.2.2 (List.cons.inj e).2⟩
  have hh := fork_depth avoid (mem_branch.mp hu) (mem_branch.mp hv) hm'
  cases w with
  | nil => rfl
  | cons a as => simp at hh

theorem priv_DepthOneOpening_strict_singletons {a b : Nat} (h : a ≠ b) : StrictMeet [] [a] [b] :=
  ⟨meet_diverge (p := []) (l := []) (r := []) h, by simp, by simp⟩

/-- Avoiding the star forces at most two distinct root children. This lemma
applies to an arbitrary rooted subtree via `branch_embeds`. -/
theorem no_three_children {t : RootedTree} (avoid : ¬ Embeds starTree t)
    {i j k : Nat} (hi : [i] ∈ t.vertices) (hj : [j] ∈ t.vertices) (hk : [k] ∈ t.vertices)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False :=
  avoid (star_embeds_of_meet3 t.root hi hj hk (priv_DepthOneOpening_strict_singletons hij)
    (priv_DepthOneOpening_strict_singletons hik) (priv_DepthOneOpening_strict_singletons hjk))

end WeakTree3.DepthOneOpening

/-! === DepthOneOpeningGraft === -/
namespace WeakTree3.DepthOneOpening

theorem priv_DepthOneOpeningGraft_ndAppend {α : Type} {l r : List α} (hl : l.Nodup) (hr : r.Nodup)
    (hd : ∀ a ∈ l, a ∉ r) : (l ++ r).Nodup := by
  induction l with
  | nil => simpa using hr
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hl
    apply List.nodup_cons.mpr
    exact ⟨fun h => (List.mem_append.mp h).elim hx (hd x (by simp)),
      ih hxs (fun a ha => hd a (by simp [ha]))⟩

/-- Glue two trees onto a new root, using distinct child labels. -/
def graft (s t : RootedTree) : RootedTree where
  vertices := [] :: (s.vertices.map (1 :: ·) ++ t.vertices.map (2 :: ·))
  nodup := by
    simp only [List.nodup_cons, List.mem_append, List.mem_map]
    refine ⟨by simp, ?_⟩
    apply priv_DepthOneOpeningGraft_ndAppend
    · change List.Pairwise (fun a b : Address => a ≠ b) _
      rw [List.pairwise_map]
      exact s.nodup.imp (fun hn e => hn (List.cons.inj e).2)
    · change List.Pairwise (fun a b : Address => a ≠ b) _
      rw [List.pairwise_map]
      exact t.nodup.imp (fun hn e => hn (List.cons.inj e).2)
    · intro x hx hy
      obtain ⟨u,_,e⟩ := List.mem_map.mp hx
      obtain ⟨v,_,f⟩ := List.mem_map.mp hy
      have h := (List.cons.inj (e.trans f.symm)).1
      omega
  root := by simp
  prefixClosed := by
    intro u v hv huv
    rcases List.mem_cons.mp hv with rfl | hv
    · have len := ancestor_length huv
      have : u = [] := List.length_eq_zero_iff.mp (by simpa using len)
      subst u
      simp
    · cases u with
      | nil => simp
      | cons i us =>
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
          obtain ⟨tl, he⟩ := huv
          have hh := List.cons.inj he
          rw [hh.1]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr
            ⟨us, s.prefixClosed _ _ hw ⟨tl,hh.2⟩, rfl⟩))
        · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
          obtain ⟨tl, he⟩ := huv
          have hh := List.cons.inj he
          rw [hh.1]
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
            ⟨us, t.prefixClosed _ _ hw ⟨tl,hh.2⟩, rfl⟩))

theorem mem_graft {s t : RootedTree} {x : Address} : x ∈ (graft s t).vertices ↔
    x = [] ∨ (∃ y ∈ s.vertices, x = 1 :: y) ∨ (∃ y ∈ t.vertices, x = 2 :: y) := by
  simp only [graft,List.mem_cons,List.mem_append,List.mem_map]
  constructor <;> rintro (e | ⟨y,hy,e⟩ | ⟨y,hy,e⟩)
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨y,hy,e.symm⟩)
  · exact Or.inr (Or.inr ⟨y,hy,e.symm⟩)
  · exact Or.inl e
  · exact Or.inr (Or.inl ⟨y,hy,e.symm⟩)
  · exact Or.inr (Or.inr ⟨y,hy,e.symm⟩)

@[simp] theorem graft_size (s t : RootedTree) :
    (graft s t).vertices.length = 1 + s.vertices.length + t.vertices.length := by
  simp [graft]; omega

def priv_DepthOneOpeningGraft_graftMap {s t r : RootedTree} {i j : Nat}
    {hi : [i] ∈ r.vertices} {hj : [j] ∈ r.vertices}
    (f : Node s → Node (branch r i hi)) (g : Node t → Node (branch r j hj)) (x : Address) : Address :=
  match x with
  | 1 :: y => if h : y ∈ s.vertices then i :: (f ⟨y,h⟩).val else []
  | 2 :: y => if h : y ∈ t.vertices then j :: (g ⟨y,h⟩).val else []
  | _ => []

/-- Branch embeddings can be grafted onto the existing root of the target. -/
theorem graft_embeds_of_branches {s t r : RootedTree} {i j : Nat}
    (hi : [i] ∈ r.vertices) (hj : [j] ∈ r.vertices) (hne : i ≠ j)
    (es : Embeds s (branch r i hi)) (et : Embeds t (branch r j hj)) : Embeds (graft s t) r := by
  obtain ⟨f,hfi,hfm⟩ := es
  obtain ⟨g,hgi,hgm⟩ := et
  let F := priv_DepthOneOpeningGraft_graftMap f g
  have Fr : F [] = [] := rfl
  have Fs (x : Node s) : F (1 :: x.val) = i :: (f x).val := by simp [F,priv_DepthOneOpeningGraft_graftMap,x.property]
  have Ft (x : Node t) : F (2 :: x.val) = j :: (g x).val := by simp [F,priv_DepthOneOpeningGraft_graftMap,x.property]
  have Fm : ∀ x ∈ (graft s t).vertices, F x ∈ r.vertices := by
    intro x hx
    rcases mem_graft.mp hx with rfl | ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · exact r.root
    · rw [Fs ⟨y,hy⟩]; exact mem_branch.mp (f ⟨y,hy⟩).property
    · rw [Ft ⟨y,hy⟩]; exact mem_branch.mp (g ⟨y,hy⟩).property
  refine ⟨fun x => ⟨F x.val,Fm _ x.property⟩,?_,?_⟩
  · intro x y h
    have he : F x.val = F y.val := congrArg Subtype.val h
    apply Subtype.ext
    rcases mem_graft.mp x.property with hx | ⟨u,hu,hx⟩ | ⟨u,hu,hx⟩ <;>
      rcases mem_graft.mp y.property with hy | ⟨v,hv,hy⟩ | ⟨v,hv,hy⟩ <;>
      rw [hx,hy] at he ⊢
    · rw [Fr,Fs ⟨v,hv⟩] at he; cases he
    · rw [Fr,Ft ⟨v,hv⟩] at he; cases he
    · rw [Fs ⟨u,hu⟩,Fr] at he; cases he
    · rw [Fs ⟨u,hu⟩,Fs ⟨v,hv⟩] at he
      have e := hfi ⟨u,hu⟩ ⟨v,hv⟩ (Subtype.ext (List.cons.inj he).2)
      exact congrArg (fun z : Node s => 1 :: z.val) e
    · rw [Fs ⟨u,hu⟩,Ft ⟨v,hv⟩] at he
      exact (hne (List.cons.inj he).1).elim
    · rw [Ft ⟨u,hu⟩,Fr] at he; cases he
    · rw [Ft ⟨u,hu⟩,Fs ⟨v,hv⟩] at he
      exact (hne (List.cons.inj he).1.symm).elim
    · rw [Ft ⟨u,hu⟩,Ft ⟨v,hv⟩] at he
      have e := hgi ⟨u,hu⟩ ⟨v,hv⟩ (Subtype.ext (List.cons.inj he).2)
      exact congrArg (fun z : Node t => 2 :: z.val) e
  · intro w x y hm
    change Meet (F w.val) (F x.val) (F y.val)
    have mode {p x y : Address} (h : Meet w.val x y) (k : Meet p x y)
        (h' : Meet (F p) (F x) (F y)) : Meet (F w.val) (F x) (F y) := by
      rw [meet_unique h k]; exact h'
    rcases mem_graft.mp x.property with hx | ⟨u,hu,hx⟩ | ⟨u,hu,hx⟩ <;>
      rcases mem_graft.mp y.property with hy | ⟨v,hv,hy⟩ | ⟨v,hv,hy⟩ <;>
      rw [hx,hy] at hm ⊢
    · apply mode hm (meet_of_ancestor (ancestor_nil _))
      rw [Fr]; exact meet_of_ancestor (ancestor_nil _)
    · apply mode hm (meet_of_ancestor (ancestor_nil _))
      rw [Fr]; exact meet_of_ancestor (ancestor_nil _)
    · apply mode hm (meet_of_ancestor (ancestor_nil _))
      rw [Fr]; exact meet_of_ancestor (ancestor_nil _)
    · apply mode hm (meet_comm (meet_of_ancestor (ancestor_nil _)))
      rw [Fr]; exact meet_comm (meet_of_ancestor (ancestor_nil _))
    · obtain ⟨p,hp⟩ := meet_exists u v
      apply mode hm (meet_prepend (p := [1]) hp)
      have hpv := s.prefixClosed p u hu hp.1
      change Meet (F (1 :: p)) (F (1 :: u)) (F (1 :: v))
      rw [Fs ⟨p,hpv⟩,Fs ⟨u,hu⟩,Fs ⟨v,hv⟩]
      exact meet_prepend (p := [i]) (hfm ⟨p,hpv⟩ ⟨u,hu⟩ ⟨v,hv⟩ hp)
    · apply mode hm (meet_diverge (p := []) (by decide : 1 ≠ 2))
      rw [Fr,Fs ⟨u,hu⟩,Ft ⟨v,hv⟩]
      exact meet_diverge (p := []) hne
    · apply mode hm (meet_comm (meet_of_ancestor (ancestor_nil _)))
      rw [Fr]; exact meet_comm (meet_of_ancestor (ancestor_nil _))
    · apply mode hm (meet_diverge (p := []) (by decide : 2 ≠ 1))
      rw [Fr,Ft ⟨u,hu⟩,Fs ⟨v,hv⟩]
      exact meet_diverge (p := []) (Ne.symm hne)
    · obtain ⟨p,hp⟩ := meet_exists u v
      apply mode hm (meet_prepend (p := [2]) hp)
      have hpv := t.prefixClosed p u hu hp.1
      change Meet (F (2 :: p)) (F (2 :: u)) (F (2 :: v))
      rw [Ft ⟨p,hpv⟩,Ft ⟨u,hu⟩,Ft ⟨v,hv⟩]
      exact meet_prepend (p := [j]) (hgm ⟨p,hpv⟩ ⟨u,hu⟩ ⟨v,hv⟩ hp)

theorem priv_DepthOneOpeningGraft_ndSubsetLength {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (hs : l ⊆ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    have hm : a ∈ r := hs (by simp)
    have hle := ih (List.nodup_cons.mp hl).2 (hr.erase a) (by
      intro x hx
      exact (hr.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hl).1 (e ▸ hx), hs (by simp [hx])⟩)
    rw [List.length_erase_of_mem hm] at hle
    have hpos := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

theorem priv_DepthOneOpeningGraft_ndLengthEq {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ r) : l.length = r.length :=
  Nat.le_antisymm (priv_DepthOneOpeningGraft_ndSubsetLength hl hr (fun _ hx => (h _).mp hx))
    (priv_DepthOneOpeningGraft_ndSubsetLength hr hl (fun _ hx => (h _).mpr hx))

theorem priv_DepthOneOpeningGraft_member_child {r : RootedTree} {i : Nat} {x : Address}
    (h : i :: x ∈ r.vertices) : [i] ∈ r.vertices := r.prefixClosed _ _ h ⟨x,rfl⟩

theorem size_two_branches {r : RootedTree} {i j : Nat}
    (hi : [i] ∈ r.vertices) (hj : [j] ∈ r.vertices) (hne : i ≠ j)
    (all : ∀ k, [k] ∈ r.vertices → k = i ∨ k = j) :
    r.vertices.length = 1 + (branch r i hi).vertices.length + (branch r j hj).vertices.length := by
  let a := (branch r i hi).vertices.map (i :: ·)
  let b := (branch r j hj).vertices.map (j :: ·)
  have an : a.Nodup := by
    change List.Pairwise (fun x y : Address => x ≠ y) _
    rw [List.pairwise_map]
    exact (branch r i hi).nodup.imp (fun h e => h (List.cons.inj e).2)
  have bn : b.Nodup := by
    change List.Pairwise (fun x y : Address => x ≠ y) _
    rw [List.pairwise_map]
    exact (branch r j hj).nodup.imp (fun h e => h (List.cons.inj e).2)
  have dn : ∀ x ∈ a, x ∉ b := by
    intro x hx hy
    obtain ⟨u,_,hu⟩ := List.mem_map.mp hx
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hy
    exact hne (List.cons.inj (hu.trans hv.symm)).1
  have nd : ([] :: (a++b)).Nodup := List.nodup_cons.mpr ⟨by simp [a,b],priv_DepthOneOpeningGraft_ndAppend an bn dn⟩
  have mem : ∀ x, x ∈ r.vertices ↔ x ∈ [] :: (a++b) := by
    intro x
    constructor
    · intro hx
      cases x with
      | nil => simp
      | cons k xs =>
        rcases all k (priv_DepthOneOpeningGraft_member_child hx) with e | e
        · subst k
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨xs,mem_branch.mpr hx,rfl⟩))
        · subst k
          exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨xs,mem_branch.mpr hx,rfl⟩))
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact r.root
      · rcases List.mem_append.mp h with h | h
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h; exact mem_branch.mp hu
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h; exact mem_branch.mp hu
  rw [priv_DepthOneOpeningGraft_ndLengthEq r.nodup nd mem]
  simp [a,b]; omega

theorem size_single_branch {r : RootedTree} {i : Nat} (hi : [i] ∈ r.vertices)
    (all : ∀ k, [k] ∈ r.vertices → k = i) :
    r.vertices.length = 1 + (branch r i hi).vertices.length := by
  let a := (branch r i hi).vertices.map (i :: ·)
  have an : a.Nodup := by
    change List.Pairwise (fun x y : Address => x ≠ y) _
    rw [List.pairwise_map]
    exact (branch r i hi).nodup.imp (fun h e => h (List.cons.inj e).2)
  have nd : ([] :: a).Nodup := List.nodup_cons.mpr ⟨by simp [a],an⟩
  have mem : ∀ x, x ∈ r.vertices ↔ x ∈ [] :: a := by
    intro x
    constructor
    · intro hx
      cases x with
      | nil => simp
      | cons k xs =>
        have e := all k (priv_DepthOneOpeningGraft_member_child hx)
        subst k
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨xs,mem_branch.mpr hx,rfl⟩)
    · intro h
      rcases List.mem_cons.mp h with rfl | h
      · exact r.root
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h; exact mem_branch.mp hu
  rw [priv_DepthOneOpeningGraft_ndLengthEq r.nodup nd mem]
  simp [a]; omega

theorem graft_sameShape_of_branches {s t r : RootedTree} {i j : Nat}
    (hi : [i] ∈ r.vertices) (hj : [j] ∈ r.vertices) (hne : i ≠ j)
    (all : ∀ k, [k] ∈ r.vertices → k = i ∨ k = j)
    (es : SameShape s (branch r i hi)) (et : SameShape t (branch r j hj)) :
    SameShape (graft s t) r := by
  have h := graft_embeds_of_branches hi hj hne es.2.1 et.2.1
  have sz : (graft s t).vertices.length = r.vertices.length := by
    rw [graft_size,es.1,et.1,size_two_branches hi hj hne all]
  exact ⟨sz,h,embeds_reverse_of_size_eq h sz⟩

theorem graft_child_mem_left (s t : RootedTree) : [1] ∈ (graft s t).vertices :=
  mem_graft.mpr (Or.inr (Or.inl ⟨[],s.root,rfl⟩))

theorem graft_child_mem_right (s t : RootedTree) : [2] ∈ (graft s t).vertices :=
  mem_graft.mpr (Or.inr (Or.inr ⟨[],t.root,rfl⟩))

theorem graft_mono {s t u v : RootedTree} (h₁ : Embeds s u) (h₂ : Embeds t v) :
    Embeds (graft s t) (graft u v) := by
  apply graft_embeds_of_branches (graft_child_mem_left u v) (graft_child_mem_right u v) (by decide)
  · exact embeds_trans h₁ (embeds_of_vertex_subset (fun _ hx => mem_branch.mpr
      (mem_graft.mpr (Or.inr (Or.inl ⟨_,hx,rfl⟩)))))
  · exact embeds_trans h₂ (embeds_of_vertex_subset (fun _ hx => mem_branch.mpr
      (mem_graft.mpr (Or.inr (Or.inr ⟨_,hx,rfl⟩)))))

theorem graft_mono_swap {s t u v : RootedTree} (h₁ : Embeds s v) (h₂ : Embeds t u) :
    Embeds (graft s t) (graft u v) := by
  apply graft_embeds_of_branches (graft_child_mem_right u v) (graft_child_mem_left u v) (by decide)
  · exact embeds_trans h₁ (embeds_of_vertex_subset (fun _ hx => mem_branch.mpr
      (mem_graft.mpr (Or.inr (Or.inr ⟨_,hx,rfl⟩)))))
  · exact embeds_trans h₂ (embeds_of_vertex_subset (fun _ hx => mem_branch.mpr
      (mem_graft.mpr (Or.inr (Or.inl ⟨_,hx,rfl⟩)))))

theorem graft_mem_left {s t : RootedTree} {x : Address} (hx : x ∈ s.vertices) :
    1 :: x ∈ (graft s t).vertices := mem_graft.mpr (Or.inr (Or.inl ⟨x,hx,rfl⟩))

theorem graft_mem_right {s t : RootedTree} {x : Address} (hx : x ∈ t.vertices) :
    2 :: x ∈ (graft s t).vertices := mem_graft.mpr (Or.inr (Or.inr ⟨x,hx,rfl⟩))

theorem embeds_refl (s : RootedTree) : Embeds s s := embeds_of_vertex_subset (fun _ h => h)

theorem graft_embed_positive_left {d a b : Nat} {s t : RootedTree} (hd : d ≤ 1)
    (h : Embeds (forkTree 0 a b) s) : Embeds (forkTree d a b) (graft s t) := by
  obtain ⟨w,u,v,hw,hu,hv,hm,_,ha,hb⟩ := forkTree_embeds_witness_iff.mp h
  exact forkTree_embeds_of_witness ⟨1::w,1::u,1::v,graft_mem_left hw,graft_mem_left hu,graft_mem_left hv,
    meet_prepend (p:=[1]) hm,by simp; omega,by simp; omega,by simp; omega⟩

theorem graft_embed_positive_right {d a b : Nat} {s t : RootedTree} (hd : d ≤ 1)
    (h : Embeds (forkTree 0 a b) t) : Embeds (forkTree d a b) (graft s t) := by
  obtain ⟨w,u,v,hw,hu,hv,hm,_,ha,hb⟩ := forkTree_embeds_witness_iff.mp h
  exact forkTree_embeds_of_witness ⟨2::w,2::u,2::v,graft_mem_right hw,graft_mem_right hu,graft_mem_right hv,
    meet_prepend (p:=[2]) hm,by simp; omega,by simp; omega,by simp; omega⟩

end WeakTree3.DepthOneOpening

/-! === DepthOneOpeningShapes === -/
namespace WeakTree3.DepthOneOpening

theorem priv_DepthOneOpeningShapes_comb_strict_depth {r : RootedTree}
    (depth : ∀ {w u v : Address}, u ∈ r.vertices → v ∈ r.vertices → StrictMeet w u v → w = []) :
    ¬ Embeds combTree r := by
  rintro ⟨f,hi,hm⟩
  let a : Node combTree := ⟨[],by decide⟩
  let b : Node combTree := ⟨[1],by decide⟩
  let c : Node combTree := ⟨[2],by decide⟩
  let x : Node combTree := ⟨[2,1],by decide⟩
  let y : Node combTree := ⟨[2,2],by decide⟩
  have h₁ : StrictMeet a.val b.val c.val :=
    ⟨meet_diverge (p:=[]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2), by decide, by decide⟩
  have h₂ : StrictMeet c.val x.val y.val :=
    ⟨meet_diverge (p:=[2]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2), by decide, by decide⟩
  have e₁ := depth (f b).property (f c).property (embed_preserves_strictMeet hi hm h₁)
  have e₂ := depth (f x).property (f y).property (embed_preserves_strictMeet hi hm h₂)
  have e := hi a c (Subtype.ext (e₁.trans e₂.symm))
  exact (by decide : a ≠ c) e

/-- The rooted subtree at a child is either a chain or a root fork. -/
theorem branch_shape {t : RootedTree} {i : Nat} (hi : [i] ∈ t.vertices)
    (hs : ¬ Embeds starTree t) (hf : ¬ Embeds (forkTree 2 0 0) t) :
    (∃ n, SameShape (chainTree n) (branch t i hi)) ∨
    ∃ a b, b ≤ a ∧ SameShape (forkTree 0 a b) (branch t i hi) := by
  have star' : ¬ Embeds starTree (branch t i hi) := fun h => hs (embeds_trans h (branch_embeds hi))
  have comb' := priv_DepthOneOpeningShapes_comb_strict_depth (r:= branch t i hi) (fun u v hm => branch_fork_at_root hi hf u v hm)
  rcases standard_opening_shapes _ star' comb' with h | ⟨d,a,b,hab,h⟩
  · exact Or.inl h
  · have ⟨w,u,v,_,hum,hvm,hm,hd,ha,hb⟩ := forkTree_embeds_witness_iff.mp h.2.1
    have hw := branch_fork_at_root hi hf hum hvm ⟨hm, by intro e; subst u; omega,
      by intro e; subst v; omega⟩
    have e : d = 0 := by simpa [hw] using hd
    subst d
    exact Or.inr ⟨a,b,hab,h⟩

/-- Canonical comb: root, one fork child, and one chain child. Parameters
are zero-based: the fork arms have `a+1`, `b+1` edges, and the external
arm has `c+1` edges. -/
def comb (a b c : Nat) : RootedTree := graft (forkTree 0 a b) (chainTree c)

/-- Canonical two-fork tree, with a fork in each child subtree. -/
def double (a b c d : Nat) : RootedTree := graft (forkTree 0 a b) (forkTree 0 c d)

@[simp] theorem comb_size (a b c : Nat) : (comb a b c).vertices.length = a+b+c+5 := by
  simp [comb]; omega
@[simp] theorem double_size (a b c d : Nat) : (double a b c d).vertices.length = a+b+c+d+7 := by
  simp [double]; omega

theorem priv_DepthOneOpeningShapes_member_child {r : RootedTree} {i : Nat} {x : Address}
    (h : i :: x ∈ r.vertices) : [i] ∈ r.vertices := r.prefixClosed _ _ h ⟨x,rfl⟩

theorem priv_DepthOneOpeningShapes_one_branch_chain {r : RootedTree} {i n : Nat} (hi : [i] ∈ r.vertices)
    (all : ∀ k, [k] ∈ r.vertices → k = i)
    (h : SameShape (chainTree n) (branch r i hi)) : SameShape (chainTree (n+1)) r := by
  have ⟨x,hx,hn⟩ := chainTree_embeds_tree_iff.mp h.2.1
  have he : Embeds (chainTree (n+1)) r := chainTree_embeds_tree_iff.mpr ⟨i::x,mem_branch.mp hx,by simpa using Nat.succ_le_succ hn⟩
  have sz := size_single_branch hi all
  have hs := h.1
  simp only [chainTree_size] at hs
  have sz' : (chainTree (n+1)).vertices.length = r.vertices.length := by simp; omega
  exact ⟨sz',he,embeds_reverse_of_size_eq he sz'⟩

theorem priv_DepthOneOpeningShapes_one_branch_fork {r : RootedTree} {i a b : Nat} (hi : [i] ∈ r.vertices)
    (all : ∀ k, [k] ∈ r.vertices → k = i)
    (h : SameShape (forkTree 0 a b) (branch r i hi)) : SameShape (forkTree 1 a b) r := by
  have ⟨w,u,v,hw,hu,hv,hm,_,ha,hb⟩ := forkTree_embeds_witness_iff.mp h.2.1
  have he : Embeds (forkTree 1 a b) r := forkTree_embeds_of_witness
    ⟨i::w,i::u,i::v,mem_branch.mp hw,mem_branch.mp hu,mem_branch.mp hv,
      meet_prepend (p := [i]) hm,by simp,by simp; omega,
      by simp; omega⟩
  have sz := size_single_branch hi all
  have hs := h.1
  simp only [forkTree_size] at hs
  have sz' : (forkTree 1 a b).vertices.length = r.vertices.length := by simp; omega
  exact ⟨sz',he,embeds_reverse_of_size_eq he sz'⟩

theorem priv_DepthOneOpeningShapes_two_branches_chain {r : RootedTree} {i j a b : Nat}
    (hi : [i] ∈ r.vertices) (hj : [j] ∈ r.vertices) (hne : i ≠ j)
    (all : ∀ k, [k] ∈ r.vertices → k = i ∨ k = j)
    (ha : SameShape (chainTree a) (branch r i hi))
    (hb : SameShape (chainTree b) (branch r j hj)) : SameShape (forkTree 0 a b) r := by
  have ⟨x,hx,hxa⟩ := chainTree_embeds_tree_iff.mp ha.2.1
  have ⟨y,hy,hyb⟩ := chainTree_embeds_tree_iff.mp hb.2.1
  have he : Embeds (forkTree 0 a b) r := forkTree_embeds_of_witness
    ⟨[],i::x,j::y,r.root,mem_branch.mp hx,mem_branch.mp hy,
      meet_diverge (p:=[]) hne,by simp,by simp; omega,by simp; omega⟩
  have sz := size_two_branches hi hj hne all
  have hsa := ha.1
  have hsb := hb.1
  simp only [chainTree_size] at hsa hsb
  have sz' : (forkTree 0 a b).vertices.length = r.vertices.length := by simp; omega
  exact ⟨sz',he,embeds_reverse_of_size_eq he sz'⟩

theorem priv_DepthOneOpeningShapes_size_no_children {t : RootedTree} (h : ∀ i, [i] ∉ t.vertices) :
    t.vertices = [[]] := by
  cases ht : t.vertices with
  | nil => have e := t.root; simp [ht] at e
  | cons a as =>
    have zero (x : Address) (hx : x ∈ t.vertices) : x = [] := by
      cases x with
      | nil => rfl
      | cons i xs => exact (h i (priv_DepthOneOpeningShapes_member_child hx)).elim
    have ea : a = [] := zero a (by simp [ht])
    subst a
    cases as with
    | nil => rfl
    | cons a as =>
      have ea : a = [] := zero a (by simp [ht])
      subst a
      have hn := t.nodup
      simp [ht] at hn

theorem shapes (t : RootedTree) (hs : ¬ Embeds starTree t) (hf : ¬ Embeds (forkTree 2 0 0) t) :
    (∃ n, SameShape (chainTree n) t) ∨
    (∃ d a b, d ≤ 1 ∧ b ≤ a ∧ SameShape (forkTree d a b) t) ∨
    (∃ a b c, b ≤ a ∧ SameShape (comb a b c) t) ∨
    (∃ a b c d, b ≤ a ∧ d ≤ c ∧ SameShape (double a b c d) t) := by
  classical
  by_cases h : ∃ i, [i] ∈ t.vertices
  · obtain ⟨i,hi⟩ := h
    by_cases h' : ∃ j, i ≠ j ∧ [j] ∈ t.vertices
    · obtain ⟨j,hne,hj⟩ := h'
      have all k (hk : [k] ∈ t.vertices) : k = i ∨ k = j := by
        by_cases ei : k = i
        · exact Or.inl ei
        · by_cases ej : k = j
          · exact Or.inr ej
          · exact (no_three_children hs hi hj hk hne (Ne.symm ei) (Ne.symm ej)).elim
      have sw k (hk : [k] ∈ t.vertices) : k = j ∨ k = i := (all k hk).symm
      rcases branch_shape hi hs hf with ⟨a,ha⟩ | ⟨a,b,hab,ha⟩ <;>
        rcases branch_shape hj hs hf with ⟨c,hc⟩ | ⟨c,d,hcd,hc⟩
      · rcases Nat.le_total c a with h | h
        · exact Or.inr (Or.inl ⟨0,a,c,by decide,h,priv_DepthOneOpeningShapes_two_branches_chain hi hj hne all ha hc⟩)
        · exact Or.inr (Or.inl ⟨0,c,a,by decide,h,priv_DepthOneOpeningShapes_two_branches_chain hj hi hne.symm sw hc ha⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨c,d,a,hcd,graft_sameShape_of_branches hj hi hne.symm sw hc ha⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨a,b,c,hab,graft_sameShape_of_branches hi hj hne all ha hc⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a,b,c,d,hab,hcd,graft_sameShape_of_branches hi hj hne all ha hc⟩))
    · have all k (hk : [k] ∈ t.vertices) : k = i := by
        by_cases e : k = i
        · exact e
        · exact (h' ⟨k,Ne.symm e,hk⟩).elim
      rcases branch_shape hi hs hf with ⟨a,ha⟩ | ⟨a,b,hab,ha⟩
      · exact Or.inl ⟨a+1,priv_DepthOneOpeningShapes_one_branch_chain hi all ha⟩
      · exact Or.inr (Or.inl ⟨1,a,b,by decide,hab,priv_DepthOneOpeningShapes_one_branch_fork hi all ha⟩)
  · have hl := priv_DepthOneOpeningShapes_size_no_children (fun i hi => h ⟨i,hi⟩)
    have he : Embeds (chainTree 0) t := chainTree_embeds_tree_iff.mpr ⟨[],t.root,by simp⟩
    have hz : (chainTree 0).vertices.length = t.vertices.length := by simp [hl]
    exact Or.inl ⟨0,hz,he,embeds_reverse_of_size_eq he hz⟩

end WeakTree3.DepthOneOpening

/-! === DepthOneOpeningNormalize === -/
namespace WeakTree3.DepthOneOpening

/-- Exhaustive size-six shapes in the depth-one case. Zero-based parameters. -/
inductive Third where
  | chain | rootLong | rootBalanced | childLong | childBalanced | combOuter | combInner
  deriving DecidableEq, Repr

def Third.tree : Third → RootedTree
  | .chain => chainTree 5
  | .rootLong => forkTree 0 3 0
  | .rootBalanced => forkTree 0 2 1
  | .childLong => forkTree 1 2 0
  | .childBalanced => forkTree 1 1 1
  | .combOuter => comb 0 0 1
  | .combInner => comb 1 0 0

theorem Third.size (s : Third) : s.tree.vertices.length = 6 := by cases s <;> decide

/-- Normalize the third move by extension without needing to enumerate the
labels of its children. All seven representatives have size exactly six. -/
theorem third_embeds_representative (t : RootedTree)
    (hs : ¬ Embeds starTree t) (hf : ¬ Embeds (forkTree 2 0 0) t)
    (sz : t.vertices.length ≤ 6) : ∃ s : Third, Embeds t s.tree := by
  rcases shapes t hs hf with ⟨n,h⟩ | ⟨d,a,b,hd,hab,h⟩ | ⟨a,b,c,hab,h⟩ | ⟨a,b,c,d,hab,hcd,h⟩
  · refine ⟨.chain,embeds_trans h.2.2 (chainTree_embeds_iff.mpr ?_)⟩
    have e := h.1
    simp only [chainTree_size] at e
    omega
  · have e := h.1
    simp only [forkTree_size] at e
    have hd' : d = 0 ∨ d = 1 := by omega
    have hh : d+a+b ≤ 3 := by omega
    rcases hd' with rfl | rfl
    · by_cases hb : b = 0
      · exact ⟨.rootLong,embeds_trans h.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
          ⟨by decide,by omega,by omega⟩)⟩
      · exact ⟨.rootBalanced,embeds_trans h.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
          ⟨by decide,by omega,by omega⟩)⟩
    · by_cases hb : b = 0
      · exact ⟨.childLong,embeds_trans h.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
          ⟨by decide,by omega,by omega⟩)⟩
      · exact ⟨.childBalanced,embeds_trans h.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
          ⟨by decide,by omega,by omega⟩)⟩
  · have e := h.1
    simp only [comb_size] at e
    by_cases hc : c = 0
    · exact ⟨.combInner,embeds_trans h.2.2 (graft_mono
        ((forkTree_embeds_iff hab (show 0 ≤ 1 by decide)).mpr ⟨by decide,by omega,by omega⟩)
        (chainTree_embeds_iff.mpr (show c ≤ 0 by omega)))⟩
    · exact ⟨.combOuter,embeds_trans h.2.2 (graft_mono
        ((forkTree_embeds_iff hab (show 0 ≤ 0 by decide)).mpr ⟨by decide,by omega,by omega⟩)
        (chainTree_embeds_iff.mpr (show c ≤ 1 by omega)))⟩
  · have e := h.1
    simp only [double_size] at e
    omega

end WeakTree3.DepthOneOpening

/-! === DepthModel === -/
namespace WeakTree3.DepthModel
open CertificateSemantics

/-- Either one below-root fork with no other root branch (`p`), a root comb
(`c`), or a root with forks in both branches (`d`). Parameters count the
variable path lengths; the same table serves the two related tree families. -/
inductive Move where
  | p (a : Nat)
  | c (a z : Nat)
  | d (a b : Nat)
  deriving DecidableEq, Hashable

instance : BEq Move := ⟨fun x y => decide (x = y)⟩
instance : LawfulBEq Move where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def Valid : Move → Prop
  | .p a => 1 ≤ a
  | .c a z => 1 ≤ a ∧ 1 ≤ z
  | .d a b => 1 ≤ b ∧ b ≤ a

def size : Move → Nat
  | .p a => a+3
  | .c a z => a+z+3
  | .d a b => a+b+5

def code : Move → Nat × Nat × Nat
  | .p a => (0,a,0)
  | .c a z => (1,a,z)
  | .d a b => (2,a,b)

def Below : Move → Move → Prop
  | .p a, .p x | .p a, .c x _ | .p a, .d x _ => a ≤ x
  | .c a z, .c x y => a ≤ x ∧ z ≤ y
  | .c a z, .d x y => (a ≤ x ∧ z ≤ y+1) ∨ (a ≤ y ∧ z ≤ x+1)
  | .d a b, .d x y => a ≤ x ∧ b ≤ y
  | _, _ => False

instance (p q : Move) : Decidable (Below p q) := by
  cases p <;> cases q <;> simp only [Below] <;> infer_instance

/-- The model includes only sorted double-fork arguments. To get a globally
transitive relation we additionally require validity on both sides. -/
def Embeds (a b : Move) : Prop := Valid a ∧ Valid b ∧ Below a b
instance (x y : Move) : Decidable (Embeds x y) := by
  cases x <;> cases y <;> simp only [Embeds, Valid, Below] <;> infer_instance

theorem emb_trans {p q r : Move} (h : Embeds p q) (g : Embeds q r) : Embeds p r := by
  refine ⟨h.1,g.2.1,?_⟩
  have hp := h.1
  have hq := g.1
  have hr := g.2.1
  have h' := h.2.2
  have g' := g.2.2
  cases p <;> cases q <;> cases r <;> simp only [Below, Valid] at * <;> omega

def canon (s : List Move) : List Move := s.mergeSort fun x y =>
  let a := code x
  let b := code y
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))

theorem mem_canon (s : List Move) (q : Move) : q ∈ canon s ↔ q ∈ s := List.mem_mergeSort

def opts (B : Nat) : List Move :=
  ((List.range' 1 (B-3)).map .p) ++
  ((List.range' 1 (B-4)).flatMap fun a => (List.range' 1 (B-3-a)).map (.c a)) ++
  ((List.range' 1 (B-6)).flatMap fun a => (List.range' 1 (min a (B-5-a))).map (.d a))

theorem mem_opts (B : Nat) (p : Move) : p ∈ opts B ↔ Valid p ∧ size p ≤ B := by
  cases p <;> simp only [opts, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range'_1,
    Move.p.injEq, Move.c.injEq, Move.d.injEq, reduceCtorEq, and_false, false_and,
    or_false, false_or, exists_false, Valid, size]
  all_goals constructor
  · rintro ⟨a,⟨ha,hu⟩,rfl⟩; omega
  · rintro ⟨ha,hu⟩; exact ⟨_,⟨ha,by omega⟩,rfl⟩
  · rintro ⟨a,⟨ha,hu⟩,b,⟨hb,hv⟩,rfl,rfl⟩; omega
  · rintro ⟨⟨ha,hb⟩,hs⟩; exact ⟨_,⟨ha,by omega⟩,_,⟨hb,by omega⟩,rfl,rfl⟩
  · rintro ⟨a,⟨ha,hu⟩,b,⟨hb,hv⟩,rfl,rfl⟩; omega
  · rintro ⟨⟨hb,ha⟩,hs⟩; exact ⟨_,⟨by omega,by omega⟩,_,⟨hb,by omega⟩,rfl,rfl⟩

abbrev History (start B : Nat) (h : List Move) :=
  ReachableHistory Embeds (fun n p => Valid p ∧ size p ≤ n) start B h

theorem history_options {start B : Nat} {h : List Move} (hh : History start B h) :
    ReachableHistory Embeds (fun n p => p ∈ opts n) start B h := by
  induction hh with
  | nil => exact .nil
  | step _ hq fresh ih => exact .step ih ((mem_opts _ _).mpr hq) fresh

theorem replay {start B : Nat} {h : List Move} (hh : History start B h) (d : Nat) :
    History (start+d) (B+d) h := by
  induction hh with
  | nil => exact .nil
  | @step B h q _ hq fresh ih =>
    rw [show B+1+d = B+d+1 by omega]
    exact .step ih ⟨hq.1,by omega⟩ fresh

axiom exhaustion_checked : (hashLayer Embeds canon opts 7 59).isEmpty = true

/-- Budget 65 cannot have been played when starting at 7 in the model. -/
theorem no_history_66 {h : List Move} : ¬ History 7 66 h := by
  intro hh
  exact no_history_of_hashLayer_empty Embeds canon opts 7 @emb_trans mem_canon
    exhaustion_checked (history_options hh)

/-- Replaying a start at budget 6 with one additional node at each step also
bounds it by the same number of pre-switch moves. -/
theorem no_history_65_from_6 {h : List Move} : ¬ History 6 65 h :=
  fun h => no_history_66 (replay h 1)

end WeakTree3.DepthModel

/-! === TwoArms === -/
/-!
# Controlled two-arm upper bound

This file proves the upper-bound half of the controlled two-arm lemma for
lists of abstract chain and root-fork moves. It does not prove the geometric
reduction from rooted trees, nor construct an attaining list.

`bounded` handles a cap on every short arm. `unrestricted_upper` lifts that
restriction, assuming only an initial budget of at least three vertices.
`budget95_upper` specializes the latter to the standard opening's switch.
-/
namespace WeakTree3.TwoArms

inductive Move where
  | chain (h : Nat)
  | fork (a b : Nat)
  deriving DecidableEq, Repr

instance : BEq Move := ⟨fun x y => decide (x = y)⟩
instance : LawfulBEq Move where
  eq_of_beq h := of_decide_eq_true h
  rfl := decide_eq_true rfl

open Move

def size : Move → Nat
  | chain h => h
  | fork a b => 1 + a + b

def Embeds : Move → Move → Prop
  | chain h, q => h ≤ (match q with | chain h' => h' | fork a _ => a + 1)
  | fork a b, fork x y => a ≤ x ∧ b ≤ y
  | fork .., chain _ => False

def Valid : Move → Prop
  | chain h => 1 ≤ h
  | fork a b => 1 ≤ b ∧ b ≤ a

def Low (k : Nat) : Move → Prop
  | chain _ => True
  | fork _ b => b ≤ k

def Fits : Nat → List Move → Prop
  | _, [] => True
  | B, p :: ps => size p ≤ B ∧ Fits (B + 1) ps

abbrev Bad (xs : List Move) := xs.Pairwise (fun p q => ¬ Embeds p q)

/-- Fork-only next budget in the attaining row order. The upper bounds below
use twice this quantity to account for the priv_TwoArms_chains. -/
def F (k B : Nat) : Nat := 2 ^ k * (B - 2 * k + 2) - 2

theorem priv_TwoArms_embeds_self (p : Move) : Embeds p p := by cases p <;> simp [Embeds]

theorem priv_TwoArms_bad_nodup {xs : List Move} (h : Bad xs) : xs.Nodup :=
  h.imp (by
    intro a b hn he
    subst b
    exact hn (priv_TwoArms_embeds_self a))

theorem priv_TwoArms_nodup_length_cover {xs ys : List Move} (hn : xs.Nodup)
    (hs : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      have he := List.length_erase_of_mem (hs x (by simp))
      have hle := ih hxs (ys := ys.erase x) (fun y hy =>
        (List.mem_erase_of_ne (by intro h; exact hx (h ▸ hy))).mpr (hs y (by simp [hy])))
      have hp : 0 < ys.length := List.length_pos_of_mem (hs x (by simp))
      simp only [List.length_cons]
      omega

theorem priv_TwoArms_fits_mono {xs : List Move} {B C : Nat} (h : Fits B xs) (hc : B ≤ C) : Fits C xs := by
  induction xs generalizing B C with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.le_trans h.1 hc, ih h.2 (by omega)⟩

theorem priv_TwoArms_filter_lengths (keep : Move → Bool) (xs : List Move) :
    (xs.filter keep).length + (xs.filter (fun x => !keep x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h] <;> omega

theorem priv_TwoArms_fits_filter (keep : Move → Bool) (xs : List Move) (B : Nat)
    (hf : Fits B xs) : Fits (B + (xs.filter (fun x => !keep x)).length) (xs.filter keep) := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := hf
      have ht := ih (B+1) hxs
      cases h : keep x
      · simpa [h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht
      · simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
        constructor
        · omega
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ht

def priv_TwoArms_chains (B : Nat) : List Move := (List.range B).map (fun i => chain (i+1))

theorem priv_TwoArms_mem_chains {h B : Nat} (hp : 1 ≤ h) (hb : h ≤ B) : chain h ∈ priv_TwoArms_chains B := by
  simp only [priv_TwoArms_chains, List.mem_map, List.mem_range]
  exact ⟨h-1, by omega, by congr 1 <;> omega⟩

def priv_TwoArms_box (loA m loB n : Nat) : List Move :=
  (List.range n).flatMap (fun j => (List.range m).map (fun i => fork (loA+i) (loB+j)))

theorem priv_TwoArms_mem_box {loA m loB n a b : Nat}
    (ha : loA ≤ a) (ha' : a < loA+m) (hb : loB ≤ b) (hb' : b < loB+n) :
    fork a b ∈ priv_TwoArms_box loA m loB n := by
  simp only [priv_TwoArms_box, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨b-loB, by omega, a-loA, by omega, by congr 1 <;> omega⟩

theorem priv_TwoArms_box_length (loA m loB n : Nat) : (priv_TwoArms_box loA m loB n).length = n*m := by
  induction n with
  | zero => simp [priv_TwoArms_box]
  | succ n ih =>
      simp [priv_TwoArms_box, List.range_succ, List.flatMap_append, Nat.succ_mul] at ih ⊢
      exact ih

/-- Forks whose large arm lies in the interval `[b,b+m)` and whose
small arm is at least `b`. -/
def priv_TwoArms_triangle (b : Nat) : Nat → List Move
  | 0 => []
  | m+1 => priv_TwoArms_triangle b m ++ (List.range (m+1)).map (fun i => fork (b+m) (b+i))

theorem priv_TwoArms_mem_triangle {b m a r : Nat} (hb : b ≤ r) (hr : r ≤ a) (ha : a < b+m) :
    fork a r ∈ priv_TwoArms_triangle b m := by
  induction m with
  | zero => omega
  | succ m ih =>
      rw [priv_TwoArms_triangle, List.mem_append]
      by_cases h : a < b+m
      · exact Or.inl (ih h)
      · right
        simp only [List.mem_map, List.mem_range]
        exact ⟨r-b, by omega, by congr 1 <;> omega⟩

theorem priv_TwoArms_triangle_length_twice (b m : Nat) :
    2*(priv_TwoArms_triangle b m).length = m*(m+1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      change 2*((priv_TwoArms_triangle b m ++ (List.range (m+1)).map (fun i => fork (b+m) (b+i))).length) = (m+1)*(m+1+1)
      simp only [List.length_append, List.length_map, List.length_range, Nat.mul_add, ih, Nat.add_mul]
      omega

def priv_TwoArms_keepLow (b : Nat) : Move → Bool
  | chain _ => true
  | fork _ r => decide (r < b)

theorem priv_TwoArms_filter_low {b : Nat} {xs : List Move} {q : Move}
    (h : q ∈ xs.filter (priv_TwoArms_keepLow b)) : Low (b-1) q := by
  have hk := (List.mem_filter.mp h).2
  cases q with
  | chain => trivial
  | fork a r =>
      simp [priv_TwoArms_keepLow] at hk
      simp [Low]; omega

theorem priv_TwoArms_high_fork {a b : Nat} {xs : List Move} {q : Move}
    (hbad : Bad (fork a b :: xs)) (hv : ∀ q ∈ xs, Valid q)
    (hq : q ∈ xs.filter (fun q => !priv_TwoArms_keepLow b q)) :
    ∃ x y, q = fork x y ∧ b ≤ y ∧ y ≤ x ∧ x < a := by
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hq
  have hn := (List.pairwise_cons.mp hbad).1 q hm
  have vv := hv q hm
  cases q with
  | chain => simp [priv_TwoArms_keepLow] at hk
  | fork x y =>
      simp [priv_TwoArms_keepLow] at hk
      simp [Valid] at vv
      simp [Embeds] at hn
      exact ⟨x,y,rfl,hk,vv.2,by omega⟩

theorem priv_TwoArms_ceil_bound {k B n : Nat}
    (h : B+n+4 ≤ 2*2^k*(B-2*k+2)) : B+n ≤ 2*F k B := by
  unfold F
  rw [Nat.mul_sub_left_distrib]
  rw [Nat.mul_assoc] at h
  omega

theorem priv_TwoArms_pBound (D : Nat) (hD : 3 ≤ D) (j : Nat) :
    (j+2)*D + (2*j*j+j) ≤ 2^(j+1)*D := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hd := Nat.mul_le_mul_left (j+1) hD
      have step : (j+1+2)*D + (2*(j+1)*(j+1)+(j+1)) ≤
          2*((j+2)*D+(2*j*j+j)) := by
        simp only [Nat.add_mul, Nat.mul_add] at hd ⊢
        omega
      refine Nat.le_trans (Nat.le_trans step (Nat.mul_le_mul_left 2 ih)) ?_
      have he : 2^(j+1+1) = 2*2^(j+1) := by
        rw [Nat.pow_add, Nat.mul_comm (2^(j+1))]
      rw [show j.succ+1 = (j+1)+1 from rfl, he, Nat.mul_assoc]
      exact Nat.le_refl _

theorem priv_TwoArms_pUnrestricted (j : Nat) :
    6+3*j+2*j*j ≤ 2^(j+1)*3 ∧ 8+5*j+2*j*j ≤ 2^(j+1)*4 := by
  induction j with
  | zero => decide
  | succ j ih =>
      have hj : j ≤ j*j := by cases j with
        | zero => decide
        | succ j => exact Nat.le_mul_of_pos_right _ (by omega)
      have h₁ : 6+3*(j+1)+2*(j+1)*(j+1) ≤ 2*(6+3*j+2*j*j) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      have h₂ : 8+5*(j+1)+2*(j+1)*(j+1) ≤ 2*(8+5*j+2*j*j) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      have he : 2^(j+1+1) = 2*2^(j+1) := by
        rw [Nat.pow_add, Nat.mul_comm (2^(j+1))]
      rw [show j.succ+1 = (j+1)+1 from rfl, he, Nat.mul_assoc]
      constructor
      · simpa [Nat.mul_assoc] using Nat.le_trans h₁ (Nat.mul_le_mul_left 2 ih.1)
      · simpa [Nat.mul_assoc] using Nat.le_trans h₂ (Nat.mul_le_mul_left 2 ih.2)

theorem priv_TwoArms_pChain (k : Nat) :
    2*k*k+3*k+6 ≤ 6*2^k ∧ 2*k*k+5*k+8 ≤ 8*2^k ∧ k+2 ≤ 2*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hk : k ≤ k*k := by cases k with
        | zero => decide
        | succ k => exact Nat.le_mul_of_pos_right _ (by omega)
      have h₁ : 2*(k+1)*(k+1)+3*(k+1)+6 ≤ 2*(2*k*k+3*k+6) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      have h₂ : 2*(k+1)*(k+1)+5*(k+1)+8 ≤ 2*(2*k*k+5*k+8) := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
      rw [Nat.pow_succ]
      constructor
      · simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
          Nat.le_trans h₁ (Nat.mul_le_mul_left 2 ih.1)
      · constructor
        · simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
            Nat.le_trans h₂ (Nat.mul_le_mul_left 2 ih.2.1)
        · have hh := Nat.mul_le_mul_left 2 ih.2.2
          rw [Nat.mul_comm (2^k) 2, ← Nat.mul_assoc]
          rw [← Nat.mul_assoc] at hh
          omega

theorem priv_TwoArms_chain_cover {B h : Nat} {xs ys : List Move}
    (hb : Bad (chain h :: xs)) (hh : 1 ≤ h) (hB : h ≤ B)
    (hv : ∀ q ∈ xs, Valid q) (hy : ∀ a b, 1 ≤ b → b ≤ a → a+1 < h → fork a b ∈ ys) :
    (chain h :: xs).length ≤ B + ys.length := by
  have hc := priv_TwoArms_nodup_length_cover (priv_TwoArms_bad_nodup hb) (ys := priv_TwoArms_chains B ++ ys) ?_
  · simpa [priv_TwoArms_chains] using hc
  · intro q hq
    rw [List.mem_append]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl (priv_TwoArms_mem_chains hh hB)
    · have hn := (List.pairwise_cons.mp hb).1 q hq
      have vv := hv q hq
      cases q with
      | chain n =>
          change ¬ h ≤ n at hn
          exact Or.inl (priv_TwoArms_mem_chains vv (by omega))
      | fork a b =>
          change ¬ h ≤ a+1 at hn
          exact Or.inr (hy a b vv.1 vv.2 (by omega))

theorem priv_TwoArms_chain_box {B h k : Nat} {xs : List Move}
    (hb : Bad (chain h :: xs)) (hh : 1 ≤ h) (hB : h ≤ B)
    (hv : ∀ q ∈ xs, Valid q) (hl : ∀ q ∈ xs, Low k q) :
    (chain h :: xs).length ≤ B + k*(B-2) := by
  have hn := priv_TwoArms_nodup_length_cover (priv_TwoArms_bad_nodup hb) (ys := priv_TwoArms_chains B ++ priv_TwoArms_box 1 (B-2) 1 k) ?_
  · simpa [priv_TwoArms_chains, priv_TwoArms_box_length] using hn
  · intro q hq
    rw [List.mem_append]
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl (priv_TwoArms_mem_chains hh hB)
    · have hbad := (List.pairwise_cons.mp hb).1 q hq
      have vv := hv q hq
      have ll := hl q hq
      cases q with
      | chain n =>
          change ¬ h ≤ n at hbad
          exact Or.inl (priv_TwoArms_mem_chains vv (by omega))
      | fork a b =>
          change ¬ h ≤ a+1 at hbad
          change b ≤ k at ll
          exact Or.inr (priv_TwoArms_mem_box (by have := vv.1; have := vv.2; omega) (by have := vv.2; omega) vv.1 (by omega))

theorem priv_TwoArms_pChainBox (k : Nat) : 2*(k*k)+4*k+6 ≤ 6*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hh : 2*((k+1)*(k+1))+4*(k+1)+6 ≤ 2*(2*(k*k)+4*k+6) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]; omega
    simpa [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.le_trans hh (Nat.mul_le_mul_left 2 ih)

theorem priv_TwoArms_chain_bounded_arith {B k n : Nat} (hk : 2*k+1 ≤ B)
    (hn : n ≤ B + k*(B-2)) : B+n ≤ 2*F k B := by
  let w := B-(2*k+1)
  have hB : B = 2*k+1+w := by dsimp [w]; omega
  have hD : B-2*k+2 = w+3 := by omega
  have hw : B-2 ≤ 2*k+w := by omega
  have hstep := Nat.mul_le_mul_left k hw
  have p := priv_TwoArms_pChain k
  have hp := Nat.mul_le_mul_right w p.2.2
  apply priv_TwoArms_ceil_bound
  rw [hD, Nat.mul_add]
  rw [Nat.mul_assoc 2 (2^k) 3]
  rw [Nat.mul_comm (2^k) 3, ← Nat.mul_assoc]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hstep hp p ⊢
  have he : k*(2*k) = 2*(k*k) := by rw [Nat.mul_comm k (2*k), Nat.mul_assoc]
  simp only [he] at hstep
  have hb := priv_TwoArms_pChainBox k
  omega

theorem priv_TwoArms_double_square (k : Nat) : (2*k)*(2*k)=4*(k*k) := by
  calc
    (2*k)*(2*k) = 2*(k*(2*k)) := Nat.mul_assoc ..
    _ = 2*(2*(k*k)) := by rw [Nat.mul_comm k (2*k), Nat.mul_assoc 2 k k]
    _ = 4*(k*k) := (Nat.mul_assoc ..).symm

theorem priv_TwoArms_chain_unbounded_arith {B k n : Nat} (hB : B = 2*k+1 ∨ B = 2*k+2)
    (hn : n ≤ B + (priv_TwoArms_triangle 1 (B-2)).length) : B+n ≤ 2*F k B := by
  have ht := priv_TwoArms_triangle_length_twice 1 (B-2)
  have p := priv_TwoArms_pChain k
  have hk : 1 ≤ k ∨ k=0 := by omega
  rcases hB with h | h
  · by_cases kz : k=0
    · subst k
      subst B
      simp [priv_TwoArms_triangle] at hn
      unfold F
      omega
    apply priv_TwoArms_ceil_bound
    have hs : B-2+1 = 2*k := by omega
    have ht' : (B-2)*(B-2+1) + 2*k = 4*k*k := by
      calc
        (B-2)*(B-2+1)+2*k = ((B-2)+1)*(2*k) := by rw [Nat.add_mul, hs]; simp
        _ = 4*k*k := by rw [hs, priv_TwoArms_double_square, Nat.mul_assoc]
    rw [← ht] at ht'
    have hD : B-2*k+2 = 3 := by omega
    rw [hD, Nat.mul_assoc, Nat.mul_comm (2^k) 3, ← Nat.mul_assoc]
    simp only [Nat.mul_assoc] at p ht' ⊢
    omega
  · apply priv_TwoArms_ceil_bound
    have hs : B-2 = 2*k := by omega
    have he : (B-2)*(B-2+1) = 4*(k*k)+2*k := by
      rw [hs, Nat.mul_add, priv_TwoArms_double_square, Nat.mul_one]
    rw [he] at ht
    have hD : B-2*k+2 = 4 := by omega
    rw [hD, Nat.mul_assoc, Nat.mul_comm (2^k) 4, ← Nat.mul_assoc]
    simp only [Nat.mul_add, Nat.mul_assoc] at ht p ⊢
    omega

theorem priv_TwoArms_fork_transfer {B k b n m : Nat}
    (hB : 2*k+1 ≤ B) (hb : 1 ≤ b) (hbk : b ≤ k)
    (hn : B+1+m+n ≤ 2*F (b-1) (B+1+m))
    (hm : (B-2*k+2)+2*(k-b)+3+m ≤ 2^(k-b+1)*(B-2*k+2)) :
    B+1+m+n ≤ 2*F k B := by
  have he : b-1+(k-b+1)=k := by omega
  have hd : B+1+m-2*(b-1)+2 = (B-2*k+2)+2*(k-b)+3+m := by omega
  unfold F at hn ⊢
  rw [hd] at hn
  have hh := Nat.mul_le_mul_left (2^(b-1)) hm
  rw [← Nat.mul_assoc, ← Nat.pow_add, he] at hh
  omega

theorem priv_TwoArms_fork_split {B a b : Nat} {xs : List Move}
    (hf : Fits B (fork a b :: xs)) :
    Fits (B+1+(xs.filter (fun q => !priv_TwoArms_keepLow b q)).length) (xs.filter (priv_TwoArms_keepLow b)) :=
  priv_TwoArms_fits_filter (priv_TwoArms_keepLow b) xs (B+1) hf.2

/-- Upper bound with an a priori cap `k` on the short arm of every fork.
The final next budget is the starting budget plus the sequence length. -/
theorem bounded (k B : Nat) (xs : List Move) (hB : 2*k+1 ≤ B)
    (hf : Fits B xs) (hb : Bad xs) (hv : ∀ q ∈ xs, Valid q) (hl : ∀ q ∈ xs, Low k q) :
    B+xs.length ≤ 2*F k B := by
  induction k using Nat.strongRecOn generalizing B xs with
  | ind k ih =>
    cases xs with
    | nil =>
        have hd : B = 2*k + (B-2*k) := by omega
        have hp := (priv_TwoArms_pChain k).2.2
        have hd' : 1 ≤ B-2*k := by omega
        have hm := Nat.mul_le_mul_right (B-2*k+2) hp
        have hn := Nat.mul_le_mul_left k hd'
        apply priv_TwoArms_ceil_bound
        rw [Nat.mul_assoc]
        simp only [List.length_nil, Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hm ⊢
        omega
    | cons q xs =>
      have hq := hv q (by simp)
      have hqk := hl q (by simp)
      have vtail : ∀ q ∈ xs, Valid q := fun q hq => hv q (by simp [hq])
      have ltail : ∀ q ∈ xs, Low k q := fun q hq => hl q (by simp [hq])
      cases q with
      | chain h => exact priv_TwoArms_chain_bounded_arith hB (priv_TwoArms_chain_box hb hq hf.1 vtail ltail)
      | fork a b =>
        have ha := hf.1
        change 1+a+b ≤ B at ha
        change 1 ≤ b ∧ b ≤ a at hq
        change b ≤ k at hqk
        let low := xs.filter (priv_TwoArms_keepLow b)
        let high := xs.filter (fun q => !priv_TwoArms_keepLow b q)
        have hlen : low.length + high.length = xs.length := priv_TwoArms_filter_lengths _ _
        have hfit : Fits (B+1+high.length) low := priv_TwoArms_fork_split hf
        have hbad : Bad low := (List.pairwise_cons.mp hb).2.filter _
        have hvc : ∀ q ∈ low, Valid q := fun q hq => vtail q (List.mem_filter.mp hq).1
        have hbound := ih (b-1) (by omega) (B+1+high.length) low (by omega) hfit hbad hvc
          (fun q hq => priv_TwoArms_filter_low hq)
        have hsize : high.length ≤ (k-b+1)*(a-b) := by
          have hnod : high.Nodup := List.Nodup.sublist List.filter_sublist (priv_TwoArms_bad_nodup (List.pairwise_cons.mp hb).2)
          have hc := priv_TwoArms_nodup_length_cover (xs := high) (ys := priv_TwoArms_box b (a-b) b (k-b+1)) hnod ?_
          · simpa [priv_TwoArms_box_length] using hc
          · intro q hq
            obtain ⟨x,y,rfl,hy,hyx,hxa⟩ := priv_TwoArms_high_fork hb vtail hq
            have hyk := ltail (fork x y) (List.mem_filter.mp hq).1
            change y ≤ k at hyk
            exact priv_TwoArms_mem_box (by omega) (by omega) hy (by omega)
        have hpoly : (B-2*k+2)+2*(k-b)+3+high.length ≤ 2^(k-b+1)*(B-2*k+2) := by
          let j := k-b
          let D := B-2*k+2
          change D+2*j+3+high.length ≤ 2^(j+1)*D
          have hj := priv_TwoArms_pBound D (by dsimp [D]; omega) j
          have ham : a-b ≤ D-3+2*j := by dsimp [D,j]; omega
          have hm := Nat.mul_le_mul_left (j+1) ham
          change high.length ≤ (j+1)*(a-b) at hsize
          have hDd : D-3+3=D := by dsimp [D]; omega
          have hprod := congrArg ((j+1)*·) hDd
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at hj hm hprod
          rw [Nat.mul_comm j (2*j), Nat.mul_assoc 2 j j] at hm
          have he : (j+1)*(a-b) = j*(a-b)+(a-b) := by rw [Nat.add_mul, Nat.one_mul]
          rw [he] at hsize
          simp only [Nat.one_mul] at hm hprod
          omega
        have hr := priv_TwoArms_fork_transfer hB hq.1 hqk hbound hpoly
        simp only [List.length_cons]
        omega

/-- The exact upper bound without an a priori cap on any future fork.
Here `k = (B-1)/2` is a cap only on the first fork if it is the first move. -/
theorem unrestricted_upper (B : Nat) (xs : List Move) (hB : 3 ≤ B)
    (hf : Fits B xs) (hb : Bad xs) (hv : ∀ q ∈ xs, Valid q) :
    B+xs.length ≤ 2*F ((B-1)/2) B := by
  let k := (B-1)/2
  change B+xs.length ≤ 2*F k B
  have hcap : 2*k+1 ≤ B := by dsimp [k]; omega
  have hpar : B = 2*k+1 ∨ B = 2*k+2 := by dsimp [k]; omega
  cases xs with
  | nil => exact bounded k B [] hcap hf hb hv (by simp)
  | cons q xs =>
    have hq := hv q (by simp)
    have vtail : ∀ q ∈ xs, Valid q := fun q hq => hv q (by simp [hq])
    cases q with
    | chain h =>
        apply priv_TwoArms_chain_unbounded_arith hpar
        apply priv_TwoArms_chain_cover hb hq hf.1 vtail
        intro a b h1 h2 h3
        apply priv_TwoArms_mem_triangle h1 h2
        have hh := hf.1
        change h ≤ B at hh
        omega
    | fork a b =>
        have ha := hf.1
        change 1+a+b ≤ B at ha
        change 1 ≤ b ∧ b ≤ a at hq
        have hbk : b ≤ k := by dsimp [k]; omega
        let low := xs.filter (priv_TwoArms_keepLow b)
        let high := xs.filter (fun q => !priv_TwoArms_keepLow b q)
        have hlen : low.length + high.length = xs.length := priv_TwoArms_filter_lengths _ _
        have hfit : Fits (B+1+high.length) low := priv_TwoArms_fork_split hf
        have hbad : Bad low := (List.pairwise_cons.mp hb).2.filter _
        have hvc : ∀ q ∈ low, Valid q := fun q hq => vtail q (List.mem_filter.mp hq).1
        have hbound := bounded (b-1) (B+1+high.length) low (by omega) hfit hbad hvc
          (fun q hq => priv_TwoArms_filter_low hq)
        have hsize : high.length ≤ (priv_TwoArms_triangle b (a-b)).length := by
          have hnod : high.Nodup := List.Nodup.sublist List.filter_sublist
            (priv_TwoArms_bad_nodup (List.pairwise_cons.mp hb).2)
          apply priv_TwoArms_nodup_length_cover hnod
          intro q hq
          obtain ⟨x,y,rfl,hy,hyx,hxa⟩ := priv_TwoArms_high_fork hb vtail hq
          exact priv_TwoArms_mem_triangle hy hyx (by omega)
        have hpoly : (B-2*k+2)+2*(k-b)+3+high.length ≤ 2^(k-b+1)*(B-2*k+2) := by
          let j := k-b
          let D := B-2*k+2
          change D+2*j+3+high.length ≤ 2^(j+1)*D
          have hp := priv_TwoArms_pUnrestricted j
          simp only [Nat.mul_assoc] at hp
          have htri := priv_TwoArms_triangle_length_twice b (a-b)
          have hm : a-b ≤ D-3+2*j := by dsimp [D,j]; omega
          have hsq := Nat.mul_le_mul hm (show a-b+1 ≤ D-3+2*j+1 by omega)
          rcases hpar with h | h
          · have hD : D=3 := by dsimp [D]; omega
            rw [hD] at hsq ⊢
            simp only [Nat.sub_self, Nat.zero_add] at hsq
            have hh : (2*j)*(2*j+1) = 4*(j*j)+2*j := by
              rw [Nat.mul_add, priv_TwoArms_double_square, Nat.mul_one]
            rw [hh, ← htri] at hsq
            omega
          · have hD : D=4 := by dsimp [D]; omega
            rw [hD] at hsq ⊢
            have he : (4-3+2*j)*(4-3+2*j+1) = 4*(j*j)+6*j+2 := by
              change (1+2*j)*(1+2*j+1) = _
              simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, priv_TwoArms_double_square]
              omega
            rw [he, ← htri] at hsq
            omega
        have hr := priv_TwoArms_fork_transfer hcap hq.1 hbk hbound hpoly
        simp only [List.length_cons]
        omega

/-- The continuation needed in the standard opening. This conclusion is
about the abstract move model, not yet about general rooted trees. -/
theorem budget95_upper (xs : List Move)
    (hf : Fits 95 xs) (hb : Bad xs) (hv : ∀ q ∈ xs, Valid q) :
    95+xs.length ≤ 844424930131964 := by
  have h := unrestricted_upper 95 xs (by decide) hf hb hv
  exact h

/-- A continuation starting no later than budget 95 can be replayed at budget
95. The conclusion uses the larger starting budget, so it also bounds the
original final next budget `B + xs.length`. -/
theorem replay_at_95 {B : Nat} (xs : List Move) (hB : B ≤ 95)
    (hf : Fits B xs) (hb : Bad xs) (hv : ∀ q ∈ xs, Valid q) :
    95+xs.length ≤ 844424930131964 :=
  budget95_upper xs (priv_TwoArms_fits_mono hf hB) hb hv

end WeakTree3.TwoArms

/-! === OpeningUpperBounds === -/
/-! Generic interfaces for covering all legal openings and transferring
model bounds back to indexed sequences. -/
namespace WeakTree3.OpeningUpperBounds

/-- Transfer a bad rooted sequence quotient to a model in which badness and
budgets have list-form hypotheses. An embedding in the model must imply an
embedding of the originals, not the other way around. -/
theorem list_model {α : Type} (size : α → Nat) (emb : α → α → Prop)
    (model : α → TwoArms.Move)
    (size_le : ∀ p, TwoArms.size (model p) ≤ size p)
    (sound : ∀ p q, TwoArms.Embeds (model p) (model q) → emb p q)
    (valid : ∀ p, TwoArms.Valid (model p)) (n : Nat) (xs : List α)
    (fit : ∀ i : Fin xs.length, size (xs.get i) ≤ n + i.val)
    (bad : xs.Pairwise fun p q => ¬ emb p q) :
    TwoArms.Fits n (xs.map model) ∧ TwoArms.Bad (xs.map model) ∧
      ∀ q ∈ xs.map model, TwoArms.Valid q := by
  refine ⟨?_, ?_, ?_⟩
  · induction xs generalizing n with
    | nil => trivial
    | cons p ps ih =>
      refine ⟨Nat.le_trans (size_le p) (fit ⟨0, by simp⟩), ?_⟩
      apply ih (n+1) ?_ (List.pairwise_cons.mp bad).2
      intro i
      have h := fit ⟨i.val+1, by simpa only [List.length_cons] using Nat.succ_lt_succ i.isLt⟩
      change size (ps.get i) ≤ n + (i.val + 1) at h
      omega
  · change (xs.map model).Pairwise (fun p q => ¬ TwoArms.Embeds p q)
    rw [List.pairwise_map]
    exact bad.imp (fun h he => h (sound _ _ he))
  · intro q hq
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
    exact valid p

/-- Replace a move by a legal extension that embeds it. This weakens the
constraints on the tail; embedded copies compose by the given transitivity. -/
theorem extend_first {α : Type} (emb : α → α → Prop)
    (trans : ∀ {p q r}, emb p q → emb q r → emb p r)
    {p p' : α} {xs : List α} (hp : emb p p')
    (bad : (p :: xs).Pairwise fun a b => ¬ emb a b) :
    (p' :: xs).Pairwise fun a b => ¬ emb a b := by
  obtain ⟨hd, ht⟩ := List.pairwise_cons.mp bad
  exact List.pairwise_cons.mpr ⟨fun q hq he => hd q hq (trans hp he), ht⟩

/-- Certified terminal bound once the suffix has been represented by chains
and root forks and shown to start by budget 95. -/
theorem terminal_upper {α : Type} (size : α → Nat) (emb : α → α → Prop)
    (model : α → TwoArms.Move)
    (size_le : ∀ p, TwoArms.size (model p) ≤ size p)
    (sound : ∀ p q, TwoArms.Embeds (model p) (model q) → emb p q)
    (valid : ∀ p, TwoArms.Valid (model p)) (B : Nat) (xs : List α) (hB : B ≤ 95)
    (fit : ∀ i : Fin xs.length, size (xs.get i) ≤ B + i.val)
    (bad : xs.Pairwise fun p q => ¬ emb p q) : B + xs.length ≤ 844424930131964 := by
  obtain ⟨hf, hb, hv⟩ := list_model size emb model size_le sound valid B xs fit bad
  have h := TwoArms.replay_at_95 (xs.map model) hB hf hb hv
  rw [List.length_map] at h
  omega

end WeakTree3.OpeningUpperBounds

/-! === TerminalTrees === -/
namespace WeakTree3

/-- The terminal class after the positive-branching phase. -/
def Terminal (t : RootedTree) : Prop :=
  (∃ n, SameShape (chainTree n) t) ∨
  ∃ a b, b ≤ a ∧ SameShape (forkTree 0 a b) t

def terminalShape (p : TwoArms.Move) : RootedTree :=
  match p with
  | .chain h => chainTree (h-1)
  | .fork a b => forkTree 0 (a-1) (b-1)

theorem terminal_size {p : TwoArms.Move} (hp : TwoArms.Valid p) :
    (terminalShape p).vertices.length = TwoArms.size p := by
  cases p <;> simp [terminalShape, TwoArms.size, TwoArms.Valid] at * <;> omega

theorem terminal_embeds {p q : TwoArms.Move} (hp : TwoArms.Valid p)
    (hq : TwoArms.Valid q) (h : TwoArms.Embeds p q) :
    Embeds (terminalShape p) (terminalShape q) := by
  cases p with
  | chain i =>
    cases q with
    | chain j => exact chainTree_embeds_iff.mpr (by simp [TwoArms.Embeds] at h; omega)
    | fork a b =>
      exact (chainTree_embeds_forkTree_iff (by simp [TwoArms.Valid] at hq; omega)).mpr
        (by simp [TwoArms.Embeds, TwoArms.Valid] at *; omega)
  | fork a b =>
    cases q with
    | chain j => exact False.elim h
    | fork x y =>
      simp [TwoArms.Embeds, TwoArms.Valid] at *
      exact (forkTree_embeds_iff (by omega) (by omega)).mpr ⟨Nat.le_refl _, by omega, by omega⟩

theorem terminal_realized (t : RootedTree) (ht : Terminal t) :
    ∃ p, TwoArms.Valid p ∧ SameShape (terminalShape p) t := by
  rcases ht with ⟨n,hn⟩ | ⟨a,b,hab,hs⟩
  · exact ⟨.chain (n+1), by simp [TwoArms.Valid], by simpa [terminalShape] using hn⟩
  · exact ⟨.fork (a+1) (b+1), by simpa [TwoArms.Valid] using hab,
      by simpa [terminalShape] using hs⟩

theorem terminal_trees_upper (B : Nat) (xs : List RootedTree) (hB : B ≤ 95)
    (fit : ∀ i : Fin xs.length, (xs.get i).vertices.length ≤ B + i.val)
    (bad : xs.Pairwise fun p q => ¬ Embeds p q) (ht : ∀ p ∈ xs, Terminal p) :
    B + xs.length ≤ 844424930131964 := by
  classical
  let ys := xs.attach
  have shape (s : {x // x ∈ xs}) := terminal_realized s.val (ht s.val s.property)
  let model (s : {x // x ∈ xs}) := Classical.choose (shape s)
  have hm (s : {x // x ∈ xs}) := Classical.choose_spec (shape s)
  have sz (s : {x // x ∈ xs}) : TwoArms.size (model s) ≤ s.val.vertices.length := by
    exact Nat.le_of_eq ((terminal_size (hm s).1).symm.trans (hm s).2.1)
  have sound (s t : {x // x ∈ xs}) : TwoArms.Embeds (model s) (model t) → Embeds s.val t.val :=
    fun he => (sameShape_embeds_iff (hm s).2 (hm t).2).mp (terminal_embeds (hm s).1 (hm t).1 he)
  have hy : ys.length = xs.length := List.length_attach
  have h := OpeningUpperBounds.terminal_upper (fun (s : {x // x ∈ xs}) => s.val.vertices.length)
    (fun s t => Embeds s.val t.val) model sz sound (fun s => (hm s).1) B ys hB
    (by
      intro i
      simpa [ys, List.get_eq_getElem] using fit ⟨i.val, by simpa only [hy] using i.isLt⟩)
    (by
      have hmap : (ys.map Subtype.val).Pairwise (fun p q => ¬ Embeds p q) := by
        simpa [ys] using bad
      exact List.pairwise_map.mp hmap)
  rwa [hy] at h

end WeakTree3

/-! === DepthOneOpeningModels === -/
namespace WeakTree3.DepthOneOpening

theorem priv_DepthOneOpeningModels_zfork_mono {a b x y : Nat} (hab : b ≤ a) (hxy : y ≤ x)
    (ha : a ≤ x) (hb : b ≤ y) : Embeds (forkTree 0 a b) (forkTree 0 x y) :=
  (forkTree_embeds_iff hab hxy).mpr ⟨Nat.le_refl _,ha,hb⟩

theorem priv_DepthOneOpeningModels_p_mono {a b x y : Nat} (hab : b ≤ a) (hxy : y ≤ x)
    (ha : a ≤ x) (hb : b ≤ y) : Embeds (forkTree 1 a b) (forkTree 1 x y) :=
  (forkTree_embeds_iff hab hxy).mpr ⟨Nat.le_refl _,ha,hb⟩

theorem priv_DepthOneOpeningModels_chain_in_zero_fork {h a b : Nat} (hab : b ≤ a) (he : h ≤ a+1) :
    Embeds (chainTree h) (forkTree 0 a b) := chainTree_embeds_forkTree_iff hab |>.mpr (by omega)

/-- The three phase families after the size-six child-balanced opening. -/
def depthTree : DepthModel.Move → RootedTree
  | .p a => forkTree 1 (a-1) 0
  | .c a z => comb (a-1) 0 (z-1)
  | .d a b => double (a-1) 0 (b-1) 0

@[simp] theorem depthTree_size (p : DepthModel.Move) (h : DepthModel.Valid p) :
    (depthTree p).vertices.length = DepthModel.size p := by
  cases p <;> simp [depthTree,DepthModel.Valid,DepthModel.size] at * <;> omega

/-- Every model comparison gives a genuine rooted-tree embedding. -/
theorem depthTree_mono {p q : DepthModel.Move} (h : DepthModel.Embeds p q) :
    Embeds (depthTree p) (depthTree q) := by
  obtain ⟨hp,hq,h⟩ := h
  cases p <;> cases q <;> simp only [DepthModel.Valid,DepthModel.Below,depthTree] at *
  · exact priv_DepthOneOpeningModels_p_mono (by omega) (by omega) (by omega) (by omega)
  · exact graft_embed_positive_left (by decide) (priv_DepthOneOpeningModels_zfork_mono (by omega) (by omega) (by omega) (by omega))
  · exact graft_embed_positive_left (by decide) (priv_DepthOneOpeningModels_zfork_mono (by omega) (by omega) (by omega) (by omega))
  · exact graft_mono (priv_DepthOneOpeningModels_zfork_mono (by omega) (by omega) (by omega) (by omega))
      (chainTree_embeds_iff.mpr (by omega))
  · rcases h with h | h
    · exact graft_mono (priv_DepthOneOpeningModels_zfork_mono (by omega) (by omega) (by omega) (by omega))
        (priv_DepthOneOpeningModels_chain_in_zero_fork (by omega) (by omega))
    · exact graft_mono_swap (priv_DepthOneOpeningModels_zfork_mono (by omega) (by omega) (by omega) (by omega))
        (priv_DepthOneOpeningModels_chain_in_zero_fork (by omega) (by omega))
  · exact graft_mono (priv_DepthOneOpeningModels_zfork_mono (by omega) (by omega) (by omega) (by omega))
      (priv_DepthOneOpeningModels_zfork_mono (by omega) (by omega) (by omega) (by omega))

theorem sameShape_trans {a b c : RootedTree} (hab : SameShape a b) (hbc : SameShape b c) : SameShape a c :=
  ⟨hab.1.trans hbc.1,embeds_trans hab.2.1 hbc.2.1,embeds_trans hbc.2.2 hab.2.2⟩

theorem sameShape_double_swap (a b c d : Nat) : SameShape (double c d a b) (double a b c d) := by
  refine ⟨by simp; omega, graft_mono_swap (embeds_refl _) (embeds_refl _),
    graft_mono_swap (embeds_refl _) (embeds_refl _)⟩

/-- Every survivor of the child-balanced normalized opening is terminal or
is represented by a valid depth-one certificate move, with size preserved. -/
theorem childBalanced_model (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hf : ¬ Embeds (forkTree 2 0 0) t) (hc : ¬ Embeds (forkTree 1 1 1) t) :
    Terminal t ∨ ∃ p, DepthModel.Valid p ∧ SameShape (depthTree p) t := by
  rcases shapes t hs hf with ⟨n,h⟩ | ⟨d,a,b,hd,hab,h⟩ | ⟨a,b,c,hab,h⟩ | ⟨a,b,c,d,hab,hcd,h⟩
  · exact Or.inl (Or.inl ⟨n,h⟩)
  · have he : d = 0 ∨ d = 1 := by omega
    rcases he with rfl | rfl
    · exact Or.inl (Or.inr ⟨a,b,hab,h⟩)
    · have hb : b = 0 := by
        by_cases hh : b = 0
        · exact hh
        · exact (hc (embeds_trans (priv_DepthOneOpeningModels_p_mono (by decide : 1 ≤ 1) hab (by omega) (by omega)) h.2.1)).elim
      subst b
      exact Or.inr ⟨.p (a+1),by simp [DepthModel.Valid],by simpa [depthTree] using h⟩
  · have hb : b = 0 := by
      by_cases hh : b = 0
      · exact hh
      · exact (hc (embeds_trans (graft_embed_positive_left (by decide : 1 ≤ 1)
          (priv_DepthOneOpeningModels_zfork_mono (by decide : 1 ≤ 1) hab (by omega) (by omega))) h.2.1)).elim
    subst b
    exact Or.inr ⟨.c (a+1) (c+1),by simp [DepthModel.Valid],by simpa [depthTree] using h⟩
  · have hb : b = 0 := by
      by_cases hh : b = 0
      · exact hh
      · exact (hc (embeds_trans (graft_embed_positive_left (by decide : 1 ≤ 1)
          (priv_DepthOneOpeningModels_zfork_mono (by decide : 1 ≤ 1) hab (by omega) (by omega))) h.2.1)).elim
    have hd : d = 0 := by
      by_cases hh : d = 0
      · exact hh
      · exact (hc (embeds_trans (graft_embed_positive_right (by decide : 1 ≤ 1)
          (priv_DepthOneOpeningModels_zfork_mono (by decide : 1 ≤ 1) hcd (by omega) (by omega))) h.2.1)).elim
    subst b; subst d
    rcases Nat.le_total c a with hca | hac
    · exact Or.inr ⟨.d (a+1) (c+1),by simpa [DepthModel.Valid] using hca,by simpa [depthTree] using h⟩
    · exact Or.inr ⟨.d (c+1) (a+1),by simpa [DepthModel.Valid] using hac,
        by simpa [depthTree] using sameShape_trans (sameShape_double_swap a 0 c 0) h⟩

end WeakTree3.DepthOneOpening

/-! === StandardPhase === -/
namespace WeakTree3.StandardPhase
open CertificateSemantics

/-- The coordinate model of the positive forks; all three coordinates count edges. -/
structure Fork where
  stem : Nat
  long : Nat
  short : Nat
  deriving DecidableEq, Hashable

instance : BEq Fork := ⟨fun x y => decide (x = y)⟩
instance : LawfulBEq Fork where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

def Below (p q : Fork) : Prop := p.stem ≤ q.stem ∧ p.long ≤ q.long ∧ p.short ≤ q.short
instance (a b : Fork) : Decidable (Below a b) := by unfold Below; infer_instance

theorem below_trans {p q r : Fork} (hpq : Below p q) (hqr : Below q r) : Below p r :=
  ⟨Nat.le_trans hpq.1 hqr.1, Nat.le_trans hpq.2.1 hqr.2.1, Nat.le_trans hpq.2.2 hqr.2.2⟩

def canon (xs : List Fork) : List Fork := xs.mergeSort fun p q =>
  p.stem < q.stem || (p.stem == q.stem && (p.long < q.long ||
    (p.long == q.long && p.short ≤ q.short)))

theorem canon_mem (xs : List Fork) (p : Fork) : p ∈ canon xs ↔ p ∈ xs := List.mem_mergeSort

def size (p : Fork) := 1 + p.stem + p.long + p.short

def options (lo B : Nat) : List Fork :=
  (List.range' lo (B - 2 - lo)).flatMap fun t =>
    (List.range' 1 ((B-t-1)/2)).flatMap fun b =>
      (List.range' b (B-t-b-b)).map fun a => ⟨t,a,b⟩

theorem mem_options (lo B : Nat) (p : Fork) : p ∈ options lo B ↔
    lo ≤ p.stem ∧ 1 ≤ p.short ∧ p.short ≤ p.long ∧ size p ≤ B := by
  obtain ⟨t,a,b⟩ := p
  simp only [options, List.mem_flatMap, List.mem_range'_1, List.mem_map, Fork.mk.injEq, size]
  constructor
  · rintro ⟨x, ⟨hxl,hxu⟩, y, ⟨hyl,hyu⟩, z, ⟨hzl,hzu⟩, rfl,rfl,rfl⟩
    omega
  · rintro ⟨ht,hb,hba,hs⟩
    exact ⟨t, ⟨ht,by omega⟩, b, ⟨hb,by omega⟩, a, ⟨hba,by omega⟩, by simp⟩

def History (lo B : Nat) (h : List Fork) : Prop :=
  ReachableHistory Below (fun b q => lo ≤ q.stem ∧ 1 ≤ q.short ∧ q.short ≤ q.long ∧ size q ≤ b) 6 B h

theorem history_options {lo B : Nat} {h : List Fork} (hh : History lo B h) :
    ReachableHistory Below (fun b q => q ∈ options lo b) 6 B h := by
  induction hh with
  | nil => exact .nil
  | step _ hq fresh ih => exact .step ih ((mem_options _ _ _).mpr hq) fresh

axiom checkedLong : (hashLayer Below canon (options 2) 6 7).isEmpty = true

/-- No history using only stems at least 2 can have played budget 12. -/
theorem noLongHistory {h : List Fork} : ¬ History 2 13 h := by
  intro hh
  exact no_history_of_hashLayer_empty Below canon (options 2) 6 @below_trans canon_mem
    checkedLong (history_options hh)

axiom checkedStandard : (hashLayer Below canon (options 1) 6 90).isEmpty = true

/-- No positive-fork history starting at budget 6 can play budget 95. -/
theorem noPositiveHistory {h : List Fork} : ¬ History 1 96 h := by
  intro hh
  exact no_history_of_hashLayer_empty Below canon (options 1) 6 @below_trans canon_mem
    checkedStandard (history_options hh)

end WeakTree3.StandardPhase

/-! === DepthOneOpeningCombModels === -/
namespace WeakTree3.DepthOneOpening

theorem priv_DepthOneOpeningCombModels_fmono {d a b e x y : Nat} (hab : b ≤ a) (hxy : y ≤ x)
    (hd : d ≤ e) (ha : a ≤ x) (hb : b ≤ y) : Embeds (forkTree d a b) (forkTree e x y) :=
  (forkTree_embeds_iff hab hxy).mpr ⟨hd,ha,hb⟩

theorem priv_DepthOneOpeningCombModels_le_chain_fork {n a b : Nat} (h : b ≤ a) (hle : n ≤ a+1) :
    Embeds (chainTree n) (forkTree 0 a b) := (chainTree_embeds_forkTree_iff h).mpr (by omega)

theorem priv_DepthOneOpeningCombModels_no_positive_terminal {t : RootedTree} (h : Terminal t) :
    ¬ Embeds (forkTree 1 0 0) t := by
  intro e
  rcases h with ⟨n,hn⟩ | ⟨a,b,hab,hf⟩
  · exact not_forkTree_embeds_chainTree (embeds_trans e hn.2.2)
  · have he := (forkTree_embeds_iff (by decide) hab).mp (embeds_trans e hf.2.2)
    omega

def LayerValid (p : StandardPhase.Fork) : Prop :=
  1 ≤ p.stem ∧ p.stem ≤ 2 ∧ 1 ≤ p.short ∧ p.short ≤ p.long

def layerTree (p : StandardPhase.Fork) : RootedTree :=
  if p.stem = 1 then forkTree 1 (p.long-1) (p.short-1) else comb (p.long-1) (p.short-1) 0

theorem layerTree_size (p : StandardPhase.Fork) (hp : LayerValid p) :
    (layerTree p).vertices.length = StandardPhase.size p := by
  by_cases e : p.stem = 1 <;> simp [layerTree,e,StandardPhase.size] <;> unfold LayerValid at hp <;> omega

theorem layerTree_mono {p q : StandardPhase.Fork} (hp : LayerValid p) (hq : LayerValid q)
    (h : StandardPhase.Below p q) : Embeds (layerTree p) (layerTree q) := by
  unfold LayerValid at hp hq
  unfold StandardPhase.Below at h
  by_cases e : p.stem = 1 <;> by_cases f : q.stem = 1 <;> simp [layerTree,e,f]
  · exact priv_DepthOneOpeningCombModels_fmono (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact graft_embed_positive_left (by decide) (priv_DepthOneOpeningCombModels_fmono (by omega) (by omega) (by decide) (by omega) (by omega))
  · omega
  · exact graft_mono (priv_DepthOneOpeningCombModels_fmono (by omega) (by omega) (by decide) (by omega) (by omega)) (embeds_refl _)

theorem layer_not_terminal {p : StandardPhase.Fork} (hp : LayerValid p) {t : RootedTree}
    (ht : Terminal t) : ¬ Embeds (layerTree p) t := by
  intro h
  apply priv_DepthOneOpeningCombModels_no_positive_terminal ht
  apply embeds_trans _ h
  unfold LayerValid at hp
  by_cases e : p.stem = 1 <;> simp [layerTree,e]
  · exact priv_DepthOneOpeningCombModels_fmono (by decide) (by omega) (by decide) (by omega) (by omega)
  · exact graft_embed_positive_left (by decide) (priv_DepthOneOpeningCombModels_fmono (by decide) (by omega) (by decide) (by omega) (by omega))

/-- Comb with external length 2 excludes all doubles and any longer external arm. -/
theorem combOuter_model (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hf : ¬ Embeds (forkTree 2 0 0) t) (hc : ¬ Embeds (comb 0 0 1) t) :
    Terminal t ∨ ∃ p, LayerValid p ∧ SameShape (layerTree p) t := by
  rcases shapes t hs hf with ⟨n,h⟩ | ⟨d,a,b,hd,hab,h⟩ | ⟨a,b,c,hab,h⟩ | ⟨a,b,c,d,hab,hcd,h⟩
  · exact Or.inl (Or.inl ⟨n,h⟩)
  · have he : d = 0 ∨ d = 1 := by omega
    rcases he with rfl | rfl
    · exact Or.inl (Or.inr ⟨a,b,hab,h⟩)
    · exact Or.inr ⟨⟨1,a+1,b+1⟩,by simp [LayerValid,hab],by simpa [layerTree] using h⟩
  · have hz : c = 0 := by
      by_cases z : c = 0
      · exact z
      · exact (hc (embeds_trans (graft_mono (priv_DepthOneOpeningCombModels_fmono (by decide) hab (by decide) (by omega) (by omega))
          (chainTree_embeds_iff.mpr (by omega : 1 ≤ c))) h.2.1)).elim
    subst c
    exact Or.inr ⟨⟨2,a+1,b+1⟩,by simp [LayerValid,hab],by simpa [layerTree] using h⟩
  · exact (hc (embeds_trans (graft_mono (priv_DepthOneOpeningCombModels_fmono (by decide) hab (by decide) (by omega) (by omega))
      (priv_DepthOneOpeningCombModels_le_chain_fork hcd (by omega : 1 ≤ c+1))) h.2.1)).elim

inductive CherryMove where
  | p (a b : Nat) | c (z : Nat) | d
  deriving DecidableEq, Repr, Hashable

def CherryMove.Valid : CherryMove → Prop
  | .p a b => 1 ≤ b ∧ b ≤ a
  | .c z => 1 ≤ z
  | .d => True

def CherryMove.size : CherryMove → Nat
  | .p a b => a+b+2
  | .c z => z+4
  | .d => 7

def CherryMove.Below : CherryMove → CherryMove → Prop
  | .p a b, .p x y => a ≤ x ∧ b ≤ y
  | .p a _, _ => a = 1
  | .c z, .c w => z ≤ w
  | .c z, .d => z ≤ 2
  | .d, .d => True
  | _, _ => False

def CherryMove.tree : CherryMove → RootedTree
  | .p a b => forkTree 1 (a-1) (b-1)
  | .c z => comb 0 0 (z-1)
  | .d => double 0 0 0 0

theorem CherryMove.tree_size (p : CherryMove) (hp : p.Valid) :
    p.tree.vertices.length = p.size := by cases p <;> simp [tree,Valid,size] at * <;> omega

theorem CherryMove.tree_mono {p q : CherryMove} (hp : p.Valid) (hq : q.Valid)
    (h : p.Below q) : Embeds p.tree q.tree := by
  cases p <;> cases q <;> simp only [Valid,Below,tree] at *
  · exact priv_DepthOneOpeningCombModels_fmono (by omega) (by omega) (by decide) (by omega) (by omega)
  · exact graft_embed_positive_left (by decide) (priv_DepthOneOpeningCombModels_fmono (by omega) (by decide) (by decide) (by omega) (by omega))
  · exact graft_embed_positive_left (by decide) (priv_DepthOneOpeningCombModels_fmono (by omega) (by decide) (by decide) (by omega) (by omega))
  · exact graft_mono (embeds_refl _) (chainTree_embeds_iff.mpr (by omega))
  · exact graft_mono (embeds_refl _) (priv_DepthOneOpeningCombModels_le_chain_fork (by decide) (by omega))
  · exact embeds_refl _

theorem CherryMove.tree_not_terminal (p : CherryMove) (hp : p.Valid) {t : RootedTree}
    (ht : Terminal t) : ¬ Embeds p.tree t := by
  intro h
  apply priv_DepthOneOpeningCombModels_no_positive_terminal ht
  apply embeds_trans _ h
  cases p <;> simp only [Valid,tree] at *
  · exact priv_DepthOneOpeningCombModels_fmono (by decide) (by omega) (by decide) (by omega) (by omega)
  · exact graft_embed_positive_left (by decide) (embeds_refl _)
  · exact graft_embed_positive_left (by decide) (embeds_refl _)

/-- A long inner branch forces every remaining child fork to be a cherry,
except when it is the root's sole branch. -/
theorem combInner_model (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hf : ¬ Embeds (forkTree 2 0 0) t) (hc : ¬ Embeds (comb 1 0 0) t) :
    Terminal t ∨ ∃ p : CherryMove, p.Valid ∧ SameShape p.tree t := by
  rcases shapes t hs hf with ⟨n,h⟩ | ⟨d,a,b,hd,hab,h⟩ | ⟨a,b,c,hab,h⟩ | ⟨a,b,c,d,hab,hcd,h⟩
  · exact Or.inl (Or.inl ⟨n,h⟩)
  · have he : d = 0 ∨ d = 1 := by omega
    rcases he with rfl | rfl
    · exact Or.inl (Or.inr ⟨a,b,hab,h⟩)
    · exact Or.inr ⟨.p (a+1) (b+1),by simp [CherryMove.Valid,hab],by simpa [CherryMove.tree] using h⟩
  · have hz : a = 0 := by
      by_cases z : a = 0
      · exact z
      · exact (hc (embeds_trans (graft_mono (priv_DepthOneOpeningCombModels_fmono (by decide) hab (by decide) (by omega) (by omega))
          (chainTree_embeds_iff.mpr (by omega : 0 ≤ c))) h.2.1)).elim
    have hb : b = 0 := by omega
    subst a; subst b
    exact Or.inr ⟨.c (c+1),by simp [CherryMove.Valid],by simpa [CherryMove.tree] using h⟩
  · have ha : a = 0 := by
      by_cases z : a = 0
      · exact z
      · exact (hc (embeds_trans (graft_mono (priv_DepthOneOpeningCombModels_fmono (by decide) hab (by decide) (by omega) (by omega))
          (priv_DepthOneOpeningCombModels_le_chain_fork hcd (by omega : 0 ≤ c+1))) h.2.1)).elim
    have hc' : c = 0 := by
      by_cases z : c = 0
      · exact z
      · exact (hc (embeds_trans (graft_mono_swap (priv_DepthOneOpeningCombModels_fmono (by decide) hcd (by decide) (by omega) (by omega))
          (priv_DepthOneOpeningCombModels_le_chain_fork hab (by omega : 0 ≤ a+1))) h.2.1)).elim
    have hb : b = 0 := by omega
    have hd' : d = 0 := by omega
    subst a; subst b; subst c; subst d
    exact Or.inr ⟨.d,True.intro,h⟩

end WeakTree3.DepthOneOpening

/-! === CherryModel === -/
namespace WeakTree3.CherryModel
open CertificateSemantics
open DepthOneOpening
abbrev Move := CherryMove
abbrev Valid := CherryMove.Valid
abbrev size := CherryMove.size
abbrev Below := CherryMove.Below

def Embeds (p q : Move) : Prop := p.Valid ∧ q.Valid ∧ p.Below q
instance (p q : Move) : Decidable (Embeds p q) := by
  cases p <;> cases q <;> simp only [Embeds, CherryMove.Below, CherryMove.Valid] <;> infer_instance
instance : BEq Move := ⟨fun x y => decide (x = y)⟩
instance : LawfulBEq Move where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

theorem trans {p q r : Move} (h : Embeds p q) (g : Embeds q r) : Embeds p r := by
  refine ⟨h.1,g.2.1,?_⟩
  have hp := h.1
  have hq := g.1
  have hr := g.2.1
  have h' := h.2.2
  have g' := g.2.2
  cases p <;> cases q <;> cases r <;> simp only [CherryMove.Valid,CherryMove.Below] at * <;> omega

def key : Move → Nat × Nat × Nat
  | .p a b => (0,a,b)
  | .c z => (1,z,0)
  | .d => (2,0,0)

def canon (s : List Move) : List Move := s.mergeSort fun x y =>
  let a := key x
  let b := key y
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))

theorem mem_canon (s : List Move) (q : Move) : q ∈ canon s ↔ q ∈ s := List.mem_mergeSort

def opts (B : Nat) : List Move :=
  ((List.range' 1 ((B-2)/2)).flatMap fun b => (List.range' b (B-1-b-b)).map (fun a => .p a b)) ++
  ((List.range' 1 (B-4)).map .c) ++ (if 7 ≤ B then [.d] else [])

theorem mem_opts (B : Nat) (p : Move) : p ∈ opts B ↔ p.Valid ∧ p.size ≤ B := by
  cases p with
  | p a b =>
    simp only [opts,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range'_1,CherryMove.p.injEq,
      reduceCtorEq,and_false,false_and,or_false,false_or,exists_false, CherryMove.Valid,CherryMove.size]
    have e : CherryMove.p a b ∉ (if 7 ≤ B then [CherryMove.d] else []) := by split <;> simp
    simp only [e,or_false]
    constructor
    · rintro ⟨b',⟨_,_⟩,a',⟨_,_⟩,rfl,rfl⟩; omega
    · rintro ⟨⟨_,_⟩,_⟩; exact ⟨b,⟨by omega,by omega⟩,a,⟨by omega,by omega⟩,rfl,rfl⟩
  | c z =>
    simp only [opts,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range'_1,CherryMove.c.injEq,
      reduceCtorEq,and_false,false_and,or_false,false_or,exists_false,CherryMove.Valid,CherryMove.size]
    have e : CherryMove.c z ∉ (if 7 ≤ B then [CherryMove.d] else []) := by split <;> simp
    simp only [e,or_false]
    constructor
    · rintro ⟨z',⟨_,_⟩,rfl⟩; omega
    · rintro ⟨_,_⟩; exact ⟨z,⟨by omega,by omega⟩,rfl⟩
  | d =>
    simp only [opts,List.mem_append,List.mem_map,List.mem_flatMap,reduceCtorEq,and_false,false_and,
      or_false,false_or,exists_false,CherryMove.Valid,CherryMove.size,true_and]
    split <;> simp_all

abbrev History (B : Nat) (h : List Move) := ReachableHistory Embeds (fun n p => p ∈ opts n) 7 B h

def shell (B : Nat) : List Move := (opts (B+1)).filter fun p => decide (p.size = B+1)
def check (B : Nat) (ss : Std.HashSet (List Move)) : Bool :=
  ss.toList.all fun s => (shell B).all fun q => s.any fun p => decide (Embeds p q)

def layers : Nat → Std.HashSet (List Move) × Bool
  | 0 => ((∅ : Std.HashSet (List Move)).insert [], true)
  | n+1 =>
    let (ss, ok) := layers n
    let B := 7+n
    (hashNext Embeds canon opts B ss, ok && (if B ≥ 50 then check B ss else true))

theorem fst_layers (n : Nat) : (layers n).1 = hashLayer Embeds canon opts 7 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [layers,hashLayer,ih]

axiom checked : ((layers 89).1.isEmpty && (layers 89).2) = true

theorem priv_CherryModel_checked_pair : (layers 89).1.isEmpty = true ∧ (layers 89).2 = true := by
  simpa only [Bool.and_eq_true] using checked

theorem no_history_96 {h : List Move} : ¬ History 96 h := by
  have he := priv_CherryModel_checked_pair.1
  rw [fst_layers] at he
  exact no_history_of_hashLayer_empty Embeds canon opts 7 @trans mem_canon he

theorem priv_CherryModel_checks_down (n m : Nat) (h : m < n) (ok : (layers n).2 = true)
    (hm : 50 ≤ 7+m) : check (7+m) (hashLayer Embeds canon opts 7 m) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have a : (layers n).2 = true ∧ (if 50 ≤ 7+n then check (7+n) (layers n).1 else true) = true := by
      simpa only [layers,Bool.and_eq_true] using ok
    obtain ⟨ha,hb⟩ := a
    by_cases e : m=n
    · subst m
      simpa [hm,fst_layers] using hb
    · exact ih (by omega) ha

theorem priv_CherryModel_shrink_to_shell (B : Nat) (hB : 50 ≤ B) (q : Move) (hq : q.Valid)
    (hs : B < q.size) : ∃ p, p.Valid ∧ p.size = B+1 ∧ Embeds p q := by
  cases q with
  | d => simp [CherryMove.size] at hs; omega
  | c z =>
    have h : (CherryMove.c (B-3)).Valid := by simp [CherryMove.Valid]; omega
    exact ⟨.c (B-3),h,by simp [CherryMove.size]; omega,h,hq,by simp [CherryMove.Below,CherryMove.size] at *; omega⟩
  | p a b =>
    simp only [CherryMove.Valid,CherryMove.size] at hq hs
    let y := min b ((B-1)/2)
    let x := B-1-y
    have hy : 1 ≤ y := by dsimp [y]; omega
    have hyx : y ≤ x := by dsimp [x,y]; omega
    have hxa : x ≤ a := by
      rcases Nat.le_total b ((B-1)/2) with h | h
      · dsimp [x,y]; rw [Nat.min_eq_left h]; omega
      · dsimp [x,y]; rw [Nat.min_eq_right h]; omega
    have h : (CherryMove.p x y).Valid := ⟨hy,hyx⟩
    exact ⟨.p x y,h,by simp [CherryMove.size,x]; omega,h,hq,hxa,Nat.min_le_left _ _⟩

theorem shell_fits {n : Nat} {h : List Move} (hb : 50 ≤ 7+n) (hn : n ≤ 88)
    (hh : History (7+n) h) (q : Move) (hq : q.Valid)
    (fresh : ¬ Blocked Embeds h q) : q.size ≤ 7+n := by
  by_cases hs : q.size ≤ 7+n
  · exact hs
  · obtain ⟨p,hp,hp',he⟩ := priv_CherryModel_shrink_to_shell _ hb q hq (by omega)
    have cs := priv_CherryModel_checks_down 89 n (by omega) priv_CherryModel_checked_pair.2 hb
    obtain ⟨st,hm,hh'⟩ := history_blocked_in_hashLayer Embeds canon opts 7 @trans mem_canon hh
    have cst := List.all_eq_true.mp cs st (Std.HashSet.mem_toList.mpr hm)
    have psh : p ∈ shell (7+n) := List.mem_filter.mpr ⟨(mem_opts _ _).mpr ⟨hp,by omega⟩,by simp [hp']⟩
    have pr := List.all_eq_true.mp cst p psh
    have blocked : Blocked Embeds st p := by simpa [List.any_eq_true,Blocked] using pr
    obtain ⟨r,hr,hrp⟩ := (hh' p).mp blocked
    exact False.elim (fresh ⟨r,hr,trans hrp he⟩)

end WeakTree3.CherryModel

/-! === DepthModelRows === -/
namespace WeakTree3.DepthModel
open CertificateSemantics

/-- Upper bound on the surviving row counts and bounded points after a root-fork
switch with short arm `b`. The numeric check does not itself prove the cover. -/
def rowExpression (B : Nat) (s : List Move) (b : Nat) : Nat :=
  let h := B+1
  let p := if s.any (fun q => match q with | .p _ => true | _ => false) then 0 else 1
  let u := s.foldl (fun n q => match q with | .p a | .c a _ => min n (a-1) | _ => n) h
  let v := if p=0 then 0 else s.foldl (fun n q => match q with | .c _ z => min n (z-1) | _ => n) h
  let w := s.foldl (fun n q => min n (match q with
      | .p _ => 0 | .c _ z => z-2 | .d _ y => y-1)) h
  let n := min u (b-2) + min v (b-1) + min w (b-2) + p
  let d := B-1-2*b
  let finite := 2*h*h+h+d*(d+1)/2
  (h+finite)*2^(b+n)

def priv_DepthModelRows_checkRows (B : Nat) (ss : Std.HashSet (List Move)) : Bool :=
  ss.toList.all fun s =>
    (List.range' 1 ((B-1)/2)).all fun b => decide (rowExpression B s b ≤ 37984690765824)

def priv_DepthModelRows_layers : Nat → Std.HashSet (List Move) × Bool
  | 0 =>
    let s := (∅ : Std.HashSet (List Move)).insert []
    (s,priv_DepthModelRows_checkRows 7 s)
  | n+1 =>
    let prev := priv_DepthModelRows_layers n
    let s := hashNext Embeds canon opts (7+n) prev.1
    (s,prev.2 && priv_DepthModelRows_checkRows (7+(n+1)) s)

theorem priv_DepthModelRows_layers_eq (n : Nat) : (priv_DepthModelRows_layers n).1 = hashLayer Embeds canon opts 7 n := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [priv_DepthModelRows_layers, hashLayer, ih]

theorem priv_DepthModelRows_sound {n : Nat} (h : (priv_DepthModelRows_layers n).2 = true) (k : Nat) (hk : k ≤ n) :
    priv_DepthModelRows_checkRows (7+k) (hashLayer Embeds canon opts 7 k) = true := by
  induction n with
  | zero => have e : k=0 := by omega
            subst k
            exact h
  | succ n ih =>
    have hp : (priv_DepthModelRows_layers n).2 = true ∧
        priv_DepthModelRows_checkRows (7+(n+1)) (hashNext Embeds canon opts (7+n) (priv_DepthModelRows_layers n).1) = true := by
      simpa only [priv_DepthModelRows_layers, Bool.and_eq_true] using h
    by_cases e : k=n+1
    · subst k
      simpa only [priv_DepthModelRows_layers, priv_DepthModelRows_layers_eq, hashLayer] using hp.2
    · exact ih hp.1 (by omega)

axiom rows_checked : (priv_DepthModelRows_layers 58).2 = true

/-- A representative of the current forbidden set has a certified row expression. -/
theorem reachable_row_bound {n : Nat} {hist : List Move} (hn : n ≤ 58)
    (hh : History 7 (7+n) hist) {b : Nat} (hb : 1 ≤ b) (hfit : 2*b+1 ≤ 7+n) :
    ∃ s, Equivalent Embeds s hist ∧ rowExpression (7+n) s b ≤ 37984690765824 := by
  obtain ⟨s, hs, he⟩ := history_blocked_in_hashLayer Embeds canon opts 7
    @emb_trans mem_canon (history_options hh)
  have ch := priv_DepthModelRows_sound rows_checked n hn
  have hs' := List.all_eq_true.mp ch s (Std.HashSet.mem_toList.mpr hs)
  have hb' : b ∈ List.range' 1 ((7+n-1)/2) := List.mem_range'_1.mpr ⟨hb,by omega⟩
  exact ⟨s, he, of_decide_eq_true (List.all_eq_true.mp hs' b hb')⟩

theorem reachable_row_bound_valid {n : Nat} {hist : List Move} (hn : n ≤ 58)
    (hh : History 7 (7+n) hist) {b : Nat} (hb : 1 ≤ b) (hfit : 2*b+1 ≤ 7+n) :
    ∃ s, Equivalent Embeds s hist ∧ (∀ p ∈ s, Valid p ∧ size p ≤ 7+n) ∧
      rowExpression (7+n) s b ≤ 37984690765824 := by
  obtain ⟨s, hs, he⟩ := history_blocked_in_hashLayer Embeds canon opts 7
    @emb_trans mem_canon (history_options hh)
  have ch := priv_DepthModelRows_sound rows_checked n hn
  have hs' := List.all_eq_true.mp ch s (Std.HashSet.mem_toList.mpr hs)
  have hb' : b ∈ List.range' 1 ((7+n-1)/2) := List.mem_range'_1.mpr ⟨hb,by omega⟩
  refine ⟨s, he, ?_, of_decide_eq_true (List.all_eq_true.mp hs' b hb')⟩
  intro p hp
  exact hashLayer_all_members Embeds canon opts 7 (fun B q => Valid q ∧ size q ≤ B)
    (fun h hq => ⟨hq.1,Nat.le_trans hq.2 h⟩) (fun hq => (mem_opts _ _).mp hq) mem_canon n hs hp

end WeakTree3.DepthModel

/-! === RowCharging === -/
/-! A generic row/exception charging bound with a budget growing by one
per move. Row covers may overlap: the input `row` assigns each move to just
one row, or to the exceptional moves. Ranks start at zero. -/
namespace WeakTree3.RowCharging

universe u v
variable {α : Type u} {ρ : Type v}

/-- `none` is an exceptional move; `some r` assigns the move to row `r`. -/
def exceptions (row : α → Option ρ) (xs : List α) : Nat :=
  (xs.filter fun x => (row x).isNone).length

/-- Along the history, earlier moves of the same row have larger rank. -/
def RowStrict (row : α → Option ρ) (rank : α → Nat) (xs : List α) : Prop :=
  xs.Pairwise fun x y => ∀ r, row x = some r → row y = some r → rank y < rank x

theorem priv_RowCharging_fits_filter_credit (size : α → Nat) (keep : α → Bool)
    {B : Nat} {xs : List α} (hf : Fits size B xs) :
    Fits size (B + (xs.filter fun x => !(keep x)).length) (xs.filter keep) := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := hf
    have hind := ih ht
    cases h : keep x with
    | false => simpa [h, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hind
    | true =>
      simp only [List.filter_cons, h, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      exact ⟨by omega, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hind⟩

theorem priv_RowCharging_filter_lengths (keep : α → Bool) (xs : List α) :
    (xs.filter keep).length + (xs.filter fun x => !(keep x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h] <;> omega

theorem priv_RowCharging_descending_length (rank : α → Nat) (xs : List α) (k : Nat)
    (hs : xs.Pairwise fun x y => rank y < rank x) (hk : ∀ x ∈ xs, rank x < k) :
    xs.length ≤ k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead, ht⟩ := List.pairwise_cons.mp hs
    have htail := ih (rank x) ht hhead
    have hx := hk x (by simp)
    simp only [List.length_cons]
    omega

/-- If at most `E` moves are exceptional, and every other move is assigned to a
row in `rows`, the final next budget is at most `(B+E) * 2^rows.length`.
Each rank need only be less than the size of the move to which it is assigned.
The list of rows need not be duplicate-free (duplicates only weaken the bound). -/
theorem final_budget_le [DecidableEq ρ] (size rank : α → Nat)
    (row : α → Option ρ) (rows : List ρ) (xs : List α) (B E : Nat)
    (hf : Fits size B xs) (hst : RowStrict row rank xs)
    (hcover : ∀ x ∈ xs, ∀ r, row x = some r → r ∈ rows)
    (hrank : ∀ x ∈ xs, ∀ r, row x = some r → rank x < size x)
    (hexc : exceptions row xs ≤ E) :
    B + xs.length ≤ (B+E) * 2^rows.length := by
  match xs with
  | [] =>
    have h : 1 ≤ 2^rows.length := Nat.pow_pos (by decide)
    simpa using calc
      B ≤ B+E := by omega
      _ = (B+E)*1 := by simp
      _ ≤ (B+E)*2^rows.length := Nat.mul_le_mul_left _ h
  | x :: xt =>
    have hx := hf.1
    have hfit := hf.2
    obtain ⟨hhead, hpair⟩ := List.pairwise_cons.mp hst
    cases he : row x with
    | none =>
      have hcount : 1 + exceptions row xt ≤ E := by
        simpa [exceptions, he, Nat.add_comm] using hexc
      have hrec := final_budget_le size rank row rows xt (B+1) (E-1) hfit hpair
        (fun y hy => hcover y (by simp [hy]))
        (fun y hy => hrank y (by simp [hy])) (by omega)
      have hB : B+1+(E-1) = B+E := by omega
      simpa [List.length_cons, hB, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec
    | some r =>
      -- Charge the whole first row now and delete it from the remaining history.
      -- Fits is preserved after raising the starting budget by the deleted count.
      let keep : α → Bool := fun y => decide (row y ≠ some r)
      let ys := (x::xt).filter keep
      let charged := ((x::xt).filter fun y => !(keep y)).length
      have hmem := hcover x (by simp) r he
      have hrows := List.length_erase_of_mem hmem
      have hrowspos := List.length_pos_of_mem hmem
      have hcharge : charged ≤ B := by
        have hp : (xt.filter (fun y => !(keep y))).Pairwise (fun a b => rank b < rank a) := by
          let p : α → Bool := fun y => !(keep y)
          have hi : xt.Pairwise (fun a b => p a = true → p b = true → rank b < rank a) := by
            apply hpair.imp
            intro a b hab ha hb
            exact hab r (by simpa [p, keep] using ha) (by simpa [p, keep] using hb)
          simpa [p] using (List.pairwise_filter (p := p)).mpr hi
        have hbelow : ∀ y ∈ xt.filter (fun y => !(keep y)), rank y < rank x := by
          intro y hy
          obtain ⟨hy, hrow⟩ := List.mem_filter.mp hy
          exact hhead y hy r he (by simpa [keep] using hrow)
        have ht := priv_RowCharging_descending_length rank _ (rank x) hp hbelow
        have hr := hrank x (by simp) r he
        have hc : charged = 1 + (xt.filter (fun y => !(keep y))).length := by
          simp [charged, keep, he, Nat.add_comm]
        omega
      have hycover : ∀ y ∈ ys, ∀ s, row y = some s → s ∈ rows.erase r := by
        intro y hy s hs
        obtain ⟨hy, hk⟩ := List.mem_filter.mp hy
        have hne : s ≠ r := by simpa [keep, hs] using hk
        exact (List.mem_erase_of_ne hne).2 (hcover y hy s hs)
      have hyrank : ∀ y ∈ ys, ∀ s, row y = some s → rank y < size y :=
        fun y hy => hrank y (List.mem_filter.mp hy).1
      have hyexc : exceptions row ys ≤ E := by
        have hs : ys.Sublist (x::xt) := List.filter_sublist
        exact Nat.le_trans (hs.filter (fun y => (row y).isNone)).length_le hexc
      have hyfit : Fits size (B+charged) ys := priv_RowCharging_fits_filter_credit size keep hf
      have hyst : RowStrict row rank ys := List.Pairwise.filter _ hst
      have hrec := final_budget_le size rank row (rows.erase r) ys (B+charged) E
        hyfit hyst hycover hyrank hyexc
      have hsum : ys.length + charged = (x::xt).length := priv_RowCharging_filter_lengths keep _
      have hpow : 2^rows.length = 2 * 2^(rows.erase r).length := by
        have hlen : rows.length = (rows.erase r).length+1 := by omega
        rw [hlen, Nat.pow_succ, Nat.mul_comm]
      calc
        B + (x::xt).length = B + charged + ys.length := by omega
        _ ≤ (B+charged+E)*2^(rows.erase r).length := hrec
        _ ≤ (2*(B+E))*2^(rows.erase r).length := Nat.mul_le_mul_right _ (by omega)
        _ = (B+E)*2^rows.length := by rw [hpow]; ac_rfl
termination_by (rows.length, xs.length)
decreasing_by
  · simp_wf
    omega
  · simp_wf
    omega

/-- Derive strict row descent from a bad history: within a row, nondecreasing
rank would imply an embedding (or any other forbidden forward relation). -/
theorem rowStrict_of_bad (row : α → Option ρ) (rank : α → Nat) (embeds : α → α → Prop)
    {xs : List α} (hbad : xs.Pairwise fun x y => ¬ embeds x y)
    (hrow : ∀ x y r, row x = some r → row y = some r → rank x ≤ rank y → embeds x y) :
    RowStrict row rank xs :=
  hbad.imp (fun h r hx hy => Nat.lt_of_not_ge (fun hle => h (hrow _ _ r hx hy hle)))

theorem priv_RowCharging_length_le_cover [DecidableEq α] {xs ys : List α}
    (hn : xs.Nodup) (hc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xt ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    have hm := hc x (by simp)
    have hb := ih (ys := ys.erase x) ht (fun y hy =>
      (List.mem_erase_of_ne (by intro he; exact hx (he ▸ hy))).2 (hc y (by simp [hy])))
    have hl := List.length_erase_of_mem hm
    have hpos := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

/-- Bound the exceptional count by an explicit point cover. This only needs
uniqueness of the exceptional subsequence. -/
theorem exceptions_le_cover [DecidableEq α] (row : α → Option ρ) (xs points : List α)
    (hn : (xs.filter fun x => (row x).isNone).Nodup)
    (hc : ∀ x ∈ xs, row x = none → x ∈ points) :
    exceptions row xs ≤ points.length :=
  priv_RowCharging_length_le_cover hn (fun x hx =>
    let ⟨hm, he⟩ := List.mem_filter.mp hx
    hc x hm (by simpa using he))

/-- Row/point cover form of the bound. Reflexivity of the forbidden relation
makes the bad history duplicate-free, so each exceptional point is charged
at most once. This is the form used in the opening analyses. -/
theorem final_budget_le_of_cover [DecidableEq α] [DecidableEq ρ]
    (size rank : α → Nat) (row : α → Option ρ) (embeds : α → α → Prop)
    (rows : List ρ) (points xs : List α) (B : Nat)
    (hf : Fits size B xs) (hbad : xs.Pairwise fun x y => ¬ embeds x y)
    (hrefl : ∀ x, embeds x x)
    (hrow : ∀ x y r, row x = some r → row y = some r → rank x ≤ rank y → embeds x y)
    (hcover : ∀ x ∈ xs, ∀ r, row x = some r → r ∈ rows)
    (hrank : ∀ x ∈ xs, ∀ r, row x = some r → rank x < size x)
    (hpoints : ∀ x ∈ xs, row x = none → x ∈ points) :
    B + xs.length ≤ (B+points.length) * 2^rows.length := by
  have hnodup : xs.Nodup := hbad.imp (by
    intro x y h he
    subst y
    exact h (hrefl x))
  exact final_budget_le size rank row rows xs B points.length hf
    (rowStrict_of_bad row rank embeds hbad hrow) hcover hrank
    (exceptions_le_cover row xs points (List.Pairwise.filter _ hnodup) hpoints)

end WeakTree3.RowCharging

/-! === DepthTail === -/
namespace WeakTree3.DepthTail
open CertificateSemantics
abbrev Move := Sum DepthModel.Move TwoArms.Move

def Valid : Move → Prop := Sum.elim DepthModel.Valid TwoArms.Valid
def size : Move → Nat := Sum.elim DepthModel.size TwoArms.size
abbrev Fits := RowCharging.Fits size

/-- Comparisons intentionally omit pre-switch to terminal edges. For the
onward terminal fork comparison we only use embeddings at the root. -/
def Below : Move → Move → Prop
  | .inl p, .inl q => DepthModel.Below p q
  | .inr p, .inr q => TwoArms.Embeds p q
  | .inr (.chain h), .inl (.p a) => h ≤ a+2
  | .inr (.chain h), .inl (.c a z) => h ≤ max (a+1) z + 1
  | .inr (.chain h), .inl (.d a b) => h ≤ max (a+1) (b+1) + 1
  | .inr (.fork a b), .inl (.c x z) => (a ≤ x+1 ∧ b ≤ z) ∨ (a ≤ z ∧ b ≤ x+1)
  | .inr (.fork a b), .inl (.d x y) => a ≤ x+1 ∧ b ≤ y+1
  | _, _ => False

abbrev Bad (xs : List Move) := xs.Pairwise (fun p q => ¬ Below p q)

theorem below_refl (p : Move) : Below p p := by
  rcases p with p | p <;> cases p <;> simp [Below,DepthModel.Below,TwoArms.Embeds]

theorem fits_mono {xs : List Move} {B C : Nat} (hf : Fits B xs) (h : B ≤ C) : Fits C xs := by
  induction xs generalizing B C with
  | nil => trivial
  | cons p ps ih => exact ⟨Nat.le_trans hf.1 h, ih hf.2 (by omega)⟩

theorem fits_append (B : Nat) (pre tail : List Move) :
    Fits B (pre ++ tail) ↔ Fits B pre ∧ Fits (B+pre.length) tail := by
  induction pre generalizing B with
  | nil => simp [RowCharging.Fits]
  | cons p ps ih =>
    simp only [List.cons_append, RowCharging.Fits, List.length_cons, ih]
    rw [show B+1+ps.length = B+(ps.length+1) by omega]
    exact and_assoc.symm

/-- An all-pre-switch prefix yields a reachable compressed history. -/
theorem prefix_history (B : Nat) (xs : List DepthModel.Move) (prior : List DepthModel.Move)
    (hist : DepthModel.History 7 B prior) (hf : Fits B (xs.map Sum.inl))
    (hb : Bad (xs.map Sum.inl)) (hv : ∀ q ∈ xs, DepthModel.Valid q)
    (fresh : ∀ q ∈ xs, ¬ Blocked DepthModel.Embeds prior q) :
    DepthModel.History 7 (B+xs.length) (xs.reverse ++ prior) := by
  induction xs generalizing B prior with
  | nil => simpa using hist
  | cons p ps ih =>
    have nxt : DepthModel.History 7 (B+1) (p::prior) :=
      .step hist ⟨hv p List.mem_cons_self,hf.1⟩ (fresh p List.mem_cons_self)
    have h := ih (B+1) _ nxt hf.2 (List.pairwise_cons.mp hb).2
      (fun q hq => hv q (List.mem_cons_of_mem _ hq)) (by
        intro q hq hbq
        obtain ⟨r,hr,he⟩ := hbq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (List.pairwise_cons.mp hb).1 (Sum.inl q) (List.mem_map.mpr ⟨q,hq,rfl⟩) he.2.2
        · exact fresh q (List.mem_cons_of_mem _ hq) ⟨r,hr,he⟩)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.reverse_cons,List.append_assoc] using h

theorem priv_DepthTail_history_exists_at {B C : Nat} {h : List DepthModel.Move}
    (hh : DepthModel.History 7 B h) (hC : 7 ≤ C) (hle : C ≤ B) :
    ∃ h', DepthModel.History 7 C h' := by
  induction hh with
  | nil =>
    have e : C = 7 := by omega
    subst C
    exact ⟨[],.nil⟩
  | @step B h q hh hq hb ih =>
    by_cases e : C=B+1
    · subst C
      exact ⟨q::h,.step hh hq hb⟩
    · exact ih (by omega)

theorem modeled_prefix_bound (xs : List DepthModel.Move) (hf : Fits 7 (xs.map Sum.inl))
    (hb : Bad (xs.map Sum.inl)) (hv : ∀ q ∈ xs, DepthModel.Valid q) :
    7+xs.length ≤ 65 := by
  by_cases h : 7+xs.length ≤ 65
  · exact h
  · have hh := prefix_history 7 xs [] .nil hf hb hv (by simp [Blocked])
    obtain ⟨_,he⟩ := priv_DepthTail_history_exists_at hh (C:=66) (by decide) (by omega)
    exact False.elim (DepthModel.no_history_66 he)

theorem split (xs : List Move) : (∃ pre : List DepthModel.Move, xs = pre.map Sum.inl) ∨
    ∃ (pre : List DepthModel.Move) (q : TwoArms.Move) (tail : List Move),
      xs = pre.map Sum.inl ++ .inr q :: tail := by
  induction xs with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons q qs ih =>
    cases q with
    | inr q => exact Or.inr ⟨[],q,qs,rfl⟩
    | inl p =>
      rcases ih with ⟨ps,e⟩ | ⟨ps,q,tail,e⟩
      · exact Or.inl ⟨p::ps,by simp [e]⟩
      · exact Or.inr ⟨p::ps,q,tail,by simp [e]⟩

end WeakTree3.DepthTail

/-! === DepthOneOpeningCross === -/
namespace WeakTree3.DepthOneOpening

theorem chain_into_graft_left {n : Nat} {s t : RootedTree}
    (h : Embeds (chainTree n) s) : Embeds (chainTree (n+1)) (graft s t) := by
  obtain ⟨u,hu,hn⟩ := chainTree_embeds_tree_iff.mp h
  exact chainTree_embeds_tree_iff.mpr ⟨1::u,graft_mem_left hu,by simp; omega⟩

theorem chain_into_graft_right {n : Nat} {s t : RootedTree}
    (h : Embeds (chainTree n) t) : Embeds (chainTree (n+1)) (graft s t) := by
  obtain ⟨u,hu,hn⟩ := chainTree_embeds_tree_iff.mp h
  exact chainTree_embeds_tree_iff.mpr ⟨2::u,graft_mem_right hu,by simp; omega⟩

theorem fork_into_graft {a b : Nat} {s t : RootedTree}
    (h : Embeds (chainTree a) s) (k : Embeds (chainTree b) t) :
    Embeds (forkTree 0 a b) (graft s t) := by
  obtain ⟨u,hu,ha⟩ := chainTree_embeds_tree_iff.mp h
  obtain ⟨v,hv,hb⟩ := chainTree_embeds_tree_iff.mp k
  exact forkTree_embeds_of_witness ⟨[],1::u,2::v,(graft s t).root,graft_mem_left hu,graft_mem_right hv,
    meet_diverge (p := []) (by decide : 1 ≠ 2),by simp,by simp; omega,by simp; omega⟩

theorem fork_into_graft_swap {a b : Nat} {s t : RootedTree}
    (h : Embeds (chainTree a) t) (k : Embeds (chainTree b) s) :
    Embeds (forkTree 0 a b) (graft s t) := by
  obtain ⟨u,hu,ha⟩ := chainTree_embeds_tree_iff.mp h
  obtain ⟨v,hv,hb⟩ := chainTree_embeds_tree_iff.mp k
  exact forkTree_embeds_of_witness ⟨[],2::u,1::v,(graft s t).root,graft_mem_right hu,graft_mem_left hv,
    meet_diverge (p := []) (by decide : 2 ≠ 1),by simp,by simp; omega,by simp; omega⟩

theorem chain_shorten {n m : Nat} {t : RootedTree} (h : n ≤ m) (e : Embeds (chainTree m) t) :
    Embeds (chainTree n) t := embeds_trans (chainTree_embeds_iff.mpr h) e

def depthTail_tree (p : DepthTail.Move) : RootedTree := Sum.elim depthTree terminalShape p

theorem depthTail_tree_size (p : DepthTail.Move) (h : DepthTail.Valid p) :
    (depthTail_tree p).vertices.length = DepthTail.size p := by
  rcases p with p | p
  · exact depthTree_size p h
  · exact terminal_size h

theorem priv_DepthOneOpeningCross_depthTerminal_chain {h : Nat} {p : DepthModel.Move}
    (hh : 1 ≤ h) (hv : DepthModel.Valid p) (he : DepthTail.Below (.inr (.chain h)) (.inl p)) :
    Embeds (chainTree (h-1)) (depthTree p) := by
  cases p with
  | p a =>
    simp only [DepthModel.Valid, DepthTail.Below, depthTree] at *
    exact (chainTree_embeds_forkTree_iff (by omega : 0 ≤ a-1)).mpr (by omega)
  | c a z =>
    simp only [DepthModel.Valid, DepthTail.Below, depthTree] at *
    rcases Nat.le_total (a+1) z with le | le
    · rw [Nat.max_eq_right le] at he
      exact chain_shorten (by omega : h-1 ≤ z-1+1) (chain_into_graft_right (n := z-1)
        (chainTree_embeds_iff.mpr (Nat.le_refl _)))
    · rw [Nat.max_eq_left le] at he
      apply chain_shorten (show h-1 ≤ a+1 by omega)
      apply chain_into_graft_left (n := a)
      exact (chainTree_embeds_forkTree_iff (by omega : 0 ≤ a-1)).mpr (by omega)
  | d a b =>
    simp only [DepthModel.Valid, DepthTail.Below, depthTree] at *
    rw [Nat.max_eq_left (by omega : b+1 ≤ a+1)] at he
    apply chain_shorten (show h-1 ≤ a+1 by omega)
    apply chain_into_graft_left (n := a)
    exact (chainTree_embeds_forkTree_iff (by omega : 0 ≤ a-1)).mpr (by omega)

theorem priv_DepthOneOpeningCross_depthTerminal_fork {a b : Nat} {p : DepthModel.Move}
    (hab : 1 ≤ b ∧ b ≤ a) (hv : DepthModel.Valid p)
    (he : DepthTail.Below (.inr (.fork a b)) (.inl p)) :
    Embeds (forkTree 0 (a-1) (b-1)) (depthTree p) := by
  cases p with
  | p x => exact False.elim he
  | c x z =>
    simp only [DepthModel.Valid, DepthTail.Below, depthTree] at *
    rcases he with h | h
    · apply fork_into_graft
      · exact (chainTree_embeds_forkTree_iff (by omega : 0 ≤ x-1)).mpr (by omega)
      · exact chainTree_embeds_iff.mpr (by omega)
    · apply fork_into_graft_swap
      · exact chainTree_embeds_iff.mpr (by omega)
      · exact (chainTree_embeds_forkTree_iff (by omega : 0 ≤ x-1)).mpr (by omega)
  | d x y =>
    simp only [DepthModel.Valid, DepthTail.Below, depthTree] at *
    apply fork_into_graft
    · exact (chainTree_embeds_forkTree_iff (by omega : 0 ≤ x-1)).mpr (by omega)
    · exact (chainTree_embeds_forkTree_iff (by omega : 0 ≤ y-1)).mpr (by omega)

theorem depthTail_tree_mono {p q : DepthTail.Move} (hp : DepthTail.Valid p) (hq : DepthTail.Valid q)
    (he : DepthTail.Below p q) : Embeds (depthTail_tree p) (depthTail_tree q) := by
  rcases p with p | p <;> rcases q with q | q
  · exact depthTree_mono ⟨hp,hq,he⟩
  · exact False.elim (by cases q <;> exact he)
  · cases p with
    | chain h => exact priv_DepthOneOpeningCross_depthTerminal_chain hp hq he
    | fork a b => exact priv_DepthOneOpeningCross_depthTerminal_fork hp hq he
  · change Embeds (terminalShape p) (terminalShape q)
    have h : TwoArms.Embeds p q := by cases p <;> cases q <;> exact he
    exact terminal_embeds hp hq h

theorem depthTail_represent (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hf : ¬ Embeds (forkTree 2 0 0) t) (hc : ¬ Embeds (forkTree 1 1 1) t) :
    ∃ p, DepthTail.Valid p ∧ SameShape (depthTail_tree p) t := by
  rcases childBalanced_model t hs hf hc with term | ⟨p,hp,h⟩
  · obtain ⟨q,hq,hq'⟩ := terminal_realized t term
    exact ⟨.inr q,hq,hq'⟩
  · exact ⟨.inl p,hp,h⟩

theorem depthTail_transport (xs : List RootedTree) (B : Nat)
    (hs : ∀ t ∈ xs, ¬ Embeds starTree t) (hf : ∀ t ∈ xs, ¬ Embeds (forkTree 2 0 0) t)
    (hc : ∀ t ∈ xs, ¬ Embeds (forkTree 1 1 1) t)
    (fits : RowCharging.Fits (fun t => t.vertices.length) B xs)
    (bad : xs.Pairwise fun a b => ¬ Embeds a b) :
    ∃ ys : List DepthTail.Move, ys.length = xs.length ∧ DepthTail.Fits B ys ∧
      DepthTail.Bad ys ∧ ∀ p ∈ ys, DepthTail.Valid p := by
  classical
  let rep (x : { t // t ∈ xs }) := depthTail_represent x.val (hs _ x.property) (hf _ x.property) (hc _ x.property)
  let f (x : { t // t ∈ xs }) := Classical.choose (rep x)
  have good x := Classical.choose_spec (rep x)
  let ys := xs.attach.map f
  refine ⟨ys,by simp [ys],?_,?_,?_⟩
  · have ind : ∀ (zs : List { t // t ∈ xs }) (C : Nat),
        RowCharging.Fits (fun x => x.val.vertices.length) C zs → DepthTail.Fits C (zs.map f) := by
      intro zs
      induction zs with
      | nil => intro C _; exact True.intro
      | cons x zs ih =>
        intro C h
        have eq := (depthTail_tree_size (f x) (good x).1).symm.trans (good x).2.1
        exact ⟨eq ▸ h.1,ih _ h.2⟩
    apply ind
    have compat : ∀ (zs : List { t // t ∈ xs }) (C : Nat),
        RowCharging.Fits (fun t : RootedTree => t.vertices.length) C (zs.map Subtype.val) →
        RowCharging.Fits (fun x => x.val.vertices.length) C zs := by
      intro zs
      induction zs with
      | nil => intro C _; exact True.intro
      | cons a zs ih => intro C h; exact ⟨h.1,ih _ h.2⟩
    exact compat xs.attach B (by simpa using fits)
  · change (xs.attach.map f).Pairwise fun p q => ¬ DepthTail.Below p q
    rw [List.pairwise_map]
    have bad' : (xs.attach.map Subtype.val).Pairwise (fun p q => ¬ Embeds p q) := by simpa using bad
    exact (List.pairwise_map.mp bad').imp (fun {p q} h he =>
      h ((sameShape_embeds_iff (good p).2 (good q).2).mp (depthTail_tree_mono (good p).1 (good q).1 he)))
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact (good x).1

/-- The height in vertices of a layer representative. -/
def layerHeight (p : StandardPhase.Fork) : Nat :=
  p.long+2

def LayerCross (q : TwoArms.Move) (p : StandardPhase.Fork) : Prop :=
  match q with
  | .chain h => h ≤ layerHeight p
  | .fork a b => (a ≤ p.long ∧ b ≤ p.short) ∨ (p.stem = 2 ∧ b = 1 ∧ a ≤ p.long+1)

theorem layerCross_sound {q : TwoArms.Move} {p : StandardPhase.Fork}
    (hq : TwoArms.Valid q) (hp : LayerValid p) (he : LayerCross q p) :
    Embeds (terminalShape q) (layerTree p) := by
  unfold LayerValid at hp
  by_cases sp : p.stem = 1
  · cases q with
    | chain h =>
      simp [LayerCross,layerHeight,sp,TwoArms.Valid] at he hq
      simp [layerTree,terminalShape,sp]
      exact (chainTree_embeds_forkTree_iff (by omega : p.short-1 ≤ p.long-1)).mpr (by omega)
    | fork a b =>
      simp [LayerCross,sp,TwoArms.Valid] at he hq
      simp [layerTree,terminalShape,sp]
      exact (forkTree_embeds_iff (by omega) (by omega)).mpr ⟨by omega,by omega,by omega⟩
  · cases q with
    | chain h =>
      simp [LayerCross,layerHeight,sp,TwoArms.Valid] at he hq
      simp [layerTree,terminalShape,sp]
      apply chain_shorten (show h-1 ≤ p.long+1 by omega)
      apply chain_into_graft_left (n := p.long)
      exact (chainTree_embeds_forkTree_iff (by omega : p.short-1 ≤ p.long-1)).mpr (by omega)
    | fork a b =>
      simp [LayerCross,TwoArms.Valid] at he hq
      simp [layerTree,terminalShape,sp]
      rcases he with he | he
      · apply graft_embed_positive_left (by decide : 0 ≤ 1)
        exact (forkTree_embeds_iff (by omega) (by omega)).mpr ⟨by omega,by omega,by omega⟩
      · apply fork_into_graft
        · exact (chainTree_embeds_forkTree_iff (by omega : p.short-1 ≤ p.long-1)).mpr (by omega)
        · exact chainTree_embeds_iff.mpr (by omega)

def CherryMove.height : CherryMove → Nat
  | .p a _ => a+2
  | .c z => max 2 z + 1
  | .d => 3

def CherryCross (q : TwoArms.Move) (p : CherryMove) : Prop :=
  match q,p with
  | .chain h, p => h ≤ p.height
  | .fork a b, .p x y => a ≤ x ∧ b ≤ y
  | .fork a b, .c z => (a ≤ 2 ∧ b ≤ z) ∨ (a ≤ z ∧ b ≤ 2)
  | .fork a _, .d => a ≤ 2

theorem cherryCross_sound {q : TwoArms.Move} {p : CherryMove}
    (hq : TwoArms.Valid q) (hp : p.Valid) (he : CherryCross q p) :
    Embeds (terminalShape q) p.tree := by
  cases q with
  | chain h =>
    cases p with
    | p a b =>
      simp [CherryCross,CherryMove.height,TwoArms.Valid,CherryMove.Valid] at he hq hp
      simp [terminalShape,CherryMove.tree]
      exact (chainTree_embeds_forkTree_iff (by omega : b-1 ≤ a-1)).mpr (by omega)
    | c z =>
      simp [CherryCross,CherryMove.height,TwoArms.Valid,CherryMove.Valid] at he hq hp
      simp [terminalShape,CherryMove.tree]
      rcases Nat.le_total 2 z with le | le
      · rw [Nat.max_eq_right le] at he
        exact chain_shorten (by omega : h-1 ≤ z-1+1) (chain_into_graft_right (n := z-1)
          (chainTree_embeds_iff.mpr (Nat.le_refl _)))
      · rw [Nat.max_eq_left le] at he
        exact chain_shorten (by omega : h-1 ≤ 2) (chain_into_graft_left (n := 1)
          ((chainTree_embeds_forkTree_iff (by decide : 0 ≤ 0)).mpr (by decide)))
    | d =>
      simp [CherryCross,CherryMove.height,TwoArms.Valid] at he hq
      exact chain_shorten (by omega : h-1 ≤ 2) (chain_into_graft_left (n := 1)
        ((chainTree_embeds_forkTree_iff (by decide : 0 ≤ 0)).mpr (by decide)))
  | fork a b =>
    cases p with
    | p x y =>
      simp [CherryCross,TwoArms.Valid,CherryMove.Valid] at he hq hp
      exact (forkTree_embeds_iff (by omega) (by omega)).mpr ⟨by omega,by omega,by omega⟩
    | c z =>
      simp [CherryCross,TwoArms.Valid,CherryMove.Valid] at he hq hp
      rcases he with he | he
      · apply fork_into_graft
        · exact (chainTree_embeds_forkTree_iff (by decide : 0 ≤ 0)).mpr (by omega)
        · exact chainTree_embeds_iff.mpr (by omega)
      · apply fork_into_graft_swap
        · exact chainTree_embeds_iff.mpr (by omega)
        · exact (chainTree_embeds_forkTree_iff (by decide : 0 ≤ 0)).mpr (by omega)
    | d =>
      simp [CherryCross,TwoArms.Valid] at he hq
      apply fork_into_graft
      · exact (chainTree_embeds_forkTree_iff (by decide : 0 ≤ 0)).mpr (by omega)
      · exact (chainTree_embeds_forkTree_iff (by decide : 0 ≤ 0)).mpr (by omega)

end WeakTree3.DepthOneOpening

/-! === CherryModelTail === -/
namespace WeakTree3.CherryModel
open CertificateSemantics
open DepthOneOpening

abbrev Tail := Sum Move TwoArms.Move

def tailTree : Tail → RootedTree := Sum.elim CherryMove.tree terminalShape
def tailSize : Tail → Nat := Sum.elim CherryMove.size TwoArms.size
def tailValid : Tail → Prop := Sum.elim CherryMove.Valid TwoArms.Valid

def tailBelow : Tail → Tail → Prop
  | .inl p,.inl q => p.Below q
  | .inr p,.inr q => TwoArms.Embeds p q
  | .inr p,.inl q => CherryCross p q
  | _,_ => False

abbrev Fits := RowCharging.Fits tailSize
abbrev Bad (xs : List Tail) := xs.Pairwise fun p q => ¬ tailBelow p q

theorem tailRefl (p : Tail) : tailBelow p p := by
  rcases p with p | p <;> cases p <;> simp [tailBelow,CherryMove.Below,TwoArms.Embeds]

theorem tail_mono {p q : Tail} (hp : tailValid p) (hq : tailValid q) (h : tailBelow p q) :
    WeakTree3.Embeds (tailTree p) (tailTree q) := by
  rcases p with p | p <;> rcases q with q | q
  · exact CherryMove.tree_mono hp hq h
  · exact False.elim h
  · exact cherryCross_sound hp hq h
  · exact terminal_embeds hp hq h

theorem tree_size_eq {p : Tail} (h : tailValid p) : (tailTree p).vertices.length = tailSize p := by
  rcases p with p | p
  · exact CherryMove.tree_size p h
  · exact terminal_size h

theorem tail_represent (t : RootedTree) (hs : ¬ WeakTree3.Embeds starTree t)
    (hf : ¬ WeakTree3.Embeds (forkTree 2 0 0) t) (hc : ¬ WeakTree3.Embeds (comb 1 0 0) t) :
    ∃ p : Tail, tailValid p ∧ SameShape (tailTree p) t := by
  rcases combInner_model t hs hf hc with term | ⟨p,hp,h⟩
  · obtain ⟨q,hq,hq'⟩ := terminal_realized t term
    exact ⟨.inr q,hq,hq'⟩
  · exact ⟨.inl p,hp,h⟩

theorem tail_transport (xs : List RootedTree) (B : Nat)
    (hs : ∀ t ∈ xs, ¬ WeakTree3.Embeds starTree t)
    (hf : ∀ t ∈ xs, ¬ WeakTree3.Embeds (forkTree 2 0 0) t)
    (hc : ∀ t ∈ xs, ¬ WeakTree3.Embeds (comb 1 0 0) t)
    (fits : RowCharging.Fits (fun t => t.vertices.length) B xs)
    (bad : xs.Pairwise fun p q => ¬ WeakTree3.Embeds p q) :
    ∃ ys : List Tail, ys.length = xs.length ∧ Fits B ys ∧ Bad ys ∧ ∀ p ∈ ys, tailValid p := by
  classical
  let rep (x : { t // t ∈ xs }) := tail_represent x.val (hs _ x.property) (hf _ x.property) (hc _ x.property)
  let f (x : { t // t ∈ xs }) := Classical.choose (rep x)
  have good (x : { t // t ∈ xs }) : tailValid (f x) ∧ SameShape (tailTree (f x)) x.val := Classical.choose_spec (rep x)
  let ys := xs.attach.map f
  refine ⟨ys,by simp [ys],?_,?_,?_⟩
  · have ind : ∀ (zs : List { t // t ∈ xs }) (C : Nat),
        RowCharging.Fits (fun t : RootedTree => t.vertices.length) C (zs.map Subtype.val) →
        Fits C (zs.map f) := by
      intro zs
      induction zs with
      | nil => intro C _; exact True.intro
      | cons x zs ih =>
        intro C h
        have eq : tailSize (f x) = x.val.vertices.length := (tree_size_eq (good x).1).symm.trans (good x).2.1
        refine ⟨?_,ih _ h.2⟩
        rw [eq]
        exact h.1
    exact ind xs.attach B (by simpa using fits)
  · change (xs.attach.map f).Pairwise fun p q => ¬ tailBelow p q
    rw [List.pairwise_map]
    have bad' : (xs.attach.map Subtype.val).Pairwise (fun p q => ¬ WeakTree3.Embeds p q) := by simpa using bad
    exact (List.pairwise_map.mp bad').imp (fun {p q} h he =>
      h ((sameShape_embeds_iff (good p).2 (good q).2).mp (tail_mono (good p).1 (good q).1 he)))
  · intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact (good x).1

theorem fits_append (B : Nat) (pre tail : List Tail) :
    Fits B (pre ++ tail) ↔ Fits B pre ∧ Fits (B+pre.length) tail := by
  induction pre generalizing B with
  | nil => simp [RowCharging.Fits]
  | cons p ps ih =>
    simp only [List.cons_append,RowCharging.Fits,List.length_cons,ih]
    rw [show B+1+ps.length = B+(ps.length+1) by omega]
    exact and_assoc.symm

theorem split (xs : List Tail) : (∃ pre : List Move, xs = pre.map Sum.inl) ∨
    ∃ (pre : List Move) (q : TwoArms.Move) (tail : List Tail), xs = pre.map Sum.inl ++ .inr q :: tail := by
  induction xs with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons q qs ih =>
    cases q with
    | inr q => exact Or.inr ⟨[],q,qs,rfl⟩
    | inl p =>
      rcases ih with ⟨ps,e⟩ | ⟨ps,q,tail,e⟩
      · exact Or.inl ⟨p::ps,by simp [e]⟩
      · exact Or.inr ⟨p::ps,q,tail,by simp [e]⟩

theorem prefix_history (B : Nat) (xs : List Move) (prior : List Move)
    (hist : History B prior) (hf : Fits B (xs.map Sum.inl))
    (hb : Bad (xs.map Sum.inl)) (hv : ∀ q ∈ xs, q.Valid)
    (fresh : ∀ q ∈ xs, ¬ Blocked Embeds prior q) :
    History (B+xs.length) (xs.reverse ++ prior) := by
  induction xs generalizing B prior with
  | nil => simpa using hist
  | cons p ps ih =>
    have nxt : History (B+1) (p::prior) :=
      .step hist ((mem_opts _ _).mpr ⟨hv p List.mem_cons_self,hf.1⟩) (fresh p List.mem_cons_self)
    have h := ih (B+1) _ nxt hf.2 (List.pairwise_cons.mp hb).2
      (fun q hq => hv q (List.mem_cons_of_mem _ hq)) (by
        intro q hq hbq
        obtain ⟨r,hr,he⟩ := hbq
        rcases List.mem_cons.mp hr with rfl | hr
        · exact (List.pairwise_cons.mp hb).1 (Sum.inl q) (List.mem_map.mpr ⟨q,hq,rfl⟩) he.2.2
        · exact fresh q (List.mem_cons_of_mem _ hq) ⟨r,hr,he⟩)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.reverse_cons,List.append_assoc] using h

theorem priv_CherryModelTail_history_at {B C : Nat} {h : List Move} (hh : History B h) (hC : 7 ≤ C) (h : C ≤ B) :
    ∃ r, History C r := by
  induction hh with
  | nil =>
    have e : C=7 := by omega
    subst C
    exact ⟨[],.nil⟩
  | @step B l q hh hq hb ih =>
    by_cases e : C=B+1
    · subst C; exact ⟨q::l,.step hh hq hb⟩
    · exact ih (by omega)

theorem prefix_bound (xs : List Move) (hf : Fits 7 (xs.map Sum.inl))
    (hb : Bad (xs.map Sum.inl)) (hv : ∀ q ∈ xs, q.Valid) : 7+xs.length ≤ 95 := by
  by_cases h : 7+xs.length ≤ 95
  · exact h
  · have hh := prefix_history 7 xs [] .nil hf hb hv (by simp [Blocked])
    obtain ⟨_,he⟩ := priv_CherryModelTail_history_at hh (C:=96) (by decide) (by omega)
    exact (no_history_96 he).elim

end WeakTree3.CherryModel

/-! === DepthOneOpeningSmall === -/
namespace WeakTree3.DepthOneOpening

/-- Shapes used for the short third-move cases. -/
inductive priv_DepthOneOpeningSmall_Small where
  | chain (n : Nat) | fork (d a b : Nat) | comb (a b c : Nat) | double (a b c d : Nat)
  deriving DecidableEq

def priv_DepthOneOpeningSmall_Small.tree : priv_DepthOneOpeningSmall_Small → RootedTree
  | .chain n => chainTree n
  | .fork d a b => forkTree d a b
  | .comb a b c => DepthOneOpening.comb a b c
  | .double a b c d => DepthOneOpening.double a b c d

def priv_DepthOneOpeningSmall_Small.isChain : priv_DepthOneOpeningSmall_Small → Prop
  | .chain _ => True
  | _ => False

def priv_DepthOneOpeningSmall_Small.Bounded (K : Nat) : priv_DepthOneOpeningSmall_Small → Prop
  | .chain n => n ≤ K
  | .fork d a b => d ≤ 1 ∧ a ≤ K ∧ b ≤ K
  | .comb a b c => a ≤ K ∧ b ≤ K ∧ c ≤ K
  | .double a b c d => a ≤ K ∧ b ≤ K ∧ c ≤ K ∧ d ≤ K

def priv_DepthOneOpeningSmall_Small.row : priv_DepthOneOpeningSmall_Small → Option Unit
  | .chain _ => some ()
  | _ => none

def priv_DepthOneOpeningSmall_Small.rank : priv_DepthOneOpeningSmall_Small → Nat
  | .chain n => n
  | _ => 0

def priv_DepthOneOpeningSmall_Small.finite (K : Nat) : List priv_DepthOneOpeningSmall_Small :=
  (List.range (K+1)).map .chain ++
  ([0,1].flatMap fun d => (List.range (K+1)).flatMap fun a => (List.range (K+1)).map (.fork d a)) ++
  ((List.range (K+1)).flatMap fun a => (List.range (K+1)).flatMap fun b => (List.range (K+1)).map (.comb a b)) ++
  ((List.range (K+1)).flatMap fun a => (List.range (K+1)).flatMap fun b =>
    (List.range (K+1)).flatMap fun c => (List.range (K+1)).map (.double a b c))

theorem priv_DepthOneOpeningSmall_Small.mem_finite {K : Nat} {p : priv_DepthOneOpeningSmall_Small} (h : p.Bounded K) : p ∈ priv_DepthOneOpeningSmall_Small.finite K := by
  cases p with
  | chain n =>
    simp only [Bounded] at h
    simp only [finite,List.mem_append,List.mem_map,List.mem_range]
    exact Or.inl (Or.inl (Or.inl ⟨n,by omega,rfl⟩))
  | fork d a b =>
    simp only [Bounded] at h
    simp only [finite,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map]
    refine Or.inl (Or.inl (Or.inr ⟨d,?_,a,by omega,b,by omega,rfl⟩))
    have e : d = 0 ∨ d = 1 := by omega
    rcases e with rfl | rfl <;> simp
  | comb a b c =>
    simp only [Bounded] at h
    simp only [finite,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map]
    exact Or.inl (Or.inr ⟨a,by omega,b,by omega,c,by omega,rfl⟩)
  | double a b c d =>
    simp only [Bounded] at h
    simp only [finite,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map]
    exact Or.inr ⟨a,by omega,b,by omega,c,by omega,d,by omega,rfl⟩

theorem priv_DepthOneOpeningSmall_list_transport (xs : List RootedTree) (B K : Nat)
    (rep : ∀ t ∈ xs, ∃ p : priv_DepthOneOpeningSmall_Small, (p.isChain ∨ p.Bounded K) ∧ SameShape p.tree t)
    (hf : RowCharging.Fits (fun t => t.vertices.length) B xs)
    (hb : xs.Pairwise fun p q => ¬ Embeds p q) :
    B + xs.length ≤ (B + (priv_DepthOneOpeningSmall_Small.finite K).length)*2 := by
  classical
  let f (x : {t // t ∈ xs}) := Classical.choose (rep x.val x.property)
  have hs (x : {t // t ∈ xs}) := Classical.choose_spec (rep x.val x.property)
  let ys := xs.attach.map f
  have hfits : RowCharging.Fits (fun p : priv_DepthOneOpeningSmall_Small => p.tree.vertices.length) B ys := by
    have aux : ∀ (zs : List {t // t ∈ xs}) (M : Nat),
        RowCharging.Fits (fun t : RootedTree => t.vertices.length) M (zs.map Subtype.val) →
        RowCharging.Fits (fun p : priv_DepthOneOpeningSmall_Small => p.tree.vertices.length) M (zs.map f) := by
      intro zs
      induction zs with
      | nil => intro M h; exact h
      | cons z zs ih =>
        intro M h
        have e : (f z).tree.vertices.length = z.val.vertices.length := (hs z).2.1
        refine ⟨?_,ih _ h.2⟩
        change (f z).tree.vertices.length ≤ M
        rw [e]
        exact h.1
    exact aux xs.attach B (by simpa using hf)
  have hbad : ys.Pairwise fun p q => ¬ Embeds p.tree q.tree := by
    rw [show ys = xs.attach.map f from rfl,List.pairwise_map]
    have pre : (xs.attach.map Subtype.val).Pairwise fun p q => ¬ Embeds p q := by simpa using hb
    exact (List.pairwise_map.mp pre).imp (fun {a b} hn he =>
      hn ((sameShape_embeds_iff (hs a).2 (hs b).2).mp he))
  have h := RowCharging.final_budget_le_of_cover (fun p : priv_DepthOneOpeningSmall_Small => p.tree.vertices.length)
    priv_DepthOneOpeningSmall_Small.rank priv_DepthOneOpeningSmall_Small.row (fun p q => Embeds p.tree q.tree) [()] (priv_DepthOneOpeningSmall_Small.finite K) ys B
    hfits hbad (fun p => embeds_refl p.tree)
    (by intro p q r hp hq hle; cases p <;> cases q <;> simp [priv_DepthOneOpeningSmall_Small.row,priv_DepthOneOpeningSmall_Small.rank] at hp hq hle
        exact chainTree_embeds_iff.mpr hle)
    (by intro p hp r hr; cases r; simp)
    (by intro p hp r hr; cases p <;> simp [priv_DepthOneOpeningSmall_Small.row,priv_DepthOneOpeningSmall_Small.rank,priv_DepthOneOpeningSmall_Small.tree] at hr ⊢)
    (by
      intro p hp hnone
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      rcases (hs x).1 with h | h
      · change (f x).isChain at h
        cases e : f x <;> simp [e,priv_DepthOneOpeningSmall_Small.isChain,priv_DepthOneOpeningSmall_Small.row] at h hnone
      · exact priv_DepthOneOpeningSmall_Small.mem_finite h)
  simpa [ys] using h

theorem priv_DepthOneOpeningSmall_chainBound_of_not {n m : Nat} {t : RootedTree} (avoid : ¬ Embeds (chainTree m) t)
    (he : Embeds (chainTree n) t) : n < m := by
  apply Nat.lt_of_not_ge
  intro h
  exact avoid (chain_shorten h he)

theorem priv_DepthOneOpeningSmall_fork_chain_height {d a b : Nat} (hab : b ≤ a) :
    Embeds (chainTree (d+a+1)) (forkTree d a b) :=
  (chainTree_embeds_forkTree_iff hab).mpr (Nat.le_refl _)

theorem priv_DepthOneOpeningSmall_zero_fork_chain_height {a b : Nat} (hab : b ≤ a) :
    Embeds (chainTree (a+1)) (forkTree 0 a b) := by
  simpa using (priv_DepthOneOpeningSmall_fork_chain_height (d := 0) hab)

theorem priv_DepthOneOpeningSmall_comb_avoid_chain {a b c : Nat} (hab : b ≤ a) (he : ¬ Embeds (chainTree 5) (comb a b c)) :
    a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 := by
  have h₁ := priv_DepthOneOpeningSmall_chainBound_of_not he (chain_into_graft_left (priv_DepthOneOpeningSmall_fork_chain_height hab))
  have h₂ := priv_DepthOneOpeningSmall_chainBound_of_not he (chain_into_graft_right (embeds_refl (chainTree c)))
  omega

theorem priv_DepthOneOpeningSmall_double_avoid_chain {a b c d : Nat} (hab : b ≤ a) (hcd : d ≤ c)
    (he : ¬ Embeds (chainTree 5) (double a b c d)) : a ≤ 4 ∧ b ≤ 4 ∧ c ≤ 4 ∧ d ≤ 4 := by
  have h₁ := priv_DepthOneOpeningSmall_chainBound_of_not he (chain_into_graft_left (priv_DepthOneOpeningSmall_fork_chain_height hab))
  have h₂ := priv_DepthOneOpeningSmall_chainBound_of_not he (chain_into_graft_right (priv_DepthOneOpeningSmall_fork_chain_height hcd))
  omega

set_option maxRecDepth 4000 in
/-- A six-vertex chain as the third move gives a small finite cover; this
proof allows the chain row as well, so it does not need a sharp finite count. -/
theorem chainThird_upper (xs : List RootedTree)
    (hs : ∀ t ∈ xs, ¬ Embeds starTree t)
    (hf : ∀ t ∈ xs, ¬ Embeds (forkTree 2 0 0) t)
    (hc : ∀ t ∈ xs, ¬ Embeds (chainTree 5) t)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 7 xs)
    (bad : xs.Pairwise fun p q => ¬ Embeds p q) : 7 + xs.length ≤ 1624 := by
  have h := priv_DepthOneOpeningSmall_list_transport xs 7 4 (by
    intro t ht
    rcases shapes t (hs _ ht) (hf _ ht) with ⟨n,hn⟩ | ⟨d,a,b,hd,hab,h⟩ | ⟨a,b,c,hab,h⟩ | ⟨a,b,c,d,hab,hcd,h⟩
    · exact ⟨.chain n,Or.inl True.intro,hn⟩
    · have hh := priv_DepthOneOpeningSmall_chainBound_of_not (hc _ ht) (embeds_trans (priv_DepthOneOpeningSmall_fork_chain_height hab) h.2.1)
      exact ⟨.fork d a b,Or.inr ⟨hd,by omega,by omega⟩,h⟩
    · exact ⟨.comb a b c,Or.inr (priv_DepthOneOpeningSmall_comb_avoid_chain hab (fun he => hc _ ht (embeds_trans he h.2.1))),h⟩
    · exact ⟨.double a b c d,Or.inr (priv_DepthOneOpeningSmall_double_avoid_chain hab hcd (fun he => hc _ ht (embeds_trans he h.2.1))),h⟩) fits bad
  exact h

theorem priv_DepthOneOpeningSmall_longRoot_forces_short_fork {d a b : Nat} (hab : b ≤ a)
    (h : ¬ Embeds (forkTree 0 3 0) (forkTree d a b)) : a < 3 := by
  apply Nat.lt_of_not_ge
  intro he
  exact h ((forkTree_embeds_iff (by decide : 0 ≤ 3) hab).mpr ⟨Nat.zero_le _,he,Nat.zero_le _⟩)

theorem priv_DepthOneOpeningSmall_longRoot_forces_short_comb {a b c : Nat} (hab : b ≤ a)
    (h : ¬ Embeds (forkTree 0 3 0) (comb a b c)) : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 := by
  have ha : a < 3 := by
    apply Nat.lt_of_not_ge
    intro he
    exact h (graft_embed_positive_left (by decide : 0 ≤ 1)
      ((forkTree_embeds_iff (by decide : 0 ≤ 3) hab).mpr ⟨by decide,he,Nat.zero_le _⟩))
  have hc : c < 3 := by
    apply Nat.lt_of_not_ge
    intro he
    exact h (fork_into_graft_swap (chainTree_embeds_iff.mpr he)
      (chainTree_embeds_tree_iff.mpr ⟨[],(forkTree 0 a b).root,by decide⟩))
  omega

theorem priv_DepthOneOpeningSmall_longRoot_forces_short_double {a b c d : Nat} (hab : b ≤ a) (hcd : d ≤ c)
    (h : ¬ Embeds (forkTree 0 3 0) (double a b c d)) : a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2 := by
  have ha : a < 3 := by
    apply Nat.lt_of_not_ge
    intro he
    exact h (graft_embed_positive_left (by decide : 0 ≤ 1)
      ((forkTree_embeds_iff (by decide : 0 ≤ 3) hab).mpr ⟨by decide,he,Nat.zero_le _⟩))
  have hc : c < 3 := by
    apply Nat.lt_of_not_ge
    intro he
    exact h (graft_embed_positive_right (by decide : 0 ≤ 1)
      ((forkTree_embeds_iff (by decide : 0 ≤ 3) hcd).mpr ⟨by decide,he,Nat.zero_le _⟩))
  omega

set_option maxRecDepth 4000 in
/-- A long root fork as the third move bounds every nonchain parameter;
chains form one row. The constant is deliberately looser than the prose. -/
theorem rootLong_upper (xs : List RootedTree)
    (hs : ∀ t ∈ xs, ¬ Embeds starTree t)
    (hf : ∀ t ∈ xs, ¬ Embeds (forkTree 2 0 0) t)
    (hc : ∀ t ∈ xs, ¬ Embeds (forkTree 0 3 0) t)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 7 xs)
    (bad : xs.Pairwise fun p q => ¬ Embeds p q) : 7 + xs.length ≤ 272 := by
  have h := priv_DepthOneOpeningSmall_list_transport xs 7 2 (by
    intro t ht
    rcases shapes t (hs _ ht) (hf _ ht) with ⟨n,hn⟩ | ⟨d,a,b,hd,hab,h⟩ | ⟨a,b,c,hab,h⟩ | ⟨a,b,c,d,hab,hcd,h⟩
    · exact ⟨.chain n,Or.inl True.intro,hn⟩
    · have hh := priv_DepthOneOpeningSmall_longRoot_forces_short_fork hab (fun he => hc _ ht (embeds_trans he h.2.1))
      exact ⟨.fork d a b,Or.inr ⟨hd,by omega,by omega⟩,h⟩
    · exact ⟨.comb a b c,Or.inr (priv_DepthOneOpeningSmall_longRoot_forces_short_comb hab (fun he => hc _ ht (embeds_trans he h.2.1))),h⟩
    · exact ⟨.double a b c d,Or.inr (priv_DepthOneOpeningSmall_longRoot_forces_short_double hab hcd (fun he => hc _ ht (embeds_trans he h.2.1))),h⟩) fits bad
  exact h

theorem priv_DepthOneOpeningSmall_balancedFork_cut {d a b : Nat} (hab : b ≤ a)
    (h : ¬ Embeds (forkTree 0 2 1) (forkTree d a b)) : b = 0 ∨ a = 1 ∧ b = 1 := by
  by_cases e : b = 0
  · exact Or.inl e
  · right
    have ha : a < 2 := by
      apply Nat.lt_of_not_ge; intro he
      exact h ((forkTree_embeds_iff (by decide : 1 ≤ 2) hab).mpr ⟨by omega,he,by omega⟩)
    omega

theorem priv_DepthOneOpeningSmall_balancedComb_cut {a b c : Nat} (hab : b ≤ a)
    (h : ¬ Embeds (forkTree 0 2 1) (comb a b c)) :
    (b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
  by_cases hc : c = 0
  · have inn : ¬ Embeds (forkTree 0 2 1) (forkTree 0 a b) :=
      fun e => h (graft_embed_positive_left (by decide : 0 ≤ 1) e)
    rcases priv_DepthOneOpeningSmall_balancedFork_cut hab inn with hb | ⟨ha,hb⟩
    · exact Or.inl ⟨hb,hc⟩
    · exact Or.inr (Or.inl ⟨ha,hb,hc⟩)
  · have ha : a = 0 := by
      by_cases ha : a = 0
      · exact ha
      · exact (h (fork_into_graft
          (chain_shorten (by omega : 2 ≤ a+1) (priv_DepthOneOpeningSmall_zero_fork_chain_height hab))
          (chainTree_embeds_iff.mpr (by omega : 1 ≤ c)))).elim
    have hc' : c ≤ 1 := by
      apply Nat.le_of_not_gt
      intro hc'
      exact h (fork_into_graft_swap (chainTree_embeds_iff.mpr (by omega : 2 ≤ c))
        (chain_shorten (by omega : 1 ≤ a+1) (priv_DepthOneOpeningSmall_zero_fork_chain_height hab)))
    exact Or.inr (Or.inr ⟨ha,by omega,by omega⟩)

theorem priv_DepthOneOpeningSmall_balancedDouble_cut {a b c d : Nat} (hab : b ≤ a) (hcd : d ≤ c)
    (h : ¬ Embeds (forkTree 0 2 1) (double a b c d)) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have ha : a = 0 := by
    by_cases ha : a = 0
    · exact ha
    · exact (h (fork_into_graft
        (chain_shorten (by omega : 2 ≤ a+1) (priv_DepthOneOpeningSmall_zero_fork_chain_height hab))
        (chain_shorten (by omega : 1 ≤ c+1) (priv_DepthOneOpeningSmall_zero_fork_chain_height hcd)))).elim
  have hc : c = 0 := by
    by_cases hc : c = 0
    · exact hc
    · exact (h (fork_into_graft_swap
        (chain_shorten (by omega : 2 ≤ c+1) (priv_DepthOneOpeningSmall_zero_fork_chain_height hcd))
        (chain_shorten (by omega : 1 ≤ a+1) (priv_DepthOneOpeningSmall_zero_fork_chain_height hab)))).elim
  omega

def priv_DepthOneOpeningSmall_Small.balRow : priv_DepthOneOpeningSmall_Small → Option Nat
  | .chain _ => some 0
  | .fork d _ b => if b = 0 then some (d+1) else none
  | .comb _ b c => if b = 0 ∧ c = 0 then some 3 else none
  | _ => none

def priv_DepthOneOpeningSmall_Small.balRank : priv_DepthOneOpeningSmall_Small → Nat
  | .chain n | .fork _ n _ | .comb n _ _ => n
  | .double .. => 0

def priv_DepthOneOpeningSmall_Small.balPoints : List priv_DepthOneOpeningSmall_Small :=
  [.fork 0 1 1,.fork 1 1 1,.comb 1 1 0,.comb 0 0 1,.double 0 0 0 0]

def priv_DepthOneOpeningSmall_Small.balValid : priv_DepthOneOpeningSmall_Small → Prop
  | .chain _ => True
  | .fork d a b => d ≤ 1 ∧ (b = 0 ∨ a = 1 ∧ b = 1)
  | .comb a b c => (b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 1)
  | .double a b c d => a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0

theorem priv_DepthOneOpeningSmall_bal_valid_tree (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hf : ¬ Embeds (forkTree 2 0 0) t) (hc : ¬ Embeds (forkTree 0 2 1) t) :
    ∃ p : priv_DepthOneOpeningSmall_Small, p.balValid ∧ SameShape p.tree t := by
  rcases shapes t hs hf with ⟨n,hn⟩ | ⟨d,a,b,hd,hab,h⟩ | ⟨a,b,c,hab,h⟩ | ⟨a,b,c,d,hab,hcd,h⟩
  · exact ⟨.chain n,True.intro,hn⟩
  · exact ⟨.fork d a b,⟨hd,priv_DepthOneOpeningSmall_balancedFork_cut hab (fun he => hc (embeds_trans he h.2.1))⟩,h⟩
  · exact ⟨.comb a b c,priv_DepthOneOpeningSmall_balancedComb_cut hab (fun he => hc (embeds_trans he h.2.1)),h⟩
  · exact ⟨.double a b c d,priv_DepthOneOpeningSmall_balancedDouble_cut hab hcd (fun he => hc (embeds_trans he h.2.1)),h⟩

theorem priv_DepthOneOpeningSmall_bal_rank_smaller (p : priv_DepthOneOpeningSmall_Small) : p.balRank < p.tree.vertices.length := by
  cases p <;> simp [priv_DepthOneOpeningSmall_Small.balRank,priv_DepthOneOpeningSmall_Small.tree] <;> omega

theorem priv_DepthOneOpeningSmall_bal_row_edge (p q : priv_DepthOneOpeningSmall_Small) {r : Nat} (hp : p.balValid) (hq : q.balValid)
    (hpr : p.balRow = some r) (hqr : q.balRow = some r) (hle : p.balRank ≤ q.balRank) :
    Embeds p.tree q.tree := by
  cases p <;> cases q <;> simp [priv_DepthOneOpeningSmall_Small.balValid,priv_DepthOneOpeningSmall_Small.balRank,priv_DepthOneOpeningSmall_Small.tree,priv_DepthOneOpeningSmall_Small.balRow] at *
  all_goals try (split at hpr <;> simp_all)
  all_goals try (split at hqr <;> simp_all)
  all_goals try simp only [Option.some.injEq] at *
  all_goals first
  | exact chainTree_embeds_iff.mpr hle
  | omega
  | apply (forkTree_embeds_iff (by omega) (by omega)).mpr; omega
  | rw [hpr.1.1,hpr.1.2,hqr.1.1,hqr.1.2]
    apply graft_mono _ (embeds_refl _)
    apply (forkTree_embeds_iff (by omega) (by omega)).mpr
    omega

theorem priv_DepthOneOpeningSmall_bal_row_cover (p : priv_DepthOneOpeningSmall_Small) {r : Nat} (hv : p.balValid) (h : p.balRow = some r) :
    r ∈ ([0,1,2,3] : List Nat) := by
  cases p <;> simp [priv_DepthOneOpeningSmall_Small.balValid,priv_DepthOneOpeningSmall_Small.balRow] at hv h
  all_goals try (split at h <;> simp_all)
  all_goals simp_all <;> omega

theorem priv_DepthOneOpeningSmall_bal_point_cover (p : priv_DepthOneOpeningSmall_Small) (hv : p.balValid) (h : p.balRow = none) : p ∈ priv_DepthOneOpeningSmall_Small.balPoints := by
  cases p <;> simp [priv_DepthOneOpeningSmall_Small.balValid,priv_DepthOneOpeningSmall_Small.balRow,priv_DepthOneOpeningSmall_Small.balPoints] at *
  all_goals try (split at h <;> simp_all)
  all_goals omega

/-- The third pivot with three and two edges in its arms leaves four rows
(including the chain row) and five exceptional types. -/
theorem rootBalanced_upper (xs : List RootedTree)
    (hs : ∀ t ∈ xs, ¬ Embeds starTree t)
    (hf : ∀ t ∈ xs, ¬ Embeds (forkTree 2 0 0) t)
    (hc : ∀ t ∈ xs, ¬ Embeds (forkTree 0 2 1) t)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 7 xs)
    (bad : xs.Pairwise fun p q => ¬ Embeds p q) : 7 + xs.length ≤ 192 := by
  classical
  let rep (x : {t // t ∈ xs}) := priv_DepthOneOpeningSmall_bal_valid_tree x.val (hs _ x.property) (hf _ x.property) (hc _ x.property)
  let f (x : {t // t ∈ xs}) := Classical.choose (rep x)
  have fprop (x : {t // t ∈ xs}) : (f x).balValid ∧ SameShape (f x).tree x.val := Classical.choose_spec (rep x)
  let ys := xs.attach.map f
  have hfits : RowCharging.Fits (fun p : priv_DepthOneOpeningSmall_Small => p.tree.vertices.length) 7 ys := by
    have aux : ∀ (zs : List {t // t ∈ xs}) (M : Nat),
        RowCharging.Fits (fun t : RootedTree => t.vertices.length) M (zs.map Subtype.val) →
        RowCharging.Fits (fun p : priv_DepthOneOpeningSmall_Small => p.tree.vertices.length) M (zs.map f) := by
      intro zs
      induction zs with
      | nil => intro M h; exact h
      | cons z zs ih =>
        intro M h
        refine ⟨?_,ih _ h.2⟩
        change (f z).tree.vertices.length ≤ M
        rw [(fprop z).2.1]
        exact h.1
    exact aux xs.attach 7 (by simpa using fits)
  have hay : ∀ p ∈ ys, p.balValid := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact (fprop x).1
  let row := fun p : priv_DepthOneOpeningSmall_Small => if _ : p.balValid then p.balRow else none
  have hbad : ys.Pairwise fun p q => ¬ Embeds p.tree q.tree := by
    rw [show ys = xs.attach.map f from rfl,List.pairwise_map]
    have prior : (xs.attach.map Subtype.val).Pairwise fun p q => ¬ Embeds p q := by simpa using bad
    exact (List.pairwise_map.mp prior).imp (fun {a b} hn he =>
      hn ((sameShape_embeds_iff (fprop a).2 (fprop b).2).mp he))
  have h := RowCharging.final_budget_le_of_cover (fun p : priv_DepthOneOpeningSmall_Small => p.tree.vertices.length)
    priv_DepthOneOpeningSmall_Small.balRank row (fun p q => Embeds p.tree q.tree) [0,1,2,3] priv_DepthOneOpeningSmall_Small.balPoints ys 7
    hfits hbad (fun p => embeds_refl p.tree)
    (by
      intro p q r hp hq hle
      by_cases a : p.balValid <;> by_cases b : q.balValid <;> simp [row,a,b] at hp hq
      exact priv_DepthOneOpeningSmall_bal_row_edge p q a b hp hq hle)
    (by intro p hp r hr; exact priv_DepthOneOpeningSmall_bal_row_cover p (hay p hp) (by simpa [row,hay p hp] using hr))
    (by intro p _ _ _; exact priv_DepthOneOpeningSmall_bal_rank_smaller p)
    (by intro p hp hr; exact priv_DepthOneOpeningSmall_bal_point_cover p (hay p hp) (by simpa [row,hay p hp] using hr))
  simpa [ys,priv_DepthOneOpeningSmall_Small.balPoints] using h

end WeakTree3.DepthOneOpening

/-! === DepthOneOpeningChildLong === -/
namespace WeakTree3.DepthOneOpening

/-- The child-long fork has stem one and a three-edge long arm. Any
below-root fork in a survivor has zero-based arm lengths at most one. -/
theorem childLong_types (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hf : ¬ Embeds (forkTree 2 0 0) t) (hc : ¬ Embeds (forkTree 1 2 0) t) :
    Terminal t ∨
    (∃ a b, b ≤ a ∧ a ≤ 1 ∧ SameShape (forkTree 1 a b) t) ∨
    (∃ a b c, b ≤ a ∧ a ≤ 1 ∧ SameShape (comb a b c) t) ∨
    (∃ a b c d, b ≤ a ∧ a ≤ 1 ∧ d ≤ c ∧ c ≤ 1 ∧ SameShape (double a b c d) t) := by
  rcases shapes t hs hf with ⟨n,h⟩ | ⟨d,a,b,hd,hab,h⟩ | ⟨a,b,c,hab,h⟩ | ⟨a,b,c,d,hab,hcd,h⟩
  · exact Or.inl (Or.inl ⟨n,h⟩)
  · have de : d = 0 ∨ d = 1 := by omega
    rcases de with rfl | rfl
    · exact Or.inl (Or.inr ⟨a,b,hab,h⟩)
    · refine Or.inr (Or.inl ⟨a,b,hab,?_,h⟩)
      apply Nat.le_of_not_gt
      intro h'
      exact hc (embeds_trans ((forkTree_embeds_iff (by decide : 0 ≤ 2) hab).mpr
        ⟨by decide,by omega,by omega⟩) h.2.1)
  · refine Or.inr (Or.inr (Or.inl ⟨a,b,c,hab,?_,h⟩))
    apply Nat.le_of_not_gt
    intro h'
    exact hc (embeds_trans (graft_embed_positive_left (by decide : 1 ≤ 1)
      ((forkTree_embeds_iff (by decide : 0 ≤ 2) hab).mpr ⟨by decide,by omega,by omega⟩)) h.2.1)
  · refine Or.inr (Or.inr (Or.inr ⟨a,b,c,d,hab,?_,hcd,?_,h⟩))
    · apply Nat.le_of_not_gt
      intro h'
      exact hc (embeds_trans (graft_embed_positive_left (by decide : 1 ≤ 1)
        ((forkTree_embeds_iff (by decide : 0 ≤ 2) hab).mpr ⟨by decide,by omega,by omega⟩)) h.2.1)
    · apply Nat.le_of_not_gt
      intro h'
      exact hc (embeds_trans (graft_embed_positive_right (by decide : 1 ≤ 1)
        ((forkTree_embeds_iff (by decide : 0 ≤ 2) hcd).mpr ⟨by decide,by omega,by omega⟩)) h.2.1)

end WeakTree3.DepthOneOpening

/-! === DepthOneOpeningWeighted === -/
namespace WeakTree3.DepthOneOpening.Weighted

variable {α ρ : Type}

theorem priv_DepthOneOpeningWeighted_credit {size : α → Nat} (key : α → Bool) {xs : List α} {B : Nat}
    (hf : RowCharging.Fits size B xs) :
    RowCharging.Fits size (B + (xs.filter fun p => !(key p)).length) (xs.filter key) := by
  induction xs generalizing B with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨hp,hs⟩ := hf
    have h := ih hs
    cases e : key p
    · simpa [e,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · simp only [List.filter_cons,e,Bool.not_true,Bool.false_eq_true,if_false,if_true]
      exact ⟨by omega, by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h⟩

theorem priv_DepthOneOpeningWeighted_counts (key : α → Bool) (xs : List α) :
    (xs.filter key).length + (xs.filter fun p => !(key p)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons p ps ih => cases h : key p <;> simp [h] <;> omega

theorem priv_DepthOneOpeningWeighted_descending_length (rank : α → Nat) (xs : List α) (k : Nat)
    (hs : xs.Pairwise fun x y => rank y < rank x) (hk : ∀ x ∈ xs, rank x < k) :
    xs.length ≤ k := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead,ht⟩ := List.pairwise_cons.mp hs
    have htail := ih (rank x) ht hhead
    have hx := hk x (by simp)
    simp only [List.length_cons]
    omega

/-- Arithmetic of visiting rows; `B` includes priv_DepthOneOpeningWeighted_credit for exceptional points. -/
def finish (cost : ρ → Nat) : Nat → List ρ → Nat
  | B, [] => B
  | B, r::rs => finish cost (B + (B+1-cost r)) rs

theorem finish_mono (cost : ρ → Nat) {B C : Nat} (h : B ≤ C) (rs : List ρ) :
    finish cost B rs ≤ finish cost C rs := by
  induction rs generalizing B C with
  | nil => exact h
  | cons r rs ih => exact ih (by omega)

/-- Stronger row charging that retains the size overhead specific to each
row. It returns a list of distinct activated rows rather than maximizing
across their possible orders. -/
theorem weighted [DecidableEq ρ] (size rank : α → Nat) (row : α → Option ρ)
    (cost : ρ → Nat) (rows : List ρ) (xs : List α) (B E : Nat)
    (hf : RowCharging.Fits size B xs) (hst : RowCharging.RowStrict row rank xs)
    (hcover : ∀ x ∈ xs, ∀ r, row x = some r → r ∈ rows)
    (hrank : ∀ x ∈ xs, ∀ r, row x = some r → rank x + cost r ≤ size x)
    (hexc : RowCharging.exceptions row xs ≤ E) (hnd : rows.Nodup) :
    ∃ rs : List ρ, rs.Nodup ∧ (∀ r ∈ rs, r ∈ rows) ∧ B + xs.length ≤ finish cost (B+E) rs := by
  match xs with
  | [] => exact ⟨[],by simp,by simp,by simp [finish]⟩
  | x :: xt =>
    have hx := hf.1
    have hfit := hf.2
    obtain ⟨hhead,hpair⟩ := List.pairwise_cons.mp hst
    cases he : row x with
    | none =>
      have hcount : 1 + RowCharging.exceptions row xt ≤ E := by
        simpa [RowCharging.exceptions,he,Nat.add_comm] using hexc
      obtain ⟨rs,hn,hs,hr⟩ := weighted size rank row cost rows xt (B+1) (E-1) hfit hpair
        (fun y hy => hcover y (by simp [hy])) (fun y hy => hrank y (by simp [hy])) (by omega) hnd
      have ce : B+1+(E-1) = B+E := by omega
      rw [ce] at hr
      exact ⟨rs,hn,hs,by simp only [List.length_cons]; omega⟩
    | some r =>
      let keep : α → Bool := fun y => decide (row y ≠ some r)
      let ys := (x::xt).filter keep
      let charged := ((x::xt).filter fun y => !(keep y)).length
      have hupper : charged ≤ B+1-cost r := by
        have hp : (xt.filter (fun y => !(keep y))).Pairwise (fun a b => rank b < rank a) := by
          let p : α → Bool := fun y => !(keep y)
          have hi : xt.Pairwise (fun a b => p a = true → p b = true → rank b < rank a) := by
            apply hpair.imp
            intro a b hab ha hb
            exact hab r (by simpa [p,keep] using ha) (by simpa [p,keep] using hb)
          simpa [p] using (List.pairwise_filter (p := p)).mpr hi
        have hbelow : ∀ y ∈ xt.filter (fun y => !(keep y)), rank y < rank x := by
          intro y hy
          obtain ⟨hy,hrow⟩ := List.mem_filter.mp hy
          exact hhead y hy r he (by simpa [keep] using hrow)
        have ht := priv_DepthOneOpeningWeighted_descending_length rank _ (rank x) hp hbelow
        have hr := hrank x (by simp) r he
        have hc : charged = 1+(xt.filter (fun y => !(keep y))).length := by simp [charged,keep,he,Nat.add_comm]
        omega
      have hycover : ∀ y ∈ ys, ∀ s, row y = some s → s ∈ rows.erase r := by
        intro y hy s hs
        obtain ⟨hy,hk⟩ := List.mem_filter.mp hy
        have hne : s ≠ r := by simpa [keep,hs] using hk
        exact (List.mem_erase_of_ne hne).2 (hcover y hy s hs)
      have hyrank : ∀ y ∈ ys, ∀ s, row y = some s → rank y + cost s ≤ size y :=
        fun y hy => hrank y (List.mem_filter.mp hy).1
      have hyexc : RowCharging.exceptions row ys ≤ E := by
        have hh : ys.Sublist (x::xt) := List.filter_sublist
        exact Nat.le_trans (hh.filter (fun y => (row y).isNone)).length_le hexc
      have hyfit : RowCharging.Fits size (B+charged) ys := priv_DepthOneOpeningWeighted_credit keep hf
      have hyst : RowCharging.RowStrict row rank ys := List.Pairwise.filter _ hst
      obtain ⟨rs,hn,hs,hr⟩ := weighted size rank row cost (rows.erase r) ys (B+charged) E
        hyfit hyst hycover hyrank hyexc (hnd.erase r)
      have hsum : ys.length + charged = (x::xt).length := priv_DepthOneOpeningWeighted_counts keep _
      have hin := hcover x (by simp) r he
      refine ⟨r::rs,List.nodup_cons.mpr ⟨?_,hn⟩,?_,?_⟩
      · intro h
        exact ((hnd.mem_erase_iff).mp (hs r h)).1 rfl
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hh
        · exact hin
        · exact List.mem_of_mem_erase (hs q hh)
      · simp only [finish]
        have hh := finish_mono cost (show B+charged+E ≤ B+E+(B+E+1-cost r) by omega) rs
        omega
termination_by (rows.length,xs.length)
decreasing_by
  · simp_wf; omega
  · simp_wf
    have hmem := hcover x (by simp) r he
    have hh := List.length_erase_of_mem hmem
    have hp := List.length_pos_of_mem hmem
    omega

end WeakTree3.DepthOneOpening.Weighted

/-! === CherryModelEarly === -/
namespace WeakTree3.CherryModel
open CertificateSemantics
open DepthOneOpening

def isP : Tail → Prop
  | .inl (.p ..) => True
  | _ => False

def priv_CherryModelEarly_preRow : Tail → Option Unit
  | .inl (.c _) => some ()
  | _ => none

def priv_CherryModelEarly_preRank : Tail → Nat
  | .inl (.c z) => z-1
  | _ => 0

theorem priv_CherryModelEarly_only_comb_prefix (xs : List Move) (hf : Fits 7 (xs.map Sum.inl))
    (hb : Bad (xs.map Sum.inl)) (hv : ∀ q ∈ xs, q.Valid)
    (hn : ∀ q ∈ xs, ¬ isP (.inl q)) : 7+xs.length ≤ 12 := by
  let ys : List Tail := xs.map Sum.inl
  have valid (q : Tail) (hq : q ∈ ys) : tailValid q := by
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hq; exact hv p hm
  have exc : RowCharging.exceptions priv_CherryModelEarly_preRow ys ≤ 1 := by
    have nd : ys.Nodup := hb.imp (fun h e => by subst e; exact h (tailRefl _))
    apply RowCharging.exceptions_le_cover priv_CherryModelEarly_preRow ys [.inl .d] (nd.sublist List.filter_sublist)
    intro q hq he
    obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hq
    cases p with
    | p a b => exact (hn _ hm True.intro).elim
    | c z => cases he
    | d => simp
  have strict : RowCharging.RowStrict priv_CherryModelEarly_preRow priv_CherryModelEarly_preRank ys := by
    unfold RowCharging.RowStrict
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij u hi' hj'
    have first := valid _ (List.getElem_mem hi)
    have second := valid _ (List.getElem_mem hj)
    have forbidden := (List.pairwise_iff_getElem.mp hb) i j hi hj hij
    generalize ys[i] = x at first hi' forbidden ⊢
    generalize ys[j] = y at second hj' forbidden ⊢
    rcases x with x | x <;> rcases y with y | y <;> cases x <;> cases y <;>
      simp [priv_CherryModelEarly_preRow,priv_CherryModelEarly_preRank,tailValid,tailBelow,CherryMove.Valid,CherryMove.Below] at * <;> omega
  obtain ⟨rs,hnd,_,bound⟩ := Weighted.weighted tailSize priv_CherryModelEarly_preRank priv_CherryModelEarly_preRow (fun _ : Unit => 5) [()] ys 7 1 hf strict
    (by intro p h r hr; cases r; simp)
    (by
      intro q hq r hr
      have h := valid q hq
      rcases q with q | q <;> cases q <;> simp [priv_CherryModelEarly_preRow,priv_CherryModelEarly_preRank,tailSize,tailValid,CherryMove.Valid,CherryMove.size] at * <;> omega)
    exc (by decide)
  have upper : Weighted.finish (fun _ : Unit => 5) 8 rs ≤ 12 := by
    rcases rs with _ | ⟨r,rs⟩
    · decide
    rcases rs with _ | ⟨s,rs⟩
    · cases r; decide
    · cases r; cases s; simp at hnd
  have bb : 7+xs.length ≤ Weighted.finish (fun _ : Unit => 5) 8 rs := by
    simpa [ys] using bound
  exact Nat.le_trans bb upper

theorem priv_CherryModelEarly_splitP (xs : List Move) :
    (∀ q ∈ xs, ¬ isP (.inl q)) ∨
    ∃ (left : List Move) (a b : Nat) (right : List Move),
      (∀ q ∈ left, ¬ isP (.inl q)) ∧ xs = left ++ .p a b :: right := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons p ps ih =>
    cases p with
    | p a b => exact Or.inr ⟨[],a,b,ps,by simp,rfl⟩
    | c z =>
      rcases ih with h | ⟨ls,a,b,rs,h,rfl⟩
      · exact Or.inl (by simpa only [List.mem_cons,forall_eq_or_imp,isP,not_false_eq_true,true_and] using h)
      · exact Or.inr ⟨.c z::ls,a,b,rs,by simpa only [List.mem_cons,forall_eq_or_imp,isP,not_false_eq_true,true_and] using h,rfl⟩
    | d =>
      rcases ih with h | ⟨ls,a,b,rs,h,rfl⟩
      · exact Or.inl (by simpa only [List.mem_cons,forall_eq_or_imp,isP,not_false_eq_true,true_and] using h)
      · exact Or.inr ⟨.d::ls,a,b,rs,by simpa only [List.mem_cons,forall_eq_or_imp,isP,not_false_eq_true,true_and] using h,rfl⟩

/-- The first P move, or the first terminal root fork if no P has appeared,
provides a pivot with bounded positive-plane arms. -/
theorem early_P_cut (pre : List Move) (A b : Nat) (xs : List Tail)
    (hf : Fits 7 (pre.map Sum.inl ++ .inr (.fork A b) :: xs))
    (hb : Bad (pre.map Sum.inl ++ .inr (.fork A b) :: xs))
    (hv : ∀ q ∈ pre.map Sum.inl ++ .inr (.fork A b) :: xs, tailValid q) :
    ∃ U V, U ≤ 10 ∧ V ≤ 5 ∧ ∀ a z, Sum.inl (.p a z) ∈ xs → z < V ∨ a < U := by
  rcases priv_CherryModelEarly_splitP pre with h | ⟨ls,a,z,rs,h,rfl⟩
  · have ff := (fits_append 7 _ _).mp hf
    obtain ⟨bp,bt,_⟩ := List.pairwise_append.mp hb
    have hc := priv_CherryModelEarly_only_comb_prefix pre ff.1 bp
      (fun q hq => hv _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩))) h
    have sq : 1+A+b ≤ 7+pre.length := by simpa [tailSize,TwoArms.size] using ff.2.1
    have vp : 1 ≤ b ∧ b ≤ A := hv _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨A,b,by omega,by omega,?_⟩
    intro a z hz
    have bad := (List.pairwise_cons.mp bt).1 _ hz
    simp [tailBelow,CherryCross] at bad
    omega
  · simp only [List.map_append,List.map_cons,List.append_assoc] at hf hb hv
    obtain ⟨ff,rf⟩ := (fits_append 7 _ _).mp hf
    obtain ⟨bp,bt,_⟩ := List.pairwise_append.mp hb
    have hc := priv_CherryModelEarly_only_comb_prefix ls ff bp
      (fun q hq => hv _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩))) h
    have sz : a+z+2 ≤ 7+ls.length := by simpa [tailSize,CherryMove.size] using rf.1
    have vp : 1 ≤ z ∧ z ≤ a := hv _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨a,z,by omega,by omega,?_⟩
    intro u v hm
    have bad := (List.pairwise_cons.mp bt).1 (Sum.inl (.p u v))
      (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    simp [tailBelow,CherryMove.Below] at bad
    omega

def priv_CherryModelEarly_rows (b : Nat) : List (Sum Nat Nat) :=
  (List.range 5).map Sum.inl ++ (List.range b).map Sum.inr

def priv_CherryModelEarly_rank : Tail → Nat
  | .inl (.p a _) => a-1
  | .inl (.c z) => z-1
  | .inl .d => 0
  | .inr (.chain h) => h-1
  | .inr (.fork a _) => a-1

def priv_CherryModelEarly_row (b V : Nat) : Tail → Option (Sum Nat Nat)
  | .inl (.p _ z) => if z < V then some (.inl z) else none
  | .inl (.c _) => some (.inl 0)
  | .inl .d => none
  | .inr (.chain _) => some (.inr 0)
  | .inr (.fork _ z) => if z < b then some (.inr z) else none

def priv_CherryModelEarly_box (n : Nat) : List (Nat × Nat) := (List.range n).flatMap fun a => (List.range n).map fun b => (a,b)
theorem priv_CherryModelEarly_box_len (n : Nat) : (priv_CherryModelEarly_box n).length = n*n := by
  have hl (xs : List Nat) : (xs.flatMap fun a => (List.range n).map fun b => (a,b)).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  simpa [priv_CherryModelEarly_box] using hl (List.range n)

theorem priv_CherryModelEarly_box_mem {a b n : Nat} (ha : a<n) (hb : b<n) : (a,b) ∈ priv_CherryModelEarly_box n := by
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩

def priv_CherryModelEarly_points : List Tail :=
  [.inl .d] ++ (priv_CherryModelEarly_box 10).map (fun (a,b) => .inl (.p a b)) ++ (priv_CherryModelEarly_box 49).map (fun (a,b) => .inr (.fork a b))

theorem priv_CherryModelEarly_points_len : priv_CherryModelEarly_points.length = 2502 := by simp [priv_CherryModelEarly_points,priv_CherryModelEarly_box_len]

theorem priv_CherryModelEarly_row_edge (b V : Nat) {p q : Tail} (hp : tailValid p) (hq : tailValid q)
    (r : Sum Nat Nat) (hpr : priv_CherryModelEarly_row b V p = some r) (hqr : priv_CherryModelEarly_row b V q = some r)
    (hle : priv_CherryModelEarly_rank p ≤ priv_CherryModelEarly_rank q) : tailBelow p q := by
  rcases p with p | p <;> rcases q with q | q <;> cases p <;> cases q <;>
    simp [priv_CherryModelEarly_row,priv_CherryModelEarly_rank,tailValid,tailBelow,CherryMove.Valid,CherryMove.Below,TwoArms.Embeds,TwoArms.Valid] at *
  all_goals first
    | have h := Sum.inl.inj (hpr.trans hqr.symm); omega
    | have h := Sum.inl.inj (hpr.2.trans hqr.symm); omega
    | have h := Sum.inl.inj (hpr.trans hqr.2.symm); omega
    | have h := Sum.inl.inj (hpr.2.trans hqr.2.symm); omega
    | have h := Sum.inr.inj (hpr.trans hqr.symm); omega
    | have h := Sum.inr.inj (hpr.2.trans hqr.symm); omega
    | have h := Sum.inr.inj (hpr.trans hqr.2.symm); omega
    | have h := Sum.inr.inj (hpr.2.trans hqr.2.symm); omega
    | cases (hpr.trans hqr.symm)
    | cases (hpr.2.trans hqr.symm)
    | cases (hpr.trans hqr.2.symm)
    | cases (hpr.2.trans hqr.2.symm)
    | omega

theorem priv_CherryModelEarly_row_mem {p : Tail} {r : Sum Nat Nat} {b V : Nat}
    (hb : 1 ≤ b) (hV : V ≤ 5) (h : priv_CherryModelEarly_row b V p = some r) : r ∈ priv_CherryModelEarly_rows b := by
  rcases p with p | p <;> cases p <;> simp [priv_CherryModelEarly_row] at h
  · rcases h with ⟨he,rfl⟩
    simp [priv_CherryModelEarly_rows]
    omega
  · subst r; simp [priv_CherryModelEarly_rows]
  · subst r; simp [priv_CherryModelEarly_rows,show 0 < b by omega]
  · rcases h with ⟨he,rfl⟩; simp [priv_CherryModelEarly_rows,he]

theorem priv_CherryModelEarly_rank_lt_size {p : Tail} (hp : tailValid p) : priv_CherryModelEarly_rank p < tailSize p := by
  rcases p with p | p <;> cases p <;>
    simp [priv_CherryModelEarly_rank,tailSize,tailValid,CherryMove.Valid,CherryMove.size,TwoArms.Valid,TwoArms.size] at * <;> omega

theorem priv_CherryModelEarly_point_cover {p : Tail} {A b U V : Nat} (hp : tailValid p) (hU : U ≤ 10) (hA : A ≤ 49)
    (cut : ∀ a z, p = .inl (.p a z) → z < V ∨ a < U)
    (forbid : ¬ tailBelow (.inr (.fork A b)) p) (hr : priv_CherryModelEarly_row b V p = none) : p ∈ priv_CherryModelEarly_points := by
  rcases p with p | p
  · cases p with
    | p a z =>
      have ha : a < U := by
        rcases cut a z rfl with e | e
        · simp [priv_CherryModelEarly_row,e] at hr
        · exact e
      have vv : 1 ≤ z ∧ z ≤ a := hp
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(a,z),priv_CherryModelEarly_box_mem (by omega) (by omega),rfl⟩))
    | c z => cases hr
    | d => simp [priv_CherryModelEarly_points]
  · cases p with
    | chain h => cases hr
    | fork a z =>
      have hz : b ≤ z := by simp [priv_CherryModelEarly_row] at hr; omega
      have ha : a < A := by simp [tailBelow,TwoArms.Embeds] at forbid; omega
      have vv : 1 ≤ z ∧ z ≤ a := hp
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(a,z),priv_CherryModelEarly_box_mem (by omega) (by omega),rfl⟩)

/-- Early root switch: a small cut of the P plane plus one comb priv_CherryModelEarly_row. -/
theorem early_upper (pre : List Move) (A b : Nat) (xs : List Tail)
    (hC : 7+pre.length ≤ 49)
    (hf : Fits 7 (pre.map Sum.inl ++ .inr (.fork A b) :: xs))
    (hb : Bad (pre.map Sum.inl ++ .inr (.fork A b) :: xs))
    (hv : ∀ q ∈ pre.map Sum.inl ++ .inr (.fork A b) :: xs, tailValid q) :
     7+(pre.map Sum.inl ++ (Sum.inr (TwoArms.Move.fork A b) : Tail) :: xs).length ≤ 844424930131964 := by
  obtain ⟨U,V,hu,hv',cut⟩ := early_P_cut pre A b xs hf hb hv
  have ff := (fits_append 7 _ _).mp hf
  have bt := (List.pairwise_append.mp hb).2.1
  have hsz : 1+A+b ≤ 7+pre.length := by
    simpa [tailSize, TwoArms.size] using ff.2.1
  have vl : 1 ≤ b ∧ b ≤ A := hv _ (List.mem_append_right _ List.mem_cons_self)
  have hvxs (p : Tail) (hp : p ∈ xs) : tailValid p := hv _ (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
  have strict : RowCharging.RowStrict (priv_CherryModelEarly_row b V) priv_CherryModelEarly_rank xs := by
    unfold RowCharging.RowStrict
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij r hx hy
    exact Nat.lt_of_not_ge (fun he => (List.pairwise_iff_getElem.mp (List.pairwise_cons.mp bt).2) i j hi hj hij
      (priv_CherryModelEarly_row_edge b V (hvxs _ (List.getElem_mem hi)) (hvxs _ (List.getElem_mem hj)) r hx hy he))
  have nd : xs.Nodup := (List.pairwise_cons.mp bt).2.imp (fun h e => by subst e; exact h (tailRefl _))
  have ex := RowCharging.exceptions_le_cover (priv_CherryModelEarly_row b V) xs priv_CherryModelEarly_points (nd.sublist List.filter_sublist)
    (fun p hp hr => priv_CherryModelEarly_point_cover (hvxs _ hp) hu (by omega) (fun a z e => cut a z (e ▸ hp)) ((List.pairwise_cons.mp bt).1 p hp) hr)
  have bound := RowCharging.final_budget_le tailSize priv_CherryModelEarly_rank (priv_CherryModelEarly_row b V) (priv_CherryModelEarly_rows b) xs (7+pre.length+1) priv_CherryModelEarly_points.length
    (by simpa using ff.2.2) strict (fun _ _ _ he => priv_CherryModelEarly_row_mem vl.1 hv' he)
    (fun p hp _ _ => priv_CherryModelEarly_rank_lt_size (hvxs p hp)) ex
  have len : (priv_CherryModelEarly_rows b).length = 5+b := by simp [priv_CherryModelEarly_rows]
  rw [len,priv_CherryModelEarly_points_len] at bound
  have h := Nat.mul_le_mul (show 7+pre.length+1+2502 ≤ 2552 by omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5+b ≤ 29 by omega))
  simp only [List.length_map,List.length_append,List.length_cons]
  exact Nat.le_trans (by omega : 7+(pre.length+(xs.length+1)) ≤ 2552*2^29) (by decide)

end WeakTree3.CherryModel

/-! === PhaseLate === -/
namespace WeakTree3.PhaseLate

variable {α : Type}

theorem priv_PhaseLate_fits_of_cap (size : α → Nat) (xs : List α) (B : Nat)
    (h : ∀ x∈xs, size x ≤ B) : RowCharging.Fits size B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih => exact ⟨h x List.mem_cons_self, ih _ (fun q hq =>
      Nat.le_trans (h q (List.mem_cons_of_mem _ hq)) (by omega))⟩

theorem fits_append (size : α → Nat) (B : Nat) (xs ys : List α) :
    RowCharging.Fits size B (xs ++ ys) ↔
      RowCharging.Fits size B xs ∧ RowCharging.Fits size (B+xs.length) ys := by
  induction xs generalizing B with
  | nil => simp [RowCharging.Fits]
  | cons x xs ih =>
    simp only [List.cons_append,RowCharging.Fits,List.length_cons,ih]
    rw [show B+1+xs.length = B+(xs.length+1) by omega]
    exact and_assoc.symm

theorem priv_PhaseLate_filter_length (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

theorem priv_PhaseLate_replay_filter (size : α → Nat) (p : α → Bool) (xs : List α) (B : Nat)
    (h : RowCharging.Fits size B xs) :
    RowCharging.Fits size (B+(xs.filter p).length) (xs.filter fun x => !p x) := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih =>
    have hh := ih (B+1) h.2
    cases hp : p x with
    | false =>
      simp only [List.filter_cons,hp,Bool.false_eq_true,Bool.not_false,↓reduceIte,RowCharging.Fits]
      refine ⟨Nat.le_trans h.1 (by omega),?_⟩
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
    | true => simpa [List.filter_cons,hp,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

/-- Move all post-pivot pre-phase items to the front, sort by size, and replay
remaining terminal moves no earlier than originally. No cross-phase embedding
assumption is needed: the terminal bound applies to the filtered suffix. -/
theorem late_upper (size : α → Nat) (below : α → α → Prop) (phase : α → Bool)
    (valid : α → Prop) (terminal : α → TwoArms.Move) (S : Nat) (pre tail : List α)
    (hf : RowCharging.Fits size S (pre++tail)) (hb : (pre++tail).Pairwise (fun p q => ¬ below p q))
    (hv : ∀ x∈pre++tail, valid x) (hp : ∀ x∈pre, phase x = true)
    (mono : ∀ x y, valid x → valid y → phase x = true → phase y = true →
      size y ≤ size x → below x y → x = y)
    (refl : ∀ x, valid x → below x x)
    (available : ∀ x∈tail, phase x = true → size x ≤ S+pre.length)
    (exhaust : ∀ ys, RowCharging.Fits size S ys → ys.Pairwise (fun p q => ¬ below p q) →
      (∀ x∈ys, valid x) → (∀ x∈ys, phase x = true) → S+ys.length ≤ 95)
    (tSize : ∀ x, phase x = false → TwoArms.size (terminal x) ≤ size x)
    (tValid : ∀ x, phase x = false → valid x → TwoArms.Valid (terminal x))
    (tBelow : ∀ x y, phase x = false → phase y = false → TwoArms.Embeds (terminal x) (terminal y) → below x y) :
    S+(pre++tail).length ≤ 844424930131964 := by
  let pos := tail.filter phase
  let neg := tail.filter fun x => !phase x
  let cmp : α → α → Bool := fun x y => decide (size y ≤ size x)
  let sorted := pos.mergeSort cmp
  have per : sorted.Perm pos := List.mergeSort_perm ..
  obtain ⟨hpre,htail⟩ := (fits_append size S pre tail).mp hf
  obtain ⟨bpre,btail,cross⟩ := List.pairwise_append.mp hb
  have pp (x) (hx : x∈sorted) := List.mem_filter.mp (per.mem_iff.mp hx)
  have tv (x) (hx : x∈tail) := hv x (List.mem_append_right _ hx)
  have nd : tail.Nodup := by
    change tail.Pairwise (fun x y => x ≠ y)
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij eq
    have hb' := List.pairwise_iff_getElem.mp btail i j hi hj hij
    exact hb' (eq ▸ refl _ (tv _ (List.getElem_mem hi)))
  have order : sorted.Pairwise (fun x y => size y ≤ size x) :=
    (List.pairwise_mergeSort (le:=cmp) (fun _ _ _ a b => by simp [cmp] at *; omega)
      (fun _ _ => by simp [cmp]; omega) pos).imp (by simp [cmp])
  have bsort : sorted.Pairwise (fun x y => ¬ below x y) := by
    have nd' := (per.nodup_iff.mpr (nd.sublist List.filter_sublist))
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij he
    have oi := pp _ (List.getElem_mem hi)
    have oj := pp _ (List.getElem_mem hj)
    have ne := List.pairwise_iff_getElem.mp nd' i j hi hj hij
    exact ne (mono _ _ (tv _ oi.1) (tv _ oj.1) oi.2 oj.2
      (List.pairwise_iff_getElem.mp order i j hi hj hij) he)
  have nex := exhaust (pre++sorted)
    ((fits_append size S pre sorted).mpr ⟨hpre,priv_PhaseLate_fits_of_cap size sorted _ (fun x hx => available x (pp x hx).1 (pp x hx).2)⟩)
    (List.pairwise_append.mpr ⟨bpre,bsort,fun x hx y hy => cross x hx y (pp y hy).1⟩)
    (fun x hx => (List.mem_append.mp hx).elim (fun h => hv x (List.mem_append_left _ h)) (fun h => tv x (pp x h).1))
    (fun x hx => (List.mem_append.mp hx).elim (hp x) (fun h => (pp x h).2))
  have pn (x) (hx : x∈neg) : x∈tail ∧ phase x = false := by
    have h := List.mem_filter.mp hx
    exact ⟨h.1,by simpa using h.2⟩
  have ft (B : Nat) (xs : List α) (hs : RowCharging.Fits size B xs)
      (hn : ∀ x∈xs, phase x = false) : TwoArms.Fits B (xs.map terminal) := by
    induction xs generalizing B with
    | nil => trivial
    | cons x xs ih => exact ⟨Nat.le_trans (tSize x (hn x List.mem_cons_self)) hs.1,
        ih _ hs.2 (fun q hq => hn q (List.mem_cons_of_mem _ hq))⟩
  have fr := ft _ neg (priv_PhaseLate_replay_filter size phase tail _ htail) (fun x hx => (pn x hx).2)
  have bneg : TwoArms.Bad (neg.map terminal) := by
    change (neg.map terminal).Pairwise _
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj hij h
    have bb := List.pairwise_iff_getElem.mp (btail.filter (fun x => !phase x)) i j hi hj hij
    exact bb (tBelow _ _ (pn _ (List.getElem_mem hi)).2 (pn _ (List.getElem_mem hj)).2 h)
  have nc : S+pre.length+pos.length ≤ 95 := by
    rw [List.length_append,per.length_eq] at nex
    omega
  have out := TwoArms.replay_at_95 (neg.map terminal) nc fr bneg (by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact tValid _ (pn _ hx).2 (tv _ (pn _ hx).1))
  have hlen := priv_PhaseLate_filter_length phase tail
  change pos.length+neg.length = tail.length at hlen
  simp only [List.length_map] at out
  rw [List.length_append]
  omega

end WeakTree3.PhaseLate

/-! === CherryModelUpper === -/
namespace WeakTree3.CherryModel
open DepthOneOpening CertificateSemantics

def isPositive : Tail → Bool
  | .inl _ => true
  | .inr _ => false

def terminal : Tail → TwoArms.Move
  | .inl _ => .chain 0
  | .inr p => p

theorem priv_CherryModelUpper_positive_cap (xs : List Tail) (hf : Fits 7 xs) (hb : Bad xs)
    (hv : ∀ p ∈ xs, tailValid p) (hp : ∀ p ∈ xs, isPositive p = true) : 7+xs.length ≤ 95 := by
  have pure : ∀ (ys : List Tail), (∀ p ∈ ys, isPositive p = true) → ∃ pre : List Move, ys = pre.map Sum.inl := by
    intro ys
    induction ys with
    | nil => intro _; exact ⟨[],rfl⟩
    | cons p ps ih =>
      intro h
      rcases p with p | p
      · obtain ⟨q,e⟩ := ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))
        exact ⟨p::q,by simpa using congrArg (List.cons (.inl p)) e⟩
      · have he := h (.inr p) List.mem_cons_self
        cases he
  have rep := pure xs hp
  obtain ⟨q,rfl⟩ := rep
  simpa using prefix_bound q hf hb (fun p hm => hv _ (List.mem_map.mpr ⟨p,hm,rfl⟩))

theorem priv_CherryModelUpper_late_pre (pre : List Move) (tail : List Tail) (hB : 50 ≤ 7+pre.length)
    (hf : Fits 7 (pre.map Sum.inl ++ tail)) (hb : Bad (pre.map Sum.inl ++ tail))
    (hv : ∀ p ∈ pre.map Sum.inl ++ tail, tailValid p) :
    7+(pre.map (Sum.inl : Move → Tail) ++ tail).length ≤ 844424930131964 := by
  have ff := (fits_append 7 _ _).mp hf
  obtain ⟨bpre,bt,cross⟩ := List.pairwise_append.mp hb
  have vp (q : Move) (hm : q ∈ pre) : q.Valid := hv _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hm,rfl⟩))
  have hc := prefix_bound pre ff.1 bpre vp
  have hh := prefix_history 7 pre [] .nil ff.1 bpre vp (by simp [Blocked])
  rw [List.append_nil] at hh
  exact PhaseLate.late_upper tailSize tailBelow isPositive tailValid terminal 7 (pre.map Sum.inl) tail hf hb hv
    (by intro p hp; obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp; rfl)
    (by
      intro p q hp hq ppos qpos sz he
      rcases p with p | p <;> rcases q with q | q <;> try contradiction
      cases p <;> cases q <;> simp [tailValid,tailSize,tailBelow,CherryMove.Valid,CherryMove.Below,CherryMove.size] at * <;> omega)
    (fun p _ => tailRefl p)
    (by
      intro p hp pos
      rcases p with p | p
      · have v : p.Valid := hv (.inl p) (List.mem_append_right _ hp)
        have fresh : ¬ Blocked Embeds pre.reverse p := by
          rintro ⟨q,hq,he⟩
          have hm : (Sum.inl q : Tail) ∈ pre.map Sum.inl := List.mem_map.mpr ⟨q,List.mem_reverse.mp hq,rfl⟩
          exact cross (.inl q) hm (.inl p) hp he.2.2
        simpa [tailSize, CherryMove.size] using shell_fits hB (by omega) hh p v fresh
      · cases pos)
    priv_CherryModelUpper_positive_cap
    (by intro p hn; rcases p with p | p; contradiction; exact Nat.le_refl _)
    (by intro p hn hv; rcases p with p | p; contradiction; exact hv)
    (by
      intro p q hp hq he
      rcases p with p | p <;> rcases q with q | q
      · cases hp
      · cases hp
      · cases hq
      · exact he)

def priv_CherryModelUpper_square (n : Nat) := (List.range n).flatMap fun a => (List.range n).map fun b => (a,b)
theorem priv_CherryModelUpper_square_len (n : Nat) : (priv_CherryModelUpper_square n).length = n*n := by
  have hl (xs : List Nat) : (xs.flatMap fun a => (List.range n).map fun b => (a,b)).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons,ih,Nat.add_mul,Nat.add_comm]
  simpa [priv_CherryModelUpper_square] using hl (List.range n)
theorem priv_CherryModelUpper_mem_square {a b n : Nat} (ha : a<n) (hb : b<n) : (a,b) ∈ priv_CherryModelUpper_square n := by
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩

def priv_CherryModelUpper_points (n : Nat) : List Tail :=
  [.inl .d] ++ (priv_CherryModelUpper_square n).map (fun (a,b) => .inl (.p a b)) ++
  (List.range n).map (fun x => .inl (.c x)) ++
  (List.range n).map (fun x => .inr (.chain x)) ++
  (priv_CherryModelUpper_square n).map (fun (a,b) => .inr (.fork a b))

theorem priv_CherryModelUpper_points_len (n : Nat) : (priv_CherryModelUpper_points n).length = 2*(n*n)+2*n+1 := by
  simp only [priv_CherryModelUpper_points,List.length_append,List.length_map,List.length_range,priv_CherryModelUpper_square_len,List.length_cons,List.length_nil]
  omega

theorem priv_CherryModelUpper_chain_point {h n : Nat} {p : Tail} (hh : h ≤ n) (hv : tailValid p)
    (avoid : ¬ tailBelow (.inr (.chain h)) p) : p ∈ priv_CherryModelUpper_points n := by
  rcases p with p | p <;> cases p
  all_goals simp only [tailBelow,CherryCross,CherryMove.height,tailValid,Sum.elim,CherryMove.Valid,TwoArms.Valid,
    TwoArms.Embeds] at hv avoid
  all_goals simp only [priv_CherryModelUpper_points,List.mem_append]
  · rename_i a b
    have he : (a,b) ∈ priv_CherryModelUpper_square n := priv_CherryModelUpper_mem_square (by omega) (by omega)
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨(a,b),he,rfl⟩))))
  · rename_i z
    exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩)))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (by simp))))
  · rename_i k
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩))
  · rename_i a b
    have he : (a,b) ∈ priv_CherryModelUpper_square n := priv_CherryModelUpper_mem_square (by omega) (by omega)
    exact Or.inr (List.mem_map.mpr ⟨(a,b),he,rfl⟩)

theorem priv_CherryModelUpper_chain_upper (B h : Nat) (xs : List Tail) (hB : B ≤ 95)
    (hf : Fits B (.inr (.chain h) :: xs)) (hb : Bad (.inr (.chain h) :: xs)) (hv : ∀ q ∈ xs, tailValid q) :
    B+1+xs.length ≤ 844424930131964 := by
  let row : Tail → Option Unit := fun _ => none
  have hall : (xs.filter fun x => (row x).isNone) = xs := by
    apply List.filter_eq_self.mpr
    simp [row]
  have hl : xs.length ≤ (priv_CherryModelUpper_points 95).length := by
    suffices h : RowCharging.exceptions row xs ≤ (priv_CherryModelUpper_points 95).length by
      simpa only [RowCharging.exceptions,hall] using h
    apply RowCharging.exceptions_le_cover row xs (priv_CherryModelUpper_points 95)
    · have hn : xs.Nodup := (List.pairwise_cons.mp hb).2.imp (by intro p q he hh; subst q; exact he (tailRefl p))
      simpa only [hall] using hn
    · intro q hq _
      exact priv_CherryModelUpper_chain_point (Nat.le_trans hf.1 hB) (hv q hq) ((List.pairwise_cons.mp hb).1 q hq)
  rw [priv_CherryModelUpper_points_len] at hl
  omega

/-- Exhaustive upper bound for the normalized cherry-comb branch. -/
theorem final_budget_upper (xs : List Tail) (hf : Fits 7 xs) (hb : Bad xs)
    (hv : ∀ p ∈ xs, tailValid p) : 7+xs.length ≤ 844424930131964 := by
  rcases split xs with ⟨pre,rfl⟩ | ⟨pre,q,tail,rfl⟩
  · have h := prefix_bound pre hf hb (fun q hq => hv _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    simp only [List.length_map]
    omega
  · by_cases late : 50 ≤ 7+pre.length
    · exact priv_CherryModelUpper_late_pre pre _ late hf hb hv
    · cases q with
      | fork A b => exact early_upper pre A b tail (by omega) hf hb hv
      | chain h =>
        have ff := (fits_append 7 _ _).mp hf
        obtain ⟨bp,bt,_⟩ := List.pairwise_append.mp hb
        have pp := prefix_bound pre ff.1 bp (fun q hq => hv _ (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩)))
        have hbnd := priv_CherryModelUpper_chain_upper (7+pre.length) h tail pp (by simpa using ff.2) bt
          (fun q hq => hv _ (List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hbnd

/-- Full rooted-tree upper bound for star, depth-two cherry, long-inner comb. -/
theorem tree_upper (xs : List RootedTree)
    (hs : ∀ t ∈ xs, ¬ WeakTree3.Embeds starTree t)
    (hf : ∀ t ∈ xs, ¬ WeakTree3.Embeds (forkTree 2 0 0) t)
    (hc : ∀ t ∈ xs, ¬ WeakTree3.Embeds (comb 1 0 0) t)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 7 xs)
    (bad : xs.Pairwise fun p q => ¬ WeakTree3.Embeds p q) : 7+xs.length ≤ 844424930131964 := by
  obtain ⟨ys,he,hf,hb,hv⟩ := tail_transport xs 7 hs hf hc fits bad
  rw [← he]
  exact final_budget_upper ys hf hb hv

end WeakTree3.CherryModel

/-! === DepthOneOpeningChildLongPrefix === -/
namespace WeakTree3.DepthOneOpening

inductive ShortFork where
  | one | two | both
  deriving DecidableEq

def ShortFork.arms : ShortFork → Nat × Nat
  | .one => (0,0)
  | .two => (1,0)
  | .both => (1,1)

def ShortFork.tree (p : ShortFork) : RootedTree := forkTree 0 p.arms.1 p.arms.2
def ShortFork.overhead (p : ShortFork) : Nat := p.arms.1+p.arms.2+4

theorem ShortFork.arms_surj (a b : Nat) (hab : b ≤ a) (ha : a ≤ 1) :
    ∃ p : ShortFork, p.arms = (a,b) := by
  have h : a = 0 ∧ b = 0 ∨ a = 1 ∧ b = 0 ∨ a = 1 ∧ b = 1 := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨.one,rfl⟩
  · exact ⟨.two,rfl⟩
  · exact ⟨.both,rfl⟩

def allShortForks : List ShortFork := [.one,.two,.both]

inductive ChildLongMove where
  | p (a : ShortFork)
  | c (a : ShortFork) (z : Nat)
  | d (a b : ShortFork)
  deriving DecidableEq

def ChildLongMove.tree : ChildLongMove → RootedTree
  | .p a => forkTree 1 a.arms.1 a.arms.2
  | .c a z => graft a.tree (chainTree z)
  | .d a b => graft a.tree b.tree

def ChildLongMove.Valid : ChildLongMove → Prop
  | .d a b => a.overhead ≤ b.overhead
  | _ => True

def ChildLongMove.size (p : ChildLongMove) : Nat := p.tree.vertices.length

def ChildLongMove.rank : ChildLongMove → Nat
  | .c _ z => z+1
  | _ => 0

def ChildLongMove.row : ChildLongMove → Option ShortFork
  | .p a | .c a _ => some a
  | .d .. => none

def doubles : List ChildLongMove := [.d .one .one,.d .one .two,.d .one .both,.d .two .two,.d .two .both,.d .both .both]

theorem ChildLongMove.mem_doubles {p : ChildLongMove} (hv : p.Valid) (h : p.row = none) : p ∈ doubles := by
  cases p with
  | p a => cases h
  | c a z => cases h
  | d a b => cases a <;> cases b <;> simp [doubles,Valid,ShortFork.overhead,ShortFork.arms] at *

theorem ChildLongMove.rank_cost (p : ChildLongMove) (r : ShortFork) (hr : p.row = some r) :
    p.rank + r.overhead ≤ p.size := by
  cases p with
  | p a =>
    have e : a = r := Option.some.inj hr
    subst r
    cases a <;> decide
  | c a z =>
    have e : a = r := Option.some.inj hr
    subst r
    simp [rank,size,tree,ShortFork.tree,ShortFork.overhead]; omega
  | d a b => cases hr

theorem ChildLongMove.in_row_embeds {p q : ChildLongMove} (r : ShortFork)
    (hp : p.row = some r) (hq : q.row = some r) (hr : p.rank ≤ q.rank) : Embeds p.tree q.tree := by
  cases p with
  | p a =>
    have e : a = r := Option.some.inj hp
    subst r
    cases q with
    | p b =>
      have e : b = a := Option.some.inj hq
      subst b
      exact embeds_refl _
    | c b z =>
      have e : b = a := Option.some.inj hq
      subst b
      exact graft_embed_positive_left (by decide : 1 ≤ 1) (embeds_refl _)
    | d b c => cases hq
  | c a z =>
    have e : a = r := Option.some.inj hp
    subst r
    cases q with
    | p b => simp only [rank] at hr; omega
    | c b w =>
      have e : b = a := Option.some.inj hq
      subst b
      simp only [rank] at hr
      exact graft_mono (embeds_refl _) (chainTree_embeds_iff.mpr (by omega))
    | d b c => cases hq
  | d a b => cases hp

theorem childLong_represent (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hf : ¬ Embeds (forkTree 2 0 0) t) (hc : ¬ Embeds (forkTree 1 2 0) t) :
    Terminal t ∨ ∃ p : ChildLongMove, p.Valid ∧ SameShape p.tree t := by
  rcases childLong_types t hs hf hc with hh | ⟨a,b,hab,ha,h⟩ | ⟨a,b,c,hab,ha,h⟩ |
    ⟨a,b,c,d,hab,ha,hcd,hc,h⟩
  · exact Or.inl hh
  · obtain ⟨p,hp⟩ := ShortFork.arms_surj a b hab ha
    exact Or.inr ⟨.p p,True.intro,by simpa [ChildLongMove.tree,hp] using h⟩
  · obtain ⟨p,hp⟩ := ShortFork.arms_surj a b hab ha
    exact Or.inr ⟨.c p c,True.intro,by simpa [ChildLongMove.tree,ShortFork.tree,hp,comb] using h⟩
  · obtain ⟨p,hp⟩ := ShortFork.arms_surj a b hab ha
    obtain ⟨q,hq⟩ := ShortFork.arms_surj c d hcd hc
    rcases Nat.le_total p.overhead q.overhead with le | le
    · exact Or.inr ⟨.d p q,le,by simpa [ChildLongMove.tree,ShortFork.tree,hp,hq,double] using h⟩
    · exact Or.inr ⟨.d q p,le,by simpa [ChildLongMove.tree,ShortFork.tree,hp,hq,double] using
        (sameShape_trans (sameShape_double_swap a b c d) h)⟩

theorem priv_DepthOneOpeningChildLongPrefix_finish_at13 (rs : List ShortFork) (hn : rs.Nodup) :
    Weighted.finish ShortFork.overhead 13 rs ≤ 79 := by
  rcases rs with _ | ⟨a,rs⟩
  · decide
  rcases rs with _ | ⟨b,rs⟩
  · cases a <;> decide
  rcases rs with _ | ⟨c,rs⟩
  · cases a <;> cases b <;> decide
  rcases rs with _ | ⟨d,rs⟩
  · cases a <;> cases b <;> cases c <;> simp at hn <;> decide
  · cases a <;> cases b <;> cases c <;> cases d <;> simp at hn

theorem priv_DepthOneOpeningChildLongPrefix_pre_exceptions (xs : List ChildLongMove) (hv : ∀ p ∈ xs, p.Valid)
    (hb : xs.Pairwise fun p q => ¬ Embeds p.tree q.tree) : RowCharging.exceptions ChildLongMove.row xs ≤ 6 := by
  have hnd : xs.Nodup := hb.imp (fun h e => by subst e; exact h (embeds_refl _))
  exact RowCharging.exceptions_le_cover ChildLongMove.row xs doubles (List.Pairwise.filter _ hnd)
    (fun p hp h => ChildLongMove.mem_doubles (hv p hp) h)

/-- Matching each standalone fork to its comb row gives costs 4,5,6;
the only exceptional points are the six sorted double-fork pairs. -/
theorem childLong_prefix_bound (xs : List ChildLongMove)
    (hf : RowCharging.Fits ChildLongMove.size 7 xs)
    (hb : xs.Pairwise fun p q => ¬ Embeds p.tree q.tree)
    (hv : ∀ p ∈ xs, p.Valid) : 7 + xs.length ≤ 79 := by
  have hst := RowCharging.rowStrict_of_bad ChildLongMove.row ChildLongMove.rank
    (fun p q : ChildLongMove => Embeds p.tree q.tree) hb
    (fun p q r => ChildLongMove.in_row_embeds r)
  obtain ⟨rs,hn,_,h⟩ := Weighted.weighted ChildLongMove.size ChildLongMove.rank ChildLongMove.row
    ShortFork.overhead allShortForks xs 7 6 hf hst
    (by intro _ _ r _; cases r <;> decide)
    (fun p _ r h => ChildLongMove.rank_cost p r h) (priv_DepthOneOpeningChildLongPrefix_pre_exceptions xs hv hb) (by decide)
  exact Nat.le_trans h (priv_DepthOneOpeningChildLongPrefix_finish_at13 rs hn)

end WeakTree3.DepthOneOpening

/-! === DepthOneOpeningChildLongTail === -/
namespace WeakTree3.DepthOneOpening

abbrev ChildLongTail := Sum ChildLongMove TwoArms.Move

def childTailTree : ChildLongTail → RootedTree := Sum.elim ChildLongMove.tree terminalShape

def childTailValid : ChildLongTail → Prop := Sum.elim ChildLongMove.Valid TwoArms.Valid

def childTailSize (p : ChildLongTail) : Nat := (childTailTree p).vertices.length

theorem childTail_represent (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hf : ¬ Embeds (forkTree 2 0 0) t) (hc : ¬ Embeds (forkTree 1 2 0) t) :
    ∃ p, childTailValid p ∧ SameShape (childTailTree p) t := by
  rcases childLong_represent t hs hf hc with ht | ⟨p,hp,he⟩
  · obtain ⟨q,hq,hq'⟩ := terminal_realized t ht
    exact ⟨.inr q,hq,hq'⟩
  · exact ⟨.inl p,hp,he⟩

/-- Exact preservation of size and the needed direction of badness by
independently choosing a representative of each concrete tree. -/
theorem childTail_transport (xs : List RootedTree) (B : Nat)
    (hs : ∀ t ∈ xs, ¬ Embeds starTree t) (hf : ∀ t ∈ xs, ¬ Embeds (forkTree 2 0 0) t)
    (hc : ∀ t ∈ xs, ¬ Embeds (forkTree 1 2 0) t)
    (fits : RowCharging.Fits (fun t => t.vertices.length) B xs)
    (bad : xs.Pairwise fun p q => ¬ Embeds p q) :
    ∃ ys : List ChildLongTail, ys.length = xs.length ∧ RowCharging.Fits childTailSize B ys ∧
      ys.Pairwise (fun a b => ¬ Embeds (childTailTree a) (childTailTree b)) ∧ ∀ p ∈ ys, childTailValid p := by
  classical
  let rep (x : { t // t ∈ xs }) := childTail_represent x.val (hs _ x.property) (hf _ x.property) (hc _ x.property)
  let f (x : { t // t ∈ xs }) := Classical.choose (rep x)
  have good (x : { t // t ∈ xs }) : childTailValid (f x) ∧ SameShape (childTailTree (f x)) x.val := Classical.choose_spec (rep x)
  let ys := xs.attach.map f
  refine ⟨ys,by simp [ys],?_,?_,?_⟩
  · have ind : ∀ (zs : List { t // t ∈ xs }) (C : Nat),
        RowCharging.Fits (fun t : RootedTree => t.vertices.length) C (zs.map Subtype.val) →
        RowCharging.Fits childTailSize C (zs.map f) := by
      intro zs
      induction zs with
      | nil => intro C _; exact True.intro
      | cons x zs ih =>
        intro C h
        have eq : childTailSize (f x) = x.val.vertices.length := (good x).2.1
        refine ⟨?_,ih _ h.2⟩
        rw [eq]
        exact h.1
    exact ind xs.attach B (by simpa using fits)
  · change (xs.attach.map f).Pairwise fun p q => ¬ Embeds (childTailTree p) (childTailTree q)
    rw [List.pairwise_map]
    have bad' : (xs.attach.map Subtype.val).Pairwise (fun p q => ¬ Embeds p q) := by simpa using bad
    exact (List.pairwise_map.mp bad').imp (fun {p q} h he =>
      h ((sameShape_embeds_iff (good p).2 (good q).2).mp he))
  · intro p hp
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    exact (good x).1

theorem childTail_split (xs : List ChildLongTail) :
    (∃ pre : List ChildLongMove, xs = pre.map Sum.inl) ∨
    ∃ (pre : List ChildLongMove) (pivot : TwoArms.Move) (rest : List ChildLongTail),
      xs = pre.map Sum.inl ++ Sum.inr pivot :: rest := by
  induction xs with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons x xs ih =>
    rcases x with x | x
    · rcases ih with ⟨p,rfl⟩ | ⟨p,q,r,rfl⟩
      · exact Or.inl ⟨x::p,rfl⟩
      · exact Or.inr ⟨x::p,q,r,rfl⟩
    · exact Or.inr ⟨[],x,xs,rfl⟩

theorem priv_DepthOneOpeningChildLongTail_fit_append (B : Nat) (l r : List ChildLongTail)
    (hf : RowCharging.Fits childTailSize B (l++r)) :
    RowCharging.Fits childTailSize B l ∧ RowCharging.Fits childTailSize (B+l.length) r := by
  induction l generalizing B with
  | nil => exact ⟨True.intro,hf⟩
  | cons p ps ih =>
    obtain ⟨hl,hr⟩ := ih (B+1) hf.2
    exact ⟨⟨hf.1,hl⟩,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr⟩

theorem childLong_prefix_fits (xs : List ChildLongMove) (B : Nat)
    (h : RowCharging.Fits childTailSize B (xs.map Sum.inl)) : RowCharging.Fits ChildLongMove.size B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih => exact ⟨h.1,ih _ h.2⟩

theorem childLong_before_pivot (xs : List ChildLongMove) (rest : List ChildLongTail)
    (hf : RowCharging.Fits childTailSize 7 (xs.map Sum.inl ++ rest))
    (hb : (xs.map Sum.inl ++ rest).Pairwise fun p q => ¬ Embeds (childTailTree p) (childTailTree q))
    (hv : ∀ x ∈ xs.map Sum.inl ++ rest, childTailValid x) :
    7+xs.length ≤ 79 ∧ RowCharging.Fits childTailSize (7+xs.length) rest := by
  have ⟨hp,hr⟩ := priv_DepthOneOpeningChildLongTail_fit_append _ _ _ hf
  have hb' := (List.pairwise_append.mp hb).1
  have hv' (p : ChildLongMove) (hm : p ∈ xs) : p.Valid :=
    hv (.inl p) (List.mem_append_left _ (List.mem_map.mpr ⟨p,hm,rfl⟩))
  exact ⟨childLong_prefix_bound xs (childLong_prefix_fits xs _ hp) (List.pairwise_map.mp hb') hv',by simpa using hr⟩

def childTailRow (b : Nat) : ChildLongTail → Option (Sum ShortFork Nat)
  | .inl (.c a _) => some (.inl a)
  | .inr (.chain _) => some (.inr 0)
  | .inr (.fork _ z) => if z < b then some (.inr z) else none
  | _ => none

def childTailRank : ChildLongTail → Nat
  | .inl (.c _ z) => z
  | .inr (.chain h) => h-1
  | .inr (.fork a _) => a-1
  | _ => 0

def childTailRows (b : Nat) : List (Sum ShortFork Nat) :=
  allShortForks.map Sum.inl ++ (List.range b).map Sum.inr

def childTailPoints (A b : Nat) : List ChildLongTail :=
  (allShortForks.map fun a => .inl (.p a)) ++ doubles.map Sum.inl ++
  ((List.range' b (A-b)).flatMap fun a =>
    (List.range' b (A-b)).map fun z => Sum.inr (TwoArms.Move.fork a z))

theorem priv_DepthOneOpeningChildLongTail_childTail_rows_len (b : Nat) : (childTailRows b).length = b+3 := by
  simp [childTailRows,allShortForks]

theorem priv_DepthOneOpeningChildLongTail_childTail_points_len (A b : Nat) : (childTailPoints A b).length = 9+(A-b)*(A-b) := by
  have len (l : List Nat) :
      (l.flatMap (fun a => (List.range' b (A-b)).map (fun z => (Sum.inr (TwoArms.Move.fork a z) : ChildLongTail)))).length =
      l.length*(A-b) := by
    induction l with
    | nil => simp
    | cons a as ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simp [childTailPoints,allShortForks,doubles,len]; omega

theorem priv_DepthOneOpeningChildLongTail_childTail_row_edge (b : Nat) {p q : ChildLongTail}
    (hp : childTailValid p) (hq : childTailValid q) (r : Sum ShortFork Nat)
    (hpr : childTailRow b p = some r) (hqr : childTailRow b q = some r)
    (hle : childTailRank p ≤ childTailRank q) : Embeds (childTailTree p) (childTailTree q) := by
  rcases p with p | p <;> rcases q with q | q <;> cases p <;> cases q <;>
    simp [childTailRow,childTailRank,childTailTree,childTailValid,ChildLongMove.tree,TwoArms.Valid] at *
  all_goals try (split at hpr <;> simp_all)
  all_goals try (split at hqr <;> simp_all)
  · have h := Sum.inl.inj (hpr.trans hqr.symm)
    cases h
    exact graft_mono (embeds_refl _) (chainTree_embeds_iff.mpr hle)
  · cases (hpr.trans hqr.symm)
  · cases (hpr.trans hqr.2.symm)
  · cases (hpr.trans hqr.symm)
  · cases (hpr.2.trans hqr.symm)
  · exact terminal_embeds (by exact hp) (by exact hq) (by simp [TwoArms.Embeds]; omega)
  · have h := Sum.inr.inj (hpr.trans hqr.2.symm); omega
  · have h := Sum.inr.inj (hpr.2.trans hqr.symm); omega
  · have h := Sum.inr.inj (hpr.2.trans hqr.2.symm)
    exact terminal_embeds (by exact hp) (by exact hq) (by simp [TwoArms.Embeds]; omega)

theorem priv_DepthOneOpeningChildLongTail_childTail_row_mem {p : ChildLongTail} {r : Sum ShortFork Nat} {b : Nat}
    (hb : 1 ≤ b) (h : childTailRow b p = some r) : r ∈ childTailRows b := by
  rcases p with p | p <;> cases p <;> simp [childTailRow] at h
  · subst r
    simp [childTailRows,allShortForks]
    rename_i a _
    cases a <;> simp
  · subst r; simp [childTailRows,show 0 < b by omega]
  · rcases h with ⟨hh,rfl⟩; simp [childTailRows,hh]

theorem priv_DepthOneOpeningChildLongTail_childTail_rank_lt {p : ChildLongTail} (hp : childTailValid p) :
    childTailRank p < childTailSize p := by
  rcases p with p | p <;> cases p <;>
    simp [childTailRank,childTailSize,childTailTree,ChildLongMove.tree,ShortFork.tree,terminalShape,
      childTailValid,TwoArms.Valid] at * <;> omega

theorem priv_DepthOneOpeningChildLongTail_childTail_point_mem {p : ChildLongTail} {A b : Nat}
    (hp : childTailValid p) (hA : 1 ≤ b ∧ b ≤ A)
    (he : ¬ Embeds (terminalShape (.fork A b)) (childTailTree p))
    (hr : childTailRow b p = none) : p ∈ childTailPoints A b := by
  rcases p with p | p
  · cases p with
    | p a => cases a <;> simp [childTailPoints,allShortForks]
    | c a z => cases hr
    | d a c =>
      have hd := ChildLongMove.mem_doubles (show (ChildLongMove.d a c).Valid from hp) (rfl : (ChildLongMove.d a c).row = none)
      simp [childTailPoints,hd]
  · cases p with
    | chain n => cases hr
    | fork a z =>
      have hz : b ≤ z := by
        simp only [childTailRow] at hr
        split at hr <;> simp_all <;> omega
      have ha : a < A := by
        apply Nat.lt_of_not_ge; intro ha
        exact he (terminal_embeds (p := .fork A b) (q := .fork a z) hA hp ⟨ha,hz⟩)
      simp only [childTailPoints,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range'_1]
      exact Or.inr ⟨a,⟨by simp [childTailValid,TwoArms.Valid] at hp; omega,by omega⟩,
        z,⟨hz,by simp [childTailValid,TwoArms.Valid] at hp; omega⟩,rfl⟩

theorem priv_DepthOneOpeningChildLongTail_pow_square (j : Nat) : 89+(2*j)*(2*j) ≤ 89*2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hs : 8*j ≤ j*j + 18 := by
      by_cases hh : j ≥ 8
      · have hm := Nat.mul_le_mul_right j hh
        omega
      · have hj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
        rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hj : 89+(2*(j+1))*(2*(j+1)) ≤ 2*(89+(2*j)*(2*j)) := by
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul] at *
      have hz : (2*j)*(2*j) = 4*(j*j) := by ac_rfl
      rw [hz]
      omega
    rw [Nat.pow_succ]
    exact Nat.le_trans hj (by omega)

theorem priv_DepthOneOpeningChildLongTail_square_bound_at79 (B A b : Nat) (hB : B ≤ 79) (hb : b ≤ A)
    (hfit : 1+A+b ≤ B) : (B+1+(9+(A-b)*(A-b)))*2^(b+3) ≤ 400000000000000 := by
  have h : b ≤ 39 := by omega
  let j := 39-b
  have hap : A-b ≤ 2*j := by dsimp [j]; omega
  have hs := Nat.mul_le_mul hap hap
  have hc : B+1+(9+(A-b)*(A-b)) ≤ 89*2^j := by
    exact Nat.le_trans (show _ ≤ 89+(2*j)*(2*j) by omega) (priv_DepthOneOpeningChildLongTail_pow_square j)
  calc
    _ ≤ (89*2^j)*2^(b+3) := Nat.mul_le_mul_right _ hc
    _ = 89*2^42 := by rw [Nat.mul_assoc,← Nat.pow_add]; congr 2; dsimp [j]; omega
    _ ≤ 400000000000000 := by decide

/-- The row-and-point estimate after the first root fork, using a square
instead of the smaller triangular exceptional-point count. -/
theorem childLong_fork_switch (B A b : Nat) (xs : List ChildLongTail)
    (hB : B ≤ 79) (hp : TwoArms.Valid (.fork A b))
    (hf : RowCharging.Fits childTailSize B (.inr (.fork A b) :: xs))
    (hb : (.inr (.fork A b) :: xs).Pairwise fun p q => ¬ Embeds (childTailTree p) (childTailTree q))
    (hv : ∀ p ∈ xs, childTailValid p) : B+1+xs.length ≤ 400000000000000 := by
  have hpfit := hf.1
  change (terminalShape (.fork A b)).vertices.length ≤ B at hpfit
  rw [terminal_size hp] at hpfit
  have hfit : 1+A+b ≤ B := hpfit
  have hpair := (List.pairwise_cons.mp hb).2
  have head := (List.pairwise_cons.mp hb).1
  let row := childTailRow b
  have strict : RowCharging.RowStrict row childTailRank xs := by
    unfold RowCharging.RowStrict
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij r hx hy
    exact Nat.lt_of_not_ge (fun he => (List.pairwise_iff_getElem.mp hpair) i j hi hj hij
      (priv_DepthOneOpeningChildLongTail_childTail_row_edge b (hv _ (List.getElem_mem hi)) (hv _ (List.getElem_mem hj)) r hx hy he))
  have hn : xs.Nodup := hpair.imp (fun h e => by subst e; exact h (embeds_refl _))
  have exc := RowCharging.exceptions_le_cover row xs (childTailPoints A b)
    (List.Pairwise.filter _ hn) (fun p h e => priv_DepthOneOpeningChildLongTail_childTail_point_mem (hv p h) hp (head p h) e)
  have bd := RowCharging.final_budget_le childTailSize childTailRank row (childTailRows b) xs
    (B+1) (childTailPoints A b).length hf.2 strict
    (fun _ _ _ h => priv_DepthOneOpeningChildLongTail_childTail_row_mem hp.1 h)
    (fun _ h _ _ => priv_DepthOneOpeningChildLongTail_childTail_rank_lt (hv _ h)) exc
  rw [priv_DepthOneOpeningChildLongTail_childTail_rows_len,priv_DepthOneOpeningChildLongTail_childTail_points_len] at bd
  exact Nat.le_trans bd (priv_DepthOneOpeningChildLongTail_square_bound_at79 B A b hB hp.2 hfit)

def childChainPoints : List ChildLongTail :=
  (allShortForks.map fun a => .inl (.p a)) ++ doubles.map Sum.inl ++
  (allShortForks.flatMap fun a => (List.range 79).map fun z => .inl (.c a z)) ++
  ((List.range 79).map fun h => .inr (.chain (h+1))) ++
  ((List.range 79).flatMap fun a => (List.range 79).map fun b => .inr (.fork (a+1) (b+1)))

axiom childChain_len : childChainPoints.length ≤ 6570

theorem priv_DepthOneOpeningChildLongTail_childChain_member {p : ChildLongTail} {h : Nat}
    (hh : 1 ≤ h) (hm : h ≤ 79) (hp : childTailValid p)
    (he : ¬ Embeds (terminalShape (.chain h)) (childTailTree p)) : p ∈ childChainPoints := by
  rcases p with p | p
  · cases p with
    | p a => cases a <;> simp [childChainPoints,allShortForks]
    | d a b =>
      have hd := ChildLongMove.mem_doubles (show (ChildLongMove.d a b).Valid from hp) rfl
      simp [childChainPoints,hd]
    | c a z =>
      have hz : z < 79 := by
        apply Nat.lt_of_not_ge; intro hh'
        exact he (chain_shorten (by omega : h-1 ≤ z+1) (chain_into_graft_right (embeds_refl (chainTree z))))
      simp only [childChainPoints,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range]
      refine Or.inl (Or.inl (Or.inr ⟨a,?_,z,hz,rfl⟩))
      cases a <;> decide
  · cases p with
    | chain k =>
      have hk : k ≤ 79 := by
        apply Nat.le_of_not_gt; intro hh'
        exact he (terminal_embeds (p := .chain h) (q := .chain k) hh hp (by simp [TwoArms.Embeds]; omega))
      have kp : 1 ≤ k := hp
      simp only [childChainPoints,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range]
      exact Or.inl (Or.inr ⟨k-1, by omega, by congr 2; omega⟩)
    | fork a b =>
      have ha : a ≤ 79 := by
        apply Nat.le_of_not_gt; intro hh'
        exact he (terminal_embeds (p := .chain h) (q := .fork a b) hh hp (by simp [TwoArms.Embeds]; omega))
      have ap : 1 ≤ b ∧ b ≤ a := hp
      simp only [childChainPoints,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_range]
      exact Or.inr ⟨a-1,by omega,b-1,by omega,by congr 2 <;> omega⟩

theorem priv_DepthOneOpeningChildLongTail_length_cover {α : Type} [DecidableEq α] {xs ys : List α} (hn : xs.Nodup)
    (hc : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp hn
    have hm : x ∈ ys := hc x List.mem_cons_self
    have he := List.length_erase_of_mem hm
    have hl := ih hxs (ys := ys.erase x) (fun z hz =>
      (List.mem_erase_of_ne (show z ≠ x from fun e => hx (e ▸ hz))).mpr (hc z (List.mem_cons_of_mem _ hz)))
    have hp := List.length_pos_of_mem hm
    simp only [List.length_cons]; omega

theorem childLong_model_upper (xs : List ChildLongTail)
    (hf : RowCharging.Fits childTailSize 7 xs)
    (hb : xs.Pairwise fun p q => ¬ Embeds (childTailTree p) (childTailTree q))
    (hv : ∀ p ∈ xs, childTailValid p) : 7+xs.length ≤ 400000000000000 := by
  rcases childTail_split xs with ⟨pre,rfl⟩ | ⟨pre,q,tail,rfl⟩
  · have h := childLong_before_pivot pre [] (by simpa using hf) (by simpa using hb) (by simpa using hv)
    simp only [List.length_map]; omega
  · obtain ⟨hpre,hf'⟩ := childLong_before_pivot pre (.inr q :: tail) hf hb hv
    have hb' := (List.pairwise_append.mp hb).2.1
    have hv' (p : ChildLongTail) (hp : p ∈ tail) : childTailValid p :=
      hv p (List.mem_append_right _ (List.mem_cons_of_mem _ hp))
    have hq : TwoArms.Valid q := hv (.inr q) (List.mem_append_right _ List.mem_cons_self)
    simp only [List.length_append,List.length_map,List.length_cons]
    cases q with
    | fork A b =>
      have bound := childLong_fork_switch (7+pre.length) A b tail hpre hq hf' hb' hv'
      omega
    | chain h =>
      have hpiv := hf'.1
      change (terminalShape (.chain h)).vertices.length ≤ 7+pre.length at hpiv
      rw [terminal_size hq] at hpiv
      have hh : h ≤ 79 := by simpa [TwoArms.size] using Nat.le_trans hpiv hpre
      obtain ⟨hhead,hbad⟩ := List.pairwise_cons.mp hb'
      have hn : tail.Nodup := hbad.imp (fun h e => by subst e; exact h (embeds_refl _))
      have bound := priv_DepthOneOpeningChildLongTail_length_cover hn (fun p hp => priv_DepthOneOpeningChildLongTail_childChain_member hq hh (hv' p hp) (hhead p hp))
      have cc := childChain_len
      omega

theorem childLong_upper (xs : List RootedTree)
    (hs : ∀ t ∈ xs, ¬ Embeds starTree t) (hf : ∀ t ∈ xs, ¬ Embeds (forkTree 2 0 0) t)
    (hc : ∀ t ∈ xs, ¬ Embeds (forkTree 1 2 0) t)
    (fits : RowCharging.Fits (fun t => t.vertices.length) 7 xs)
    (bad : xs.Pairwise fun p q => ¬ Embeds p q) : 7+xs.length ≤ 400000000000000 := by
  obtain ⟨ys,he,hf,hb,hv⟩ := childTail_transport xs 7 hs hf hc fits bad
  rw [← he]
  exact childLong_model_upper ys hf hb hv

end WeakTree3.DepthOneOpening

/-! === DepthTailChain === -/
namespace WeakTree3.DepthTail

def priv_DepthTailChain_pairs (n : Nat) := (List.range n).flatMap fun a => (List.range n).map fun b => (a,b)
theorem priv_DepthTailChain_pairs_len (n : Nat) : (priv_DepthTailChain_pairs n).length = n*n := by
  have hl (xs : List Nat) : (xs.flatMap fun a => (List.range n).map fun b => (a,b)).length = xs.length*n := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  simpa [priv_DepthTailChain_pairs] using hl (List.range n)

theorem priv_DepthTailChain_pairs_mem {a b n : Nat} (ha : a<n) (hb : b<n) : (a,b) ∈ priv_DepthTailChain_pairs n := by
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩

def priv_DepthTailChain_box (n : Nat) : List Move :=
  (List.range n).map (fun i => .inl (.p i)) ++
  (priv_DepthTailChain_pairs n).map (fun (a,b) => .inl (.c a b)) ++
  (priv_DepthTailChain_pairs n).map (fun (a,b) => .inl (.d a b)) ++
  (List.range n).map (fun i => .inr (.chain i)) ++
  (priv_DepthTailChain_pairs n).map (fun (a,b) => .inr (.fork a b))

theorem priv_DepthTailChain_box_len (n : Nat) : (priv_DepthTailChain_box n).length = 3*(n*n)+2*n := by
  simp only [priv_DepthTailChain_box,List.length_append,List.length_map,List.length_range,priv_DepthTailChain_pairs_len]
  omega

theorem priv_DepthTailChain_not_chain_in_box {h n : Nat} {q : Move} (hh : h ≤ n) (hv : Valid q)
    (hb : ¬ Below (.inr (.chain h)) q) : q ∈ priv_DepthTailChain_box n := by
  rcases q with p | p <;> cases p
  all_goals simp only [Below,TwoArms.Embeds,Valid,Sum.elim,DepthModel.Valid,TwoArms.Valid] at hb hv
  all_goals simp only [priv_DepthTailChain_box,List.mem_append]
  · rename_i a
    exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨a,List.mem_range.mpr (by omega),rfl⟩))))
  · rename_i a z
    have hm : (a,z) ∈ priv_DepthTailChain_pairs n := priv_DepthTailChain_pairs_mem (by omega) (by omega)
    exact Or.inl (Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨(a,z),hm,rfl⟩))))
  · rename_i a b
    have hm : (a,b) ∈ priv_DepthTailChain_pairs n := priv_DepthTailChain_pairs_mem (by omega) (by omega)
    exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨(a,b),hm,rfl⟩)))
  · rename_i k
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩))
  · rename_i a b
    have hm : (a,b) ∈ priv_DepthTailChain_pairs n := priv_DepthTailChain_pairs_mem (by omega) (by omega)
    exact Or.inr (List.mem_map.mpr ⟨(a,b),hm,rfl⟩)

theorem chain_switch (B h : Nat) (xs : List Move) (hB : B ≤ 65)
    (hf : Fits B (.inr (.chain h) :: xs)) (hb : Bad (.inr (.chain h) :: xs))
    (hv : ∀ q ∈ xs, Valid q) : B+1+xs.length ≤ 12871 := by
  let row : Move → Option Unit := fun _ => none
  have hall : (xs.filter fun x => (row x).isNone) = xs := by
    apply List.filter_eq_self.mpr
    simp [row]
  have hl : xs.length ≤ (priv_DepthTailChain_box 65).length := by
    suffices h : RowCharging.exceptions row xs ≤ (priv_DepthTailChain_box 65).length by
      simpa only [RowCharging.exceptions,hall] using h
    apply RowCharging.exceptions_le_cover row xs (priv_DepthTailChain_box 65)
    · have hn : xs.Nodup := (List.pairwise_cons.mp hb).2.imp (by
        intro p q he hh
        subst q
        exact he (below_refl p))
      simpa only [hall] using hn
    · intro q hq _
      exact priv_DepthTailChain_not_chain_in_box (Nat.le_trans hf.1 hB) (hv q hq) ((List.pairwise_cons.mp hb).1 q hq)
  rw [priv_DepthTailChain_box_len] at hl
  omega

end WeakTree3.DepthTail

/-! === DepthRowCover === -/
namespace WeakTree3.DepthTail

inductive Row where
  | p | cInner (a : Nat) | cOuter (z : Nat) | d (b : Nat) | root (b : Nat) | chain
  deriving DecidableEq

def rank (H : Nat) : Move → Nat
  | .inl (.p a) => a
  | .inl (.c a z) => if H ≤ z then z else a
  | .inl (.d a _) => a
  | .inr (.fork a _) => a
  | .inr (.chain h) => h-1

def row (H b : Nat) (hasP : Bool) : Move → Option Row
  | .inl (.p a) => if hasP && a < H then none else some .p
  | .inl (.c a z) => if H ≤ z then some (.cInner a) else if H ≤ a then some (.cOuter z) else none
  | .inl (.d a y) => if H ≤ a then some (.d y) else none
  | .inr (.fork _ y) => if y < b then some (.root y) else none
  | .inr (.chain _) => some .chain

set_option grind.warning false in
/-- The variable coordinate of each unbounded row is its rank. -/
theorem row_sound (H b : Nat) (hasP : Bool) {x y : Move} {r : Row}
    (hx : row H b hasP x = some r) (hy : row H b hasP y = some r)
    (hv : Valid y) (hr : rank H x ≤ rank H y) : Below x y := by
  rcases x with x | x <;> rcases y with y | y <;> cases x <;> cases y <;>
    simp only [row, rank, Below, DepthModel.Below, TwoArms.Embeds, Valid, Sum.elim,
      DepthModel.Valid, TwoArms.Valid] at * <;>
    (repeat' first | split at hx | split at hy) <;>
    simp_all only [Option.some.injEq, reduceCtorEq, if_pos, if_neg, if_true, if_false] <;>
    first | contradiction | omega | grind

theorem rank_lt_size (H : Nat) {p : Move} (hv : Valid p) : rank H p < size p := by
  rcases p with p | p <;> cases p <;>
    simp only [rank,size,Valid,Sum.elim,DepthModel.size,DepthModel.Valid,TwoArms.size,TwoArms.Valid] at * <;>
    first | omega | split <;> omega

end WeakTree3.DepthTail

/-! === DepthRowCaps === -/
namespace WeakTree3.DepthTail
open CertificateSemantics

def isP : DepthModel.Move → Bool
  | .p _ => true
  | _ => false

def uCost (H : Nat) : DepthModel.Move → Nat
  | .p a | .c a _ => a-1
  | _ => H

def vCost (H : Nat) : DepthModel.Move → Nat
  | .c _ z => z-1
  | _ => H

def wCost : DepthModel.Move → Nat
  | .p _ => 0
  | .c _ z => z-2
  | .d _ y => y-1

def cap (H : Nat) (f : DepthModel.Move → Nat) (s : List DepthModel.Move) : Nat :=
  s.foldl (fun n p => min n (f p)) H

theorem le_cap (H k : Nat) (f : DepthModel.Move → Nat) (s : List DepthModel.Move)
    (h : k ≤ H) (hf : ∀ p ∈ s, k ≤ f p) : k ≤ cap H f s := by

  induction s generalizing H with
  | nil => exact h
  | cons p ps ih =>
    exact ih _ (Nat.le_min.mpr ⟨h, hf p List.mem_cons_self⟩)
      (fun q hq => hf q (List.mem_cons_of_mem _ hq))

def uc (H b : Nat) (s : List DepthModel.Move) := min (cap H (uCost H) s) (b-2)
def vc (H b : Nat) (s : List DepthModel.Move) :=
  min (if s.any isP then 0 else cap H (vCost H) s) (b-1)
def wc (H b : Nat) (s : List DepthModel.Move) := min (cap H wCost s) (b-2)

def rows (H b : Nat) (s : List DepthModel.Move) : List Row :=
  (if s.any isP then [] else [.p]) ++
  (List.range' 1 (uc H b s)).map .cInner ++
  (List.range' 1 (vc H b s)).map .cOuter ++
  (List.range' 1 (wc H b s)).map .d ++
  (List.range' 1 (b-1)).map .root ++ [.chain]

theorem rows_len (H b : Nat) (s : List DepthModel.Move) (hb : 1 ≤ b) :
    (rows H b s).length = b + (uc H b s + vc H b s + wc H b s + if s.any isP then 0 else 1) := by
  cases e : s.any isP <;> simp [rows,e] <;> omega

theorem priv_DepthRowCaps_forbid_previous {s : List DepthModel.Move} {p q : DepthModel.Move}
    (hm : p ∈ s) (hp : DepthModel.Valid p) (hq : DepthModel.Valid q)
    (h : ¬ Blocked DepthModel.Embeds s q) : ¬ DepthModel.Below p q :=
  fun hb => h ⟨p,hm,⟨hp,hq,hb⟩⟩

/-- For large variable coordinates, avoidance of the pivot and prior generators
forces the other coordinate to lie in the corresponding certified row list. -/
theorem row_in_rows (B A b : Nat) (s : List DepthModel.Move) (q : Move)
    (hA : A < B+1) (hb : 1 ≤ b) (hba : b ≤ A)
    (hs : ∀ p ∈ s, DepthModel.Valid p ∧ DepthModel.size p ≤ B)
    (hq : Valid q) (hr : ¬ Below (.inr (.fork A b)) q)
    (fresh : ∀ p, q = .inl p → ¬ Blocked DepthModel.Embeds s p)
    {r : Row} (hm : row (B+1) b (s.any isP) q = some r) : r ∈ rows (B+1) b s := by
  cases q with
  | inl q =>
    have hfr := fresh q rfl
    have hprev (p) (hp : p ∈ s) := priv_DepthRowCaps_forbid_previous hp (hs p hp).1 hq hfr
    cases q with
    | p a =>
      by_cases e : s.any isP
      · have ha : B+1 ≤ a := by
          by_cases hn : a < B+1
          · simp [row,e,hn] at hm
          · omega
        obtain ⟨p,hp,hep⟩ := List.any_eq_true.mp e
        cases p <;> simp [isP] at hep
        rename_i no
        have hsize := (hs (.p no) hp).2
        simp [DepthModel.size] at hsize
        exact False.elim (hprev _ hp (by simp [DepthModel.Below]; omega))
      · simp [row,e] at hm
        subst r
        simp [rows,e]
    | c a z =>
      have hq' : 1 ≤ a ∧ 1 ≤ z := hq
      by_cases hz : B+1 ≤ z
      · have ha : a ≤ b-2 := by
          simp [Below] at hr
          omega
        have hc : a ≤ uc (B+1) b s := by
          apply Nat.le_min.mpr
          refine ⟨le_cap _ _ _ _ (by omega) ?_,ha⟩
          intro p hp
          have hsize := (hs p hp).2
          have ht := hprev p hp
          cases p <;> simp [DepthModel.size,DepthModel.Below,uCost] at * <;> omega
        simp [row,hz] at hm
        subst r
        simp only [rows,List.mem_append,List.mem_map]
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a,List.mem_range'_1.mpr ⟨hq'.1,by omega⟩,rfl⟩))))
      · by_cases ha : B+1 ≤ a
        · have hz' : z ≤ b-1 := by simp [Below] at hr; omega
          have hn : s.any isP = false := by
            cases h : s.any isP
            · rfl
            · obtain ⟨p,hp,hep⟩ := List.any_eq_true.mp h
              cases p <;> simp [isP] at hep
              rename_i no
              have hsize := (hs (.p no) hp).2
              simp [DepthModel.size] at hsize
              exact False.elim (hprev _ hp (by simp [DepthModel.Below]; omega))
          have hc : z ≤ vc (B+1) b s := by
            simp only [vc,hn,Bool.false_eq_true,if_false]
            refine Nat.le_min.mpr ⟨le_cap _ _ _ _ (by omega) ?_,hz'⟩
            intro p hp
            have hsize := (hs p hp).2
            have ht := hprev p hp
            cases p <;> simp [DepthModel.size,DepthModel.Below,vCost] at * <;> omega
          simp [row,hz,ha] at hm
          subst r
          simp only [rows,List.mem_append,List.mem_map]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z,List.mem_range'_1.mpr ⟨hq'.2,by omega⟩,rfl⟩)))
        · simp [row,hz,ha] at hm
    | d a y =>
      have hq' : 1 ≤ y ∧ y ≤ a := hq
      by_cases ha : B+1 ≤ a
      · have hy : y ≤ b-2 := by simp [Below] at hr; omega
        have hc : y ≤ wc (B+1) b s := by
          refine Nat.le_min.mpr ⟨le_cap _ _ _ _ (by omega) ?_,hy⟩
          intro p hp
          have hsize := (hs p hp).2
          have ht := hprev p hp
          cases p <;> simp [DepthModel.size,DepthModel.Below,wCost] at * <;> omega
        simp [row,ha] at hm
        subst r
        simp only [rows,List.mem_append,List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨y,List.mem_range'_1.mpr ⟨hq'.1,by omega⟩,rfl⟩))
      · simp [row,ha] at hm
  | inr q =>
    cases q with
    | chain k =>
      have e : Row.chain = r := Option.some.inj hm
      subst r
      simp [rows]
    | fork a y =>
      by_cases h : y < b
      · have hy : 1 ≤ y := hq.1
        simp [row,h] at hm
        subst r
        simp only [rows,List.mem_append,List.mem_map]
        exact Or.inl (Or.inr ⟨y,List.mem_range'_1.mpr ⟨hy,by omega⟩,rfl⟩)
      · simp [row,h] at hm

end WeakTree3.DepthTail

/-! === DepthRowPoints === -/
namespace WeakTree3.DepthTail

def priv_DepthRowPoints_box (H : Nat) : List (Nat × Nat) :=
  (List.range H).flatMap fun a => (List.range H).map fun b => (a,b)
theorem priv_DepthRowPoints_box_len (H : Nat) : (priv_DepthRowPoints_box H).length = H*H := by
  have hl (xs : List Nat) : (xs.flatMap fun a => (List.range H).map fun b => (a,b)).length = xs.length*H := by
    induction xs with
    | nil => simp
    | cons a xs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]
  simpa [priv_DepthRowPoints_box] using hl (List.range H)
theorem priv_DepthRowPoints_box_mem {a b H : Nat} (ha : a<H) (hb : b<H) : (a,b) ∈ priv_DepthRowPoints_box H := by
  exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr ha,List.mem_map.mpr ⟨b,List.mem_range.mpr hb,rfl⟩⟩

/-- Extra root-fork points, with long arm less than the pivot long arm. -/
def priv_DepthRowPoints_triangle (b : Nat) : Nat → List Move
  | 0 => []
  | d+1 => priv_DepthRowPoints_triangle b d ++ (List.range' b (d+1)).map fun y => .inr (.fork (b+d) y)

theorem priv_DepthRowPoints_triangle_mem {b d x y : Nat} (hby : b ≤ y) (hyx : y ≤ x) (hxd : x < b+d) :
    Sum.inr (TwoArms.Move.fork x y) ∈ priv_DepthRowPoints_triangle b d := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases h : x < b+d
    · exact List.mem_append_left _ (ih h)
    · have he : x=b+d := by omega
      subst x
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨y,List.mem_range'_1.mpr ⟨hby,by omega⟩,rfl⟩

theorem priv_DepthRowPoints_triangle_len (b d : Nat) : 2*(priv_DepthRowPoints_triangle b d).length = d*(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [priv_DepthRowPoints_triangle,List.length_append,List.length_map,List.length_range',Nat.mul_add] at *
    have he : (d+1)*d = d*d+d := by rw [Nat.add_mul,Nat.one_mul]
    rw [he]
    omega

def points (H b d : Nat) : List Move :=
  (List.range H).map (fun a => .inl (.p a)) ++
  (priv_DepthRowPoints_box H).map (fun p => .inl (.c p.1 p.2)) ++
  (priv_DepthRowPoints_box H).map (fun p => .inl (.d p.1 p.2)) ++ priv_DepthRowPoints_triangle b d

theorem points_len (H b d : Nat) : (points H b d).length = 2*H*H+H+d*(d+1)/2 := by
  have ht := priv_DepthRowPoints_triangle_len b d
  have he : 2*H*H = 2*(H*H) := by rw [Nat.mul_assoc]
  simp only [points,List.length_append,List.length_map,List.length_range,priv_DepthRowPoints_box_len]
  omega

theorem point_in_points (B A b : Nat) (hasP : Bool) (q : Move)
    (hA : 1+A+b ≤ B) (hq : Valid q) (hr : ¬ Below (.inr (.fork A b)) q)
    (hm : row (B+1) b hasP q = none) : q ∈ points (B+1) b (B-1-2*b) := by
  rcases q with q | q <;> cases q
  · rename_i a
    have hh : a < B+1 := by by_cases h : a < B+1 <;> simp_all [row]
    simp only [points,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨a,List.mem_range.mpr hh,rfl⟩)))
  · rename_i a z
    have hh : a < B+1 ∧ z < B+1 := by
      by_cases hz : B+1 ≤ z <;> by_cases ha : B+1 ≤ a <;> simp_all [row] <;> omega
    simp only [points,List.mem_append]
    exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨(a,z),priv_DepthRowPoints_box_mem hh.1 hh.2,rfl⟩)))
  · rename_i a y
    have ha : a < B+1 := by by_cases hh : B+1 ≤ a <;> simp_all [row] <;> omega
    have hy : y ≤ a := hq.2
    simp only [points,List.mem_append]
    exact Or.inl (Or.inr (List.mem_map.mpr ⟨(a,y),priv_DepthRowPoints_box_mem ha (by omega),rfl⟩))
  · simp [row] at hm
  · rename_i a y
    have hy : b ≤ y := by by_cases hh : y < b <;> simp_all [row] <;> omega
    have ha : a < A := by simp [Below,TwoArms.Embeds] at hr; omega
    have hya : y ≤ a := hq.2
    simp only [points,List.mem_append]
    exact Or.inr (priv_DepthRowPoints_triangle_mem hy hya (by omega))

end WeakTree3.DepthTail

/-! === DepthTailUpper === -/
namespace WeakTree3.DepthTail
open CertificateSemantics

theorem priv_DepthTailUpper_expression_align (B b : Nat) (s : List DepthModel.Move) (hb : 1 ≤ b) :
    (B+1+(points (B+1) b (B-1-2*b)).length)*2^(rows (B+1) b s).length =
    DepthModel.rowExpression B s b := by
  rw [points_len,rows_len _ _ _ hb]
  unfold DepthModel.rowExpression uc vc wc cap
  have fU (ss : List DepthModel.Move) (n : Nat) (hn : n ≤ B+1) :
      ss.foldl (fun m p => min m (uCost (B+1) p)) n =
        ss.foldl (fun m p => match p with | .p a | .c a _ => min m (a-1) | _ => m) n := by
    induction ss generalizing n with
    | nil => rfl
    | cons p ps ih =>
      cases p <;> simp only [List.foldl_cons,uCost]
      · apply ih; omega
      · apply ih; omega
      · rw [Nat.min_eq_left hn]; exact ih n hn
  have fV (ss : List DepthModel.Move) (n : Nat) (hn : n ≤ B+1) :
      ss.foldl (fun m p => min m (vCost (B+1) p)) n =
        ss.foldl (fun m p => match p with | .c _ z => min m (z-1) | _ => m) n := by
    induction ss generalizing n with
    | nil => rfl
    | cons p ps ih =>
      cases p <;> simp only [List.foldl_cons,vCost]
      · rw [Nat.min_eq_left hn]; exact ih n hn
      · apply ih; omega
      · rw [Nat.min_eq_left hn]; exact ih n hn
  rw [fU s _ (Nat.le_refl _), fV s _ (Nat.le_refl _)]
  change _ = (B+1+(2*(B+1)*(B+1)+(B+1)+(B-1-2*b)*(B-1-2*b+1)/2)) *
    2^(b + (min (s.foldl (fun n q => match q with | .p a | .c a _ => min n (a-1) | _ => n) (B+1)) (b-2) +
      min (if (if s.any isP then 0 else 1 : Nat) = 0 then 0 else
        s.foldl (fun n q => match q with | .c _ z => min n (z-1) | _ => n) (B+1)) (b-1) +
      min (s.foldl (fun n q => min n (wCost q)) (B+1)) (b-2) + (if s.any isP then 0 else 1)))
  cases he : s.any isP <;> simp only [he,Bool.false_eq_true,if_false,if_true,
    Nat.one_ne_zero, Nat.zero_min, Nat.add_zero]

theorem fork_switch (B A b : Nat) (s : List DepthModel.Move) (xs : List Move)
    (hf : Fits B (.inr (.fork A b) :: xs)) (hb : Bad (.inr (.fork A b) :: xs))
    (hb' : 1 ≤ b) (hba : b ≤ A) (hv : ∀ q ∈ xs, Valid q)
    (hs : ∀ p ∈ s, DepthModel.Valid p ∧ DepthModel.size p ≤ B)
    (fresh : ∀ p, Sum.inl p ∈ xs → ¬ Blocked DepthModel.Embeds s p) :
    B+1+xs.length ≤ DepthModel.rowExpression B s b := by
  have hpiv : 1+A+b ≤ B := hf.1
  have hbad := (List.pairwise_cons.mp hb).2
  have hfirst := (List.pairwise_cons.mp hb).1
  let assignment := row (B+1) b (s.any isP)
  have strict : RowCharging.RowStrict assignment (rank (B+1)) xs := by
    unfold RowCharging.RowStrict
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij r hx hy
    have hfwd := (List.pairwise_iff_getElem.mp hbad) i j hi hj hij
    exact Nat.lt_of_not_ge (fun h => hfwd (row_sound (B+1) b _ hx hy (hv _ (List.getElem_mem hj)) h))
  have hn : xs.Nodup := hbad.imp (by
    intro x y hx he
    subst y
    exact hx (below_refl x))
  have ecover : ∀ q ∈ xs, assignment q = none → q ∈ points (B+1) b (B-1-2*b) :=
    fun q hq hr => point_in_points B A b _ q hpiv (hv q hq) (hfirst q hq) hr
  have exc := RowCharging.exceptions_le_cover assignment xs (points (B+1) b (B-1-2*b))
    (hn.sublist List.filter_sublist) ecover
  have bound := RowCharging.final_budget_le size (rank (B+1)) assignment (rows (B+1) b s)
    xs (B+1) _ hf.2 strict
    (fun q hq r hr => row_in_rows B A b s q (by omega) hb' hba hs (hv q hq)
      (hfirst q hq) (fun p h => fresh p (h ▸ hq)) hr)
    (fun q hq _ _ => rank_lt_size (B+1) (hv q hq)) exc
  rwa [priv_DepthTailUpper_expression_align B b s hb'] at bound

/-- Uniform bound for the shared depth model, including arbitrary mixtures
of post-switch terminal and nonterminal items. -/
theorem final_budget_upper (xs : List Move) (hf : Fits 7 xs) (hb : Bad xs)
    (hv : ∀ q ∈ xs, Valid q) : 7+xs.length ≤ 37984690765824 := by
  rcases split xs with ⟨pre,rfl⟩ | ⟨pre,q,tail,rfl⟩
  · have h := modeled_prefix_bound pre hf hb (fun p hp => hv (.inl p) (List.mem_map.mpr ⟨p,hp,rfl⟩))
    simp only [List.length_map]
    omega
  · obtain ⟨fp,ft⟩ := (fits_append ..).mp hf
    obtain ⟨bp,bt,cross⟩ := List.pairwise_append.mp hb
    have vp (p) (hm : p ∈ pre) : DepthModel.Valid p := hv (.inl p)
      (List.mem_append_left _ (List.mem_map.mpr ⟨p,hm,rfl⟩))
    have vt (p) (hm : p ∈ tail) := hv p (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
    have hB := modeled_prefix_bound pre fp bp vp
    simp only [List.length_map] at ft
    have hvq := hv (.inr q) (List.mem_append_right _ List.mem_cons_self)
    cases q with
    | chain h =>
      have hh := chain_switch (7+pre.length) h tail hB ft bt vt
      simp only [List.length_append,List.length_cons,List.length_map]
      omega
    | fork a b =>
      have hfit : 1+a+b ≤ 7+pre.length := ft.1
      have hvq' : 1 ≤ b ∧ b ≤ a := hvq
      have hh := prefix_history 7 pre [] .nil fp bp vp (by simp [Blocked])
      simp only [List.append_nil] at hh
      obtain ⟨s,he,hs,hle⟩ := DepthModel.reachable_row_bound_valid
        (show pre.length ≤ 58 by omega) hh hvq'.1 (by omega)
      have hv' := fork_switch (7+pre.length) a b s tail ft bt hvq'.1 hvq'.2 vt hs (by
        intro p hp hblk
        obtain ⟨x,hx,hxp⟩ := (he p).mp hblk
        have hx' := List.mem_reverse.mp hx
        exact cross (.inl x) (List.mem_map.mpr ⟨x,hx',rfl⟩) (.inl p)
          (List.mem_cons_of_mem _ hp) hxp.2.2)
      simp only [List.length_append,List.length_cons,List.length_map]
      omega

end WeakTree3.DepthTail

/-! === FirstOpening === -/
/-! The first two opening classifications in the prefix-closed address model. -/
namespace WeakTree3

theorem priv_FirstOpening_opening_nodup_length {xs ys : List Address} (hx : xs.Nodup) (hy : ys.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ha := hsub List.mem_cons_self
    have hxs : xs ⊆ ys.erase a := by
      intro b hb
      exact (hy.mem_erase_iff).2 ⟨fun e => (List.nodup_cons.mp hx).1 (e ▸ hb),
        hsub (List.mem_cons_of_mem _ hb)⟩
    have h := ih (List.nodup_cons.mp hx).2 (hy.erase _) hxs
    have hp := List.length_pos_of_mem ha
    rw [List.length_erase_of_mem ha] at h
    simp only [List.length_cons]
    omega

theorem priv_FirstOpening_opening_map_nodup {l : List Address} (f : Address → Address) (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.nodup_cons,List.map_cons,List.mem_map] at hl ⊢
    refine ⟨?_, ih hl.2 (fun x hx y hy => hf x (List.mem_cons_of_mem _ hx)
      y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b,hb,e⟩
    exact hl.1 ((hf b (List.mem_cons_of_mem _ hb) a List.mem_cons_self e) ▸ hb)

/-- An injection on address-tree vertices cannot decrease vertex count. -/
theorem size_le_of_embeds {s t : RootedTree} (h : Embeds s t) :
    s.vertices.length ≤ t.vertices.length := by
  obtain ⟨f,hi,_⟩ := h
  let F : Address → Address := fun x => if hx : x ∈ s.vertices then (f ⟨x,hx⟩).val else []
  have hF (x : Node s) : F x.val = (f x).val := by simp [F,x.property]
  have hnodup : (s.vertices.map F).Nodup := by
    apply priv_FirstOpening_opening_map_nodup F s.nodup
    intro x hx y hy e
    let a : Node s := ⟨x,hx⟩
    let b : Node s := ⟨y,hy⟩
    change F a.val = F b.val at e
    rw [hF,hF] at e
    exact congrArg Subtype.val (hi a b (Subtype.ext e))
  have hsub : s.vertices.map F ⊆ t.vertices := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    let a : Node s := ⟨y,hy⟩
    change F a.val ∈ t.vertices
    rw [hF]
    exact (f a).property
  simpa only [List.length_map] using priv_FirstOpening_opening_nodup_length hnodup t.nodup hsub

/-- The first-move extension options, all of size four. `forkTree` counts
arm lengths minus one, so `forkTree 0 1 0` has arm lengths two and one. -/
def FirstOpening.Choices (t : RootedTree) : Prop :=
  t = chainTree 3 ∨ t = forkTree 0 1 0 ∨ t = forkTree 1 0 0 ∨ t = starTree

theorem FirstOpening.choices_size {t : RootedTree} (h : Choices t) : t.vertices.length = 4 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

/-- Every first move is covered by one of the four size-four openings. -/
theorem FirstOpening.cover (t : RootedTree) (hle : t.vertices.length ≤ 4) :
    ∃ s, Choices s ∧ Embeds t s := by
  by_cases hstar : Embeds starTree t
  · have hl := size_le_of_embeds hstar
    rw [starTree_size] at hl
    exact ⟨starTree, Or.inr (Or.inr (Or.inr rfl)),
      embeds_reverse_of_size_eq hstar (by rw [starTree_size]; omega)⟩
  have hcomb : ¬ Embeds combTree t := by
    intro h
    have hl := size_le_of_embeds h
    rw [combTree_size] at hl
    omega
  rcases standard_opening_shapes t hstar hcomb with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
  · have hl := hs.1
    rw [chainTree_size] at hl
    exact ⟨chainTree 3, Or.inl rfl, embeds_trans hs.2.2 (chainTree_embeds_iff.mpr (by omega))⟩
  · have hl := hs.1
    rw [forkTree_size] at hl
    by_cases hd : d = 0
    · exact ⟨forkTree 0 1 0, Or.inr (Or.inl rfl), embeds_trans hs.2.2
        ((forkTree_embeds_iff hab (by decide)).mpr ⟨by omega,by omega,by omega⟩)⟩
    · exact ⟨forkTree 1 0 0, Or.inr (Or.inr (Or.inl rfl)), embeds_trans hs.2.2
        ((forkTree_embeds_iff hab (by decide)).mpr ⟨by omega,by omega,by omega⟩)⟩

/-- If the first move has size four already, this classification preserves
size and the original tree embeds both ways with its representative. -/
theorem FirstOpening.exact (t : RootedTree) (he : t.vertices.length = 4) :
    ∃ s, Choices s ∧ SameShape s t := by
  obtain ⟨s,hc,h⟩ := cover t (by omega)
  have hl := (choices_size hc).trans he.symm
  exact ⟨s, hc, hl, embeds_reverse_of_size_eq h hl.symm, h⟩

/-- Second moves following the star, listed at maximal budget five. -/
def FirstOpening.AfterStar (t : RootedTree) : Prop :=
  t = combTree ∨ t = chainTree 4 ∨ t = forkTree 0 2 0 ∨ t = forkTree 0 1 1 ∨
  t = forkTree 1 1 0 ∨ t = forkTree 2 0 0

theorem FirstOpening.afterStar_size {t : RootedTree} (h : AfterStar t) : t.vertices.length = 5 := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem FirstOpening.afterStar_avoids_star {t : RootedTree} (h : AfterStar t) :
    ¬ Embeds starTree t := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_starTree_embeds_combTree
  · exact not_starTree_embeds_chainTree
  all_goals exact not_starTree_embeds_forkTree

/-- Every legal second move after the star extends to a legal opening of full
budget, including the standard comb case. -/
theorem FirstOpening.afterStar_cover (t : RootedTree) (hle : t.vertices.length ≤ 5)
    (hstar : ¬ Embeds starTree t) : ∃ s, AfterStar s ∧ Embeds t s := by
  by_cases hcomb : Embeds combTree t
  · have hl := size_le_of_embeds hcomb
    rw [combTree_size] at hl
    exact ⟨combTree, Or.inl rfl, embeds_reverse_of_size_eq hcomb (by rw [combTree_size]; omega)⟩
  rcases standard_opening_shapes t hstar hcomb with ⟨n,hs⟩ | ⟨d,a,b,hab,hs⟩
  · have hl := hs.1
    rw [chainTree_size] at hl
    exact ⟨chainTree 4, Or.inr (Or.inl rfl), embeds_trans hs.2.2
      (chainTree_embeds_iff.mpr (by omega))⟩
  · have hl := hs.1
    rw [forkTree_size] at hl
    by_cases h₂ : 2 ≤ d
    · exact ⟨forkTree 2 0 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
        embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
          ⟨by omega,by omega,by omega⟩)⟩
    · by_cases h₁ : d = 1
      · exact ⟨forkTree 1 1 0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
            ⟨by omega,by omega,by omega⟩)⟩
      · by_cases hb : b = 0
        · exact ⟨forkTree 0 2 0, Or.inr (Or.inr (Or.inl rfl)),
            embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
              ⟨by omega,by omega,by omega⟩)⟩
        · exact ⟨forkTree 0 1 1, Or.inr (Or.inr (Or.inr (Or.inl rfl))),
            embeds_trans hs.2.2 ((forkTree_embeds_iff hab (by decide)).mpr
              ⟨by omega,by omega,by omega⟩)⟩

theorem FirstOpening.afterStar_exact (t : RootedTree) (he : t.vertices.length = 5)
    (hstar : ¬ Embeds starTree t) : ∃ s, AfterStar s ∧ SameShape s t := by
  obtain ⟨s,hc,h⟩ := afterStar_cover t (by omega) hstar
  have hl := (afterStar_size hc).trans he.symm
  exact ⟨s, hc, hl, embeds_reverse_of_size_eq h hl.symm, h⟩

/-- A legal extension of the first move leaves the entire old tail legal. -/
theorem FirstOpening.replace_head {s t : RootedTree} {tail : List RootedTree}
    (h : Embeds s t) (bad : (s :: tail).Pairwise fun p q => ¬ Embeds p q) :
    (t :: tail).Pairwise fun p q => ¬ Embeds p q := by
  obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp bad
  exact List.pairwise_cons.mpr ⟨fun q hq htq => hhead q hq (embeds_trans h htq), htail⟩

/-- Normalize the first two positions without changing the length or the tail.
Nonstar starts need only have their first position normalized. Star starts
also have their second position normalized to one of the six full-budget moves. -/
theorem FirstOpening.classify_two (p q : RootedTree) (tail : List RootedTree)
    (hp : p.vertices.length ≤ 4) (hq : q.vertices.length ≤ 5)
    (bad : (p :: q :: tail).Pairwise fun s t => ¬ Embeds s t) :
    (∃ p', (p' = chainTree 3 ∨ p' = forkTree 0 1 0 ∨ p' = forkTree 1 0 0) ∧
      (p' :: q :: tail).Pairwise (fun s t => ¬ Embeds s t)) ∨
    ∃ q', AfterStar q' ∧ (starTree :: q' :: tail).Pairwise (fun s t => ¬ Embeds s t) := by
  obtain ⟨p', hp', hpp'⟩ := cover p hp
  have hb := replace_head hpp' bad
  rcases hp' with h | h | h | rfl
  · exact Or.inl ⟨p', Or.inl h, hb⟩
  · exact Or.inl ⟨p', Or.inr (Or.inl h), hb⟩
  · exact Or.inl ⟨p', Or.inr (Or.inr h), hb⟩
  · obtain ⟨hs, hqt⟩ := List.pairwise_cons.mp hb
    obtain ⟨q', hq', hqq'⟩ := afterStar_cover q hq (hs q List.mem_cons_self)
    refine Or.inr ⟨q', hq', List.pairwise_cons.mpr ⟨?_, replace_head hqq' hqt⟩⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact afterStar_avoids_star hq'
    · exact hs t (List.mem_cons_of_mem _ ht)

end WeakTree3

/-! === StandardEarlyModel === -/
namespace WeakTree3.StandardEarly

inductive Move where
  | chain (h : Nat)
  | fork (t a b : Nat)
  deriving DecidableEq, Repr

open Move

def size : Move → Nat
  | chain h => h
  | fork t a b => 1+t+a+b

def Valid : Move → Prop
  | chain h => 1 ≤ h
  | fork _ a b => 1 ≤ b ∧ b ≤ a

def Embeds : Move → Move → Prop
  | chain h, chain k => h ≤ k
  | chain h, fork t a _ => h ≤ 1+t+a
  | fork t a b, fork s x y => t ≤ s ∧ a ≤ x ∧ b ≤ y
  | fork .., chain _ => False

instance (p q : Move) : Decidable (Embeds p q) := by cases p <;> cases q <;> unfold Embeds <;> infer_instance

theorem embeds_refl (p : Move) : Embeds p p := by cases p <;> simp [Embeds]

abbrev Fits := RowCharging.Fits size
abbrev Bad (xs : List Move) := xs.Pairwise (fun p q => ¬ Embeds p q)

def Positive : Move → Prop
  | chain _ => False
  | fork t _ _ => 1 ≤ t

instance (p : Move) : Decidable (Positive p) := by cases p <;> unfold Positive <;> infer_instance

def terminalCode : Move → TwoArms.Move
  | chain h => .chain h
  | fork _ a b => .fork a b

theorem fits_append (B : Nat) (xs ys : List Move) :
    Fits B (xs ++ ys) ↔ Fits B xs ∧ Fits (B+xs.length) ys := by
  induction xs generalizing B with
  | nil => simp [RowCharging.Fits]
  | cons x xs ih =>
    simp only [List.cons_append, RowCharging.Fits, List.length_cons, ih]
    rw [show B+1+xs.length = B+(xs.length+1) by omega]
    exact and_assoc.symm

theorem fits_prefix (B : Nat) (xs ys : List Move) (hf : Fits B (xs ++ ys)) : Fits B xs :=
  ((fits_append B xs ys).mp hf).1

theorem fits_suffix (B : Nat) (xs ys : List Move) (hf : Fits B (xs ++ ys)) : Fits (B+xs.length) ys :=
  ((fits_append B xs ys).mp hf).2

theorem fits_mono {B C : Nat} {xs : List Move} (h : Fits B xs) (hc : B ≤ C) : Fits C xs := by
  induction xs generalizing B C with
  | nil => trivial
  | cons x xs ih => exact ⟨Nat.le_trans h.1 hc, ih h.2 (by omega)⟩

theorem fits_nonpositive {B : Nat} {xs : List Move} (hf : Fits B xs)
    (hn : ∀ q ∈ xs, ¬ Positive q) : TwoArms.Fits B (xs.map terminalCode) := by
  induction xs generalizing B with
  | nil => trivial
  | cons p ps ih =>
    refine ⟨?_, ih hf.2 (fun q hq => hn q (List.mem_cons_of_mem _ hq))⟩
    have h := hn p List.mem_cons_self
    cases p <;> simp [Positive,terminalCode,TwoArms.size,size] at *
    · exact hf.1
    · have hp := hf.1
      simp [size] at hp
      omega

theorem terminal_valid {q : Move} (hv : Valid q) : TwoArms.Valid (terminalCode q) := by
  cases q <;> exact hv

theorem embeds_of_terminal {p q : Move} (hp : ¬ Positive p) (hq : ¬ Positive q)
    (he : TwoArms.Embeds (terminalCode p) (terminalCode q)) : Embeds p q := by
  cases p <;> cases q <;> simp [Positive,terminalCode,TwoArms.Embeds,Embeds] at * <;> omega

end WeakTree3.StandardEarly

/-! === StandardTreeModel === -/
namespace WeakTree3
open StandardEarly

/-- Realize the sorted-fork model with positive edge-length parameters. -/
def standardShape (p : Move) : RootedTree :=
  match p with
  | .chain h => chainTree (h-1)
  | .fork t a b => forkTree t (a-1) (b-1)

theorem standard_size {p : Move} (hp : Valid p) :
    (standardShape p).vertices.length = size p := by
  cases p <;> simp [standardShape, size, Valid] at * <;> omega

theorem standard_embeds {p q : Move} (hp : Valid p) (hq : Valid q) :
    StandardEarly.Embeds p q ↔ Embeds (standardShape p) (standardShape q) := by
  cases p with
  | chain i =>
    cases q with
    | chain j =>
      rw [standardShape, standardShape, chainTree_embeds_iff]
      simp [Valid, StandardEarly.Embeds] at *; omega
    | fork t a b =>
      rw [standardShape, standardShape, chainTree_embeds_forkTree_iff (by simp [Valid] at hq; omega)]
      simp [Valid, StandardEarly.Embeds] at *; omega
  | fork t a b =>
    cases q with
    | chain j =>
      exact ⟨False.elim, fun h => not_forkTree_embeds_chainTree h⟩
    | fork s x y =>
      rw [standardShape, standardShape, forkTree_embeds_iff (by simp [Valid] at hp; omega)
        (by simp [Valid] at hq; omega)]
      simp [Valid, StandardEarly.Embeds] at *; omega

theorem standard_realized (t : RootedTree) (hs : ¬ Embeds starTree t) (hc : ¬ Embeds combTree t) :
    ∃ p, Valid p ∧ SameShape (standardShape p) t := by
  rcases standard_opening_shapes t hs hc with ⟨n,hn⟩ | ⟨d,a,b,hab,hf⟩
  · exact ⟨.chain (n+1), by simp [Valid], by simpa [standardShape] using hn⟩
  · exact ⟨.fork d (a+1) (b+1), by simpa [Valid] using hab, by simpa [standardShape] using hf⟩

theorem standard_model {B : Nat} (xs : List RootedTree)
    (fit : ∀ i : Fin xs.length, (xs.get i).vertices.length ≤ B+i.val)
    (bad : xs.Pairwise fun p q => ¬ Embeds p q)
    (avoids : ∀ x ∈ xs, ¬ Embeds starTree x ∧ ¬ Embeds combTree x) :
    ∃ ys : List Move, ys.length = xs.length ∧ Fits B ys ∧ Bad ys ∧ ∀ q ∈ ys, Valid q := by
  classical
  induction xs generalizing B with
  | nil => exact ⟨[],rfl,trivial, by simp, by simp⟩
  | cons x xs ih =>
    -- Keep a correspondence to originals, so that all cross-pair constraints transfer.
    let ts := (x::xs).attach
    have shape (s : {z // z ∈ x::xs}) := standard_realized s.val
      (avoids s.val s.property).1 (avoids s.val s.property).2
    let model (s : {z // z ∈ x::xs}) := Classical.choose (shape s)
    have hm (s : {z // z ∈ x::xs}) := Classical.choose_spec (shape s)
    refine ⟨ts.map model, by simp [ts], ?_, ?_, ?_⟩
    · have step : ∀ (zs : List {z // z ∈ x::xs}) (C : Nat),
          (∀ i : Fin zs.length, (zs.get i).val.vertices.length ≤ C+i.val) → Fits C (zs.map model) := by
        intro zs; induction zs with
        | nil => intro C h; trivial
        | cons z rest hi =>
          intro C h
          refine ⟨?_, hi (C+1) ?_⟩
          · have hz := h ⟨0,by simp⟩
            change z.val.vertices.length ≤ C+0 at hz
            rw [← standard_size (hm z).1, (hm z).2.1]
            omega
          · intro i
            have hz := h ⟨i.val+1,by simpa only [List.length_cons] using Nat.succ_lt_succ i.isLt⟩
            change (rest.get i).val.vertices.length ≤ C+(i.val+1) at hz
            omega
      apply step ts B
      intro i
      have hi : i.val < (x::xs).length := by simpa only [ts,List.length_attach] using i.isLt
      simpa only [ts,List.get_eq_getElem,List.getElem_attach] using fit ⟨i.val,hi⟩
    · have hmap : (ts.map Subtype.val).Pairwise (fun p q => ¬ Embeds p q) := by simpa [ts] using bad
      change (ts.map model).Pairwise _
      exact List.pairwise_map.mpr ((List.pairwise_map.mp hmap).imp (fun {p q} hn he =>
        hn ((sameShape_embeds_iff (hm p).2 (hm q).2).mp ((standard_embeds (hm p).1 (hm q).1).mp he))))
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact (hm p).1

end WeakTree3

/-! === StandardSplit === -/
namespace WeakTree3.StandardEarly

/-- Split at the first nonpositive move, if any. -/
theorem split_positive (xs : List Move) : (∀ p ∈ xs, Positive p) ∨
    ∃ pre x tail, xs = pre ++ x :: tail ∧ (∀ p ∈ pre, Positive p) ∧ ¬ Positive x := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons x xs ih =>
    by_cases hp : Positive x
    · rcases ih with h | ⟨pre,q,tail,eq,ha,hq⟩
      · exact Or.inl (by simpa using And.intro hp h)
      · exact Or.inr ⟨x::pre,q,tail,by simp only [List.cons_append, ← eq],
          by simpa using And.intro hp ha,hq⟩
    · exact Or.inr ⟨[],x,xs,rfl,by simp,hp⟩

/-- Once standard model cases are established, this transports their upper
bound to arbitrary bad address-tree sequences following the two canonical moves. -/
theorem transfer_standard_upper
    (upper : ∀ ys : List Move, Fits 6 ys → Bad ys → (∀ q ∈ ys, Valid q) →
      6 + ys.length ≤ 844424930131964)
    (xs : List RootedTree)
    (fit : ∀ i : Fin xs.length, (xs.get i).vertices.length ≤ 6+i.val)
    (bad : (starTree :: combTree :: xs).Pairwise fun p q => ¬ WeakTree3.Embeds p q) :
    2+xs.length ≤ 3*2^48-8 := by
  have starFresh := (List.pairwise_cons.mp bad).1
  have combBad := (List.pairwise_cons.mp bad).2
  have combFresh := (List.pairwise_cons.mp combBad).1
  obtain ⟨ys, hlen, hf, hb, hv⟩ := standard_model xs fit (List.pairwise_cons.mp combBad).2
    (fun p hp => ⟨starFresh p (List.mem_cons_of_mem _ hp), combFresh p hp⟩)
  have hu := upper ys hf hb hv
  rw [hlen] at hu
  change 2+xs.length ≤ 844424930131960
  omega

end WeakTree3.StandardEarly

/-! === StandardEarly === -/
namespace WeakTree3.StandardEarly
open Move

inductive Row where
  | chains
  | long (t b : Nat)
  | stem (a b : Nat)
  | short (t a : Nat)
  deriving DecidableEq, Repr

def On : Row → Move → Prop
  | .chains, .chain _ => True
  | .long t b, .fork s _ y => t=s ∧ b=y
  | .stem a b, .fork _ x y => a=x ∧ b=y
  | .short t a, .fork s x _ => t=s ∧ a=x
  | _, _ => False

instance (r : Row) (p : Move) : Decidable (On r p) := by
  cases r <;> cases p <;> unfold On <;> infer_instance

def rowRank : Row → Move → Nat
  | .chains, .chain h => h-1
  | .long _ _, .fork _ a _ => a
  | .stem _ _, .fork t _ _ => t
  | .short _ _, .fork _ _ b => b
  | _, _ => 0

def assign (rows : List Row) (p : Move) : Option Row := rows.find? fun r => decide (On r p)

def rank (rows : List Row) (p : Move) : Nat :=
  match assign rows p with
  | some r => rowRank r p
  | none => 0

theorem priv_StandardEarly_assign_mem {rs : List Row} {p : Move} {r : Row} (h : assign rs p = some r) :
    r ∈ rs := List.mem_of_find?_eq_some h

theorem priv_StandardEarly_assign_on {rs : List Row} {p : Move} {r : Row} (h : assign rs p = some r) :
    On r p := by
  have he := List.find?_some (p := fun r => decide (On r p)) h
  exact of_decide_eq_true he

theorem priv_StandardEarly_assign_none {rs : List Row} {p : Move} (h : assign rs p = none) :
    ∀ r ∈ rs, ¬ On r p := by
  intro r hr
  have hn := List.find?_eq_none.mp h r hr
  simpa using hn

theorem priv_StandardEarly_assign_embeds {rs : List Row} {p q : Move} {r : Row}
    (hpv : Valid p) (hqv : Valid q)
    (hp : assign rs p = some r) (hq : assign rs q = some r)
    (hle : rank rs p ≤ rank rs q) : Embeds p q := by
  have hpo := priv_StandardEarly_assign_on hp
  have hqo := priv_StandardEarly_assign_on hq
  simp only [rank, hp, hq] at hle
  cases r <;> cases p <;> cases q <;>
    simp [On, Embeds, Valid, rowRank] at * <;> omega

theorem priv_StandardEarly_assign_rank {rs : List Row} {p : Move} {r : Row} (hp : Valid p)
    (ha : assign rs p = some r) : rank rs p < size p := by
  have ho := priv_StandardEarly_assign_on ha
  simp only [rank,ha]
  cases r <;> cases p <;> simp [On, rowRank, size, Valid] at * <;> omega

/-- Charge a list of coordinate rows and a finite list of leftover points. -/
theorem cover_upper (rs : List Row) (points xs : List Move) (B : Nat)
    (hf : Fits B xs) (hb : Bad xs) (hv : ∀ p ∈ xs, Valid p)
    (hc : ∀ p ∈ xs, (∃ r ∈ rs, On r p) ∨ p ∈ points) :
    B+xs.length ≤ (B+points.length)*2^rs.length := by
  have hd : xs.Nodup := hb.imp (by
    intro p q hne he
    subst q
    exact hne (embeds_refl p))
  have he := RowCharging.exceptions_le_cover (assign rs) xs points
    (List.Pairwise.filter _ hd) (fun p hp hn =>
      (hc p hp).elim (fun ⟨r,hr,ho⟩ => False.elim (priv_StandardEarly_assign_none hn r hr ho)) id)
  apply RowCharging.final_budget_le size (rank rs) (assign rs) rs xs B points.length hf _ _ _ he
  · clear hf hc hd he B points
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons p ps ih =>
      obtain ⟨hhead,ht⟩ := List.pairwise_cons.mp hb
      exact List.pairwise_cons.mpr ⟨fun q hq r hp hr =>
        Nat.lt_of_not_ge (fun hl => hhead q hq (priv_StandardEarly_assign_embeds (hv p List.mem_cons_self)
          (hv q (List.mem_cons_of_mem _ hq)) hp hr hl)),
        ih ht (fun q hq => hv q (List.mem_cons_of_mem _ hq))⟩
  · intro p hp r hr
    exact priv_StandardEarly_assign_mem hr
  · intro p hp r hr
    exact priv_StandardEarly_assign_rank (hv p hp) hr

/-- A rectangular finite cover; its dimensions bound the point count even
if some of its coordinates do not represent valid forks. -/
def box (ts : List Nat) (A B : Nat) : List Move := ts.flatMap fun t =>
  (List.range A).flatMap fun a => (List.range B).map fun b => .fork t a b

theorem mem_box {ts : List Nat} {A B t a b : Nat} (ht : t ∈ ts) (ha : a<A) (hb : b<B) :
    .fork t a b ∈ box ts A B := by
  simp only [box,List.mem_flatMap,List.mem_map,List.mem_range,fork.injEq]
  exact ⟨t,ht,a,ha,b,hb,rfl,rfl,rfl⟩

theorem box_length (ts : List Nat) (A B : Nat) : (box ts A B).length = ts.length*A*B := by
  have hl (xs : List Nat) (t : Nat) :
      (xs.flatMap (fun a => (List.range B).map fun b => fork t a b)).length = xs.length*B := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]
  induction ts with
  | nil => simp [box]
  | cons t ts ih =>
    simp only [box,List.flatMap_cons,List.length_append,List.length_cons,hl,List.length_range]
    change A*B+(box ts A B).length = _
    rw [ih]; simp [Nat.add_mul, Nat.add_comm]

def chainPoints (N : Nat) : List Move := (List.range N).map (.chain ·)

/-- Once a chain of budget at most 95 is played, the whole suffix is
contained in a small explicitly enumerated box, regardless of opening. -/
theorem chain_switch_upper (C h : Nat) (xs : List Move) (hc : C ≤ 95)
    (hf : Fits C (.chain h :: xs)) (hb : Bad (.chain h :: xs))
    (hv : ∀ q ∈ xs, Valid q) :
    C + (.chain h :: xs).length ≤ 844424930131964 := by
  have hfit : h ≤ C := hf.1
  obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hb
  have cover : ∀ q ∈ xs, q ∈ chainPoints 95 ++ box (List.range 95) 95 95 := by
    intro q hq
    have hne := hfirst q hq
    cases q with
    | chain k =>
      apply List.mem_append_left
      exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by simp [Embeds] at hne; omega), rfl⟩
    | fork s a b =>
      have hqv := hv (.fork s a b) hq
      simp [Embeds, Valid] at hne hqv
      exact List.mem_append_right _ (mem_box (List.mem_range.mpr (by omega)) (by omega) (by omega))
  have h := cover_upper [] (chainPoints 95 ++ box (List.range 95) 95 95) xs (C+1)
    hf.2 htail hv (fun q hq => Or.inr (cover q hq))
  simp [chainPoints,box_length] at h
  simp only [List.length_cons]
  omega

end WeakTree3.StandardEarly

/-! === StandardEarlySwitch === -/
namespace WeakTree3.StandardEarly
open Move

def longRows (t n : Nat) : List Row := (List.range n).map fun i => .long t (i+1)
def stemRows (b n : Nat) : List Row := (List.range n).map fun i => .stem (i+1) b
def upperRows (b n : Nat) : List Row := (List.range n).map fun i => .long (i+1) b

theorem mem_longRows {t n b : Nat} (h₁ : 1 ≤ b) (h₂ : b ≤ n) : .long t b ∈ longRows t n := by
  exact List.mem_map.mpr ⟨b-1,List.mem_range.mpr (by omega),by congr 1 <;> omega⟩

theorem mem_stemRows {a b n : Nat} (h₁ : 1 ≤ a) (h₂ : a ≤ n) : .stem a b ∈ stemRows b n := by
  exact List.mem_map.mpr ⟨a-1,List.mem_range.mpr (by omega),by congr 1 <;> omega⟩

theorem mem_upperRows {t b n : Nat} (h₁ : 1 ≤ t) (h₂ : t ≤ n) : .long t b ∈ upperRows b n := by
  exact List.mem_map.mpr ⟨t-1,List.mem_range.mpr (by omega),by congr 1 <;> omega⟩

def Covered (rs : List Row) (ps : List Move) (q : Move) : Prop :=
  (∃ r ∈ rs, On r q) ∨ q ∈ ps

theorem covered_mono {rs rs' : List Row} {ps ps' : List Move} {q : Move}
    (hr : ∀ r ∈ rs, r ∈ rs') (hp : ∀ p ∈ ps, p ∈ ps') (h : Covered rs ps q) : Covered rs' ps' q :=
  h.elim (fun ⟨r,hm,ho⟩ => Or.inl ⟨r,hr r hm,ho⟩) (fun hm => Or.inr (hp _ hm))

theorem covered_append_left {rs rs' : List Row} {ps ps' : List Move} {q : Move}
    (h : Covered rs ps q) : Covered (rs++rs') (ps++ps') q :=
  covered_mono (fun _ hr => List.mem_append_left _ hr) (fun _ hp => List.mem_append_left _ hp) h

theorem covered_append_right {rs rs' : List Row} {ps ps' : List Move} {q : Move}
    (h : Covered rs' ps' q) : Covered (rs++rs') (ps++ps') q :=
  covered_mono (fun _ hr => List.mem_append_right _ hr) (fun _ hp => List.mem_append_right _ hp) h

theorem zero_cover {A k a b : Nat} (hA : A ≤ 47) (hb : Valid (.fork 0 a b))
    (hn : ¬ Embeds (.fork 0 A k) (.fork 0 a b)) :
    Covered (longRows 0 (k-1)) (box [0] 48 48) (.fork 0 a b) := by
  simp [Embeds,Valid] at hn hb
  by_cases hk : b < k
  · exact Or.inl ⟨.long 0 b,mem_longRows (by omega) (by omega),by simp [On]⟩
  · exact Or.inr (mem_box (by simp) (by omega) (by omega))

theorem early_from_cover (xs : List Move) (A k C : Nat) (rs : List Row) (points : List Move)
    (hC : C ≤ 49) (hf : Fits C (.fork 0 A k :: xs)) (hb : Bad (.fork 0 A k :: xs))
    (hv : ∀ q ∈ .fork 0 A k :: xs, Valid q)
    (hr : rs.length ≤ 8) (hp : points.length ≤ 200)
    (cover : ∀ q ∈ xs, Positive q → Covered rs points q) :
    C + (.fork 0 A k :: xs).length ≤ 844424930131964 := by
  have hsz := hf.1
  have hv₀ := hv (.fork 0 A k) List.mem_cons_self
  simp [size,Valid] at hsz hv₀
  obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hb
  let rows := rs ++ (.chains :: longRows 0 (k-1))
  let pts := points ++ box [0] 48 48
  have hcov : ∀ q ∈ xs, Covered rows pts q := by
    intro q hq
    by_cases hpos : Positive q
    · exact covered_append_left (cover q hq hpos)
    · cases q with
      | chain h =>
        exact covered_append_right (Or.inl ⟨.chains,by simp,by simp [On]⟩)
      | fork t a b =>
        have ht : t = 0 := by simpa [Positive] using hpos
        subst t
        exact covered_append_right (covered_mono (fun _ hm => List.mem_cons_of_mem _ hm)
          (fun _ hm => hm) (zero_cover (by omega) (hv _ (List.mem_cons_of_mem _ hq)) (hfirst _ hq)))
  have hbound := cover_upper rows pts xs (C+1) hf.2 htail
    (fun q hq => hv q (List.mem_cons_of_mem _ hq)) hcov
  have hrows : rows.length ≤ 32 := by simp [rows,longRows]; omega
  have hpoints : pts.length ≤ 2504 := by simp [pts,box_length]; omega
  have hfinal := Nat.le_trans hbound (Nat.mul_le_mul (by omega : C+1+pts.length ≤ 2554)
    (Nat.pow_le_pow_right (by decide) hrows))
  simp only [List.length_cons]
  exact Nat.le_trans (by omega : C+(xs.length+1) ≤ 2554*2^32) (by decide)

/-- A small pivot with a long-arm cap of 10 and a short-arm cap of 5
cuts each fixed stem into four rows and at most 100 points. -/
theorem small_pivot_cover (s A b t x y : Nat) (hs : s ≤ t)
    (hA : A ≤ 10) (hb : b ≤ 5) (hy : Valid (.fork t x y))
    (hn : ¬ Embeds (.fork s A b) (.fork t x y)) :
    Covered (longRows t 4) (box [t] 10 10) (.fork t x y) := by
  simp [Valid,Embeds] at hy hn
  by_cases hh : y < b
  · exact Or.inl ⟨.long t y,mem_longRows (by omega) (by omega),by simp [On]⟩
  · exact Or.inr (mem_box (by simp) (by omega) (by omega))

def DoublePivot (xs : List Move) : Prop :=
  ∃ s L S, s ≤ 1 ∧ L ≤ 10 ∧ S ≤ 5 ∧
    ∀ q ∈ xs, ¬ Embeds (.fork s L S) q

/-- Cases with a nontrivial positive opening except the single exceptional
plane `(1,2,2)`, which is handled by a second positive move. -/
theorem first_positive_cover (t a b : Nat) (xs : List Move)
    (hv : Valid (.fork t a b)) (hp : Positive (.fork t a b)) (hf : size (.fork t a b) ≤ 6)
    (hcase : (t,a,b) ≠ (1,2,2))
    (hfirst : ∀ q ∈ xs, ¬ Embeds (.fork t a b) q)
    (hgood : ∀ q ∈ xs, Valid q) (hsmall : DoublePivot xs) :
    ∃ rs ps, rs.length ≤ 8 ∧ ps.length ≤ 200 ∧
      ∀ q ∈ xs, Positive q → Covered rs ps q := by
  obtain ⟨s,L,S,hs,hL,hS,hpivot⟩ := hsmall
  simp [Valid,Positive,size] at hv hp hf
  by_cases ht : t=1
  · refine ⟨stemRows 1 2 ++ [.stem 2 2],[],by simp [stemRows],by simp,?_⟩
    intro q hq hpos
    have hbad := hfirst q hq
    have hvalid := hgood q hq
    cases q with
    | chain h => exact False.elim hpos
    | fork u x y =>
      simp [Embeds,Positive,Valid] at hbad hpos hvalid
      have hb : b=1 := by
        by_cases hh : b=1
        · exact hh
        · exact False.elim (hcase (by congr <;> omega))
      by_cases hy : y=1
      · exact Or.inl ⟨.stem x 1,List.mem_append_left _ (mem_stemRows (by omega) (by omega)),by simp [On,hy]⟩
      · exact Or.inl ⟨.stem 2 2,by simp,by simp [On]; omega⟩
  · by_cases ht' : t=2
    · refine ⟨longRows 1 4 ++ [.stem 1 1],box [1] 10 10,by simp [longRows],
        by simp [box_length],?_⟩
      intro q hq hpos
      have hh := hfirst q hq
      have hqv := hgood q hq
      cases q with
      | chain h => exact False.elim hpos
      | fork u x y =>
        simp [Embeds,Positive,Valid] at hh hpos hqv
        by_cases hu : u=1
        · subst u
          exact covered_mono (fun _ hm => List.mem_append_left _ hm) (fun _ hm => hm)
            (small_pivot_cover s L S 1 x y hs hL hS hqv (hpivot _ hq))
        · exact Or.inl ⟨.stem 1 1,by simp,by simp [On]; omega⟩
    · refine ⟨longRows 1 4 ++ longRows 2 4,box [1] 10 10 ++ box [2] 10 10,
        by simp [longRows],by simp [box_length],?_⟩
      intro q hq hpos
      have hh := hfirst q hq
      have hqv := hgood q hq
      cases q with
      | chain h => exact False.elim hpos
      | fork u x y =>
        simp [Embeds,Positive,Valid] at hh hpos hqv
        by_cases hu : u=1
        · subst u
          exact covered_append_left (small_pivot_cover s L S 1 x y hs hL hS hqv (hpivot _ hq))
        · have he : u=2 := by omega
          subst u
          exact covered_append_right (small_pivot_cover s L S 2 x y (by omega) hL hS hqv (hpivot _ hq))

/-- A cut through the positive `b=1` plane selects stem or long-arm rows. -/
theorem plane_cover (s L u x : Nat) (hs : 1 ≤ s) (hu : 1 ≤ u) (hx : 1 ≤ x)
    (hn : ¬ Embeds (.fork s L 1) (.fork u x 1)) :
    Covered (upperRows 1 (s-1) ++ stemRows 1 (L-1)) [] (.fork u x 1) := by
  simp [Embeds] at hn
  by_cases h : u < s
  · exact Or.inl ⟨.long u 1,List.mem_append_left _ (mem_upperRows hu (by omega)),by simp [On]⟩
  · exact Or.inl ⟨.stem x 1,List.mem_append_right _ (mem_stemRows hx (by omega)),by simp [On]⟩

theorem cover_two_positive (q : Move) (xs : List Move) (v : Valid q) (hq : Positive q)
    (hf : size q ≤ 7) (hqfirst : ¬ Embeds (.fork 1 2 2) q) (h1 : ∀ p ∈ xs, ¬ Embeds (.fork 1 2 2) p)
    (h2 : ∀ p ∈ xs, ¬ Embeds q p) (hv : ∀ p ∈ xs, Valid p) :
    ∃ rs ps, rs.length ≤ 8 ∧ ps.length ≤ 200 ∧
      ∀ p ∈ xs, Positive p → Covered rs ps p := by
  cases q with
  | chain h => exact False.elim hq
  | fork s L S =>
    simp [size,Valid,Positive,Embeds] at v hq hf hqfirst
    have hS : S=1 := by omega
    refine ⟨upperRows 1 (s-1) ++ stemRows 1 (L-1),[],?_,by simp,?_⟩
    · simp [upperRows,stemRows]; omega
    · intro p hp hpos
      have hpv := hv p hp
      have h₁ := h1 p hp
      have h₂ := h2 p hp
      cases p with
      | chain h => exact False.elim hpos
      | fork u x y =>
        simp [Positive,Valid,Embeds] at hpos hpv h₁
        have hy : y=1 := by omega
        subst y
        refine plane_cover s L u x hq hpos (by omega) ?_
        simp [Embeds] at h₂ ⊢
        omega

/-- Switches at budgets 8–49, and at 7 unless the first move is the exceptional
fork `(1,2,2)`. `hsmall` is provided by the long-stem exhaustion certificate. -/
theorem early_after_positive (pre xs : List Move) (A k : Nat)
    (hpre : pre ≠ [])
    (hnot : pre ≠ [.fork 1 2 2])
    (hC : 6+pre.length ≤ 49)
    (hf : Fits 6 (pre ++ .fork 0 A k :: xs))
    (hb : Bad (pre ++ .fork 0 A k :: xs))
    (hv : ∀ q ∈ pre ++ .fork 0 A k :: xs, Valid q)
    (hp : ∀ q ∈ pre, Positive q)
    (hsmall : DoublePivot xs) :
    6 + (pre ++ .fork 0 A k :: xs).length ≤ 844424930131964 := by
  let C := 6+pre.length
  have hs : Fits C (.fork 0 A k :: xs) := fits_suffix 6 pre _ hf
  have hsb : Bad (.fork 0 A k :: xs) := (List.pairwise_append.mp hb).2.1
  have hsv : ∀ q ∈ .fork 0 A k :: xs, Valid q := fun q hq => hv q (List.mem_append_right _ hq)
  have hcov : ∃ rs ps, rs.length ≤ 8 ∧ ps.length ≤ 200 ∧
      ∀ q ∈ xs, Positive q → Covered rs ps q := by
    cases pre with
    | nil => exact False.elim (hpre rfl)
    | cons p ps =>
      have hpf := hf.1
      have hpv := hv p (by simp)
      have hpp := hp p (by simp)
      have hn := (List.pairwise_cons.mp hb).1
      have hxs : ∀ q ∈ xs, ¬ Embeds p q := fun q hq => hn q (List.mem_append_right _ (by simp [hq]))
      have hxsv : ∀ q ∈ xs, Valid q := fun q hq => hv q (by simp [hq])
      cases p with
      | chain h => exact False.elim hpp
      | fork t a b =>
        by_cases hcase : (t,a,b) = (1,2,2)
        · simp only [Prod.mk.injEq] at hcase
          obtain ⟨rfl,rfl,rfl⟩ := hcase
          cases ps with
          | nil => exact False.elim (hnot rfl)
          | cons q qs =>
            have hh := hf.2.1
            have hqv := hv q (by simp)
            have hqp := hp q (by simp)
            have hqnb := (List.pairwise_cons.mp (List.pairwise_cons.mp hb).2).1
            exact cover_two_positive q xs hqv hqp hh (hn q (by simp)) hxs
              (fun p hq => hqnb p (List.mem_append_right _ (by simp [hq]))) hxsv
        · exact first_positive_cover t a b xs hpv hpp hpf hcase hxs hxsv hsmall
  obtain ⟨rs,ps,hr,hps,hcover⟩ := hcov
  have hh := early_from_cover xs A k C rs ps hC hs hsb hsv hr hps hcover
  simpa [C,List.length_append, Nat.add_assoc] using hh

theorem early_zero6_short1 (A : Nat) (xs : List Move)
    (hf : Fits 6 (.fork 0 A 1 :: xs)) (hb : Bad (.fork 0 A 1 :: xs))
    (hv : ∀ q ∈ xs, Valid q) : 6 + (.fork 0 A 1 :: xs).length ≤ 844424930131964 := by
  have hfit := hf.1
  simp [size] at hfit
  let rs := .chains :: ((List.range 3).flatMap fun a => (List.range 3).map fun b => Row.stem (a+1) (b+1))
  obtain ⟨hn,ht⟩ := List.pairwise_cons.mp hb
  have h := cover_upper rs [] xs 7 hf.2 ht hv (by
    intro q hq
    have hnv := hv q hq
    have hneq := hn q hq
    cases q with
    | chain h => exact Or.inl ⟨.chains,by simp [rs],by simp [On]⟩
    | fork t a b =>
      simp [Valid,Embeds] at hnv hneq
      refine Or.inl ⟨.stem a b,?_,by simp [On]⟩
      simp only [rs,List.mem_cons,List.mem_flatMap,List.mem_map,List.mem_range,Row.stem.injEq]
      exact Or.inr ⟨a-1,by omega,b-1,by omega,by omega,by omega⟩)
  have hs : rs.length = 10 := rfl
  rw [hs] at h
  simp only [List.length_nil, Nat.add_zero] at h
  simp [List.length_cons]; omega

/-- Take the longest initial segment satisfying `P`, or exhibit its next move. -/
theorem split_at_first {α : Type} (P : α → Prop) [DecidablePred P] (xs : List α) :
    (∀ q ∈ xs, P q) ∨ ∃ pre p rest, xs = pre ++ p :: rest ∧
      (∀ q ∈ pre, P q) ∧ ¬ P p := by
  induction xs with
  | nil => exact Or.inl (by simp)
  | cons p ps ih =>
    by_cases hp : P p
    · rcases ih with hs | ⟨pre,q,rest,rfl,hpre,hn⟩
      · exact Or.inl (by simpa [hp] using hs)
      · exact Or.inr ⟨p::pre,q,rest,rfl, by simpa [hp] using hpre,hn⟩
    · exact Or.inr ⟨[],p,ps,rfl,by simp,hp⟩

theorem plane0_cover (s L u x : Nat) (hx : 1 ≤ x)
    (hn : ¬ Embeds (.fork s L 1) (.fork u x 1)) :
    Covered ((List.range s).map (fun i => Row.long i 1) ++ stemRows 1 (L-1)) [] (.fork u x 1) := by
  simp [Embeds] at hn
  by_cases h : u < s
  · exact Or.inl ⟨.long u 1,List.mem_append_left _ (List.mem_map.mpr ⟨u,List.mem_range.mpr h,rfl⟩),by simp [On]⟩
  · exact Or.inl ⟨.stem x 1,List.mem_append_right _ (mem_stemRows hx (by omega)),by simp [On]⟩

def High : Move → Prop
  | chain _ => False
  | fork _ _ b => 2 ≤ b
instance (p : Move) : Decidable (High p) := by cases p <;> unfold High <;> infer_instance

theorem high_prefix_length (A : Nat) (pre : List Move) (hf : Fits 7 pre) (hb : Bad pre)
    (hp : ∀ q ∈ pre, High q) (hv : ∀ q ∈ pre, Valid q)
    (hn : ∀ q ∈ pre, ¬ Embeds (.fork 0 A 2) q) (hA : A ≤ 3) : pre.length ≤ 3 := by
  have hpoint : ∀ q ∈ pre, ∃ t, q = .fork t 2 2 := by
    intro q hq
    have hq' := hp q hq
    have hv' := hv q hq
    have hn' := hn q hq
    cases q with
    | chain h => exact False.elim hq'
    | fork t a b =>
      simp [High,Valid,Embeds] at hq' hv' hn'
      exact ⟨t,by congr <;> omega⟩
  cases pre with
  | nil => simp
  | cons q qs =>
    obtain ⟨t,rfl⟩ := hpoint q List.mem_cons_self
    have htf := hf.1
    simp [size] at htf
    obtain ⟨hfirst,ht⟩ := List.pairwise_cons.mp hb
    have h' := cover_upper [] ((List.range 2).map fun i => fork i 2 2) qs 8 hf.2 ht
      (fun p hp => hv p (by simp [hp])) (by
        intro p pp
        obtain ⟨u,rfl⟩ := hpoint p (by simp [pp])
        have hne := hfirst (fork u 2 2) pp
        simp [Embeds] at hne
        exact Or.inr (List.mem_map.mpr ⟨u,List.mem_range.mpr (by omega),rfl⟩))
    simp at h'; simp; omega

theorem early_zero6_short2 (A : Nat) (xs : List Move)
    (hf : Fits 6 (.fork 0 A 2 :: xs)) (hb : Bad (.fork 0 A 2 :: xs))
    (hv : ∀ q ∈ .fork 0 A 2 :: xs, Valid q) :
    6 + (.fork 0 A 2 :: xs).length ≤ 844424930131964 := by
  have hsize := hf.1
  simp [size] at hsize
  obtain ⟨h₀,hbxs⟩ := List.pairwise_cons.mp hb
  rcases split_at_first High xs with hall | ⟨pre,p,rest,rfl,hpre,hnp⟩
  · have hh := high_prefix_length A xs hf.2 hbxs hall (fun q hq => hv q (by simp [hq])) h₀ (by omega)
    simp; omega
  · have hpart := high_prefix_length A pre (fits_prefix 7 pre _ hf.2)
      (List.pairwise_append.mp hbxs).1 hpre (fun q hq => hv q (by simp [hq]))
      (fun q hq => h₀ q (List.mem_append_left _ hq)) (by omega)
    let M := 7+pre.length
    have hM : M ≤ 10 := by dsimp [M]; omega
    have hfit := fits_suffix 7 pre _ hf.2
    have hb' := (List.pairwise_append.mp hbxs).2.1
    have hv' : ∀ q ∈ rest, Valid q := fun q hq => hv q (by simp [hq])
    have hfinal : M+(p::rest).length ≤ 844424930131964 := by
      cases p with
      | chain h => exact chain_switch_upper M h rest (by omega) hfit hb' hv'
      | fork s L S =>
        have hpv := hv (.fork s L S) (by simp)
        simp [High,Valid] at hnp hpv
        have hS : S=1 := by omega
        subst S
        have hpf := hfit.1
        change 1+s+L+1 ≤ M at hpf
        obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hb'
        let rs := ((List.range s).map (fun i => Row.long i 1) ++ stemRows 1 (L-1)) ++ [.chains,.stem 2 2]
        have cover : ∀ q ∈ rest, Covered rs [] q := by
          intro q hq
          have hpv := hv' q hq
          have hn := hhead q hq
          have hz := h₀ q (by simp [hq])
          cases q with
          | chain h => exact Or.inl ⟨.chains,by simp [rs],by simp [On]⟩
          | fork t a b =>
            simp [Valid,Embeds] at hpv hz
            by_cases h : b=1
            · subst b
              exact covered_mono (fun _ hm => List.mem_append_left _ hm) (fun _ hm => hm)
                (plane0_cover s L t a (by omega) hn)
            · exact Or.inl ⟨.stem 2 2,by simp [rs],by simp [On]; omega⟩
        have hh := cover_upper rs [] rest (M+1) hfit.2 htail hv' cover
        have hrows : rs.length ≤ 9 := by simp [rs,stemRows]; omega
        have hbnd : (M+1+([] : List Move).length)*2^rs.length ≤ 11*2^9 :=
          Nat.mul_le_mul (by simp; omega) (Nat.pow_le_pow_right (by decide) hrows)
        have hnum := Nat.le_trans hh hbnd
        simp only [List.length_cons]
        omega
    simpa [M,List.length_append,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hfinal

def IsZero : Move → Prop
  | .chain _ => False
  | .fork t _ _ => t=0
instance (p : Move) : Decidable (IsZero p) := by cases p <;> unfold IsZero <;> infer_instance

/-- After a budget-7 zero fork with short arm at least two, the upper triangle
of surviving zero forks is at most three explicit points. -/
def sevenPoints (k : Nat) : List Move :=
  if k=2 then [.fork 0 2 2,.fork 0 3 2,.fork 0 3 3] else []

theorem seven_zero_cover (A k t a b : Nat) (hf : 1+A+k ≤ 7) (hk : 2 ≤ k)
    (hv : Valid (.fork t a b)) (hz : IsZero (.fork t a b))
    (hn : ¬ Embeds (.fork 0 A k) (.fork t a b)) :
    Covered (longRows 0 (k-1)) (sevenPoints k) (.fork t a b) := by
  change t=0 at hz
  subst t
  simp [Valid,Embeds] at hv hn
  by_cases hb : b<k
  · exact Or.inl ⟨.long 0 b,mem_longRows (by omega) (by omega),by simp [On]⟩
  · have hkk : k=2 := by omega
    subst k
    right
    simp [sevenPoints]
    omega

theorem seven_prefix_bound (A k : Nat) (pre : List Move)
    (hfits : 1+A+k ≤ 7) (hkv : k≤A) (hk : 2≤k)
    (hf : Fits 8 pre) (hb : Bad pre) (hv : ∀ q ∈ pre, Valid q)
    (hz : ∀ q ∈ pre, IsZero q) (hn : ∀ q ∈ pre, ¬ Embeds (.fork 0 A k) q) :
    8+pre.length ≤ 32 := by
  have hh := cover_upper (longRows 0 (k-1)) (sevenPoints k) pre 8 hf hb hv (by
    intro q hq
    have hz' := hz q hq
    cases q with
    | chain h => exact False.elim hz'
    | fork t a b => exact seven_zero_cover A k t a b hfits hk (hv _ hq) hz' (hn _ hq))
  have hk' : k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl <;> simp [longRows,sevenPoints] at hh <;> omega

theorem early_seven_exceptional (A k : Nat) (xs : List Move)
    (hf : Fits 6 (.fork 1 2 2 :: .fork 0 A k :: xs))
    (hb : Bad (.fork 1 2 2 :: .fork 0 A k :: xs))
    (hv : ∀ q ∈ .fork 1 2 2 :: .fork 0 A k :: xs, Valid q) :
    6 + (.fork 1 2 2 :: .fork 0 A k :: xs).length ≤ 844424930131964 := by
  obtain ⟨h₁,hbt⟩ := List.pairwise_cons.mp hb
  obtain ⟨h₀,hbxs⟩ := List.pairwise_cons.mp hbt
  have hfit := hf.2.1
  have hv₀ := hv (.fork 0 A k) (by simp)
  simp [size,Valid] at hfit hv₀
  by_cases hk : k=1
  · subst k
    change 6 + ((.fork 0 A 1 :: xs : List Move).length + 1) ≤ _
    rw [show 6 + ((.fork 0 A 1 :: xs : List Move).length+1) = 7 + (.fork 0 A 1 :: xs : List Move).length by omega]
    apply early_from_cover xs A 1 7 (stemRows 1 4) [] (by decide) hf.2 hbt
      (fun q hq => hv q (List.mem_cons_of_mem _ hq)) (by decide) (by decide)
    intro q hq hpos
    have v := hv q (by simp [hq])
    have n₁ := h₁ q (List.mem_cons_of_mem _ hq)
    have n₀ := h₀ q hq
    cases q with
    | chain h => exact False.elim hpos
    | fork t a b =>
      simp [Valid,Positive,Embeds] at v hpos n₁ n₀
      exact Or.inl ⟨.stem a 1,mem_stemRows (by omega) (by omega),by simp [On]; omega⟩
  · have hk' : 2≤k := by omega
    have hk3 : k≤3 := by omega
    rcases split_at_first IsZero xs with hall | ⟨pre,p,rest,rfl,hpre,hnp⟩
    · have hh := seven_prefix_bound A k xs hfit hv₀.2 hk' hf.2.2 hbxs
        (fun q hq => hv q (by simp [hq])) hall h₀
      simp; omega
    · have hpart := seven_prefix_bound A k pre hfit hv₀.2 hk' (fits_prefix 8 pre _ hf.2.2)
        (List.pairwise_append.mp hbxs).1 (fun q hq => hv q (by simp [hq])) hpre
        (fun q hq => h₀ q (List.mem_append_left _ hq))
      let M := 8+pre.length
      have hM : M ≤ 32 := hpart
      have hmfit := fits_suffix 8 pre _ hf.2.2
      have hmb := (List.pairwise_append.mp hbxs).2.1
      have hmv : ∀ q ∈ rest, Valid q := fun q hq => hv q (by simp [hq])
      have hfinal : M+(p::rest).length ≤ 844424930131964 := by
        cases p with
        | chain h => exact chain_switch_upper M h rest (by omega) hmfit hmb hmv
        | fork s L S =>
          have hpv := hv (.fork s L S) (by simp)
          have hn := h₁ (.fork s L S) (by simp)
          simp [Valid,Embeds,IsZero] at hpv hn hnp
          have hs : 1≤s := by omega
          have hS : S=1 := by omega
          subst S
          have hsf := hmfit.1
          change 1+s+L+1 ≤ M at hsf
          obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hmb
          let rs := (upperRows 1 (s-1) ++ stemRows 1 (L-1)) ++ (.chains :: longRows 0 (k-1))
          have cover : ∀ q ∈ rest, Covered rs (sevenPoints k) q := by
            intro q hq
            have hpv := hmv q hq
            have hn := hhead q hq
            have hz := h₀ q (by simp [hq])
            have hn₂ := h₁ q (by simp [hq])
            cases q with
            | chain h => exact Or.inl ⟨.chains,by simp [rs],by simp [On]⟩
            | fork t a b =>
              by_cases ht : t=0
              · exact covered_mono (fun _ hm => List.mem_append_right _ (List.mem_cons_of_mem _ hm))
                  (fun _ hm => hm) (seven_zero_cover A k t a b hfit hk' hpv ht hz)
              · simp [Valid,Embeds] at hpv hn₂
                have hh : b=1 := by omega
                subst b
                exact covered_mono (fun _ hm => List.mem_append_left _ hm) (fun _ hm => by simp at hm)
                  (plane_cover s L t a hs (by omega) (by omega) hn)
          have hq := cover_upper rs (sevenPoints k) rest (M+1) hmfit.2 htail hmv cover
          have hrows : rs.length ≤ 31 := by simp [rs,longRows,upperRows,stemRows]; omega
          have hpoints : (sevenPoints k).length ≤ 3 := by unfold sevenPoints; split <;> decide
          have hlim : (M+1+(sevenPoints k).length)*2^rs.length ≤ 36*2^31 :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hrows)
          have hh := Nat.le_trans hq hlim
          simp only [List.length_cons]
          omega
      simpa [M,List.length_append,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hfinal

end WeakTree3.StandardEarly

/-! === StandardLate === -/
namespace WeakTree3.StandardEarly
open CertificateSemantics
open StandardPhase (Below History noPositiveHistory noLongHistory)

def positiveCode : Move → StandardPhase.Fork
  | .chain _ => ⟨0,0,0⟩
  | .fork t a b => ⟨t,a,b⟩

theorem priv_StandardLate_code_positive {p : Move} (hp : Positive p) (hv : Valid p) :
    1 ≤ (positiveCode p).stem ∧ 1 ≤ (positiveCode p).short ∧
      (positiveCode p).short ≤ (positiveCode p).long ∧ StandardPhase.size (positiveCode p) = size p := by
  cases p <;> simp_all [Positive, Valid, positiveCode, StandardPhase.size, size]

theorem priv_StandardLate_code_below {p q : Move} (hp : Positive p) (hq : Positive q) :
    Below (positiveCode p) (positiveCode q) ↔ Embeds p q := by
  cases p <;> cases q <;> simp_all [Positive, positiveCode, Below, Embeds]

theorem positive_history (lo B : Nat) (xs : List Move)
    (prior : List StandardPhase.Fork) (h : History lo B prior) (hf : Fits B xs) (hb : Bad xs)
    (hv : ∀ x ∈ xs, Valid x) (hp : ∀ x ∈ xs, Positive x)
    (hl : ∀ x ∈ xs, lo ≤ (positiveCode x).stem)
    (fresh : ∀ x ∈ xs, ¬ Blocked Below prior (positiveCode x)) :
    History lo (B+xs.length) ((xs.map positiveCode).reverse ++ prior) := by
  induction xs generalizing B prior with
  | nil => simpa using h
  | cons x xs ih =>
    have hx := priv_StandardLate_code_positive (hp x List.mem_cons_self) (hv x List.mem_cons_self)
    have nxt : History lo (B+1) (positiveCode x :: prior) :=
      .step h ⟨hl x List.mem_cons_self, hx.2.1, hx.2.2.1, by rw [hx.2.2.2]; exact hf.1⟩
        (fresh x List.mem_cons_self)
    have hi := ih (B+1) _ nxt hf.2 (List.pairwise_cons.mp hb).2
      (fun y hy => hv y (List.mem_cons_of_mem _ hy)) (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (by
        intro y hy hyb
        obtain ⟨q,hqm,hq⟩ := hyb
        rcases List.mem_cons.mp hqm with rfl | hm
        · exact (List.pairwise_cons.mp hb).1 y hy ((priv_StandardLate_code_below (hp x List.mem_cons_self)
            (hp y (List.mem_cons_of_mem _ hy))).mp hq)
        · exact fresh y (List.mem_cons_of_mem _ hy) ⟨q,hm,hq⟩)
    simpa [List.reverse_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi

theorem positive_prefix_history (xs : List Move) (hf : Fits 6 xs) (hb : Bad xs)
    (hv : ∀ x ∈ xs, Valid x) (hp : ∀ x ∈ xs, Positive x) :
    History 1 (6+xs.length) ((xs.map positiveCode).reverse) := by
  simpa using positive_history 1 6 xs [] .nil hf hb hv hp
    (fun x hx => (priv_StandardLate_code_positive (hp x hx) (hv x hx)).1) (by simp [Blocked])

theorem priv_StandardLate_history_exists_at {lo B C : Nat} {h : List StandardPhase.Fork}
    (hh : History lo B h) (hC : 6 ≤ C) (hle : C ≤ B) : ∃ h', History lo C h' := by
  induction hh with
  | nil =>
    have e : C = 6 := by omega
    subst C
    exact ⟨[], .nil⟩
  | @step B h q hh hq hb ih =>
    by_cases e : C = B+1
    · subst C
      exact ⟨q :: h, .step hh hq hb⟩
    · exact ih (by omega)

theorem positive_length_le (xs : List Move) (hf : Fits 6 xs) (hb : Bad xs)
    (hv : ∀ x ∈ xs, Valid x) (hp : ∀ x ∈ xs, Positive x) : 6+xs.length ≤ 95 := by
  by_cases h : 6+xs.length ≤ 95
  · exact h
  · obtain ⟨_,he⟩ := priv_StandardLate_history_exists_at (positive_prefix_history xs hf hb hv hp) (C:=96) (by decide) (by omega)
    exact False.elim (noPositiveHistory he)

theorem long_length_le (xs : List Move) (hf : Fits 6 xs) (hb : Bad xs)
    (hv : ∀ x ∈ xs, Valid x) (hp : ∀ x ∈ xs, Positive x)
    (hl : ∀ x ∈ xs, 2 ≤ (positiveCode x).stem) : 6+xs.length ≤ 12 := by
  by_cases h : 6+xs.length ≤ 12
  · exact h
  · have hh := positive_history 2 6 xs [] .nil hf hb hv hp hl (by simp [Blocked])
    obtain ⟨_,he⟩ := priv_StandardLate_history_exists_at hh (C:=13) (by decide) (by omega)
    exact False.elim (noLongHistory he)

theorem priv_StandardLate_reverseFresh {ps : List Move} {q : Move} (hp : ∀ p ∈ ps, Positive p)
    (hq : Positive q) (hf : ∀ p ∈ ps, ¬ Embeds p q) :
    ¬ Blocked Below (ps.map positiveCode).reverse (positiveCode q) := by
  rintro ⟨v,hm,hv⟩
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hm)
  exact hf p hp' ((priv_StandardLate_code_below (hp p hp') hq).mp hv)

theorem priv_StandardLate_sorted_size_noembed {p q : Move} (hp : Positive p) (hq : Positive q)
    (hs : size q ≤ size p) (hne : p ≠ q) : ¬ Embeds p q := by
  cases p <;> cases q <;> simp_all [Positive, Embeds, size] <;> omega

theorem priv_StandardLate_positive_not_terminal {p q : Move} (hp : Positive p) (hq : ¬ Positive q) :
    ¬ Embeds p q := by
  cases p <;> cases q <;> simp_all [Positive, Embeds] <;> omega

theorem priv_StandardLate_ordered_bad (xs : List Move) (hp : ∀ p ∈ xs, Positive p) (hn : xs.Nodup)
    (hs : xs.Pairwise (fun p q => size q ≤ size p)) : Bad xs := by
  induction xs with
  | nil => simp
  | cons x ys ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih (fun p hm => hp p (List.mem_cons_of_mem _ hm))
      (List.nodup_cons.mp hn).2 (List.pairwise_cons.mp hs).2⟩
    intro y hy
    exact priv_StandardLate_sorted_size_noembed (hp x List.mem_cons_self) (hp y (List.mem_cons_of_mem _ hy))
      ((List.pairwise_cons.mp hs).1 y hy) (fun he => (List.nodup_cons.mp hn).1 (he.symm ▸ hy))

theorem priv_StandardLate_sorted_bad (xs : List Move) (hp : ∀ p ∈ xs, Positive p) (hn : xs.Nodup) :
    Bad (xs.mergeSort (fun p q => size q ≤ size p)) := by
  let cmp : Move → Move → Bool := fun p q => size q ≤ size p
  have perm := List.mergeSort_perm xs cmp
  have sorted := List.pairwise_mergeSort (le:=cmp)
    (fun _ _ _ h₁ h₂ => by simp [cmp] at *; omega)
    (fun x y => by simp [cmp]; omega) xs
  exact priv_StandardLate_ordered_bad _ (fun p hm => hp p (perm.mem_iff.mp hm)) (perm.nodup_iff.mpr hn)
    (sorted.imp (by simp [cmp]))

theorem priv_StandardLate_fits_of_all_size {B : Nat} {xs : List Move} (h : ∀ p ∈ xs, size p ≤ B) : Fits B xs := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x List.mem_cons_self,
      ih (fun p hp => Nat.le_trans (h p (List.mem_cons_of_mem _ hp)) (by omega))⟩

theorem priv_StandardLate_filter_replay (xs : List Move) (B : Nat) (hf : Fits B xs) :
    Fits (B+(xs.filter fun p => decide (Positive p)).length)
      (xs.filter fun p => !decide (Positive p)) := by
  induction xs generalizing B with
  | nil => trivial
  | cons x xs ih =>
    have hh := ih (B+1) hf.2
    cases h : decide (Positive x) with
    | false =>
      simp only [List.filter_cons, h, Bool.false_eq_true, Bool.not_false, ↓reduceIte, RowCharging.Fits]
      refine ⟨Nat.le_trans hf.1 (by omega), ?_⟩
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hh
    | true =>
      simpa [List.filter_cons, h, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hh

/-- For a late switch it is enough to reorder the positive moves actually
present in the suffix, rather than enumerate and append unused moves. -/
def ShellBound : Prop := ∀ {n : Nat} {h : List StandardPhase.Fork},
    44 ≤ n → n ≤ 89 → History 1 (6+n) h → ∀ q : StandardPhase.Fork,
      1 ≤ q.stem → 1 ≤ q.short → q.short ≤ q.long → ¬ Blocked Below h q →
      StandardPhase.size q ≤ 6+n

theorem late_upper (shellBound : ShellBound) (pre tail : List Move) (hB : 50 ≤ 6+pre.length)
    (hf : Fits 6 (pre ++ tail)) (hb : Bad (pre ++ tail))
    (hv : ∀ p ∈ pre ++ tail, Valid p) (hp : ∀ p ∈ pre, Positive p) :
    6+(pre ++ tail).length ≤ 844424930131964 := by
  let pos := tail.filter fun p => decide (Positive p)
  let neg := tail.filter fun p => !decide (Positive p)
  let sorted := pos.mergeSort fun p q => size q ≤ size p
  have per : sorted.Perm pos := List.mergeSort_perm ..
  obtain ⟨hbpre, hbtail, hcross⟩ := List.pairwise_append.mp hb
  have hpreFit := fits_prefix _ _ _ hf
  have hprev (p : Move) (hm : p ∈ pre) := hv p (List.mem_append_left _ hm)
  have hlimit := positive_length_le pre hpreFit hbpre hprev hp
  have hhist := positive_prefix_history pre hpreFit hbpre hprev hp
  have posInfo (p : Move) (hm : p ∈ sorted) : p ∈ tail ∧ Positive p := by
    have h := List.mem_filter.mp (per.mem_iff.mp hm)
    exact ⟨h.1, of_decide_eq_true h.2⟩
  have hsortedFit : Fits (6+pre.length) sorted := by
    apply priv_StandardLate_fits_of_all_size
    intro p hm
    obtain ⟨ht,hp'⟩ := posInfo p hm
    have hh := priv_StandardLate_code_positive hp' (hv p (List.mem_append_right _ ht))
    have hs := shellBound (by omega : 44 ≤ pre.length) (by omega : pre.length ≤ 89)
      hhist _ hh.1 hh.2.1 hh.2.2.1 (priv_StandardLate_reverseFresh hp hp' (fun q hq => hcross q hq p ht))
    exact hh.2.2.2 ▸ hs
  have htnd : tail.Nodup := hbtail.imp (by
    intro a b hn he
    subst b
    exact hn (embeds_refl a))
  have hsbad : Bad sorted := priv_StandardLate_sorted_bad pos
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)
    (htnd.sublist List.filter_sublist)
  have hpfit : Fits 6 (pre ++ sorted) := (fits_append ..).mpr ⟨hpreFit,hsortedFit⟩
  have hpbad : Bad (pre ++ sorted) := List.pairwise_append.mpr
    ⟨hbpre, hsbad, fun p hm q hq => hcross p hm q (posInfo q hq).1⟩
  have hC := positive_length_le (pre ++ sorted) hpfit hpbad
    (fun p hm => (List.mem_append.mp hm).elim (hprev p) (fun h => hv p (List.mem_append_right _ (posInfo p h).1)))
    (fun p hm => (List.mem_append.mp hm).elim (hp p) (fun h => (posInfo p h).2))
  have hnPos (p : Move) (hm : p ∈ neg) : ¬ Positive p := by
    have h := (List.mem_filter.mp hm).2
    simpa using h
  have hnValid (p : Move) (hm : p ∈ neg) := hv p (List.mem_append_right _ (List.mem_filter.mp hm).1)
  have hnFit := fits_nonpositive (priv_StandardLate_filter_replay tail _ (fits_suffix _ _ _ hf)) hnPos
  have hnBad : TwoArms.Bad (neg.map terminalCode) := by
    change (neg.map terminalCode).Pairwise _
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij he
    have hh := (List.pairwise_iff_getElem.mp (hbtail.filter _)) i j hi hj hij
    exact hh (embeds_of_terminal (hnPos _ (List.getElem_mem hi)) (hnPos _ (List.getElem_mem hj)) he)
  have partition_length (xs : List Move) : (xs.filter fun p => decide (Positive p)).length +
      (xs.filter fun p => !decide (Positive p)).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons p ps ih => cases he : decide (Positive p) <;> simp [he] <;> omega
  have hlen : pos.length + neg.length = tail.length := partition_length tail
  have hbudget : (6+pre.length)+pos.length ≤ 95 := by
    simp only [List.length_append, per.length_eq] at hC
    omega
  have hne := TwoArms.replay_at_95 (neg.map terminalCode) hbudget hnFit hnBad (by
      intro q hm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
      exact terminal_valid (hnValid p hp))
  simp only [List.length_map, List.length_append, per.length_eq] at hC hne ⊢
  omega

end WeakTree3.StandardEarly

/-! === StandardEarlyFinal === -/
namespace WeakTree3.StandardEarly
open Move

theorem prefix_small_pivot (pre xs : List Move) (A k : Nat)
    (hf : Fits 6 (pre ++ .fork 0 A k :: xs)) (hb : Bad (pre ++ .fork 0 A k :: xs))
    (hv : ∀ q ∈ pre ++ .fork 0 A k :: xs, Valid q)
    (hp : ∀ q ∈ pre, Positive q) : DoublePivot xs := by
  let P : Move → Prop := fun q => 2 ≤ (positiveCode q).stem
  rcases split_at_first P pre with hall | ⟨ys,p,zs,rfl,hy,hp'⟩
  · have hlen := long_length_le pre (fits_prefix 6 pre _ hf) (List.pairwise_append.mp hb).1
      (fun q hq => hv q (List.mem_append_left _ hq)) hp hall
    have hsz := (fits_suffix 6 pre _ hf).1
    have hv₀ := hv (.fork 0 A k) (by simp)
    simp [size,Valid] at hsz hv₀
    refine ⟨0,A,k,by decide,by omega,by omega,?_⟩
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hb).2.1).1
  · rw [List.append_assoc] at hf hb hv
    have hylen := long_length_le ys (fits_prefix 6 ys _ hf) (List.pairwise_append.mp hb).1
      (fun q hq => hv q (List.mem_append_left _ hq)) (fun q hq => hp q (List.mem_append_left _ hq)) hy
    have hfit := (fits_suffix 6 ys _ hf).1
    have hpv := hv p (by simp)
    have hpp := hp p (by simp)
    have hno := (List.pairwise_cons.mp (List.pairwise_append.mp hb).2.1).1
    cases p with
    | chain h => exact False.elim hpp
    | fork t a b =>
      simp [size,Positive,Valid,P,positiveCode] at hfit hpv hpp hp'
      exact ⟨t,a,b,by omega,by omega,by omega,fun q hq => hno q (by simp [hq])⟩

/-- Every zero-fork first switch at budget at most 49 has a bounded final budget. -/
theorem early_upper (pre xs : List Move) (A k : Nat)
    (hC : 6+pre.length ≤ 49)
    (hf : Fits 6 (pre ++ .fork 0 A k :: xs))
    (hb : Bad (pre ++ .fork 0 A k :: xs))
    (hv : ∀ q ∈ pre ++ .fork 0 A k :: xs, Valid q)
    (hp : ∀ q ∈ pre, Positive q) :
    6 + (pre ++ .fork 0 A k :: xs).length ≤ 844424930131964 := by
  by_cases h : pre=[]
  · subst pre
    have hv₀ := hv (.fork 0 A k) (by simp)
    have hs := hf.1
    simp [Valid,size] at hv₀ hs
    have hh : k=1 ∨ k=2 := by omega
    rcases hh with rfl | rfl
    · exact early_zero6_short1 A xs hf hb (fun q hq => hv q (by simp [hq]))
    · exact early_zero6_short2 A xs hf hb hv
  · by_cases he : pre=[.fork 1 2 2]
    · subst pre
      exact early_seven_exceptional A k xs hf hb hv
    · exact early_after_positive pre xs A k h he hC hf hb hv hp (prefix_small_pivot pre xs A k hf hb hv hp)

end WeakTree3.StandardEarly

/-! === StandardShell === -/
namespace WeakTree3.StandardPhase
open CertificateSemantics

/-- Shrink by one node without leaving the sorted-arm positive-fork model. -/
theorem shrink_one (lo : Nat) (p : Fork)
    (ht : lo ≤ p.stem) (hb : 1 ≤ p.short) (hab : p.short ≤ p.long)
    (h : lo + 3 < size p) :
    ∃ q, lo ≤ q.stem ∧ 1 ≤ q.short ∧ q.short ≤ q.long ∧
      Below q p ∧ size q + 1 = size p := by
  obtain ⟨t,a,b⟩ := p
  simp only [size] at h
  by_cases hs : lo < t
  · refine ⟨⟨t-1,a,b⟩, ?_, hb, hab, ⟨?_, Nat.le_refl _, Nat.le_refl _⟩, ?_⟩
    · dsimp; omega
    · dsimp; omega
    · simp only [size]; omega
  · by_cases ha : b < a
    · refine ⟨⟨t,a-1,b⟩, ht, hb, ?_, ⟨Nat.le_refl _, ?_, Nat.le_refl _⟩, ?_⟩
      · dsimp; omega
      · dsimp; omega
      · simp only [size]; omega
    · have hb' : 1 < b := by dsimp at ht hb hab h; omega
      refine ⟨⟨t,a,b-1⟩, ht, ?_, ?_, ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩, ?_⟩
      · dsimp; omega
      · dsimp at hab ⊢; omega
      · dsimp; omega
      · simp only [size]; omega

/-- Every larger candidate has a predecessor on the requested size shell. -/
theorem shrink_to (lo N : Nat) (p : Fork)
    (ht : lo ≤ p.stem) (hb : 1 ≤ p.short) (hab : p.short ≤ p.long)
    (hmin : lo + 3 ≤ N) (hN : N ≤ size p) :
    ∃ q, lo ≤ q.stem ∧ 1 ≤ q.short ∧ q.short ≤ q.long ∧ Below q p ∧ size q = N := by
  by_cases h : size p = N
  · exact ⟨p, ht, hb, hab, ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, h⟩
  · obtain ⟨q, hqt, hqb, hqba, hqp, hq⟩ := shrink_one lo p ht hb hab (by omega)
    obtain ⟨r, hrt, hrb, hrba, hrq, hr⟩ := shrink_to lo N q hqt hqb hqba hmin (by omega)
    exact ⟨r, hrt, hrb, hrba, below_trans hrq hqp, hr⟩
termination_by size p

theorem blocked_of_shell (lo B : Nat) (s : List Fork) (hmin : lo + 3 ≤ B+1)
    (shell : ∀ q, lo ≤ q.stem → 1 ≤ q.short → q.short ≤ q.long →
      size q = B+1 → Blocked Below s q) (p : Fork)
    (ht : lo ≤ p.stem) (hb : 1 ≤ p.short) (hab : p.short ≤ p.long)
    (fresh : ¬ Blocked Below s p) : size p ≤ B := by
  by_cases h : size p ≤ B
  · exact h
  · obtain ⟨q, hqt, hqb, hqba, hqp, hq⟩ := shrink_to lo (B+1) p ht hb hab hmin (by omega)
    obtain ⟨r, hr, hrq⟩ := shell q hqt hqb hqba hq
    exact False.elim (fresh ⟨r, hr, below_trans hrq hqp⟩)

/-- Size `B+1` is the difference of two consecutive candidate layers. -/
def shellOptions (lo B : Nat) : List Fork :=
  (options lo (B+1)).filter fun p => size p == B+1

theorem mem_shellOptions (lo B : Nat) (q : Fork) : q ∈ shellOptions lo B ↔
    lo ≤ q.stem ∧ 1 ≤ q.short ∧ q.short ≤ q.long ∧ size q = B+1 := by
  simp only [shellOptions, List.mem_filter, mem_options, beq_iff_eq]
  constructor
  · rintro ⟨⟨ht,hb,ha,_⟩,hs⟩
    exact ⟨ht,hb,ha,hs⟩
  · rintro ⟨ht,hb,ha,hs⟩
    exact ⟨⟨ht,hb,ha,by omega⟩,hs⟩

/-- An executable shell check for a given layer. -/
def verifyShell (lo B : Nat) (states : Std.HashSet (List Fork)) : Bool :=
  let shell := shellOptions lo B
  states.toList.all fun s => shell.all fun q => s.any fun p => decide (Below p q)

theorem verifyShell_sound {lo B : Nat} {states : Std.HashSet (List Fork)}
    (verified : verifyShell lo B states = true) {s : List Fork} (hs : s ∈ states)
    (q : Fork) (ht : lo ≤ q.stem) (hb : 1 ≤ q.short) (ha : q.short ≤ q.long)
    (hq : size q = B+1) : Blocked Below s q := by
  have th := List.all_eq_true.mp verified s (Std.HashSet.mem_toList.mpr hs)
  have hq' := (mem_shellOptions lo B q).mpr ⟨ht,hb,ha,hq⟩
  have he := List.all_eq_true.mp th q hq'
  simpa [List.any_eq_true, Blocked] using he

/-- The checked shell excludes every larger positive candidate in any
concrete legal model history represented at this layer. -/
theorem fits_of_verified {lo n : Nat} {h : List Fork}
    (hh : History lo (6+n) h) (hmin : lo+3 ≤ 6+n+1)
    (verified : verifyShell lo (6+n) (hashLayer Below canon (options lo) 6 n) = true)
    (q : Fork) (ht : lo ≤ q.stem) (hb : 1 ≤ q.short) (ha : q.short ≤ q.long)
    (fresh : ¬ Blocked Below h q) : size q ≤ 6+n := by
  obtain ⟨s, hs, he⟩ := history_blocked_in_hashLayer Below canon (options lo) 6
    @below_trans canon_mem (history_options hh)
  exact blocked_of_shell lo (6+n) s hmin (verifyShell_sound verified hs)
    q ht hb ha (fun blocked => fresh ((he q).mp blocked))

def priv_StandardShell_checkedLayers : Nat → Std.HashSet (List Fork) × Bool
  | 0 => ((∅ : Std.HashSet (List Fork)).insert [], true)
  | n+1 =>
    let prev := priv_StandardShell_checkedLayers n
    let states := hashNext Below canon (options 1) (6+n) prev.1
    (states, prev.2 && (decide (n+1 < 44) || verifyShell 1 (6+(n+1)) states))

theorem priv_StandardShell_checkedLayers_states (n : Nat) :
    (priv_StandardShell_checkedLayers n).1 = hashLayer Below canon (options 1) 6 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [priv_StandardShell_checkedLayers, hashLayer, ih]

theorem priv_StandardShell_checkedLayers_sound {n : Nat} (h : (priv_StandardShell_checkedLayers n).2 = true)
    (k : Nat) (hk : 44 ≤ k) (hn : k ≤ n) :
    verifyShell 1 (6+k) (hashLayer Below canon (options 1) 6 k) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [priv_StandardShell_checkedLayers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    by_cases he : k = n+1
    · subst k
      have hh := h.2.resolve_left (by omega)
      simpa only [priv_StandardShell_checkedLayers, priv_StandardShell_checkedLayers_states, hashLayer] using hh
    · exact ih h.1 (by omega)

axiom lateShells_checked : (priv_StandardShell_checkedLayers 89).2 = true

/-- No legal positive fork beyond the current budget is available in a
positive-only history at a budget from 50 through 95. -/
theorem late_positive_fits {n : Nat} {h : List Fork} (hn : 44 ≤ n) (hn' : n ≤ 89)
    (hh : History 1 (6+n) h) (q : Fork) (ht : 1 ≤ q.stem) (hb : 1 ≤ q.short)
    (ha : q.short ≤ q.long) (fresh : ¬ Blocked Below h q) : size q ≤ 6+n :=
  fits_of_verified hh (by omega) (priv_StandardShell_checkedLayers_sound lateShells_checked n hn hn')
    q ht hb ha fresh

end WeakTree3.StandardPhase

/-! === StandardUpper === -/
namespace WeakTree3.StandardEarly

/-- Every bad continuation of the standard opening obeys the final budget. -/
theorem standard_model_upper (ys : List Move) (hf : Fits 6 ys) (hb : Bad ys)
    (hv : ∀ q ∈ ys, Valid q) : 6+ys.length ≤ 844424930131964 := by
  rcases split_positive ys with hpos | ⟨pre,x,tail,rfl,hpre,hx⟩
  · have h := positive_length_le ys hf hb hv hpos
    omega
  · by_cases hlate : 50 ≤ 6+pre.length
    · exact late_upper (fun hn hn' h q ht hb ha fresh =>
        StandardPhase.late_positive_fits hn hn' h q ht hb ha fresh)
        pre (x::tail) hlate hf hb hv hpre
    · cases x with
      | chain h =>
        have hu := chain_switch_upper (6+pre.length) h tail (by omega) (fits_suffix _ _ _ hf)
          (List.pairwise_append.mp hb).2.1 (fun p hp => hv p (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
        simpa [List.length_append, Nat.add_assoc] using hu
      | fork s a b =>
        have hs : s = 0 := by simp [Positive] at hx; omega
        subst s
        exact early_upper pre tail a b (by omega) hf hb hv hpre

/-- The standard-opening upper bound on actual rooted trees. -/
theorem standard_opening_upper (xs : List RootedTree)
    (fit : ∀ i : Fin xs.length, (xs.get i).vertices.length ≤ 6+i.val)
    (bad : (starTree :: combTree :: xs).Pairwise fun p q => ¬ WeakTree3.Embeds p q) :
    2+xs.length ≤ 3*2^48-8 :=
  transfer_standard_upper standard_model_upper xs fit bad

end WeakTree3.StandardEarly

/-! === LayerHistory === -/
namespace WeakTree3.DepthLayer
open CertificateSemantics StandardPhase

/-- Positive phase with exactly two layers, beginning at budget seven. -/
abbrev History (B : Nat) (h : List Fork) :=
  ReachableHistory Below (fun n q => 1 ≤ q.stem ∧ q.stem ≤ 2 ∧ 1 ≤ q.short ∧
    q.short ≤ q.long ∧ size q ≤ n) 7 B h

def priv_LayerHistory_blocker : Fork := ⟨3,1,1⟩

/-- Prepending the budget-six stem-three cherry embeds every legal two-layer
history in the standard positive-phase history space. -/
theorem pad {B : Nat} {h : List Fork} (hh : History B h) :
    StandardPhase.History 1 B (h ++ [priv_LayerHistory_blocker]) := by
  induction hh with
  | nil =>
    exact .step .nil (q:=priv_LayerHistory_blocker) (by decide) (by simp [Blocked])
  | @step B h q _ hq fresh ih =>
    change StandardPhase.History 1 (B+1) (q :: (h ++ [priv_LayerHistory_blocker]))
    refine .step ih ⟨hq.1,hq.2.2.1,hq.2.2.2.1,hq.2.2.2.2⟩ ?_
    rintro ⟨p,hp,he⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact fresh ⟨p,hp,he⟩
    · have eq : p = priv_LayerHistory_blocker := by simpa using hp
      subst p
      have ha := he.1
      have hb := hq.2.1
      change 3 ≤ q.stem at ha
      omega

theorem no_history_96 {h : List Fork} (hh : History 96 h) : False :=
  noPositiveHistory (pad hh)

theorem late_fits {n : Nat} {h : List Fork} (hn : 44 ≤ n) (hn' : n ≤ 89)
    (hh : History (6+n) h) (q : Fork) (ht : 1 ≤ q.stem) (ht' : q.stem ≤ 2)
    (hb : 1 ≤ q.short) (ha : q.short ≤ q.long) (fresh : ¬ Blocked Below h q) : size q ≤ 6+n := by
  apply late_positive_fits hn hn' (pad hh) q ht hb ha
  rintro ⟨p,hp,he⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact fresh ⟨p,hp,he⟩
  · have eq : p = priv_LayerHistory_blocker := by simpa using hp
    subst p
    have ha := he.1
    change 3 ≤ q.stem at ha
    omega

end WeakTree3.DepthLayer

/-! === LayerUpper === -/
namespace WeakTree3.DepthOneOpening
open StandardEarly

/-- The two-layer case is dominated by the ordinary standard model after
prepending the stem-3 cherry. All its required comparisons are sound. -/
def layerCode : Sum StandardPhase.Fork TwoArms.Move → StandardEarly.Move
  | .inl p => .fork p.stem p.long p.short
  | .inr (.fork a b) => .fork 0 a b
  | .inr (.chain h) => .chain h

abbrev LayerMove := Sum StandardPhase.Fork TwoArms.Move

def layerValid : LayerMove → Prop := Sum.elim LayerValid TwoArms.Valid

def layerShape : LayerMove → RootedTree := Sum.elim layerTree terminalShape

theorem priv_LayerUpper_layer_code_valid {p : LayerMove} (hp : layerValid p) : StandardEarly.Valid (layerCode p) := by
  rcases p with p | p
  · exact ⟨hp.2.2.1,hp.2.2.2⟩
  · cases p <;> exact hp

theorem priv_LayerUpper_layer_code_size {p : LayerMove} (hp : layerValid p) :
    (layerShape p).vertices.length = StandardEarly.size (layerCode p) := by
  rcases p with p | p
  · exact layerTree_size p hp
  · have h := terminal_size (p:=p) hp
    cases p <;> exact h

def layerBelow (p q : LayerMove) : Prop :=
  match p,q with
  | .inl p,.inl q => StandardPhase.Below p q
  | .inr p,.inr q => TwoArms.Embeds p q
  | .inr p,.inl q => LayerCross p q
  | _,_ => False

theorem priv_LayerUpper_layer_below_sound {p q : LayerMove} (hp : layerValid p) (hq : layerValid q)
    (h : layerBelow p q) : Embeds (layerShape p) (layerShape q) := by
  rcases p with p | p <;> rcases q with q | q
  · exact layerTree_mono hp hq h
  · exact False.elim h
  · exact layerCross_sound hp hq h
  · exact terminal_embeds hp hq h

theorem priv_LayerUpper_code_embeds_of_no_false {p q : LayerMove} (hp : layerValid p) (hq : layerValid q)
    (imp : ∀ h r, p = .inr (.chain h) → q = .inl r →
      h ≤ 1+r.stem+r.long → h ≤ r.long+2)
    (h : StandardEarly.Embeds (layerCode p) (layerCode q)) : layerBelow p q := by
  rcases p with p | p <;> rcases q with q | q
  · exact h
  · cases q with
    | chain k => exact h
    | fork a b => exact False.elim (by have hh := hp.1; have h' := h.1; omega)
  · cases p with
    | chain k => exact imp k q rfl rfl h
    | fork a b => exact Or.inl ⟨h.2.1,h.2.2⟩
  · cases p <;> cases q <;> simp [layerBelow,layerCode,StandardEarly.Embeds,TwoArms.Embeds] at * <;> omega

theorem code_nonchain {p q : LayerMove} (hp : layerValid p) (hq : layerValid q)
    (h : StandardEarly.Embeds (layerCode p) (layerCode q))
    (cond : ∀ k, p = .inr (.chain k) → ∀ r, q ≠ .inl r) : layerBelow p q := by
  exact priv_LayerUpper_code_embeds_of_no_false hp hq (fun k r e e' _ => (cond k e r e').elim) h

/-- When both code moves lie on a common coordinate row, the height
mismatch cannot arise: all chain ranks share only the chain row. -/
theorem row_code_sound {p q : LayerMove} (hp : layerValid p) (hq : layerValid q)
    {r : StandardEarly.Row} (a : StandardEarly.On r (layerCode p))
    (b : StandardEarly.On r (layerCode q))
    (h : StandardEarly.rowRank r (layerCode p) ≤ StandardEarly.rowRank r (layerCode q)) :
    layerBelow p q := by
  have he : StandardEarly.Embeds (layerCode p) (layerCode q) := by
    have hp' := priv_LayerUpper_layer_code_valid hp
    have hq' := priv_LayerUpper_layer_code_valid hq
    generalize layerCode p = x at *
    generalize layerCode q = y at *
    cases r <;> cases x <;> cases y <;>
      simp [StandardEarly.On,StandardEarly.rowRank,StandardEarly.Embeds,StandardEarly.Valid] at * <;> omega
  apply code_nonchain hp hq he
  intro k e z e'
  subst p
  subst q
  cases r <;> simp [StandardEarly.On,layerCode] at a b

theorem code_injective {p q : LayerMove} (hp : layerValid p) (hq : layerValid q)
    (h : layerCode p = layerCode q) : p = q := by
  rcases p with p | p <;> rcases q with q | q
  · cases p; cases q; simp_all [layerCode]
  · have hs := hp.1
    cases q <;> simp [layerCode] at h <;> omega
  · have hs := hq.1
    cases p <;> simp [layerCode] at h <;> omega
  · cases p <;> cases q <;> simp_all [layerCode]

abbrev layerFits := RowCharging.Fits (fun p : LayerMove => StandardEarly.size (layerCode p))
abbrev layerBad (xs : List LayerMove) := xs.Pairwise (fun p q => ¬ layerBelow p q)

/-- Ignoring chains gives an exact comparison with standard code moves. -/
theorem code_forks_bad (xs : List LayerMove) (hb : layerBad xs) (hv : ∀ p∈xs, layerValid p)
    (hchain : ∀ p∈xs, ∀ k, p ≠ .inr (.chain k)) : Bad (xs.map layerCode) := by
  rw [show Bad (xs.map layerCode) = (xs.map layerCode).Pairwise (fun p q => ¬ StandardEarly.Embeds p q) by rfl,
    List.pairwise_map, List.pairwise_iff_getElem]
  intro i j hi hj hij he
  have hb' := List.pairwise_iff_getElem.mp hb i j hi hj hij
  exact hb' (code_nonchain (hv _ (List.getElem_mem hi)) (hv _ (List.getElem_mem hj)) he
    (fun k e _ => (hchain _ (List.getElem_mem hi) k e).elim))

theorem layerFit_map (B : Nat) (xs : List LayerMove) (hf : layerFits B xs) : Fits B (xs.map layerCode) := by
  induction xs generalizing B with
  | nil => trivial
  | cons p ps ih => exact ⟨hf.1, ih _ hf.2⟩

theorem layerFit_append (B : Nat) (xs ys : List LayerMove) :
    layerFits B (xs++ys) ↔ layerFits B xs ∧ layerFits (B+xs.length) ys := by
  induction xs generalizing B with
  | nil => simp [RowCharging.Fits]
  | cons p ps ih =>
    simp only [List.cons_append,RowCharging.Fits,List.length_cons,ih]
    rw [show B+1+ps.length = B+(ps.length+1) by omega]
    exact and_assoc.symm

theorem layer_model (xs : List RootedTree) (B : Nat)
    (h : ∀ t ∈ xs, Terminal t ∨ ∃ p : StandardPhase.Fork, LayerValid p ∧ SameShape (layerTree p) t)
    (hf : RowCharging.Fits (fun t : RootedTree => t.vertices.length) B xs)
    (hb : xs.Pairwise fun p q => ¬ Embeds p q) :
    ∃ ys : List LayerMove, ys.length = xs.length ∧ layerFits B ys ∧ layerBad ys ∧ ∀ p∈ys, layerValid p := by
  classical
  let ts := xs.attach
  have rep (s : {t // t ∈ xs}) : ∃ p : LayerMove, layerValid p ∧ SameShape (layerShape p) s.val := by
    rcases h s.val s.property with ht | ⟨p,hp,hs⟩
    · obtain ⟨p,hp,hs⟩ := terminal_realized s.val ht
      exact ⟨.inr p,hp,hs⟩
    · exact ⟨.inl p,hp,hs⟩
  let model (s : {t // t ∈ xs}) := Classical.choose (rep s)
  have hr (s : {t // t ∈ xs}) := Classical.choose_spec (rep s)
  refine ⟨ts.map model,by simp [ts],?_,?_,?_⟩
  · have hf' : RowCharging.Fits (fun q : {t // t ∈ xs} => q.val.vertices.length) B ts := by
      have aux (B : Nat) (ys : List {t // t ∈ xs}) :
          RowCharging.Fits (fun t : RootedTree => t.vertices.length) B (ys.map Subtype.val) →
          RowCharging.Fits (fun p : {t // t ∈ xs} => p.val.vertices.length) B ys := by
        induction ys generalizing B with
        | nil => intro; trivial
        | cons p ps ih => intro hh; exact ⟨hh.1,ih _ hh.2⟩
      exact aux B ts (by simpa [ts] using hf)
    have transfer (B : Nat) (ys : List {t // t ∈ xs})
        (hf' : RowCharging.Fits (fun q : {t // t ∈ xs} => q.val.vertices.length) B ys) :
        layerFits B (ys.map model) := by
      induction ys generalizing B with
      | nil => trivial
      | cons p ps ih =>
        refine ⟨?_,ih _ hf'.2⟩
        have e := (hr p).2.1
        rw [priv_LayerUpper_layer_code_size (hr p).1] at e
        change StandardEarly.size (layerCode (Classical.choose (rep p))) ≤ B
        rw [e]
        exact hf'.1
    exact transfer B ts hf'
  · have ht : (ts.map Subtype.val).Pairwise (fun p q => ¬ Embeds p q) := by simpa [ts] using hb
    change (ts.map model).Pairwise (fun p q => ¬ layerBelow p q)
    exact List.pairwise_map.mpr ((List.pairwise_map.mp ht).imp (fun {p q} hn he => hn
      ((sameShape_embeds_iff (hr p).2 (hr q).2).mp (priv_LayerUpper_layer_below_sound (hr p).1 (hr q).1 he))))
  · intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact (hr q).1

def layerPositive : LayerMove → Bool
  | .inl _ => true
  | .inr _ => false

theorem layer_split (xs : List LayerMove) : (∃ pre : List StandardPhase.Fork, xs = pre.map Sum.inl) ∨
    ∃ (pre : List StandardPhase.Fork) (q : TwoArms.Move) (tail : List LayerMove),
      xs = pre.map Sum.inl ++ .inr q :: tail := by
  induction xs with
  | nil => exact Or.inl ⟨[],rfl⟩
  | cons p ps ih =>
    cases p with
    | inr q => exact Or.inr ⟨[],q,ps,rfl⟩
    | inl p =>
      rcases ih with ⟨pre,e⟩ | ⟨pre,q,tail,e⟩
      · exact Or.inl ⟨p::pre,by simp [e]⟩
      · exact Or.inr ⟨p::pre,q,tail,by simp [e]⟩

def priv_LayerUpper_layerBlock : Move := .fork 3 1 1

theorem priv_LayerUpper_padded_layer_length (pre : List StandardPhase.Fork)
    (hf : layerFits 7 (pre.map Sum.inl)) (hb : layerBad (pre.map Sum.inl))
    (hv : ∀ p ∈ pre, LayerValid p) : 7+pre.length ≤ 95 := by
  have v (x : LayerMove) (hx : x ∈ pre.map Sum.inl) : layerValid x := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact hv p hp
  have noChain (x : LayerMove) (hx : x ∈ pre.map Sum.inl) (k : Nat) : x ≠ .inr (.chain k) := by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    simp
  let bs := (pre.map Sum.inl).map layerCode
  have hfit : Fits 6 (priv_LayerUpper_layerBlock::bs) := ⟨by decide, layerFit_map _ _ hf⟩
  have hp (x : Move) (hx : x ∈ bs) : Positive x ∧ Valid x ∧ ¬ StandardEarly.Embeds priv_LayerUpper_layerBlock x := by
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    have hh := hv p hp
    have ht := hh.1
    have ht' := hh.2.1
    refine ⟨ht,priv_LayerUpper_layer_code_valid hh,?_⟩
    intro he
    have hs := he.1
    change 3 ≤ p.stem at hs
    omega
  have hbad : Bad (priv_LayerUpper_layerBlock::bs) := List.pairwise_cons.mpr
    ⟨fun x hx => (hp x hx).2.2, code_forks_bad _ hb v noChain⟩
  have vp (x : Move) (hx : x ∈ priv_LayerUpper_layerBlock::bs) : Valid x := by
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [priv_LayerUpper_layerBlock,Valid]
    · exact (hp _ hx).2.1
  have pp (x : Move) (hx : x ∈ priv_LayerUpper_layerBlock::bs) : Positive x := by
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact (hp _ hx).1
  simpa [bs,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    positive_length_le (priv_LayerUpper_layerBlock::bs) hfit hbad vp pp

theorem layerPrefixFits (xs : List LayerMove) (hf : layerFits 7 xs) (hb : layerBad xs)
    (hv : ∀ p∈xs, layerValid p) (hpos : ∀ p∈xs, layerPositive p = true) : 7+xs.length ≤ 95 := by
  rcases layer_split xs with ⟨pre,rfl⟩ | ⟨pre,q,tail,rfl⟩
  · have hh := priv_LayerUpper_padded_layer_length pre hf hb (fun p hp => hv _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
    simpa using hh
  · have hh := hpos (.inr q) (List.mem_append_right _ List.mem_cons_self)
    simp [layerPositive] at hh

theorem priv_LayerUpper_layerHist (B : Nat) (xs prior : List StandardPhase.Fork)
    (hh : DepthLayer.History B prior) (hf : layerFits B (xs.map Sum.inl))
    (hb : layerBad (xs.map Sum.inl)) (hv : ∀ p ∈ xs, LayerValid p)
    (fresh : ∀ x ∈ xs, ¬ CertificateSemantics.Blocked StandardPhase.Below prior x) :
    DepthLayer.History (B+xs.length) (xs.reverse ++ prior) := by
  induction xs generalizing B prior with
  | nil => simpa using hh
  | cons x xs ih =>
    have hx := hv x List.mem_cons_self
    have nxt : DepthLayer.History (B+1) (x::prior) :=
      .step hh ⟨hx.1,hx.2.1,hx.2.2.1,hx.2.2.2,hf.1⟩ (fresh x List.mem_cons_self)
    have he := ih (B+1) _ nxt hf.2 (List.pairwise_cons.mp hb).2
      (fun p hp => hv p (List.mem_cons_of_mem _ hp)) (by
        intro p hp hblock
        obtain ⟨q,hq,hqp⟩ := hblock
        rcases List.mem_cons.mp hq with rfl | hq
        · exact (List.pairwise_cons.mp hb).1 (.inl p) (List.mem_map.mpr ⟨p,hp,rfl⟩) hqp
        · exact fresh p (List.mem_cons_of_mem _ hp) ⟨q,hq,hqp⟩)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,List.reverse_cons,List.append_assoc] using he

def priv_LayerUpper_layerTerminal : LayerMove → TwoArms.Move
  | .inl _ => .chain 1
  | .inr p => p

theorem late_layer (pre : List StandardPhase.Fork) (tail : List LayerMove)
    (hf : layerFits 7 (pre.map Sum.inl++tail)) (hb : layerBad (pre.map Sum.inl++tail))
    (hv : ∀ p ∈ pre.map Sum.inl++tail, layerValid p) (hC : 50 ≤ 7+pre.length) :
    7+(pre.map Sum.inl++tail).length ≤ 844424930131964 := by
  have hp : ∀ p∈pre, LayerValid p := fun p hp => hv _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
  have hfit := ((layerFit_append 7 _ _).mp hf).1
  obtain ⟨hbad,_,cross⟩ := List.pairwise_append.mp hb
  have hlen := priv_LayerUpper_padded_layer_length pre hfit hbad hp
  have hist := priv_LayerUpper_layerHist 7 pre [] .nil hfit hbad hp (by simp [CertificateSemantics.Blocked])
  simp only [List.append_nil] at hist
  apply PhaseLate.late_upper _ layerBelow layerPositive layerValid priv_LayerUpper_layerTerminal 7 _ _ hf hb hv
  · intro q hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    rfl
  · intro x y hx hy hpx hpy hsz he
    rcases x with x | x <;> rcases y with y | y <;> simp [layerPositive] at hpx hpy
    have hh : StandardPhase.size y ≤ StandardPhase.size x := hsz
    change StandardPhase.Below x y at he
    cases x; cases y
    simp only [StandardPhase.size,StandardPhase.Below,Sum.inl.injEq,StandardPhase.Fork.mk.injEq] at *
    omega
  · intro q _
    rcases q with q | q
    · exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
    · cases q <;> simp [layerBelow,TwoArms.Embeds]
  · intro q hq hpos
    rcases q with q | q
    · have v := hv (.inl q) (List.mem_append_right _ hq)
      have eq : 7+pre.length = 6+(pre.length+1) := by omega
      have h := DepthLayer.late_fits (n:=pre.length+1) (by omega) (by omega)
        (eq ▸ hist) q v.1 v.2.1 v.2.2.1 v.2.2.2 (by
          rintro ⟨p,hm,he⟩
          exact cross (.inl p) (List.mem_map.mpr ⟨p,List.mem_reverse.mp hm,rfl⟩) (.inl q) hq he)
      simp only [List.length_map]
      exact eq.symm ▸ h
    · simp [layerPositive] at hpos
  · exact layerPrefixFits
  · intro q hq
    rcases q with q | q
    · simp [layerPositive] at hq
    · cases q <;> exact Nat.le_refl _
  · intro q hq hv
    rcases q with q | q
    · simp [layerPositive] at hq
    · exact hv
  · intro p q hp hq h
    rcases p with p | p <;> rcases q with q | q <;> simp [layerPositive] at hp hq
    exact h

theorem priv_LayerUpper_cover_layer (rs : List Row) (pts : List Move) (xs : List LayerMove) (B : Nat)
    (hf : layerFits B xs) (hb : layerBad xs) (hv : ∀ p∈xs, layerValid p)
    (cover : ∀ p∈xs, Covered rs pts (layerCode p)) :
    B+xs.length ≤ (B+pts.length)*2^rs.length := by
  classical
  let row' (p : LayerMove) := assign rs (layerCode p)
  let rank' (p : LayerMove) := rank rs (layerCode p)
  let pts' := (xs.filter fun p => (row' p).isNone)
  have hrs {p : LayerMove} {r : Row} (he : row' p = some r) : On r (layerCode p) := by
    have h := List.find?_some (p := fun k => decide (On k (layerCode p))) he
    exact of_decide_eq_true h
  have strict : RowCharging.RowStrict row' rank' xs := by
    unfold RowCharging.RowStrict
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij r rx ry
    have hbad := List.pairwise_iff_getElem.mp hb i j hi hj hij
    apply Nat.lt_of_not_ge
    intro hr
    have hRank : rowRank r (layerCode xs[i]) ≤ rowRank r (layerCode xs[j]) := by
      change rank rs (layerCode xs[i]) ≤ rank rs (layerCode xs[j]) at hr
      change assign rs (layerCode xs[i]) = some r at rx
      change assign rs (layerCode xs[j]) = some r at ry
      simpa only [rank,rx,ry] using hr
    exact hbad (row_code_sound (hv _ (List.getElem_mem hi)) (hv _ (List.getElem_mem hj))
      (hrs rx) (hrs ry) hRank)
  have hpts : pts'.length ≤ pts.length := by
    let zs := pts'.map layerCode
    have hnd : xs.Nodup := hb.imp (by
      intro p q hn he
      subst q
      apply hn
      rcases p with p | p
      · exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
      · cases p <;> simp [layerBelow,TwoArms.Embeds])
    have hn : zs.Nodup := by
      change (pts'.map layerCode).Pairwise (fun p q => p ≠ q)
      rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j hi hj hij he
      have hd : pts'.Nodup := hnd.sublist List.filter_sublist
      exact (List.pairwise_iff_getElem.mp hd) i j hi hj hij
        (code_injective (hv _ (List.mem_filter.mp (List.getElem_mem hi)).1)
          (hv _ (List.mem_filter.mp (List.getElem_mem hj)).1) he)
    have hcover : ∀ x∈zs, x∈pts := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      obtain ⟨hm,hnone⟩ := List.mem_filter.mp hp
      have he : row' p = none := by simpa using hnone
      rcases cover p hm with ⟨r,hr,ho⟩ | hmem
      · have hfalse := List.find?_eq_none.mp he r hr
        simp [ho] at hfalse
      · exact hmem
    let noneRow : Move → Option Unit := fun _ => none
    have hall : (zs.filter fun x => (noneRow x).isNone) = zs := by
      apply List.filter_eq_self.mpr
      simp [noneRow]
    have hh := RowCharging.exceptions_le_cover noneRow zs pts (by simpa only [hall] using hn)
      (fun x hx _ => hcover x hx)
    simpa only [RowCharging.exceptions,hall,zs,List.length_map] using hh
  have hk : RowCharging.exceptions row' xs ≤ pts.length := hpts
  apply RowCharging.final_budget_le _ rank' row' rs xs B _ hf strict _ _ hk
  · intro p hp r h
    exact List.mem_of_find?_eq_some h
  · intro p hp r h
    have hor := hrs h
    have hval := priv_LayerUpper_layer_code_valid (hv p hp)
    change rank rs (layerCode p) < size (layerCode p)
    change assign rs (layerCode p) = some r at h
    simp only [rank,h]
    generalize layerCode p = x at *
    cases r <;> cases x <;> simp [On,rowRank,Valid,size] at * <;> omega

theorem priv_LayerUpper_first_one_or_small (pre : List StandardPhase.Fork)
    (hf : layerFits 7 (pre.map Sum.inl)) (hb : layerBad (pre.map Sum.inl))
    (hv : ∀ p∈pre, LayerValid p) :
    7+pre.length ≤ 12 ∨ ∃ p ∈ pre, p.stem = 1 ∧ p.long ≤ 10 ∧ p.short ≤ 5 := by
  let P (p : StandardPhase.Fork) := 2 ≤ p.stem
  have long (ps : List StandardPhase.Fork) (hfit : layerFits 7 (ps.map Sum.inl))
      (hbad : layerBad (ps.map Sum.inl)) (hval : ∀ p∈ps, LayerValid p)
      (hlt : ∀ p∈ps, P p) : 7+ps.length ≤ 12 := by
    let cs := (ps.map Sum.inl).map layerCode
    have hh : Fits 6 (priv_LayerUpper_layerBlock::cs) := ⟨by decide,layerFit_map _ _ hfit⟩
    have m (x) (hx : x∈cs) : ∃ p∈ps, x = .fork p.stem p.long p.short := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      exact ⟨p,hp,rfl⟩
    have hvs (x) (hx : x∈ps.map Sum.inl) : layerValid x := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact hval p hp
    have he : Bad (priv_LayerUpper_layerBlock::cs) := by
      apply List.pairwise_cons.mpr
      refine ⟨?_, code_forks_bad _ hbad hvs ?_⟩
      · intro x hx h
        obtain ⟨p,hp,rfl⟩ := m x hx
        have ht := (hval p hp).2.1
        have hr := h.1
        change 3 ≤ p.stem at hr
        omega
      · intro x hx k
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
        simp
    have hv' (x) (hx : x∈priv_LayerUpper_layerBlock::cs) : Valid x := by
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [priv_LayerUpper_layerBlock,Valid]
      · obtain ⟨p,hp,rfl⟩ := m x hx
        exact ⟨(hval p hp).2.2.1,(hval p hp).2.2.2⟩
    have hL (x) (hx : x∈priv_LayerUpper_layerBlock::cs) : 2 ≤ (positiveCode x).stem := by
      rcases List.mem_cons.mp hx with rfl | hx
      · decide
      · obtain ⟨p,hp,rfl⟩ := m x hx
        exact hlt p hp
    have hp' (x) (hx : x∈priv_LayerUpper_layerBlock::cs) : Positive x := by
      cases x with
      | chain h => exact False.elim (by have h := hL _ hx; simp [positiveCode] at h)
      | fork t a b => have h := hL _ hx; simp [Positive,positiveCode] at *; omega
    simpa [cs,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using long_length_le _ hh he hv' hp' hL
  let D (p : StandardPhase.Fork) : Decidable (P p) := inferInstanceAs (Decidable (2 ≤ p.stem))
  letI : DecidablePred P := D
  rcases StandardEarly.split_at_first P pre with hall | ⟨xs,p,ys,rfl,hxs,hp⟩
  · exact Or.inl (long pre hf hb hv hall)
  · have v := hv p (by simp)
    have hfit := (layerFit_append 7 (xs.map Sum.inl) (.inl p :: ys.map Sum.inl)).mp (by simpa using hf)
    have hbad := (List.pairwise_append.mp (show layerBad (xs.map Sum.inl ++ (.inl p :: ys.map Sum.inl)) by simpa using hb)).1
    have hh := long xs hfit.1 hbad (fun x hx => hv x (by simp [hx])) hxs
    have hsz : StandardPhase.size p ≤ 7+xs.length := by
      simpa [layerCode, StandardEarly.size, StandardPhase.size] using hfit.2.1
    have hp' : p.stem = 1 := by simp [P] at hp; have := v.1; omega
    refine Or.inr ⟨p,by simp,hp',?_,?_⟩ <;>
      have hshort := v.2.2.1 <;> have hsort := v.2.2.2 <;>
      simp only [StandardPhase.size] at hsz <;> omega

theorem priv_LayerUpper_layer_early (pre : List StandardPhase.Fork) (A b : Nat) (tail : List LayerMove)
    (hf : layerFits 7 (pre.map Sum.inl ++ .inr (.fork A b) :: tail))
    (hb : layerBad (pre.map Sum.inl ++ .inr (.fork A b) :: tail))
    (hv : ∀ p ∈ pre.map Sum.inl ++ .inr (.fork A b) :: tail, layerValid p)
    (hC : 7+pre.length ≤ 49) :
    7+(pre.map Sum.inl ++ (Sum.inr (TwoArms.Move.fork A b) : LayerMove) :: tail).length ≤ 844424930131964 := by
  obtain ⟨fp,ft⟩ := (layerFit_append ..).mp hf
  simp only [List.length_map] at ft
  obtain ⟨bp,bt,cross⟩ := List.pairwise_append.mp hb
  have vp (p) (hm : p∈pre) := hv (.inl p) (List.mem_append_left _ (List.mem_map.mpr ⟨p,hm,rfl⟩))
  have vt (p) (hm : p∈tail) := hv p (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
  have hvp : 1 ≤ b ∧ b ≤ A := hv (.inr (.fork A b)) (List.mem_append_right _ List.mem_cons_self)
  have pvfit : 1+A+b ≤ 7+pre.length := ft.1
  have pivot := priv_LayerUpper_first_one_or_small pre fp bp vp
  let rs := (longRows 1 4 ++ longRows 2 4) ++ (.chains :: longRows 0 (b-1))
  let pts := box [1,2] 10 10 ++ box [0] 48 48
  have cov (p) (hp : p∈tail) : Covered rs pts (layerCode p) := by
    have hbad := (List.pairwise_cons.mp bt).1 p hp
    rcases p with p | p
    · have hvalid := vt (.inl p) hp
      have ht : p.stem=1 ∨ p.stem=2 := by have a := hvalid.1; have d := hvalid.2.1; omega
      have cut : ∃ L S, L ≤ 10 ∧ S ≤ 5 ∧ ¬(L ≤ p.long ∧ S ≤ p.short) := by
        rcases pivot with hc | ⟨q,hq,hq1,hql,hqs⟩
        · refine ⟨A,b,by omega,by omega,fun h => hbad (Or.inl h)⟩
        · refine ⟨q.long,q.short,hql,hqs,?_⟩
          intro h
          have h1 := hvalid.1
          exact cross (.inl q) (List.mem_map.mpr ⟨q,hq,rfl⟩) (.inl p) (List.mem_cons_of_mem _ hp)
            ⟨by omega,h.1,h.2⟩
      obtain ⟨L,S,hL,hS,hn⟩ := cut
      have hs := small_pivot_cover 0 L S p.stem p.long p.short (by omega) hL hS
        (priv_LayerUpper_layer_code_valid hvalid) (fun h => hn h.2)
      refine covered_mono (rs':=rs) (ps':=pts) ?_ ?_ hs
      · intro r hr
        apply List.mem_append_left
        rcases ht with e | e
        · exact List.mem_append_left _ (e ▸ hr)
        · exact List.mem_append_right _ (e ▸ hr)
      · intro z hz
        simp only [box,List.mem_flatMap] at hz
        obtain ⟨t,ht',hz'⟩ := hz
        apply List.mem_append_left
        simp only [box,List.mem_flatMap]
        refine ⟨t,?_,hz'⟩
        have e : t = p.stem := by simpa using ht'
        rw [e]
        simpa using ht
    · cases p with
      | chain h => exact Or.inl ⟨.chains,by simp [rs],by simp [On,layerCode]⟩
      | fork x y =>
        have hv' : 1 ≤ y ∧ y ≤ x := vt (.inr (.fork x y)) hp
        change ¬(A ≤ x ∧ b ≤ y) at hbad
        by_cases he : y < b
        · exact Or.inl ⟨.long 0 y,List.mem_append_right _ (List.mem_cons_of_mem _
            (mem_longRows hv'.1 (by omega))),by simp [On,layerCode]⟩
        · exact Or.inr (List.mem_append_right _ (mem_box (by simp) (by omega) (by omega)))
  have h := priv_LayerUpper_cover_layer rs pts tail (7+pre.length+1) ft.2 (List.pairwise_cons.mp bt).2 vt cov
  have hr : rs.length ≤ 32 := by simp [rs,longRows]; omega
  have hpt : pts.length = 2504 := by simp [pts,box_length]
  have hlim := Nat.le_trans h (Nat.mul_le_mul (show 7+pre.length+1+pts.length ≤ 2554 by omega)
    (Nat.pow_le_pow_right (by decide) hr))
  simp only [List.length_append,List.length_cons,List.length_map]
  exact Nat.le_trans (by omega : 7+(pre.length+(tail.length+1)) ≤ 2554*2^32) (by decide)

theorem priv_LayerUpper_layer_chain (B h : Nat) (xs : List LayerMove) (hB : B ≤ 95)
    (hf : layerFits B (.inr (.chain h)::xs)) (hb : layerBad (.inr (.chain h)::xs))
    (hv : ∀ q∈xs, layerValid q) : B+1+xs.length ≤ 844424930131964 := by
  have hh : h ≤ B := hf.1
  let ps := chainPoints 95 ++ box [0,1,2] 95 95
  have cov : ∀ q∈xs, Covered [] ps (layerCode q) := by
    intro q hq
    have v := hv q hq
    have hn := (List.pairwise_cons.mp hb).1 q hq
    apply Or.inr
    rcases q with q | q
    · have ht := v.1
      have ht' := v.2.1
      have ha := v.2.2.2
      change ¬ h ≤ q.long+2 at hn
      exact List.mem_append_right _ (mem_box (by simp; omega) (by omega) (by omega))
    · cases q with
      | chain k =>
        change ¬ h ≤ k at hn
        exact List.mem_append_left _ (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩)
      | fork a b =>
        change ¬ h ≤ a+1 at hn
        have ha : b ≤ a := v.2
        exact List.mem_append_right _ (mem_box (by simp) (by omega) (by omega))
  have hu := priv_LayerUpper_cover_layer [] ps xs (B+1) hf.2 (List.pairwise_cons.mp hb).2 hv cov
  simp [ps,chainPoints,box_length] at hu
  omega

theorem layer_upper (xs : List LayerMove) (hf : layerFits 7 xs) (hb : layerBad xs)
    (hv : ∀ q∈xs, layerValid q) : 7+xs.length ≤ 844424930131964 := by
  rcases layer_split xs with ⟨pre,rfl⟩ | ⟨pre,q,tail,rfl⟩
  · have h := layerPrefixFits _ hf hb hv (by
      intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      rfl)
    omega
  · by_cases h : 50 ≤ 7+pre.length
    · exact late_layer pre (.inr q::tail) hf hb hv h
    · cases q with
      | fork a b => exact priv_LayerUpper_layer_early pre a b tail hf hb hv (by omega)
      | chain k =>
        have hs := ((layerFit_append ..).mp hf).2
        simp only [List.length_map] at hs
        have hu := priv_LayerUpper_layer_chain (7+pre.length) k tail (by omega) hs (List.pairwise_append.mp hb).2.1
          (fun p hp => hv p (List.mem_append_right _ (List.mem_cons_of_mem _ hp)))
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hu

theorem combOuter_upper (xs : List RootedTree)
    (hs : ∀ t∈xs, ¬ Embeds starTree t) (hf : ∀ t∈xs, ¬ Embeds (forkTree 2 0 0) t)
    (hc : ∀ t∈xs, ¬ Embeds (comb 0 0 1) t)
    (fit : RowCharging.Fits (fun t => t.vertices.length) 7 xs)
    (bad : xs.Pairwise (fun a b => ¬ Embeds a b)) : 7+xs.length ≤ 844424930131964 := by
  obtain ⟨ys,hlen,hfit,hbad,hv⟩ := layer_model xs 7
    (fun t ht => combOuter_model t (hs t ht) (hf t ht) (hc t ht)) fit bad
  simpa [hlen] using layer_upper ys hfit hbad hv

end WeakTree3.DepthOneOpening

/-! === DepthOneProgress === -/
namespace WeakTree3.DepthOneOpening

/-- Every normalized third move of the depth-one opening is bounded. -/
theorem after_depthOne_upper (xs : List RootedTree)
    (bad : (starTree :: forkTree 2 0 0 :: xs).Pairwise (fun a b => ¬ Embeds a b))
    (fit : RowCharging.Fits (fun t => t.vertices.length) 6 xs) :
    6+xs.length ≤ 844424930131964 := by
  cases xs with
  | nil => decide
  | cons t tail =>
    have hs := (List.pairwise_cons.mp bad).1
    have hrest := (List.pairwise_cons.mp bad).2
    have hd := (List.pairwise_cons.mp hrest).1
    have hb := (List.pairwise_cons.mp hrest).2
    have hst : ∀ t ∈ tail, ¬ Embeds starTree t := fun z hm =>
      hs z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    have hdt : ∀ t ∈ tail, ¬ Embeds (forkTree 2 0 0) t := fun z hm =>
      hd z (List.mem_cons_of_mem _ hm)
    obtain ⟨s, hea⟩ := third_embeds_representative t
      (hs t (by simp)) (hd t List.mem_cons_self) fit.1
    have hav : ∀ t ∈ tail, ¬ Embeds s.tree t := fun z hm he =>
      (List.pairwise_cons.mp hb).1 z hm (embeds_trans hea he)
    have hbt := (List.pairwise_cons.mp hb).2
    have ft := fit.2
    have hu : 7+tail.length ≤ 844424930131964 := by
      cases s with
      | chain => have h := chainThird_upper tail hst hdt hav ft hbt; omega
      | rootLong => have h := rootLong_upper tail hst hdt hav ft hbt; omega
      | rootBalanced => have h := rootBalanced_upper tail hst hdt hav ft hbt; omega
      | childLong => have h := childLong_upper tail hst hdt hav ft hbt; omega
      | combOuter => exact combOuter_upper tail hst hdt hav ft hbt
      | combInner => exact CherryModel.tree_upper tail hst hdt hav ft hbt
      | childBalanced =>
        obtain ⟨ys,hlen,hfit,hbad,hv⟩ := depthTail_transport tail 7 hst hdt hav ft hbt
        have h := DepthTail.final_budget_upper ys hfit hbad hv
        omega
    simp only [List.length_cons]
    omega

end WeakTree3.DepthOneOpening

/-! === StarSmallOpenings === -/
namespace WeakTree3.StarSmallOpenings

/-- The star exclusion forces at most two distinct immediate children. -/
theorem no_three_children {t : RootedTree} (hs : ¬ Embeds starTree t) {p : Address}
    {i j k : Nat} (hi : p ++ [i] ∈ t.vertices) (hj : p ++ [j] ∈ t.vertices)
    (hk : p ++ [k] ∈ t.vertices) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  have hp := t.prefixClosed _ _ hi (List.prefix_append p [i])
  apply hs (star_embeds_of_meet3 hp hi hj hk ?_ ?_ ?_)
  all_goals exact ⟨meet_diverge (l:=[]) (r:=[]) (by assumption),
    by intro h; have := congrArg List.length h; simp at this,
    by intro h; have := congrArg List.length h; simp at this⟩

noncomputable def bit (t : RootedTree) (p : Address) (i : Nat) : Nat := by
  classical
  exact if ∃ j, j < i ∧ p ++ [j] ∈ t.vertices then 1 else 0

theorem priv_StarSmallOpenings_bit_bound (t : RootedTree) (p : Address) (i : Nat) : bit t p i ≤ 1 := by
  unfold bit
  split <;> omega

theorem priv_StarSmallOpenings_bit_ne_of_lt {t : RootedTree} (hs : ¬ Embeds starTree t) {p : Address}
    {i j : Nat} (hi : p ++ [i] ∈ t.vertices) (hj : p ++ [j] ∈ t.vertices)
    (hij : i < j) : bit t p i ≠ bit t p j := by
  classical
  have h₁ : ¬ ∃ k, k < i ∧ p ++ [k] ∈ t.vertices := by
    rintro ⟨k, hki, hk⟩
    exact no_three_children hs hk hi hj (by omega) (by omega) (by omega)
  have h₂ : ∃ k, k < j ∧ p ++ [k] ∈ t.vertices := ⟨i, hij, hi⟩
  simp [bit, h₁, h₂]

theorem priv_StarSmallOpenings_bit_ne {t : RootedTree} (hs : ¬ Embeds starTree t) {p : Address}
    {i j : Nat} (hi : p ++ [i] ∈ t.vertices) (hj : p ++ [j] ∈ t.vertices)
    (hij : i ≠ j) : bit t p i ≠ bit t p j := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact priv_StarSmallOpenings_bit_ne_of_lt hs hi hj h
  · exact Ne.symm (priv_StarSmallOpenings_bit_ne_of_lt hs hj hi h)

noncomputable def encodeFrom (t : RootedTree) (p : Address) : Address → Address
  | [] => []
  | i :: xs => bit t p i :: encodeFrom t (p ++ [i]) xs

noncomputable def encode (t : RootedTree) (x : Address) : Address := encodeFrom t [] x

theorem priv_StarSmallOpenings_encodeFrom_append (t : RootedTree) (p x y : Address) :
    encodeFrom t p (x ++ y) = encodeFrom t p x ++ encodeFrom t (p ++ x) y := by
  induction x generalizing p with
  | nil => simp [encodeFrom]
  | cons i xs ih => simp [encodeFrom, ih, List.append_assoc]

theorem priv_StarSmallOpenings_encode_append (t : RootedTree) (x y : Address) :
    encode t (x ++ y) = encode t x ++ encodeFrom t x y := by
  simpa [encode] using priv_StarSmallOpenings_encodeFrom_append t [] x y

theorem priv_StarSmallOpenings_encodeFrom_length (t : RootedTree) (p x : Address) :
    (encodeFrom t p x).length = x.length := by
  induction x generalizing p with
  | nil => rfl
  | cons i xs ih => simp [encodeFrom, ih]

@[simp] theorem encode_length (t : RootedTree) (x : Address) : (encode t x).length = x.length :=
  priv_StarSmallOpenings_encodeFrom_length t [] x

theorem priv_StarSmallOpenings_encodeFrom_bit (t : RootedTree) (p x : Address) :
    ∀ b ∈ encodeFrom t p x, b ≤ 1 := by
  induction x generalizing p with
  | nil => simp [encodeFrom]
  | cons i xs ih =>
    simp only [encodeFrom, List.mem_cons]
    rintro b (rfl | hb)
    · exact priv_StarSmallOpenings_bit_bound _ _ _
    · exact ih _ _ hb

theorem encode_binary (t : RootedTree) (x : Address) : ∀ b ∈ encode t x, b ≤ 1 :=
  priv_StarSmallOpenings_encodeFrom_bit t [] x

theorem priv_StarSmallOpenings_encode_ancestor (t : RootedTree) {x y : Address} (h : Ancestor x y) :
    Ancestor (encode t x) (encode t y) := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨encodeFrom t x z, (priv_StarSmallOpenings_encode_append t x z).symm⟩

theorem priv_StarSmallOpenings_split_meet {w x y : Address} (h : StrictMeet w x y) :
    ∃ i j xs ys, i ≠ j ∧ x = w ++ i :: xs ∧ y = w ++ j :: ys := by
  obtain ⟨xs, hx⟩ := h.1.1
  obtain ⟨ys, hy⟩ := h.1.2.1
  cases xs with
  | nil => exact False.elim (h.2.1 (by simpa using hx))
  | cons i xs =>
    cases ys with
    | nil => exact False.elim (h.2.2 (by simpa using hy))
    | cons j ys =>
      refine ⟨i,j,xs,ys,?_,hx.symm,hy.symm⟩
      intro he
      subst j
      have hpre := h.1.2.2 (w ++ [i]) ⟨xs, by simpa using hx⟩ ⟨ys, by simpa using hy⟩
      have hlen := ancestor_length hpre
      simp at hlen
      omega

theorem priv_StarSmallOpenings_encode_meet {t : RootedTree} (hs : ¬ Embeds starTree t) {w x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hm : Meet w x y) :
    Meet (encode t w) (encode t x) (encode t y) := by
  by_cases h₁ : w = x
  · subst x
    exact meet_of_ancestor (priv_StarSmallOpenings_encode_ancestor t hm.2.1)
  by_cases h₂ : w = y
  · subst y
    exact meet_comm (meet_of_ancestor (priv_StarSmallOpenings_encode_ancestor t hm.1))
  obtain ⟨i,j,xs,ys,hij,rfl,rfl⟩ := priv_StarSmallOpenings_split_meet ⟨hm,h₁,h₂⟩
  have hi := t.prefixClosed _ _ hx (show Ancestor (w++[i]) (w++i::xs) from ⟨xs, by simp⟩)
  have hj := t.prefixClosed _ _ hy (show Ancestor (w++[j]) (w++j::ys) from ⟨ys, by simp⟩)
  rw [priv_StarSmallOpenings_encode_append, priv_StarSmallOpenings_encode_append]
  exact meet_diverge (priv_StarSmallOpenings_bit_ne hs hi hj hij)

theorem priv_StarSmallOpenings_encode_inj {t : RootedTree} (hs : ¬ Embeds starTree t) {x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (he : encode t x = encode t y) : x = y := by
  obtain ⟨w, hw⟩ := meet_exists x y
  have hm := priv_StarSmallOpenings_encode_meet hs hx hy hw
  rw [he] at hm
  have hw' := meet_unique hm (meet_of_ancestor (ancestor_refl _))
  have hl : w.length = y.length := by simpa only [encode_length] using congrArg List.length hw'
  have hl' : x.length = y.length := by simpa only [encode_length] using congrArg List.length he
  exact (ancestor_eq_of_length hw.1 (hl.trans hl'.symm)).symm.trans
    (ancestor_eq_of_length hw.2.1 hl)

theorem priv_StarSmallOpenings_encode_reflects_ancestor {t : RootedTree} (hs : ¬ Embeds starTree t) {x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (he : Ancestor (encode t x) (encode t y)) : Ancestor x y := by
  obtain ⟨w,hw⟩ := meet_exists x y
  have e := meet_unique (priv_StarSmallOpenings_encode_meet hs hx hy hw) (meet_of_ancestor he)
  have hmp := t.prefixClosed _ _ hx hw.1
  have h := priv_StarSmallOpenings_encode_inj hs hmp hx e
  simpa [h] using hw.2.1

theorem priv_StarSmallOpenings_embed_refl (t : RootedTree) : Embeds t t :=
  ⟨id, fun _ _ e => e, fun _ _ _ h => h⟩

/-- Encoding trees and recovering a common ancestor of the encoded points. -/
noncomputable def normalize (t : RootedTree) (hs : ¬ Embeds starTree t) : RootedTree where
  vertices := t.vertices.map (encode t)
  nodup := by
    change (t.vertices.map (encode t)).Pairwise (fun x y => x ≠ y)
    rw [List.pairwise_map]
    exact t.nodup.imp_of_mem (fun hx hy hn he => hn (priv_StarSmallOpenings_encode_inj hs hx hy he))
  root := List.mem_map.mpr ⟨[], t.root, rfl⟩
  prefixClosed := by
    intro u v hv huv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    let w := x.take u.length
    have hl : u.length ≤ x.length := by simpa only [encode_length] using ancestor_length huv
    have hw : Ancestor w x := List.take_prefix _ _
    refine List.mem_map.mpr ⟨w,t.prefixClosed _ _ hx hw,?_⟩
    apply ancestor_eq_of_length (ancestor_of_prefix_length (priv_StarSmallOpenings_encode_ancestor t hw) huv (by simp [w, Nat.min_le_left]))
    simp [w, Nat.min_eq_left hl]

/-- The encoding is a size-preserving embedding both ways. -/
theorem normalize_shape (t : RootedTree) (hs : ¬ Embeds starTree t) : SameShape (normalize t hs) t := by
  have hlen : (normalize t hs).vertices.length = t.vertices.length := List.length_map _
  have he : Embeds t (normalize t hs) := by
    let f (x : Node t) : Node (normalize t hs) := ⟨encode t x.val,List.mem_map.mpr ⟨x.val,x.property,rfl⟩⟩
    refine ⟨f,fun x y e => Subtype.ext (priv_StarSmallOpenings_encode_inj hs x.property y.property (congrArg Subtype.val e)),?_⟩
    intro w x y hm
    exact priv_StarSmallOpenings_encode_meet hs x.property y.property hm
  exact ⟨hlen, embeds_reverse_of_size_eq he hlen.symm, he⟩

/-- All binary addresses of length at most `d`, including the root. -/
def addresses : Nat → List Address
  | 0 => [[]]
  | d+1 => [] :: (addresses d).map (0 :: ·) ++ (addresses d).map (1 :: ·)

theorem mem_addresses (d : Nat) (x : Address) : x ∈ addresses d ↔
    x.length ≤ d ∧ ∀ a ∈ x, a ≤ 1 := by
  induction d generalizing x with
  | zero => cases x <;> simp [addresses]
  | succ d ih =>
    cases x with
    | nil => simp [addresses]
    | cons a x =>
      simp only [addresses, List.mem_cons, List.mem_append, List.mem_map, List.cons_ne_nil,
        false_or, List.cons.injEq, List.length_cons]
      constructor
      · intro h
        rcases h with ⟨w,hw,ha,rfl⟩ | ⟨w,hw,ha,rfl⟩ <;> subst a <;>
          refine ⟨Nat.succ_le_succ ((ih _).mp hw).1, ?_⟩ <;>
          intro b hb <;> rcases hb with rfl | hb <;> first | decide | exact ((ih _).mp hw).2 b hb
      · rintro ⟨hlen,h⟩
        have ha := h a (Or.inl rfl)
        have hx : x ∈ addresses d := (ih x).mpr ⟨by omega, fun b hb => h b (Or.inr hb)⟩
        have h' : a = 0 ∨ a = 1 := by omega
        rcases h' with rfl | rfl
        · exact Or.inl ⟨x,hx,rfl,rfl⟩
        · exact Or.inr ⟨x,hx,rfl,rfl⟩

/-- Boolean membership vectors of a fixed length. -/
def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (vectors n).map (false :: ·) ++ (vectors n).map (true :: ·)

theorem mem_vectors {n : Nat} {xs : List Bool} : xs ∈ vectors n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [vectors]
  | succ n ih =>
    cases xs with
    | nil => simp [vectors]
    | cons b xs => cases b <;> simp [vectors, ih]

theorem length_vectors (n : Nat) : (vectors n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vectors, ih, Nat.pow_succ, Nat.mul_two]

theorem priv_StarSmallOpenings_map_agree_of_mem {α β : Type} (f g : α → β) {u : List α}
    (he : u.map f = u.map g) {x : α} (hx : x ∈ u) : f x = g x := by
  induction u with
  | nil => simp at hx
  | cons a u ih =>
    obtain ⟨ea,eu⟩ := List.cons.inj he
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ea
    · exact ih eu hx

theorem priv_StarSmallOpenings_embeds_of_subset {s t : RootedTree} (h : s.vertices ⊆ t.vertices) : Embeds s t := by
  refine ⟨fun x => ⟨x.val,h x.property⟩, ?_, fun _ _ _ k => k⟩
  intro x y e
  exact Subtype.ext (congrArg (fun z : Node t => z.val) e)

noncomputable def shallowCode (t : RootedTree) (hs : ¬ Embeds starTree t) : List Bool :=
  (addresses 3).map (fun a => decide (a ∈ (normalize t hs).vertices))

theorem priv_StarSmallOpenings_normalized_bound (t : RootedTree) (hs : ¬ Embeds starTree t)
    (hc : ¬ Embeds (chainTree 4) t) {a : Address} (ha : a ∈ (normalize t hs).vertices) :
    a ∈ addresses 3 := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have hl : x.length < 4 := by
    exact Nat.lt_of_not_ge (fun h => hc (chainTree_embeds_tree_iff.mpr ⟨x,hx,h⟩))
  exact (mem_addresses _ _).mpr ⟨by simpa only [encode_length] using (show x.length ≤ 3 by omega), encode_binary _ _⟩

theorem priv_StarSmallOpenings_shallowCode_eq_embeds {s t : RootedTree}
    (hs : ¬ Embeds starTree s) (ht : ¬ Embeds starTree t)
    (hsc : ¬ Embeds (chainTree 4) s) (e : shallowCode s hs = shallowCode t ht) : Embeds s t := by
  apply (sameShape_embeds_iff (normalize_shape s hs) (normalize_shape t ht)).mp
  apply priv_StarSmallOpenings_embeds_of_subset
  intro a ha
  have h := priv_StarSmallOpenings_map_agree_of_mem _ _ e (priv_StarSmallOpenings_normalized_bound s hs hsc ha)
  exact of_decide_eq_true (h.symm.trans (decide_eq_true ha))

theorem priv_StarSmallOpenings_nodup_length_subset {α : Type} [DecidableEq α] {xs ys : List α} (hn : xs.Nodup)
    (hsub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xt ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    have hm := hsub (List.mem_cons_self : x ∈ x :: xt)
    have hb := ih ht (ys := ys.erase x) (fun y hy =>
      (List.mem_erase_of_ne (by intro he; exact hx (he ▸ hy))).mpr (hsub (List.mem_cons_of_mem _ hy)))
    have hl := List.length_erase_of_mem hm
    have hp := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

/-- The tail after the star and the five-vertex chain is bounded independently of its budgets. -/
theorem after_chain_upper (xs : List RootedTree)
    (hbad : (starTree :: chainTree 4 :: xs).Pairwise (fun s t => ¬ Embeds s t)) :
    6 + xs.length ≤ 32774 := by
  have hstar := (List.pairwise_cons.mp hbad).1
  have hchain := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).1
  have htail := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).2
  let code (x : {s // s ∈ xs}) := shallowCode x.val (hstar _ (List.mem_cons_of_mem _ x.property))
  let codes := xs.attach.map code
  have hnod : codes.Nodup := by
    change (xs.attach.map code).Pairwise (fun a b => a ≠ b)
    rw [List.pairwise_map]
    have hd : xs.attach.Pairwise (fun a b => ¬ Embeds a.val b.val) := by
      have h : (xs.attach.map Subtype.val).Pairwise (fun a b => ¬ Embeds a b) := by simpa using htail
      exact List.pairwise_map.mp h
    refine hd.imp ?_
    intro a b he eq
    exact he (priv_StarSmallOpenings_shallowCode_eq_embeds _ _ (hchain a.val a.property) eq)
  have hlen := priv_StarSmallOpenings_nodup_length_subset (ys := vectors 15) hnod (by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    apply mem_vectors.mpr
    change ((addresses 3).map _).length = 15
    rw [List.length_map]
    decide)
  simp [codes, length_vectors] at hlen
  omega

/-- A vertex with two distinct immediate children. -/
def Branch (t : RootedTree) (w : Address) : Prop :=
  ∃ i j : Nat, i ≠ j ∧ w ++ [i] ∈ t.vertices ∧ w ++ [j] ∈ t.vertices

theorem priv_StarSmallOpenings_branch_of_strictMeet {t : RootedTree} {w x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hm : StrictMeet w x y) : Branch t w := by
  obtain ⟨i,j,p,q,hij,rfl,rfl⟩ := priv_StarSmallOpenings_split_meet hm
  exact ⟨i,j,hij, t.prefixClosed _ _ hx ⟨p, by simp⟩, t.prefixClosed _ _ hy ⟨q, by simp⟩⟩

theorem priv_StarSmallOpenings_min_branch {t : RootedTree} (h : ∃ p, Branch t p) :
    ∃ w, Branch t w ∧ ∀ p, Branch t p → w.length ≤ p.length := by
  let A (n : Nat) := ∃ w, Branch t w ∧ w.length = n
  have ex : ∃ n, A n := by obtain ⟨p,hp⟩ := h; exact ⟨p.length,p,hp,rfl⟩
  exact Nat.strongRecOn (motive := fun n => A n → ∃ w, Branch t w ∧ ∀ p, Branch t p → w.length ≤ p.length)
    (Classical.choose ex) (fun n ih hn => by
      by_cases hlt : ∃ j, j < n ∧ A j
      · obtain ⟨j,hj,hAj⟩ := hlt
        exact ih j hj hAj
      · obtain ⟨w,hw,rfl⟩ := hn
        exact ⟨w,hw,fun p hp => Nat.le_of_not_gt (fun ht => hlt ⟨p.length,ht,p,hp,rfl⟩)⟩)
    (Classical.choose_spec ex)

theorem priv_StarSmallOpenings_branch_mem {t : RootedTree} {w : Address} (h : Branch t w) : w ∈ t.vertices := by
  obtain ⟨i,_,_,hi,_⟩ := h
  exact t.prefixClosed _ _ hi (List.prefix_append _ _)

theorem priv_StarSmallOpenings_comparable_of_min_branch {t : RootedTree} {w x : Address}
    (hw : Branch t w) (hmin : ∀ p, Branch t p → w.length ≤ p.length) (hx : x ∈ t.vertices) :
    Ancestor x w ∨ Ancestor w x := by
  classical
  by_cases h : Ancestor x w ∨ Ancestor w x
  · exact h
  · obtain ⟨m, hm⟩ := meet_exists w x
    have e₁ : m ≠ w := fun e => h (Or.inr (e ▸ hm.2.1))
    have e₂ : m ≠ x := fun e => h (Or.inl (e ▸ hm.1))
    have hle := hmin _ (priv_StarSmallOpenings_branch_of_strictMeet (priv_StarSmallOpenings_branch_mem hw) hx ⟨hm,e₁,e₂⟩)
    have hb := ancestor_length hm.1
    exact False.elim (e₁ (ancestor_eq_of_length hm.1 (by omega)))

theorem priv_StarSmallOpenings_suffix_short {t : RootedTree} {w : Address} (hw : Branch t w)
    (hf : ¬ Embeds (forkTree 0 2 0) t) {u : Address} (hu : w ++ u ∈ t.vertices) : u.length ≤ 2 := by
  -- For a long suffix choose one of the two children in the other branch.
  cases u with
  | nil => simp
  | cons k v =>
    by_cases h : (k::v).length ≤ 2
    · exact h
    · obtain ⟨i,j,hij,hi,hj⟩ := hw
      have hb (l : Nat) (hl : l ≠ k) (hm : w ++ [l] ∈ t.vertices) : False := by
        apply hf (forkTree_embeds_of_witness ?_)
        exact ⟨w,w++k::v,w++[l],t.prefixClosed _ _ hm (List.prefix_append _ _), hu,hm,
          meet_diverge (l:=v) (r:=[]) (Ne.symm hl), Nat.zero_le _,by simp at h ⊢; omega,by simp⟩
      by_cases e : i = k
      · exact False.elim (hb j (by omega) hj)
      · exact False.elim (hb i e hi)

structure Core (t : RootedTree) where
  stem : Address
  mem : stem ∈ t.vertices
  comparable : ∀ x ∈ t.vertices, Ancestor x stem ∨ Ancestor stem x

/-- Embedding truncated stem paths and preserving an entire suffix above the pivot. -/
theorem priv_StarSmallOpenings_core_embeds {s t : RootedTree} (c : Core s) (d : Core t)
    (hle : c.stem.length ≤ d.stem.length)
    (hcore : ∀ u, c.stem ++ u ∈ s.vertices → d.stem ++ u ∈ t.vertices) : Embeds s t := by
  let F (x : Address) : Address := if x.length < c.stem.length then d.stem.take x.length
    else d.stem ++ x.drop c.stem.length
  have Fbelow {x : Address} (hx : x.length < c.stem.length) : F x = d.stem.take x.length := by
    simp [F,hx]
  have Fabove (u : Address) : F (c.stem ++ u) = d.stem ++ u := by
    have h : ¬ (c.stem ++ u).length < c.stem.length := by simp
    rw [show F (c.stem ++ u) = _ from if_neg h]
    simp [List.drop_left]
  have Flen (x : Address) : (F x).length =
      if x.length < c.stem.length then x.length else d.stem.length + (x.length - c.stem.length) := by
    by_cases h : x.length < c.stem.length
    · simp [F,h,Nat.min_eq_left (show x.length ≤ d.stem.length by omega)]
    · simp [F,h]
  have Fmem {x : Address} (hx : x ∈ s.vertices) : F x ∈ t.vertices := by
    rcases c.comparable x hx with h | h
    · by_cases hl : x.length < c.stem.length
      · rw [Fbelow hl]
        exact t.prefixClosed _ _ d.mem (List.take_prefix _ _)
      · have hh := ancestor_length h
        have e := ancestor_eq_of_length h (by omega)
        subst x
        simpa [F] using d.mem
    · obtain ⟨u,rfl⟩ := h
      rw [Fabove]
      exact hcore _ hx
  have atOrAbove {x : Address} (hx : x ∈ s.vertices) (hl : c.stem.length ≤ x.length) : Ancestor c.stem x := by
    rcases c.comparable x hx with h | h
    · have hh := ancestor_length h
      rw [ancestor_eq_of_length h (by omega)]
      exact ancestor_refl _
    · exact h
  have Fanc {x y : Address} (hx : x ∈ s.vertices) (hy : y ∈ s.vertices)
      (hxy : Ancestor x y) : Ancestor (F x) (F y) := by
    have hl := ancestor_length hxy
    by_cases hy' : y.length < c.stem.length
    · rw [Fbelow (by omega : x.length < c.stem.length), Fbelow hy']
      exact List.take_prefix_take_left hl
    · obtain ⟨u,rfl⟩ := atOrAbove hy (by omega)
      rw [Fabove]
      by_cases hx' : x.length < c.stem.length
      · rw [Fbelow hx']
        exact ancestor_trans (List.take_prefix _ _) (List.prefix_append _ _)
      · obtain ⟨v,rfl⟩ := atOrAbove hx (by omega)
        rw [Fabove]
        exact ancestor_append_cancel.mpr (ancestor_append_cancel.mp hxy)
  have Finj {x y : Address} (hx : x ∈ s.vertices) (hy : y ∈ s.vertices) (e : F x = F y) : x = y := by
    have el := congrArg List.length e
    rw [Flen x, Flen y] at el
    split at el <;> split at el
    · have hx' : Ancestor x c.stem := (c.comparable x hx).resolve_right (fun h => by
        have := ancestor_length h; omega)
      have hy' : Ancestor y c.stem := (c.comparable y hy).resolve_right (fun h => by
        have := ancestor_length h; omega)
      exact ancestor_eq_of_length (ancestor_of_prefix_length hx' hy' (by omega)) el
    · omega
    · omega
    · rcases c.comparable x hx with hx' | hx'
      · have hxe := ancestor_eq_of_length hx' (by have := ancestor_length hx'; omega)
        have hye : y = c.stem := by
          rcases c.comparable y hy with hy' | hy'
          · exact ancestor_eq_of_length hy' (by have := ancestor_length hx'; omega)
          · exact (ancestor_eq_of_length hy' (by have := ancestor_length hx'; omega)).symm
        exact hxe.trans hye.symm
      · rcases c.comparable y hy with hy' | hy'
        · have hye := ancestor_eq_of_length hy' (by have := ancestor_length hy'; omega)
          have hxe := ancestor_eq_of_length hx' (by have := ancestor_length hy'; omega)
          exact hxe.symm.trans hye.symm
        · obtain ⟨u,rfl⟩ := hx'
          obtain ⟨v,rfl⟩ := hy'
          rw [Fabove,Fabove] at e
          rw [List.append_cancel_left e]
  refine ⟨fun x => ⟨F x.val,Fmem x.property⟩,
    fun x y e => Subtype.ext (Finj x.property y.property (congrArg (fun z : Node t => z.val) e)), ?_⟩
  intro w x y hm
  change Meet (F w.val) (F x.val) (F y.val)
  by_cases h₁ : w.val = x.val
  · rw [h₁] at hm ⊢
    exact meet_of_ancestor (Fanc x.property y.property hm.2.1)
  by_cases h₂ : w.val = y.val
  · rw [h₂] at hm ⊢
    exact meet_comm (meet_of_ancestor (Fanc y.property x.property hm.1))
  have hx : Ancestor c.stem x.val := (c.comparable x.val x.property).resolve_left (fun hx => by
    rcases c.comparable y.val y.property with hy | hy
    · rcases Nat.le_total x.val.length y.val.length with h | h
      · exact strictMeet_not_ancestor ⟨hm,h₁,h₂⟩ (ancestor_of_prefix_length hx hy h)
      · exact strictMeet_not_ancestor (strictMeet_comm ⟨hm,h₁,h₂⟩) (ancestor_of_prefix_length hy hx h)
    · exact strictMeet_not_ancestor ⟨hm,h₁,h₂⟩ (ancestor_trans hx hy))
  have hy : Ancestor c.stem y.val := (c.comparable y.val y.property).resolve_left (fun hy =>
    strictMeet_not_ancestor (strictMeet_comm ⟨hm,h₁,h₂⟩) (ancestor_trans hy hx))
  have hw := hm.2.2 _ hx hy
  obtain ⟨p,hp⟩ := hw
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  change Meet (F w.val) (F x.val) (F y.val)
  rw [← hp, ← hu, ← hv, Fabove, Fabove, Fabove]
  rw [← hp, ← hu, ← hv] at hm
  exact meet_prepend ⟨ancestor_append_cancel.mp hm.1, ancestor_append_cancel.mp hm.2.1,
    fun z hz₁ hz₂ => ancestor_append_cancel.mp (hm.2.2 (c.stem++z)
        (ancestor_append_cancel.mpr hz₁) (ancestor_append_cancel.mpr hz₂))⟩

theorem priv_StarSmallOpenings_comparable_if_no_branch {t : RootedTree} (h : ¬ ∃ p, Branch t p)
    {x y : Address} (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) : Ancestor x y ∨ Ancestor y x := by
  obtain ⟨w, hw⟩ := meet_exists x y
  by_cases e₁ : w = x
  · exact Or.inl (e₁ ▸ hw.2.1)
  by_cases e₂ : w = y
  · exact Or.inr (e₂ ▸ hw.1)
  exact False.elim (h ⟨w,priv_StarSmallOpenings_branch_of_strictMeet hx hy ⟨hw,e₁,e₂⟩⟩)

noncomputable def coreChoice (t : RootedTree) : Core t := by
  classical
  by_cases h : ∃ p, Branch t p
  · let w := Classical.choose (priv_StarSmallOpenings_min_branch h)
    let hw := Classical.choose_spec (priv_StarSmallOpenings_min_branch h)
    exact ⟨w,priv_StarSmallOpenings_branch_mem hw.1,fun _ hx => priv_StarSmallOpenings_comparable_of_min_branch hw.1 hw.2 hx⟩
  · let w := Classical.choose (exists_leaf_above t.root)
    let hw := Classical.choose_spec (exists_leaf_above t.root)
    exact ⟨w,hw.1.1,fun _ hx => priv_StarSmallOpenings_comparable_if_no_branch h hx hw.1.1⟩

theorem priv_StarSmallOpenings_coreChoice_branch {t : RootedTree} (h : ∃ p, Branch t p) : Branch t (coreChoice t).stem := by
  classical
  simpa [coreChoice, h] using (Classical.choose_spec (priv_StarSmallOpenings_min_branch h)).1

theorem priv_StarSmallOpenings_coreChoice_leaf {t : RootedTree} (h : ¬ ∃ p, Branch t p) : IsLeaf t (coreChoice t).stem := by
  classical
  simpa [coreChoice, h] using (Classical.choose_spec (exists_leaf_above t.root)).1

theorem priv_StarSmallOpenings_child_bits {t : RootedTree} (bin : ∀ x ∈ t.vertices, ∀ b ∈ x, b ≤ 1)
    {w : Address} (hw : Branch t w) : w ++ [0] ∈ t.vertices ∧ w ++ [1] ∈ t.vertices := by
  obtain ⟨i,j,hij,hi,hj⟩ := hw
  have hb₁ := bin _ hi i (by simp)
  have hb₂ := bin _ hj j (by simp)
  have he : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨hi,hj⟩
  · exact ⟨hj,hi⟩

theorem priv_StarSmallOpenings_normalize_binary {t : RootedTree} (hs : ¬ Embeds starTree t) :
    ∀ x ∈ (normalize t hs).vertices, ∀ b ∈ x, b ≤ 1 := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact encode_binary _ _

def priv_StarSmallOpenings_deepTwo : List Address := [[0,0], [0,1], [1,0], [1,1]]

theorem priv_StarSmallOpenings_mem_deepTwo {x : Address} (hl : x.length = 2) (hb : ∀ i ∈ x, i ≤ 1) : x ∈ priv_StarSmallOpenings_deepTwo := by
  cases x with
  | nil => simp at hl
  | cons a x => cases x with
    | nil => simp at hl
    | cons b xs =>
      have e : xs = [] := by simpa using hl
      subst xs
      have ha := hb a (by simp)
      have hb' := hb b (by simp)
      have h₁ : a = 0 ∨ a = 1 := by omega
      have h₂ : b = 0 ∨ b = 1 := by omega
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

noncomputable def coreCode (t : RootedTree) : Option (List Bool) := by
  classical
  exact if ∃ p, Branch t p then some (priv_StarSmallOpenings_deepTwo.map fun u => decide ((coreChoice t).stem ++ u ∈ t.vertices)) else none

def priv_StarSmallOpenings_coreRows : List (Option (List Bool)) := none :: (vectors 4).map some

theorem priv_StarSmallOpenings_coreCode_mem (t : RootedTree) : coreCode t ∈ priv_StarSmallOpenings_coreRows := by
  classical
  unfold coreCode
  split
  · simp only [priv_StarSmallOpenings_coreRows,List.mem_cons,List.mem_map]
    exact Or.inr ⟨_,mem_vectors.mpr (List.length_map _),rfl⟩
  · exact List.mem_cons_self

theorem priv_StarSmallOpenings_coreCode_embeds {s t : RootedTree}
    (bin : ∀ x ∈ t.vertices, ∀ b ∈ x, b ≤ 1)
    (binS : ∀ x ∈ s.vertices, ∀ b ∈ x, b ≤ 1)
    (hs : ¬ Embeds (forkTree 0 2 0) s)
    (h : coreCode s = coreCode t) (hl : (coreChoice s).stem.length ≤ (coreChoice t).stem.length) :
    Embeds s t := by
  classical
  apply priv_StarSmallOpenings_core_embeds (coreChoice s) (coreChoice t) hl
  intro u hu
  by_cases hb : ∃ p, Branch s p
  · have ht : ∃ p, Branch t p := by
      by_cases hc : ∃ p, Branch t p
      · exact hc
      · simp [coreCode,hb,hc] at h
    have hv := priv_StarSmallOpenings_suffix_short (priv_StarSmallOpenings_coreChoice_branch hb) hs hu
    have hbi : ∀ i ∈ u, i ≤ 1 := fun i hi => binS _ hu i (List.mem_append.mpr (Or.inr hi))
    by_cases h₂ : u.length = 2
    · have hu' := priv_StarSmallOpenings_mem_deepTwo h₂ hbi
      simp only [coreCode, if_pos hb, if_pos ht, Option.some.injEq] at h
      have e := priv_StarSmallOpenings_map_agree_of_mem _ _ h hu'
      exact of_decide_eq_true (e.symm.trans (decide_eq_true hu))
    · cases u with
      | nil => simpa using (coreChoice t).mem
      | cons i us =>
        have e : us = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hv h₂; omega)
        subst us
        have hy := hbi i (by simp)
        have hi : i = 0 ∨ i = 1 := by omega
        rcases hi with rfl | rfl
        · exact (priv_StarSmallOpenings_child_bits bin (priv_StarSmallOpenings_coreChoice_branch ht)).1
        · exact (priv_StarSmallOpenings_child_bits bin (priv_StarSmallOpenings_coreChoice_branch ht)).2
  · have hw := priv_StarSmallOpenings_coreChoice_leaf hb
    have he := hw.2 _ hu (List.prefix_append _ _)
    have he' := congrArg List.length he
    have hn : u = [] := List.length_eq_zero_iff.mp (by simp only [List.length_append] at he'; omega)
    subst u
    simpa using (coreChoice t).mem

/-- The tail after the star and root fork with arms three and one. The coarse
17 rows (16 binary grandchild masks and the chains) are more than enough. -/
theorem after_root_fork_upper (xs : List RootedTree)
    (hbad : (starTree :: forkTree 0 2 0 :: xs).Pairwise (fun s t => ¬ Embeds s t))
    (hfit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 786432 := by
  classical
  have hstar := (List.pairwise_cons.mp hbad).1
  have hf := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).1
  have htail := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).2
  let norm (x : {s // s ∈ xs}) := normalize x.val (hstar _ (List.mem_cons_of_mem _ x.property))
  have shape (x : {s // s ∈ xs}) : SameShape (norm x) x.val := normalize_shape _ _
  let size (x : {s // s ∈ xs}) := x.val.vertices.length
  let rank (x : {s // s ∈ xs}) := (coreChoice (norm x)).stem.length
  let row (x : {s // s ∈ xs}) : Option (Option (List Bool)) := some (coreCode (norm x))
  have hb : xs.attach.Pairwise (fun a b => ¬ Embeds a.val b.val) := by
    have h : (xs.attach.map Subtype.val).Pairwise (fun a b => ¬ Embeds a b) := by simpa using htail
    exact List.pairwise_map.mp h
  have hFit : RowCharging.Fits size 6 xs.attach := by
    have eq : xs.attach.map (fun x => x.val) = xs := List.attach_map_subtype_val xs
    have aux {α β : Type} (size : β → Nat) (f : α → β) (B : Nat) (ys : List α) :
        RowCharging.Fits size B (ys.map f) → RowCharging.Fits (fun x => size (f x)) B ys := by
      induction ys generalizing B with
      | nil => simp [RowCharging.Fits]
      | cons x ys ih => exact fun h => ⟨h.1,ih _ h.2⟩
    exact aux _ Subtype.val _ _ (eq.symm ▸ hfit)
  have hr (x y : {s // s ∈ xs}) (r : Option (List Bool))
      (hx : row x = some r) (hy : row y = some r) (hl : rank x ≤ rank y) : Embeds x.val y.val := by
    have hc : coreCode (norm x) = coreCode (norm y) :=
      Option.some.inj (hx.trans hy.symm)
    have hx' : ¬ Embeds (forkTree 0 2 0) (norm x) := fun h => hf _ x.property (embeds_trans h (shape x).2.1)
    exact (sameShape_embeds_iff (shape x) (shape y)).mp
      (priv_StarSmallOpenings_coreCode_embeds (priv_StarSmallOpenings_normalize_binary _) (priv_StarSmallOpenings_normalize_binary _) hx' hc hl)
  have hRank (x : {s // s ∈ xs}) : rank x < size x := by
    have h := size_le_of_embeds (chainTree_embeds_tree_iff.mpr
      ⟨(coreChoice (norm x)).stem, (coreChoice (norm x)).mem, Nat.le_refl _⟩ :
      Embeds (chainTree (rank x)) (norm x))
    rw [chainTree_size, (shape x).1] at h
    exact h
  have hl := RowCharging.final_budget_le_of_cover size rank row
    (fun a b => Embeds a.val b.val) priv_StarSmallOpenings_coreRows [] xs.attach 6 hFit hb (fun _ => priv_StarSmallOpenings_embed_refl _) hr
    (fun x _ r h => by have e : coreCode (norm x) = r := Option.some.inj h; rw [← e]; exact priv_StarSmallOpenings_coreCode_mem _)
    (fun x _ _ _ => hRank x) (fun x _ h => by simp [row] at h)
  have hrows : 6 * 2 ^ priv_StarSmallOpenings_coreRows.length = 786432 := by decide
  simp only [List.length_nil, Nat.add_zero, List.length_attach, hrows] at hl
  exact hl

end WeakTree3.StarSmallOpenings

/-! === StarCherryOpening === -/
/-! Structural restrictions after the star and the one-stem fork with arms
of length two and one. -/
namespace WeakTree3.StarCherryOpening
open StarSmallOpenings

/-- Every branch at positive depth must be a cherry. -/
theorem nonroot_branch_suffix_le_one {t : RootedTree} {w u : Address}
    (hf : ¬ Embeds (forkTree 1 1 0) t) (hdepth : 1 ≤ w.length)
    (hw : Branch t w) (hu : w ++ u ∈ t.vertices) : u.length ≤ 1 := by
  cases u with
  | nil => simp
  | cons k v =>
    by_cases h : (k::v).length ≤ 1
    · exact h
    · obtain ⟨i,j,hij,hi,hj⟩ := hw
      have hb (l : Nat) (hl : l ≠ k) (hm : w ++ [l] ∈ t.vertices) : False := by
        apply hf (forkTree_embeds_of_witness ?_)
        exact ⟨w,w++k::v,w++[l],t.prefixClosed _ _ hm (List.prefix_append _ _), hu,hm,
          meet_diverge (l:=v) (r:=[]) (Ne.symm hl), hdepth,
          by simp only [List.length_cons,List.length_append] at h ⊢; omega,by simp⟩
      by_cases e : i = k
      · exact False.elim (hb j (by omega) hj)
      · exact False.elim (hb i e hi)

theorem priv_StarCherryOpening_branch_of_meet {t : RootedTree} {w x y : Address}
    (hx : x ∈ t.vertices) (hy : y ∈ t.vertices) (hm : StrictMeet w x y) : Branch t w := by
  obtain ⟨u,hu⟩ := hm.1.1
  obtain ⟨v,hv⟩ := hm.1.2.1
  cases u with
  | nil => exact False.elim (hm.2.1 (by simpa using hu))
  | cons i us =>
    cases v with
    | nil => exact False.elim (hm.2.2 (by simpa using hv))
    | cons j vs =>
      have hi : Ancestor (w++[i]) x := ⟨us,by simpa using hu⟩
      have hj : Ancestor (w++[j]) y := ⟨vs,by simpa using hv⟩
      refine ⟨i,j,?_,t.prefixClosed _ _ hx hi,t.prefixClosed _ _ hy hj⟩
      intro e
      subst j
      have h := ancestor_length (hm.1.2.2 (w++[i]) hi hj)
      simp at h
      omega

theorem branch_to_vertex {t : RootedTree} {w : Address} (hw : Branch t w) : w ∈ t.vertices := by
  obtain ⟨i,_,_,hi,_⟩ := hw
  exact t.prefixClosed _ _ hi (List.prefix_append _ _)

/-- Two non-root branch points can only occur in different root branches. -/
theorem nonroot_branches_independent {t : RootedTree} (hf : ¬ Embeds (forkTree 1 1 0) t)
    {w x : Address} (hw₀ : w ≠ []) (hx₀ : x ≠ []) (hw : Branch t w) (hx : Branch t x)
    (hne : w ≠ x) : Meet [] w x := by
  have pos {a : Address} (h : a ≠ []) : 1 ≤ a.length := by
    cases a <;> simp_all
  have noAnc {a b : Address} (ha₀ : a ≠ []) (ha : Branch t a) (hb : Branch t b)
      (hab : a ≠ b) : ¬ Ancestor a b := by
    rintro ⟨p,rfl⟩
    obtain ⟨i,_,_,hi,_⟩ := hb
    have h₁ := nonroot_branch_suffix_le_one hf (pos ha₀) ha
      (u := p ++ [i]) (by simpa only [List.append_assoc] using hi)
    have hp : p ≠ [] := by intro h; simp [h] at hab
    have := pos hp
    simp only [List.length_append,List.length_cons,List.length_nil] at h₁
    omega
  obtain ⟨p,hp⟩ := meet_exists w x
  have hpw : p ≠ w := fun e => noAnc hw₀ hw hx hne (e ▸ hp.2.1)
  have hpx : p ≠ x := fun e => noAnc hx₀ hx hw (Ne.symm hne) (e ▸ hp.1)
  by_cases he : p = []
  · simpa [he] using hp
  · have hb := priv_StarCherryOpening_branch_of_meet (branch_to_vertex hw) (branch_to_vertex hx) ⟨hp,hpw,hpx⟩
    exact False.elim (noAnc he hb hw hpw hp.1)

open DepthOneOpening (graft graft_size)

/-- Realize the shared pre-switch model using stemmed cherries. -/
def represent : DepthModel.Move → RootedTree
  | .p a => forkTree a 0 0
  | .c a z => graft (forkTree (a-1) 0 0) (chainTree (z-1))
  | .d a b => graft (forkTree (a-1) 0 0) (forkTree (b-1) 0 0)

theorem represent_size {x : DepthModel.Move} (hx : DepthModel.Valid x) :
    (represent x).vertices.length = DepthModel.size x := by
  cases x <;> simp [represent, DepthModel.Valid, DepthModel.size] at * <;> omega

theorem priv_StarCherryOpening_graft_left_root {s t : RootedTree} : [1] ∈ (graft s t).vertices :=
  DepthOneOpening.mem_graft.mpr (Or.inr (Or.inl ⟨[],s.root,rfl⟩))
theorem priv_StarCherryOpening_graft_right_root {s t : RootedTree} : [2] ∈ (graft s t).vertices :=
  DepthOneOpening.mem_graft.mpr (Or.inr (Or.inr ⟨[],t.root,rfl⟩))

theorem priv_StarCherryOpening_in_left {s t : RootedTree} {x : Address} :
    x ∈ (DepthOneOpening.branch (graft s t) 1 priv_StarCherryOpening_graft_left_root).vertices ↔ x ∈ s.vertices := by
  rw [DepthOneOpening.mem_branch, DepthOneOpening.mem_graft]
  simp
theorem priv_StarCherryOpening_in_right {s t : RootedTree} {x : Address} :
    x ∈ (DepthOneOpening.branch (graft s t) 2 priv_StarCherryOpening_graft_right_root).vertices ↔ x ∈ t.vertices := by
  rw [DepthOneOpening.mem_branch, DepthOneOpening.mem_graft]
  simp

theorem priv_StarCherryOpening_subset_embed {s t : RootedTree} (h : s.vertices ⊆ t.vertices) : Embeds s t := by
  refine ⟨fun x => ⟨x.val,h x.property⟩, ?_, fun _ _ _ h => h⟩
  intro x y e
  exact Subtype.ext (congrArg (fun z : Node t => z.val) e)

theorem priv_StarCherryOpening_mono_graft {s t u v : RootedTree} (hs : Embeds s u) (ht : Embeds t v) :
    Embeds (graft s t) (graft u v) :=
  DepthOneOpening.graft_embeds_of_branches priv_StarCherryOpening_graft_left_root priv_StarCherryOpening_graft_right_root (by decide)
    (embeds_trans hs (priv_StarCherryOpening_subset_embed (fun _ h => priv_StarCherryOpening_in_left.mpr h)))
    (embeds_trans ht (priv_StarCherryOpening_subset_embed (fun _ h => priv_StarCherryOpening_in_right.mpr h)))

theorem priv_StarCherryOpening_mono_graft_swap {s t u v : RootedTree} (hs : Embeds s v) (ht : Embeds t u) :
    Embeds (graft s t) (graft u v) :=
  DepthOneOpening.graft_embeds_of_branches priv_StarCherryOpening_graft_right_root priv_StarCherryOpening_graft_left_root (by decide)
    (embeds_trans hs (priv_StarCherryOpening_subset_embed (fun _ h => priv_StarCherryOpening_in_right.mpr h)))
    (embeds_trans ht (priv_StarCherryOpening_subset_embed (fun _ h => priv_StarCherryOpening_in_left.mpr h)))

theorem priv_StarCherryOpening_graft_pivot {a : Nat} (ha : 1 ≤ a) {r : RootedTree} :
    ForkWitness a 0 0 (graft (forkTree (a-1) 0 0) r) := by
  let w := Z (a-1)
  have hm₀ : w ∈ (forkTree (a-1) 0 0).vertices := mem_forkTree.mpr
    (Or.inl ⟨a-1,by omega,rfl⟩)
  have hm₁ : w++[1] ∈ (forkTree (a-1) 0 0).vertices := mem_forkTree.mpr
    (Or.inr (Or.inl ⟨0,by omega,rfl⟩))
  have hm₂ : w++[2] ∈ (forkTree (a-1) 0 0).vertices := mem_forkTree.mpr
    (Or.inr (Or.inr ⟨0,by omega,rfl⟩))
  refine ⟨1::w,1::(w++[1]),1::(w++[2]),?_,?_,?_,?_,?_,?_,?_⟩
  · exact DepthOneOpening.mem_graft.mpr (Or.inr (Or.inl ⟨_,hm₀,rfl⟩))
  · exact DepthOneOpening.mem_graft.mpr (Or.inr (Or.inl ⟨_,hm₁,rfl⟩))
  · exact DepthOneOpening.mem_graft.mpr (Or.inr (Or.inl ⟨_,hm₂,rfl⟩))
  · exact meet_prepend (p := [1]) (meet_diverge (p:=w) (l:=[]) (r:=[]) (by decide : 1 ≠ 2))
  · simp [w]; omega
  · simp
  · simp

theorem priv_StarCherryOpening_forkMono {a b : Nat} (h : a ≤ b) : Embeds (forkTree a 0 0) (forkTree b 0 0) :=
  (forkTree_embeds_iff (Nat.le_refl 0) (Nat.le_refl 0)).mpr ⟨h,Nat.le_refl _,Nat.le_refl _⟩

theorem represent_embeds_depth {x y : DepthModel.Move} (h : DepthModel.Embeds x y) :
    Embeds (represent x) (represent y) := by
  obtain ⟨hx, hy, h⟩ := h
  cases x <;> cases y <;> simp only [DepthModel.Below,DepthModel.Valid,represent] at *
  · exact priv_StarCherryOpening_forkMono h
  · exact embeds_trans (priv_StarCherryOpening_forkMono h) (forkTree_embeds_of_witness (priv_StarCherryOpening_graft_pivot hy.1))
  · exact embeds_trans (priv_StarCherryOpening_forkMono h) (forkTree_embeds_of_witness (priv_StarCherryOpening_graft_pivot (by omega)))
  · exact priv_StarCherryOpening_mono_graft (priv_StarCherryOpening_forkMono (by omega)) (chainTree_embeds_iff.mpr (by omega))
  · rcases h with h | h
    · apply priv_StarCherryOpening_mono_graft (priv_StarCherryOpening_forkMono (by omega))
      exact (chainTree_embeds_forkTree_iff (Nat.le_refl 0)).mpr (by omega)
    · apply priv_StarCherryOpening_mono_graft_swap (priv_StarCherryOpening_forkMono (by omega))
      exact (chainTree_embeds_forkTree_iff (Nat.le_refl 0)).mpr (by omega)
  · exact priv_StarCherryOpening_mono_graft (priv_StarCherryOpening_forkMono (by omega)) (priv_StarCherryOpening_forkMono (by omega))

theorem priv_StarCherryOpening_branch_branch {t : RootedTree} {i : Nat} {hi : [i] ∈ t.vertices}
    {w : Address} (h : Branch (DepthOneOpening.branch t i hi) w) : Branch t (i::w) := by
  obtain ⟨a,b,hne,ha,hb⟩ := h
  exact ⟨a,b,hne,DepthOneOpening.mem_branch.mp ha,DepthOneOpening.mem_branch.mp hb⟩

theorem priv_StarCherryOpening_singleton_branch_iff {t : RootedTree} {i : Nat} {hi : [i] ∈ t.vertices} {w : Address} :
    Branch t (i::w) ↔ Branch (DepthOneOpening.branch t i hi) w := by
  constructor
  · rintro ⟨a,b,hne,ha,hb⟩
    exact ⟨a,b,hne,DepthOneOpening.mem_branch.mpr ha,DepthOneOpening.mem_branch.mpr hb⟩
  · exact priv_StarCherryOpening_branch_branch

theorem priv_StarCherryOpening_not_comb_of_one_branch {t : RootedTree}
    (unique : ∀ w u, Branch t w → Branch t u → w = u) : ¬ Embeds combTree t := by
  rintro ⟨f,hi,hf⟩
  let root : Node combTree := ⟨[],by decide⟩
  let p : Node combTree := ⟨[2],by decide⟩
  let x : Node combTree := ⟨[1],by decide⟩
  let y : Node combTree := ⟨[2,1],by decide⟩
  let z : Node combTree := ⟨[2,2],by decide⟩
  have h₁ : StrictMeet root.val x.val p.val := by
    exact ⟨meet_diverge (p:=[]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2),by decide,by decide⟩
  have h₂ : StrictMeet p.val y.val z.val := by
    exact ⟨meet_diverge (p:=[2]) (l:=[]) (r:=[]) (by decide : 1 ≠ 2),by decide,by decide⟩
  have h₃ := priv_StarCherryOpening_branch_of_meet (f x).property (f p).property (embed_preserves_strictMeet hi hf h₁)
  have h₄ := priv_StarCherryOpening_branch_of_meet (f y).property (f z).property (embed_preserves_strictMeet hi hf h₂)
  have e := hi _ _ (Subtype.ext (unique _ _ h₃ h₄))
  have es := congrArg (fun a : Node combTree => a.val) e
  change ([] : Address) = [2] at es
  cases es

theorem priv_StarCherryOpening_fork_unique_branch {d a b : Nat} {w : Address} (hw : Branch (forkTree d a b) w) : w = Z d := by
  obtain ⟨i,j,hne,hi,hj⟩ := hw
  exact (fork_strictMeet_cases hi hj ⟨meet_diverge (l:=[]) (r:=[]) hne,
    by intro e; have := congrArg List.length e; simp at this,
    by intro e; have := congrArg List.length e; simp at this⟩).1

theorem priv_StarCherryOpening_branch_transport {s t : RootedTree} (h : Embeds s t) {w : Address}
    (hw : Branch s w) : ∃ z, Branch t z ∧ w.length ≤ z.length := by
  obtain ⟨f,hi,hf⟩ := h
  obtain ⟨i,j,hne,hmi,hmj⟩ := hw
  let x : Node s := ⟨w++[i],hmi⟩
  let y : Node s := ⟨w++[j],hmj⟩
  let p : Node s := ⟨w,s.prefixClosed _ _ hmi (List.prefix_append _ _)⟩
  let root : Node s := ⟨[],s.root⟩
  have hs : StrictMeet p.val x.val y.val := by
    exact ⟨meet_diverge (l:=[]) (r:=[]) hne,
      by intro e; have hl := congrArg List.length e; simp [p,x] at hl,
      by intro e; have hl := congrArg List.length e; simp [p,y] at hl⟩
  have hl := embed_depth_segment hi hf root p (ancestor_nil _)
  change (f root).val.length + w.length ≤ (f p).val.length + 0 at hl
  exact ⟨(f p).val,priv_StarCherryOpening_branch_of_meet (f x).property (f y).property (embed_preserves_strictMeet hi hf hs), by omega⟩

theorem priv_StarCherryOpening_model_branch {d a b : Nat} : Branch (forkTree d a b) (Z d) :=
  ⟨1,2,by decide,mem_forkTree.mpr (Or.inr (Or.inl ⟨0,Nat.zero_le _,rfl⟩)),
    mem_forkTree.mpr (Or.inr (Or.inr ⟨0,Nat.zero_le _,rfl⟩))⟩

/-- A root branch has at most one cherry, and its stem is retained in the model. -/
theorem child_shapes (t : RootedTree) (i : Nat) (hi : [i] ∈ t.vertices)
    (hs : ¬ Embeds starTree t) (hf : ¬ Embeds (forkTree 1 1 0) t) :
    (∃ n, SameShape (chainTree n) (DepthOneOpening.branch t i hi)) ∨
    (∃ d, SameShape (forkTree d 0 0) (DepthOneOpening.branch t i hi)) := by
  let r := DepthOneOpening.branch t i hi
  have hs' : ¬ Embeds starTree r := fun he => hs (embeds_trans he (DepthOneOpening.branch_embeds hi))
  have hb (w u : Address) (hw : Branch r w) (hu : Branch r u) : w = u := by
    by_cases he : w = u
    · exact he
    · have hm := nonroot_branches_independent hf (show i::w ≠ [] from by simp) (show i::u ≠ [] from by simp)
        (priv_StarCherryOpening_branch_branch hw) (priv_StarCherryOpening_branch_branch hu) (by simpa using he)
      have h := hm.2.2 [i] (List.prefix_cons_iff.mpr (Or.inr ⟨[],rfl,ancestor_nil _⟩))
        (List.prefix_cons_iff.mpr (Or.inr ⟨[],rfl,ancestor_nil _⟩))
      exact False.elim (by have hh := ancestor_length h; simp at hh)
  rcases standard_opening_shapes r hs' (priv_StarCherryOpening_not_comb_of_one_branch hb) with ⟨n,h⟩ | ⟨d,a,b,hab,h⟩
  · exact Or.inl ⟨n,h⟩
  · have fd : ¬ Embeds (forkTree 0 1 0) r := by
      intro he
      obtain ⟨w,u,v,hw,hu,hv,hm,_,hul,hvl⟩ := forkTree_embeds_witness_iff.mp he
      apply hf (forkTree_embeds_of_witness ?_)
      exact ⟨i::w,i::u,i::v,DepthOneOpening.mem_branch.mp hw,DepthOneOpening.mem_branch.mp hu,
        DepthOneOpening.mem_branch.mp hv,meet_prepend (p:=[i]) hm,by simp,
        by simp only [List.length_cons]; omega,by simp only [List.length_cons]; omega⟩
    have ha : a = 0 := by
      by_cases hpos : 1 ≤ a
      · exact False.elim (fd (embeds_trans ((forkTree_embeds_iff (by decide) hab).mpr ⟨Nat.zero_le _,hpos,Nat.zero_le _⟩) h.2.1))
      · omega
    have hb' : b = 0 := by omega
    exact Or.inr ⟨d,by simpa [ha,hb'] using h⟩

theorem priv_StarCherryOpening_leaf_from_height {t : RootedTree} {w : Address} (hw : Branch t w)
    (hn : ¬ Embeds (forkTree 1 1 0) t) (hpos : 1 ≤ w.length) :
    ∀ u ∈ t.vertices, Ancestor w u → u.length ≤ w.length + 1 := by
  intro u hu h
  obtain ⟨tail,rfl⟩ := h
  have hb := nonroot_branch_suffix_le_one hn hpos hw hu
  simp only [List.length_append]
  omega

theorem priv_StarCherryOpening_graft_fork {a b : Nat} : SameShape (forkTree 0 a b)
    (graft (chainTree a) (chainTree b)) := by
  have hl : (forkTree 0 a b).vertices.length = (graft (chainTree a) (chainTree b)).vertices.length := by
    simp; omega
  have h : Embeds (forkTree 0 a b) (graft (chainTree a) (chainTree b)) := by
    apply forkTree_embeds_of_witness
    refine ⟨[],1::Z a,2::Z b,(graft _ _).root,?_,?_,?_,by simp,by simp,by simp⟩
    · exact DepthOneOpening.mem_graft.mpr (Or.inr (Or.inl ⟨_,mem_line.mpr ⟨a,Nat.le_refl _,rfl⟩,rfl⟩))
    · exact DepthOneOpening.mem_graft.mpr (Or.inr (Or.inr ⟨_,mem_line.mpr ⟨b,Nat.le_refl _,rfl⟩,rfl⟩))
    · exact meet_diverge (p:=[]) (by decide : 1 ≠ 2)
  exact ⟨hl,h,embeds_reverse_of_size_eq h hl⟩

theorem priv_StarCherryOpening_sameShape_trans {s t u : RootedTree} (h : SameShape s t) (k : SameShape t u) :
    SameShape s u := ⟨h.1.trans k.1,embeds_trans h.2.1 k.2.1,embeds_trans k.2.2 h.2.2⟩

/-- The corrected list of families: terminal trees or stemmed-cherry representatives. -/
theorem shapes (t : RootedTree) (hs : ¬ Embeds starTree t) (hf : ¬ Embeds (forkTree 1 1 0) t) :
    (∃ n, SameShape (chainTree n) t) ∨
    (∃ a b, b ≤ a ∧ SameShape (forkTree 0 a b) t) ∨
    ∃ p, DepthModel.Valid p ∧ SameShape (represent p) t := by
  by_cases rootBranch : Branch t []
  · obtain ⟨i,j,hne,hi,hj⟩ := rootBranch
    have all : ∀ k, [k] ∈ t.vertices → k = i ∨ k = j := by
      intro k hk
      by_cases hki : k = i
      · exact Or.inl hki
      · by_cases hkj : k = j
        · exact Or.inr hkj
        · exact False.elim (DepthOneOpening.no_three_children hs hi hj hk hne (Ne.symm hki) (Ne.symm hkj))
    rcases child_shapes t i hi hs hf with ⟨a,ha⟩ | ⟨a,ha⟩ <;>
      rcases child_shapes t j hj hs hf with ⟨b,hb⟩ | ⟨b,hb⟩
    · refine Or.inr (Or.inl ?_)
      rcases Nat.le_total b a with h | h
      · exact ⟨a,b,h,priv_StarCherryOpening_sameShape_trans priv_StarCherryOpening_graft_fork (DepthOneOpening.graft_sameShape_of_branches hi hj hne all ha hb)⟩
      · exact ⟨b,a,h,priv_StarCherryOpening_sameShape_trans priv_StarCherryOpening_graft_fork (DepthOneOpening.graft_sameShape_of_branches hj hi hne.symm
          (fun k hk => (all k hk).symm) hb ha)⟩
    · refine Or.inr (Or.inr ⟨.c (b+1) (a+1), by simp [DepthModel.Valid], ?_⟩)
      simpa [represent] using DepthOneOpening.graft_sameShape_of_branches hj hi hne.symm
        (fun k hk => (all k hk).symm) hb ha
    · refine Or.inr (Or.inr ⟨.c (a+1) (b+1), by simp [DepthModel.Valid], ?_⟩)
      simpa [represent] using DepthOneOpening.graft_sameShape_of_branches hi hj hne all ha hb
    · refine Or.inr (Or.inr ?_)
      rcases Nat.le_total b a with h | h
      · exact ⟨.d (a+1) (b+1), by simp [DepthModel.Valid,h], by
          simpa [represent] using DepthOneOpening.graft_sameShape_of_branches hi hj hne all ha hb⟩
      · exact ⟨.d (b+1) (a+1), by simp [DepthModel.Valid,h], by
          simpa [represent] using DepthOneOpening.graft_sameShape_of_branches hj hi hne.symm
            (fun k hk => (all k hk).symm) hb ha⟩
  · have hb (w u : Address) (hw : Branch t w) (hu : Branch t u) : w = u := by
      by_cases he : w = u
      · exact he
      · have hmw : w ≠ [] := fun e => rootBranch (e ▸ hw)
        have hmu : u ≠ [] := fun e => rootBranch (e ▸ hu)
        have hm := nonroot_branches_independent hf hmw hmu hw hu he
        exact False.elim (rootBranch (priv_StarCherryOpening_branch_of_meet (branch_to_vertex hw) (branch_to_vertex hu)
          ⟨hm, Ne.symm hmw, Ne.symm hmu⟩))
    rcases standard_opening_shapes t hs (priv_StarCherryOpening_not_comb_of_one_branch hb) with ⟨n,hn⟩ | ⟨d,a,b,hab,h⟩
    · exact Or.inl ⟨n,hn⟩
    · have dpos : 1 ≤ d := by
        by_cases e : d = 0
        · obtain ⟨z,hz,_⟩ := priv_StarCherryOpening_branch_transport h.2.1 priv_StarCherryOpening_model_branch
          obtain ⟨w,hw,hzw⟩ := priv_StarCherryOpening_branch_transport h.2.2 hz
          have he := priv_StarCherryOpening_fork_unique_branch hw
          have hl : z = [] := List.length_eq_zero_iff.mp (by simpa [he,e] using hzw)
          exact False.elim (rootBranch (hl ▸ hz))
        · omega
      have ha : a = 0 := by
        by_cases ap : 1 ≤ a
        · exact False.elim (hf (embeds_trans ((forkTree_embeds_iff (by decide) hab).mpr
            ⟨dpos,ap,Nat.zero_le _⟩) h.2.1))
        · omega
      have hb' : b = 0 := by omega
      exact Or.inr (Or.inr ⟨.p d,dpos,by simpa [represent,ha,hb'] using h⟩)

theorem priv_StarCherryOpening_chain_into_graft_left {h : Nat} {s t : RootedTree}
    (hs : ∃ x ∈ s.vertices, h ≤ x.length) : Embeds (chainTree (h+1)) (graft s t) := by
  obtain ⟨x,hx,hh⟩ := hs
  apply chainTree_embeds_tree_iff.mpr
  exact ⟨1::x,DepthOneOpening.mem_graft.mpr (Or.inr (Or.inl ⟨x,hx,rfl⟩)),by simp; omega⟩

theorem priv_StarCherryOpening_chain_into_graft_right {h : Nat} {s t : RootedTree}
    (ht : ∃ x ∈ t.vertices, h ≤ x.length) : Embeds (chainTree (h+1)) (graft s t) := by
  obtain ⟨x,hx,hh⟩ := ht
  apply chainTree_embeds_tree_iff.mpr
  exact ⟨2::x,DepthOneOpening.mem_graft.mpr (Or.inr (Or.inr ⟨x,hx,rfl⟩)),by simp; omega⟩

theorem priv_StarCherryOpening_chain_into_cherry {h s : Nat} (hs : h ≤ s+1) : Embeds (chainTree h) (forkTree s 0 0) :=
  (chainTree_embeds_forkTree_iff (Nat.le_refl 0)).mpr hs

theorem priv_StarCherryOpening_chain_graft_left {h l : Nat} {s t : RootedTree} (hl : h ≤ l+1)
    (hs : Embeds (chainTree l) s) : Embeds (chainTree h) (graft s t) := by
  exact embeds_trans (chainTree_embeds_iff.mpr hl) (priv_StarCherryOpening_chain_into_graft_left (chainTree_embeds_tree_iff.mp hs))

theorem priv_StarCherryOpening_chain_graft_right {h l : Nat} {s t : RootedTree} (hl : h ≤ l+1)
    (ht : Embeds (chainTree l) t) : Embeds (chainTree h) (graft s t) := by
  exact embeds_trans (chainTree_embeds_iff.mpr hl) (priv_StarCherryOpening_chain_into_graft_right (chainTree_embeds_tree_iff.mp ht))

/-- The shared full movement model, including the two terminal families. -/
def fullTree : DepthTail.Move → RootedTree := Sum.elim represent terminalShape

theorem fullTree_size {x : DepthTail.Move} (hx : DepthTail.Valid x) :
    (fullTree x).vertices.length = DepthTail.size x := by
  rcases x with x | x
  · exact represent_size hx
  · exact terminal_size hx

/-- All comparisons needed by the shared depth-tail upper bound are sound. -/
theorem fullTree_mono {x y : DepthTail.Move} (hx : DepthTail.Valid x) (hy : DepthTail.Valid y)
    (h : DepthTail.Below x y) : Embeds (fullTree x) (fullTree y) := by
  rcases x with x | x <;> rcases y with y | y
  · exact represent_embeds_depth ⟨hx,hy,h⟩
  · cases x <;> cases y <;> exact False.elim h
  · change TwoArms.Valid x at hx
    change DepthModel.Valid y at hy
    cases x with
    | chain hsize =>
      cases y with
      | p a => exact priv_StarCherryOpening_chain_into_cherry (show hsize-1 ≤ a+1 by simp [DepthTail.Below] at h; omega)
      | c a z =>
        change Embeds (chainTree (hsize-1)) (graft (forkTree (a-1) 0 0) (chainTree (z-1)))
        change hsize ≤ max (a+1) z + 1 at h
        rcases Nat.le_total (a+1) z with e | e
        · rw [Nat.max_eq_right e] at h
          apply priv_StarCherryOpening_chain_graft_right (l:=z-1) (by simp [DepthModel.Valid] at hy; omega)
          exact chainTree_embeds_iff.mpr (Nat.le_refl _)
        · rw [Nat.max_eq_left e] at h
          apply priv_StarCherryOpening_chain_graft_left (l:=a) (by omega)
          exact priv_StarCherryOpening_chain_into_cherry (by simp [DepthModel.Valid] at hy; omega)
      | d a b =>
        change Embeds (chainTree (hsize-1)) (graft (forkTree (a-1) 0 0) (forkTree (b-1) 0 0))
        change hsize ≤ max (a+1) (b+1) + 1 at h
        simp only [DepthModel.Valid] at hy
        rw [Nat.max_eq_left (by omega)] at h
        exact priv_StarCherryOpening_chain_graft_left (l:=a) (by omega) (priv_StarCherryOpening_chain_into_cherry (by omega))
    | fork a b =>
      cases y with
      | p p => exact False.elim h
      | c x z =>
        change Embeds (forkTree 0 (a-1) (b-1)) (graft (forkTree (x-1) 0 0) (chainTree (z-1)))
        change (a ≤ x+1 ∧ b ≤ z) ∨ (a ≤ z ∧ b ≤ x+1) at h
        simp only [TwoArms.Valid,DepthModel.Valid] at hx hy
        apply embeds_trans priv_StarCherryOpening_graft_fork.2.1
        rcases h with e | e
        · exact priv_StarCherryOpening_mono_graft (priv_StarCherryOpening_chain_into_cherry (by omega)) (chainTree_embeds_iff.mpr (by omega))
        · exact priv_StarCherryOpening_mono_graft_swap (chainTree_embeds_iff.mpr (by omega)) (priv_StarCherryOpening_chain_into_cherry (by omega))
      | d x y =>
        change Embeds (forkTree 0 (a-1) (b-1)) (graft (forkTree (x-1) 0 0) (forkTree (y-1) 0 0))
        change a ≤ x+1 ∧ b ≤ y+1 at h
        simp only [TwoArms.Valid,DepthModel.Valid] at hx hy
        exact embeds_trans priv_StarCherryOpening_graft_fork.2.1 (priv_StarCherryOpening_mono_graft (priv_StarCherryOpening_chain_into_cherry (by omega)) (priv_StarCherryOpening_chain_into_cherry (by omega)))
  · apply terminal_embeds hx hy
    cases x <;> cases y <;> exact h

/-- Each surviving tree has a size-preserving representative in the combined model. -/
theorem fullTree_complete (t : RootedTree) (hs : ¬ Embeds starTree t) (hf : ¬ Embeds (forkTree 1 1 0) t) :
    ∃ p, DepthTail.Valid p ∧ SameShape (fullTree p) t := by
  rcases shapes t hs hf with ⟨n,hn⟩ | ⟨a,b,hab,hsz⟩ | ⟨p,hp,hp'⟩
  · obtain ⟨q,hq,hq'⟩ := terminal_realized t (Or.inl ⟨n,hn⟩)
    exact ⟨.inr q,hq,hq'⟩
  · obtain ⟨q,hq,hq'⟩ := terminal_realized t (Or.inr ⟨a,b,hab,hsz⟩)
    exact ⟨.inr q,hq,hq'⟩
  · exact ⟨.inl p,hp,hp'⟩

/-- Transport an actual bad, size-fitting tail to the abstract shared model. -/
theorem model_tail (xs : List RootedTree) (B : Nat)
    (hfit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) B xs)
    (hbad : (starTree :: forkTree 1 1 0 :: xs).Pairwise (fun s t => ¬ Embeds s t)) :
    ∃ ys : List DepthTail.Move, ys.length = xs.length ∧ DepthTail.Fits B ys ∧
      DepthTail.Bad ys ∧ ∀ q ∈ ys, DepthTail.Valid q := by
  have hs := (List.pairwise_cons.mp hbad).1
  have hf := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).1
  have ht := (List.pairwise_cons.mp (List.pairwise_cons.mp hbad).2).2
  have he (t : {t // t ∈ xs}) : ∃ p, DepthTail.Valid p ∧ SameShape (fullTree p) t.val :=
    fullTree_complete t.val (hs _ (List.mem_cons_of_mem _ t.property)) (hf _ t.property)
  let f (t : {t // t ∈ xs}) := Classical.choose (he t)
  have hspec (t : {t // t ∈ xs}) : DepthTail.Valid (f t) ∧ SameShape (fullTree (f t)) t.val :=
    Classical.choose_spec (he t)
  let ys := xs.attach.map f
  have hLen : ys.length = xs.length := by simp [ys]
  have sz (t : {t // t ∈ xs}) : DepthTail.size (f t) = t.val.vertices.length :=
    (fullTree_size (hspec t).1).symm.trans (hspec t).2.1
  have emb (s t : {t // t ∈ xs}) (h : DepthTail.Below (f s) (f t)) : Embeds s.val t.val :=
    (sameShape_embeds_iff (hspec s).2 (hspec t).2).mp (fullTree_mono (hspec s).1 (hspec t).1 h)
  have fits_map (l : List {t // t ∈ xs}) (B : Nat)
      (hl : RowCharging.Fits (fun t : RootedTree => t.vertices.length) B (l.map Subtype.val)) :
      DepthTail.Fits B (l.map f) := by
    induction l generalizing B with
    | nil => trivial
    | cons x xt ih => exact ⟨Nat.le_trans (Nat.le_of_eq (sz x)) hl.1,ih _ hl.2⟩
  have hp : xs.attach.Pairwise (fun s t => ¬ Embeds s.val t.val) := by
    have hmap : (xs.attach.map Subtype.val).Pairwise (fun s t => ¬ Embeds s t) := by simpa using ht
    exact List.pairwise_map.mp hmap
  refine ⟨ys,hLen,fits_map xs.attach B (by simpa using hfit),?_,?_⟩
  · exact List.pairwise_map.mpr (hp.imp (fun h hn => h (emb _ _ hn)))
  · intro q hq
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hq
    exact (hspec t).1

/-- Replaying the actual six-budget tail at seven validates reuse of the
shared depth-phase certificate. The final inequality credits the extra
budget only to the relaxed model, not to the original sequence. -/
theorem after_cherry_upper_of_model
    {N : Nat}
    (bound : ∀ ys : List DepthTail.Move, DepthTail.Fits 7 ys → DepthTail.Bad ys →
      (∀ q ∈ ys, DepthTail.Valid q) → 7 + ys.length ≤ N)
    (xs : List RootedTree)
    (hbad : (starTree :: forkTree 1 1 0 :: xs).Pairwise (fun s t => ¬ Embeds s t))
    (hfit : RowCharging.Fits (fun t : RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ N := by
  obtain ⟨ys,hlen,hfit',hbad',hv⟩ := model_tail xs 6 hfit hbad
  have h := bound ys (DepthTail.fits_mono hfit' (by decide)) hbad' hv
  omega

end WeakTree3.StarCherryOpening


