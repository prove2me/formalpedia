-- Prove2me | Definitions.hex_cf.hex_03.Def_ZF192Chunk14_g2u
-- name    : ZF192Chunk14_g2u
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:35:00.939437+00:00
-- url     : https://prove2.me/theorems/cf03f72d-2bf1-5c74-99d3-babc76236a2e
-- title:
--   ZF192Chunk14_g2u
-- statement:
--   ZF192Chunk14_g2u is chunk 14 of the ZF192 definition chain in the Palomar ZF192 development, importing the published server module Def_ZF192Chunk09_g2u (fresh-restage publishing order 09->10->11->12->13->14; predecessor in gate chain Chunk13_g2u PUBLISHED run489 1st poll, job 17dea5d6, tid 1d511c65, server sha 5e4509f2). It carries the 10 units preserved verbatim from the keeper body modulo ONLY (a) L3 repoint Definitions.Def_ZF192Chunk09 -> Definitions.Def_ZF192Chunk09_g2u, (b) deletion of 4 keeper local infixr/notation decl lines, and (c) parse-driven rewrites (adjoin/MemVec/SubsetVec/nth application forms) per keeper metadata server_notes and report-chunk14prestage.md. Formalization Note: Definitions-chunk submission; chain predecessor Def_ZF192Chunk13_g2u SERVER PUBLISHED; FULL expanded guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab-decl/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom-decl absent; English words elaboration/elaborates in doc-comments only, 3 hits lines 632/633/1054, no elab declaration); keeper metadata publishable with own EXIT0; gate489 own olean-deleted rebuild EXIT0 Built Definitions.Def_ZF192Chunk14_g2u (18s) WALL 18.83s <=120s pinned v4.33.1 shared-cache zf192 sandbox (sandbox file byte-identical to staged chunk, sha asserted), FULL64 recomputed fresh == keeper metadata.

module

public import Definitions.hex_f0.hex_e9.Def_ZF192Chunk09_g2u
public import Aesop
public import Aesop.Frontend.Command
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Vector.Basic
public import Mathlib.Data.PFun
public import Mathlib.Computability.Halting

set_option autoImplicit false
@[expose] public section

section
/-! unit: Foundation.Vorspiel.Tactic.Primrec.Init (from Foundation/Vorspiel/Tactic/Primrec/Init.lean) -/

-- Aesop named rule sets are only visible in importing modules, never in the
-- declaring file itself (module-mode `initialiser` is deferred to import time),
-- so this single-file chunk registers its Primrec rules in Aesop's default
-- rule set instead (see the `attribute [aesop ...]` lines below).

end

section
/-! unit: Foundation.Vorspiel.Tactic.Primrec (from Foundation/Vorspiel/Tactic/Primrec.lean) -/


/-!
# The `primrec` tactic

Proves `Primrec f` by reading the shape of `f` off the goal, via Aesop. The rules are in
`Foundation/Vorspiel/Computability/Primrec.lean`; `@[aesop 10 safe apply (transparency := reducible)]` adds more.
-/

section

open Lean.Parser.Tactic (config)

-- The default simp set is too costly on goals built from arithmetical formal trees.
def primrecConfig : Aesop.Options where
  terminal := true
  maxRuleApplicationDepth := 100
  maxRuleApplications := 4000
  useDefaultSimpSet := false
  useSimpAll := false




end
end

section
/-! unit: Foundation.Vorspiel.Computability.Primrec (from Foundation/Vorspiel/Computability/Primrec.lean) -/


/-!
# The rules of the `primrec` tactic

Pointwise forms `Primrec fun a ↦ F (f a) (g a)` of Mathlib's combinators: the head `F` is what
lets Aesop key a rule.
-/

section

variable {α β γ δ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
  [Primcodable σ]

namespace Primrec

/-! ## The leaves -/

variable (α) in
lemma id' : Primrec fun a : α ↦ a := Primrec.id

/-! ## Products -/

lemma fst' {f : α → β × γ} (hf : Primrec f) : Primrec fun a ↦ (f a).1 := fst.comp hf

lemma snd' {f : α → β × γ} (hf : Primrec f) : Primrec fun a ↦ (f a).2 := snd.comp hf

/-! ## Arithmetic -/

section nat

variable {f g : α → ℕ}

lemma succ' (hf : Primrec f) : Primrec fun a ↦ (f a).succ := succ.comp hf

lemma nat_add' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a + g a :=
  nat_add.comp hf hg

lemma nat_sub' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a - g a :=
  nat_sub.comp hf hg

lemma nat_mul' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a * g a :=
  nat_mul.comp hf hg

lemma nat_div' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a / g a :=
  nat_div.comp hf hg

lemma nat_mod' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a % g a :=
  nat_mod.comp hf hg

lemma nat_max' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ max (f a) (g a) :=
  nat_max.comp hf hg

lemma nat_min' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ min (f a) (g a) :=
  nat_min.comp hf hg

lemma nat_pair' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ (f a).pair (g a) :=
  Primrec₂.natPair.comp hf hg

lemma unpair' (hf : Primrec f) : Primrec fun a ↦ (f a).unpair := unpair.comp hf

lemma nat_pow' (hf : Primrec f) (hg : Primrec g) : Primrec fun a ↦ f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp hf hg

lemma nat_le' (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a ↦ f a ≤ g a :=
  PrimrecRel.comp nat_le hf hg

lemma nat_lt' (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a ↦ f a < g a :=
  PrimrecRel.comp nat_lt hf hg

end nat

/-! ## Lists and vectors -/

section list

variable {f : α → β} {l m : α → List β}

lemma list_cons' (hf : Primrec f) (hl : Primrec l) : Primrec fun a ↦ f a :: l a :=
  list_cons.comp hf hl

lemma list_append' (hl : Primrec l) (hm : Primrec m) : Primrec fun a ↦ l a ++ m a :=
  list_append.comp hl hm

lemma list_length' (hl : Primrec l) : Primrec fun a ↦ (l a).length := list_length.comp hl

lemma list_getD' (d : β) {n : α → ℕ} (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a ↦ (l a).getD (n a) d :=
  (list_getD d).comp hl hn

lemma list_getElem?' {n : α → ℕ} (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a ↦ (l a)[n a]? :=
  list_getElem?.comp hl hn

lemma vector_cons' {n : ℕ} {v : α → List.Vector β n} (hf : Primrec f) (hv : Primrec v) :
    Primrec fun a ↦ f a ::ᵥ v a :=
  vector_cons.comp hf hv

lemma vector_toList' {n : ℕ} {v : α → List.Vector β n} (hv : Primrec v) :
    Primrec fun a ↦ (v a).toList :=
  vector_toList.comp hv

-- `vector_get'` is taken upstream.
lemma vector_get'' {n : ℕ} {v : α → List.Vector β n} {i : α → Fin n} (hv : Primrec v)
    (hi : Primrec i) : Primrec fun a ↦ (v a).get (i a) :=
  vector_get.comp hv hi

end list

/-! ## Equality -/

lemma eq' {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a ↦ f a = g a :=
  PrimrecRel.comp Primrec.eq hf hg

/-! ## Encodings -/

section encodable

open Encodable

variable {f : α → β} {n : α → ℕ}

lemma encode' (hf : Primrec f) : Primrec fun a ↦ encode (f a) := Primrec.encode.comp hf

lemma decode' (hn : Primrec n) : Primrec fun a ↦ (decode (n a) : Option β) :=
  Primrec.decode.comp hn

lemma decode₂' (hn : Primrec n) : Primrec fun a ↦ decode₂ β (n a) := Primrec.decode₂.comp hn

lemma encdec' (hn : Primrec n) : Primrec fun a ↦ encode (decode (n a) : Option β) :=
  encdec.comp hn

lemma option_some' (hf : Primrec f) : Primrec fun a ↦ some (f a) := option_some.comp hf

lemma option_isSome' {o : α → Option β} (ho : Primrec o) : Primrec fun a ↦ (o a).isSome :=
  option_isSome.comp ho

lemma option_getD' {o : α → Option β} (ho : Primrec o) (hf : Primrec f) :
    Primrec fun a ↦ (o a).getD (f a) :=
  option_getD.comp ho hf

end encodable

end Primrec

/-! ## Predicates -/

namespace PrimrecPred

variable {p q : α → Prop}

lemma imp (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a ↦ p a → q a :=
  (hp.not.or hq).of_eq fun _ ↦ by simp [imp_iff_not_or]

lemma iff (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a ↦ (p a ↔ q a) :=
  ((hp.imp hq).and (hq.imp hp)).of_eq fun _ ↦ by simp [iff_iff_implies_and_implies]

lemma const (p : Prop) : PrimrecPred fun _ : α ↦ p := by
  classical
  exact Primrec.primrecPred (Primrec.const (decide p))

end PrimrecPred

/-! ## Bounded quantifiers

Mathlib's `PrimrecRel.exists_lt` and `forall_lt` fix the parameter at `ℕ`.
-/

section quantifier

variable {R : ℕ → β → Prop}

lemma PrimrecRel.exists_lt' (h : PrimrecRel R) : PrimrecRel fun n y ↦ ∃ x < n, R x y :=
  (PrimrecRel.exists_mem_list h |>.comp (Primrec.list_range.comp .fst) .snd).of_eq (by simp)

lemma PrimrecRel.forall_lt' (h : PrimrecRel R) : PrimrecRel fun n y ↦ ∀ x < n, R x y :=
  (PrimrecRel.forall_mem_list h |>.comp (Primrec.list_range.comp .fst) .snd).of_eq (by simp)

end quantifier

section pointwiseQuantifier

variable {n : α → ℕ} {R : α → ℕ → Prop}

lemma PrimrecPred.exists_lt' (hn : Primrec n) (hR : PrimrecRel R) :
    PrimrecPred fun a ↦ ∃ x < n a, R a x := by
  have h : PrimrecRel fun (m : ℕ) (a : α) ↦ ∃ x < m, R a x := PrimrecRel.exists_lt' hR.swap;
  exact PrimrecRel.comp h hn Primrec.id

lemma PrimrecPred.forall_lt' (hn : Primrec n) (hR : PrimrecRel R) :
    PrimrecPred fun a ↦ ∀ x < n a, R a x := by
  have h : PrimrecRel fun (m : ℕ) (a : α) ↦ ∀ x < m, R a x := PrimrecRel.forall_lt' hR.swap;
  exact PrimrecRel.comp h hn Primrec.id

end pointwiseQuantifier

lemma PrimrecRel.mk {r : α → β → Prop} (h : PrimrecPred fun p : α × β ↦ r p.1 p.2) :
    PrimrecRel r := h

/-! ## The rule set

Rules match at `reducible` transparency: at default, a failed match unfolds `Nat.unpair` and
`Nat.sqrt`, which costs minutes.
-/


-- Point-free forms too: `Primrec fun l ↦ l.length` is eta-reduced before indexing.
attribute [aesop 1 safe apply (transparency := reducible)]
  Primrec.id' Primrec.id Primrec.const Primrec₂.const
  Primrec.fst Primrec.snd Primrec.succ Primrec.pred Primrec.unpair
  Primrec.list_length Primrec.list_range Primrec.list_reverse Primrec.vector_toList
  Primrec.vector_ofFn'
  Primrec.encode Primrec.decode Primrec.decode₂ Primrec.encdec Primrec.option_some
  Primrec.option_isSome

attribute [aesop 2 safe apply (transparency := reducible)]
  Primrec.fst' Primrec.snd'
  Primrec.succ' Primrec.nat_add' Primrec.nat_sub' Primrec.nat_mul' Primrec.nat_div'
  Primrec.nat_mod' Primrec.nat_max' Primrec.nat_min' Primrec.nat_pair' Primrec.unpair'
  Primrec.nat_pow'
  Primrec.nat_le' Primrec.nat_lt'
  Primrec.list_cons' Primrec.list_append' Primrec.list_length' Primrec.list_getD'
  Primrec.list_getElem?' Primrec.eq' Primrec.vector_cons' Primrec.vector_toList'
  Primrec.vector_get'' Primrec.vector_ofFn
  Primrec.encode' Primrec.decode' Primrec.decode₂' Primrec.encdec' Primrec.option_some'
  Primrec.option_isSome' Primrec.option_getD'

attribute [aesop 3 safe apply (transparency := reducible)]
  PrimrecPred.not PrimrecPred.and PrimrecPred.or PrimrecPred.imp PrimrecPred.iff
  Primrec.ite Primrec.cond Primrec.nat_rec' Primrec.nat_casesOn Primrec.nat_iterate
  Primrec.option_casesOn Primrec.option_map Primrec.option_bind Primrec.list_map
  Primrec.list_foldl Primrec.list_foldr Primrec.list_rec

attribute [aesop 10 safe apply (transparency := reducible)]
  PrimrecPred.exists_lt' PrimrecPred.forall_lt' PrimrecPred.const

-- After `@[aesop 10 safe apply (transparency := reducible)]` (penalty 10): uncurrying a goal such a lemma closes makes the search loop.
attribute [aesop 20 safe apply (transparency := reducible)]
  Primrec₂.mk PrimrecRel.mk

-- (unpreferred rule: heavy) by structure eta it matches projections too, and loops.
attribute [aesop 50% apply (transparency := reducible)]
  Primrec.pair

attribute [aesop 20% apply (transparency := reducible)]
  Primrec.comp Primrec₂.comp PrimrecPred.comp PrimrecRel.comp

section examples

variable {k : ℕ} {F : α → ℕ → ℕ} {f g : List ℕ → ℕ → ℕ}

example : Primrec fun p : α × ℕ × ℕ ↦ p.2.1 := by aesop (config := primrecConfig) 

example : Primrec fun p : ℕ × ℕ ↦ max p.1 (p.2 + 1) := by aesop (config := primrecConfig) 

example : PrimrecRel fun (b : ℕ) (l : List ℕ) ↦ b < l.length := by aesop (config := primrecConfig) 

example : Primrec₂ fun a b : ℕ ↦ if a = 1 then b else a := by aesop (config := primrecConfig) 

example : Primrec fun m : ℕ ↦
    Nat.pair (Nat.unpair (Nat.unpair ((Nat.unpair m).1 - 1)).2).2
      (Nat.unpair (Nat.unpair ((Nat.unpair m).2 - 1)).2).2 := by aesop (config := primrecConfig) 

example {u v : ℕ → ℕ} (hu : Primrec u) (hv : Primrec v) : Primrec fun a ↦ (u a, v a) := by aesop (config := primrecConfig) 

example (hF : Primrec₂ F) : Primrec₂ fun (a : α) (q : ℕ × ℕ) ↦ max (F a q.1) q.2 := by aesop (config := primrecConfig) 

example (hf : Primrec₂ f) : Primrec₂ fun (l : List ℕ) (b : ℕ) ↦ f (b :: l) (b + 1) := by aesop (config := primrecConfig) 

example (hf : Primrec₂ f) (hg : Primrec₂ g) :
    Primrec₂ fun (l : List ℕ) (b : ℕ) ↦
      max (max (f l b) (g l (max b (f l b)))) (max (g l b) (f l (max b (g l b)))) := by aesop (config := primrecConfig) 

example (hg : Primrec₂ g) : Primrec fun w : List.Vector ℕ k ↦ g w.toList 0 := by aesop (config := primrecConfig) 

example : Primrec fun p : ℕ × ℕ ↦ (p.1 ::ᵥ p.2 ::ᵥ List.Vector.nil : List.Vector ℕ 2) := by
  aesop (config := primrecConfig) 
example : Primrec fun w : List.Vector ℕ 2 ↦ w.get 0 + w.get 1 := by aesop (config := primrecConfig) 

example {p : ℕ → ℕ → Prop} (hp : PrimrecRel p) :
    PrimrecPred fun a : ℕ ↦ ∀ x < a + 1, ∃ y < x, p x y := by aesop (config := primrecConfig) 

end examples

end
end

section
/-! unit: Foundation.Vorspiel.Part (from Foundation/Vorspiel/Part.lean) -/


section

namespace Part

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma mem_vector_mOfFn {α : Type*} : ∀ {n : ℕ} {w : List.Vector α n} {v : Fin n →. α},
    w ∈ List.Vector.mOfFn v ↔ ∀ i, w.get i ∈ v i
  |     0, _, _ => by simp [List.Vector.mOfFn, List.Vector.eq_nil]
  | n + 1, w, v => by
    suffices (∃ a ∈ v 0, ∃ u, (∀ (i : Fin n), u.get i ∈ v i.succ) ∧ w = a ::ᵥ u) ↔
        ∀ (i : Fin (n + 1)), w.get i ∈ v i by
      simpa [List.Vector.mOfFn, @mem_vector_mOfFn _ n]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩ i; cases i using Fin.cases <;> simp [ha, hv]
    · intro h; exact ⟨w.head, by simpa using h 0, w.tail, fun i ↦ by simpa using h i.succ, by simp⟩

lemma unit_dom_iff (x : Part Unit) : x.Dom ↔ () ∈ x := by
  simp [dom_iff_mem, show ∀ x : Unit, x = () by intro x; rfl]

end Part
end

section
/-! unit: Foundation.Vorspiel.Computability (from Foundation/Vorspiel/Computability.lean) -/


section

namespace Nat.Partrec

open Part _root_.Primrec

lemma projection {f : ℕ →. ℕ} (hf : Nat.Partrec f)
    (unif : ∀ {m n₁ n₂ a₁ a₂ : ℕ}, a₁ ∈ f (m.pair n₁) → a₂ ∈ f (m.pair n₂) → a₁ = a₂) :
    ∃ g : ℕ →. ℕ, Nat.Partrec g ∧ (∀ a m, a ∈ g m ↔ ∃ z, a ∈ f (m.pair z)) := by
  obtain ⟨cf, rfl⟩ := Code.exists_code.1 hf
  let F : ℕ → ℕ → Option ℕ :=
    fun m n ↦ Nat.rec .none (fun x ih ↦ ih.casesOn (cf.evaln n (m.pair x)) .some) n
  have : Primrec₂ F := .to₂ <| Primrec.nat_rec' Primrec.snd (.const Option.none)
      (Primrec.option_casesOn (Primrec.snd.comp .snd)
        (Code.primrec_evaln.comp <| _root_.Primrec.pair
          (_root_.Primrec.pair (snd.comp .fst) (.const cf))
          (Primrec₂.natPair.comp (fst.comp fst) (fst.comp snd)))
        (Primrec.option_some.comp snd).to₂).to₂
  have hF : ∀ {m n a}, a ∈ F m n ↔ ∃ x < n, a ∈ cf.evaln n (m.pair x) := by
    suffices ∀ m n s a : ℕ,
      Nat.rec Option.none (fun x ih ↦ ih.casesOn (cf.evaln s (m.pair x)) Option.some) n =
        Option.some a ↔
      ∃ x < n, cf.evaln s (m.pair x) = .some a from fun m n a ↦ this m n n a
    intro m n s a
    induction n generalizing a
    case zero => simp
    case succ n ih =>
      cases hC : @Nat.rec (fun _ ↦ Option ℕ) Option.none
        (fun x ih ↦ ih.rec (cf.evaln s (m.pair x)) Option.some) n
      · suffices
          Code.evaln s cf (Nat.pair m n) = Option.some a
          ↔ ∃ x < n + 1, Code.evaln s cf (Nat.pair m x) = Option.some a by simpa [hC]
        constructor
        · intro h; exact ⟨n, by simp, h⟩
        · rintro ⟨x, hx, Hx⟩
          rcases eq_or_lt_of_le (le_of_lt_succ hx) with (rfl | hx)
          · exact Hx
          · exfalso; simpa using ((ih _).mpr ⟨x, hx, Hx⟩).symm.trans hC
      case some i =>
        suffices i = a ↔ ∃ x < n + 1, Code.evaln s cf (Nat.pair m x) = Option.some a by simpa [hC]
        constructor
        · rintro rfl;
          rcases (ih _).mp hC with ⟨x, hx, Hx⟩
          exact ⟨x, lt_trans hx (by simp), Hx⟩
        · rintro ⟨x, _, Hx⟩
          rcases (ih _).mp hC with ⟨y, _, Hy⟩
          exact unif (Nat.Partrec.Code.evaln_sound Hy) (Nat.Partrec.Code.evaln_sound Hx)
  have mono : ∀ {a m n₁ n₂ : ℕ}, n₁ ≤ n₂ → a ∈ F m n₁ → a ∈ F m n₂ := by
    intro a m n₁ n₂ hn h₁
    rcases hF.mp h₁ with ⟨x, hx, H⟩
    apply hF.mpr ⟨x, lt_of_lt_of_le hx hn, Code.evaln_mono hn H⟩
  have : Partrec (fun m ↦ rfindOpt (F m)) := Partrec.rfindOpt <| this.to_comp
  exact ⟨_, this, by
    intro a m
    suffices (∃ n, F m n = .some a) ↔ ∃ z, a ∈ cf.eval (m.pair z) by
      simpa [Nat.rfindOpt_mono mono]
    constructor
    · rintro ⟨n, H⟩
      obtain ⟨x, _, H⟩ := hF.mp H
      exact ⟨x, Code.evaln_sound H⟩
    · rintro ⟨x, H⟩
      obtain ⟨s, Hs⟩ := Code.evaln_complete.mp H
      exact ⟨max s x + 1, (@hF m (max s x + 1) a).mpr
        ⟨x, by simp,
          Code.evaln_mono (le_trans (Nat.le_max_left s x) (le_add_right (max s x) 1)) Hs⟩⟩⟩

end Nat.Partrec

namespace Partrec

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma projection {f : α → β →. γ} (hf : Partrec₂ f)
    (unif : ∀ {a b₁ b₂ c₁ c₂}, c₁ ∈ f a b₁ → c₂ ∈ f a b₂ → c₁ = c₂) :
    ∃ g : α →. γ, Partrec g ∧ (∀ c a, c ∈ g a ↔ ∃ b, c ∈ f a b) := by
  have := Nat.Partrec.projection (Partrec.bind_decode₂_iff.mp hf)
    (by intro m n₁ n₂ c₁ c₂; simp only [Part.mem_bind_iff, Part.mem_ofOption,
          Option.mem_def, Encodable.decode₂_eq_some, Part.mem_map_iff, Prod.exists,
          Encodable.encode_prod_val, Nat.pair_eq_pair, forall_exists_index, and_imp]
        rintro a b₁ rfl rfl c₁ h₁ rfl a b₂ e rfl c₂ h₂ rfl
        rcases Encodable.encode_inj.mp e
        rw [unif h₁ h₂])
  rcases this with ⟨g, hg, H⟩
  let g' : α →. γ := fun a ↦ (g (Encodable.encode a)).bind fun n ↦ Encodable.decode (α := γ) n
  refine ⟨g', ((nat_iff.2 hg).comp Computable.encode).bind
    (Computable.decode.ofOption.comp Computable.snd).to₂, ?_⟩
  have H : ∀ {c a : ℕ}, c ∈ g a ↔
      ∃ a' b, Encodable.encode a' = a ∧ ∃ c' ∈ f a' b, Encodable.encode c' = c := by
    have H : ∀ (a m : ℕ),
      a ∈ g m ↔ ∃ z a' b, (Encodable.encode a' = m ∧ Encodable.encode b = z) ∧
        ∃ a'' ∈ f a' b, Encodable.encode a'' = a := by
      simpa [Encodable.decode₂_eq_some] using H
    intro c a; constructor
    · intro h; rcases (H c a).mp h with ⟨b, a, b, ⟨rfl, rfl⟩, ⟨c, H, rfl⟩⟩
      exact ⟨a, b, rfl, c, H, rfl⟩
    · rintro ⟨a, b, rfl, c, hc, rfl⟩
      exact (H _ _).mpr ⟨Encodable.encode b, a, b, ⟨rfl, rfl⟩, c, hc, rfl⟩
  intro c a
  suffices (∃ c' ∈ g (Encodable.encode a), Encodable.decode c' = some c) ↔ ∃ b, c ∈ f a b by
    simpa [g']
  constructor
  · rintro ⟨c', h, hc⟩
    rcases H.mp h with ⟨a, b, ae, c, habc, rfl⟩;
    rcases by simpa using hc
    rcases Encodable.encode_inj.mp ae
    exact ⟨b, habc⟩
  · rintro ⟨b, habc⟩
    exact ⟨Encodable.encode c, H.mpr ⟨a, b, rfl, c, habc, rfl⟩, by simp⟩

end Partrec

namespace REPred

variable {α β : Type*} [Primcodable α] [Primcodable β] {p q : α → Prop}

@[simp]
protected lemma const (p : Prop) : REPred fun _ : α ↦ p := by
  by_cases h : p
  · simpa [h] using Partrec.some.dom_re
  · simpa [h] using (Partrec.none (α := α) (σ := α)).dom_re

lemma iff : REPred p ↔ ∃ f : α →. Unit, Partrec f ∧ p = fun x ↦ (f x).Dom :=
  ⟨fun h ↦ ⟨_, h, by ext x; simp [Part.assert]⟩, by rintro ⟨f, hf, rfl⟩; exact hf.dom_re⟩

lemma iff' : REPred p ↔ ∃ f : α →. Unit, Partrec f ∧ ∀ x, p x ↔ (f x).Dom :=
  ⟨fun h ↦ ⟨_, h, by intro x; simp [Part.assert]⟩,
    by rintro ⟨f, hf, H⟩; exact hf.dom_re.of_eq (by simp [H])⟩

lemma and (hp : REPred p) (hq : REPred q) : REPred fun x ↦ p x ∧ q x := by
  rcases REPred.iff.mp hp with ⟨f, hf, rfl⟩
  rcases REPred.iff.mp hq with ⟨g, hg, rfl⟩
  let h : α →. Unit := fun x ↦ (f x).bind fun _ ↦ (g x).map fun _ ↦ ()
  have : Partrec h :=
    Partrec.bind hf <| Partrec.to₂ <| Partrec.map (hg.comp Computable.fst) (Computable.const ()).to₂
  exact REPred.iff.mpr ⟨_, this, by funext x; simp [h]⟩

lemma or (hp : REPred p) (hq : REPred q) : REPred fun x ↦ p x ∨ q x := by
  rcases REPred.iff.mp hp with ⟨f, hf, rfl⟩
  rcases REPred.iff.mp hq with ⟨g, hg, rfl⟩
  rcases hf.merge hg (by intro a x; simp) with ⟨k, hk, h⟩
  exact REPred.iff.mpr ⟨k, hk, by funext x; simp [Part.unit_dom_iff, h]⟩

lemma projection {p : α × β → Prop} (hp : REPred p) : REPred fun x ↦ ∃ y, p (x, y) := by
  rcases REPred.iff.mp hp with ⟨f, hf, rfl⟩
  have : Partrec₂ fun a b ↦ f (a, b) := hf.comp <| Computable.pair .fst .snd
  obtain ⟨g, hg, Hg⟩ := Partrec.projection this (by simp)
  exact REPred.iff.mpr ⟨g, hg, by funext x; simp [Part.unit_dom_iff, Hg]⟩

protected lemma comp {f : α → β} (hf : Computable f) {p : β → Prop} (hp : REPred p) :
    REPred fun x ↦ p (f x) := by
  rcases REPred.iff.mp hp with ⟨p, pp, rfl⟩
  exact REPred.iff'.mpr ⟨_, pp.comp hf, by intro x; simp⟩

end REPred

namespace ComputablePred

variable {α β : Type*} [Primcodable α] [Primcodable β] {p q : α → Prop}

@[simp] protected lemma const (p : Prop) : ComputablePred fun _ : α ↦ p :=
  computable_iff_re_compl_re'.mpr ⟨REPred.const _, REPred.const _⟩

lemma and : ComputablePred p → ComputablePred q → ComputablePred fun x ↦ p x ∧ q x := by
  simp_rw [computable_iff_re_compl_re']
  rintro ⟨hp, hnp⟩
  rintro ⟨hq, hnq⟩
  refine ⟨hp.and hq, (hnp.or hnq).of_eq <| by grind⟩

lemma or : ComputablePred p → ComputablePred q → ComputablePred fun x ↦ p x ∨ q x := by
  simp_rw [computable_iff_re_compl_re']
  rintro ⟨hp, hnp⟩
  rintro ⟨hq, hnq⟩
  refine ⟨hp.or hq, (hnp.and hnq).of_eq <| by grind⟩

lemma of_graph_rePred {g : α → ℕ}
    (h : REPred fun p : α × ℕ ↦ p.2 = g p.1) :
    Computable g := by
  have hF : Partrec₂
      fun (a : α) (b : ℕ) ↦ (Part.assert (b = g a) fun _ ↦ Part.some ()).map fun _ ↦ b :=
    (Partrec.map h ((Computable.snd.comp Computable.fst).to₂)).to₂
  obtain ⟨k, hk, Hk⟩ := Partrec.projection hF (by
    rintro a b₁ b₂ c₁ c₂ h₁ h₂
    simp only [Part.mem_map_iff, Part.mem_assert_iff] at h₁ h₂
    obtain ⟨-, ⟨rfl, -⟩, rfl⟩ := h₁
    obtain ⟨-, ⟨rfl, -⟩, rfl⟩ := h₂
    rfl)
  refine hk.of_eq_tot fun a ↦ ?_
  exact (Hk (g a) a).mpr ⟨g a, by simp [Part.mem_map_iff, Part.mem_assert_iff]⟩

end ComputablePred

namespace Nat

variable {f : ℕ → ℕ}

def boundedMax (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (f 0) (fun k ih ↦ max ih (f (k + 1))) n

lemma computable_boundedMax (hf : Computable f) : Computable (boundedMax f) := by
  have h : Computable fun q : ℕ × (ℕ × ℕ) ↦ max q.2.2 (f (q.2.1 + 1)) :=
    Computable₂.comp Primrec.nat_max.to_comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
  exact Computable.nat_rec Computable.id (Computable.const (f 0)) h.to₂

lemma le_boundedMax {k n : ℕ} (h : k ≤ n) : f k ≤ boundedMax f n := by
  induction n with
  | zero => simp_all [boundedMax]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · simp [boundedMax]
    · exact (ih (Nat.le_of_lt_succ h)).trans (Nat.le_max_left _ _)

end Nat

section
open Primrec

theorem Primrec.nat_natToList : Primrec Nat.natToList := by
  have step : Primrec₂ fun (_ : Unit) (l : List (List ℕ)) ↦
      (Nat.casesOn l.length (some []) fun e ↦
        (l[e.unpair.2]?).map fun t ↦ e.unpair.1 :: t : Option (List ℕ)) := by aesop (config := primrecConfig) 
  have main : Primrec₂ fun (_ : Unit) (n : ℕ) ↦ Nat.natToList n := by
    refine Primrec.nat_strong_rec _ step ?_
    rintro ⟨⟩ (_ | e)
    · simp [Nat.natToList]
    · have hlen : ((List.range (e + 1)).map Nat.natToList).length = e + 1 := by simp
      have hlt : e.unpair.2 < e + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le e)
      simp [hlen, List.getElem?_map, hlt, Nat.natToList]
  simpa using main.comp (const ()) Primrec.id

@[aesop 10 safe apply (transparency := reducible)]
lemma Primrec.nat_natToList' {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a ↦ Nat.natToList (f a) := Primrec.nat_natToList.comp hf

end

end
end

section
/-! unit: Foundation.FirstOrder.Syntax.Classical.PrimrecCoding (from Foundation/FirstOrder/Syntax/Classical/PrimrecCoding.lean) -/


section
/-!
# `Primcodable` for `Semiterm` and `Semiformula` (issue #506)

`Semiterm.ofNat`/`Semiformula.ofNat` are strong recursions on the code: the `func` branch reads an
argument vector out of the code and calls itself on each entry. Their `Primrec` versions go
through `Primrec.nat_strong_rec` (terms) and `Primrec.nat_omega_rec'` (formulas), whose step
functions this file builds. Two design points:

Everything happens at the level of codes. The table entry for a sub-code `j` is
`encode (ofNat n j)`, and `encode` on `Option` is `0` for `none` and `encode t + 1` for `some t`,
so a successful entry already contains the argument's `toNat`, one less than itself, and the
argument-vector code is rebuilt by arithmetic alone. No term is ever reconstructed, and nothing
here needs `L` or `ξ` decidable.

`Option` is kept out of the folds. `stepVec` returns `ℕ` with `0` for failure and `r + 1` for
success with value `r`: with `Option ℕ` as the fold's accumulator, the `Primrec` combinators must
synthesise `Primcodable` for towers of products ending in `Option ℕ`, and elaboration diverges.
The `ℕ` encoding costs one `- 1` per lookup and elaborates immediately.

`Nat.natToList` (`Vorspiel/Nat/Matrix.lean`) is used throughout for the same reason:
`Nat.natToVec` produces a `Fin k → ℕ` whose length lives in its type, which no `Primrec`
combinator can consume, so `natToList` is the same decoding without the dependency, and
`natToVec_eq_some_iff` lets the correctness proofs move between them.
-/

namespace Matrix

/-- The equation lemma that keeps reasoning out of `Option`'s applicative layer: at `Option`,
`getM`'s recursive step is a `bind` of a `map`. -/
lemma getM_option_succ {n : ℕ} {β : Type*} (f : Fin (n + 1) → Option β) :
    Matrix.getM f
      = (f 0).bind fun a ↦ (Matrix.getM fun j ↦ f j.succ).map fun w ↦ Fin.cases a w := by
  rw [Matrix.getM]
  rcases f 0 with _ | a
  · rfl
  · rcases Matrix.getM (fun j ↦ f j.succ) with _ | w <;> rfl

/-- `getM` at `Option` succeeds exactly when every component does. This is what turns the `func`
branch of `ofNat` into a statement about each argument separately. -/
lemma getM_option_eq_some_iff {n : ℕ} {β : Type*} {f : Fin n → Option β} {v : Fin n → β} :
    Matrix.getM f = some v ↔ ∀ i, f i = some (v i) := by
  induction n with
  | zero =>
    refine ⟨fun _ i ↦ i.elim0, fun _ ↦ ?_⟩
    rw [Matrix.getM]
    exact congrArg some (funext fun i ↦ i.elim0)
  | succ n ih =>
    rw [getM_option_succ]
    constructor
    · intro h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, hm⟩ := h
      rw [Option.map_eq_some_iff] at hm
      obtain ⟨w, hw, rfl⟩ := hm
      intro i
      exact i.cases (by simpa using ha) (by simpa using ih.mp hw)
    · intro h
      refine Option.bind_eq_some_iff.mpr ⟨v 0, by simpa using h 0, ?_⟩
      refine Option.map_eq_some_iff.mpr
        ⟨fun j ↦ v j.succ, ih.mpr fun j ↦ by simpa using h j.succ, ?_⟩
      exact funext fun i ↦ i.cases (by simp) (by simp)

end Matrix

namespace FFL.FirstOrder

open Encodable _root_.Nat

/-- Primitive-recursiveness of a language's symbol encodings, uniformly in the arity.

This is strictly stronger than `[(k : ℕ) → Primcodable (L.Func k)]`, necessarily so:
`Semiterm.ofNat` reads the arity `k` *out of the code being decoded* and then calls
`decode : ℕ → Option (L.Func k)` at that `k`, so simulating it needs
`(k, e) ↦ encode (decode e : Option (L.Func k))` to be primitive recursive as a function of the
pair. A per-arity family gives primitive recursiveness only at each fixed `k`, with no uniformity
across `k`. -/
protected class Language.Primcodable (L : Language) [L.Encodable] where
  func : Primrec₂ fun k e : ℕ ↦ Encodable.encode (Encodable.decode e : Option (L.Func k))
  rel : Primrec₂ fun k e : ℕ ↦ Encodable.encode (Encodable.decode e : Option (L.Rel k))

section

variable (L : Language) [L.Encodable] [L.Primcodable]

instance (k : ℕ) : Primcodable (L.Func k) where
  toEncodable := Language.Encodable.func k
  prim := Primrec.nat_iff.mp <| (Language.Primcodable.func (L := L)).comp
    (Primrec.const k) Primrec.id

instance (k : ℕ) : Primcodable (L.Rel k) where
  toEncodable := Language.Encodable.rel k
  prim := Primrec.nat_iff.mp <| (Language.Primcodable.rel (L := L)).comp
    (Primrec.const k) Primrec.id

example (k : ℕ) : (inferInstance : Primcodable (L.Func k)).toEncodable
    = (inferInstance : Encodable (L.Func k)) := by with_reducible_and_instances rfl

variable {α : Type*} [Primcodable α] {k e : α → ℕ}

@[aesop 10 safe apply (transparency := reducible)]
lemma Language.Primcodable.func' (hk : Primrec k) (he : Primrec e) :
    Primrec fun a ↦ Encodable.encode (Encodable.decode (e a) : Option (L.Func (k a))) :=
  (Language.Primcodable.func (L := L)).comp hk he

@[aesop 10 safe apply (transparency := reducible)]
lemma Language.Primcodable.rel' (hk : Primrec k) (he : Primrec e) :
    Primrec fun a ↦ Encodable.encode (Encodable.decode (e a) : Option (L.Rel (k a))) :=
  (Language.Primcodable.rel (L := L)).comp hk he

end

/-- `ℒₒᵣ` satisfies the uniform condition: `encode ∘ decode` is
`fun k e ↦ if (k = 0 ∨ k = 2) ∧ e < 2 then e + 1 else 0`. -/
instance : Language.Primcodable ℒₒᵣ where
  func := by
    have h : Primrec fun p : ℕ × ℕ ↦ if (p.1 = 0 ∨ p.1 = 2) ∧ p.2 < 2 then p.2 + 1 else 0 := by
      aesop (config := primrecConfig) 
    refine h.of_eq ?_
    rintro ⟨k, e⟩
    match k, e with
    |     0,     0 => rfl
    |     0,     1 => rfl
    |     0, _ + 2 => simp [Encodable.decode]
    |     1,     _ => simp [Encodable.decode]
    |     2,     0 => rfl
    |     2,     1 => rfl
    |     2, _ + 2 => simp [Encodable.decode]
    | _ + 3,     _ => simp [Encodable.decode]
  rel := by
    have h : Primrec fun p : ℕ × ℕ ↦ if p.1 = 2 ∧ p.2 < 2 then p.2 + 1 else 0 := by aesop (config := primrecConfig) 
    refine h.of_eq ?_
    rintro ⟨k, e⟩
    match k, e with
    |     0,     _ => simp [Encodable.decode]
    |     1,     _ => simp [Encodable.decode]
    |     2,     0 => rfl
    |     2,     1 => rfl
    |     2, _ + 2 => simp [Encodable.decode]
    | _ + 3,     _ => simp [Encodable.decode]

namespace Semiterm

/-- The argument-vector fold of the `func` branch. `T` is the table of values already computed by
the strong recursion, `l` the list of argument codes.

The result is `0` for failure and `r + 1` for success with vector code `r`; see the module
docstring for why this is `ℕ` and not `Option ℕ`. A lookup that is absent or `0` — that is, an
argument whose own decoding failed — fails the whole fold. -/
def stepVec (T : List ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun j acc ↦
    if T.getD j 0 = 0 ∨ acc = 0 then 0
    else Nat.pair (T.getD j 0 - 1) (acc - 1) + 2) 1

@[simp] lemma stepVec_nil (T : List ℕ) : stepVec T [] = 1 := rfl

lemma stepVec_cons (T : List ℕ) (j : ℕ) (l : List ℕ) :
    stepVec T (j :: l) =
      if T.getD j 0 = 0 ∨ stepVec T l = 0 then 0
      else Nat.pair (T.getD j 0 - 1) (stepVec T l - 1) + 2 := rfl

/-- With every lookup present and non-zero, the fold rebuilds the `vecToNat` code of the
arguments. -/
lemma stepVec_ofFn {T : List ℕ} {a : ℕ} {w u : Fin a → ℕ}
    (h : ∀ i, T.getD (w i) 0 = u i + 1) :
    stepVec T (List.ofFn w) = Matrix.vecToNat u + 1 := by
  induction a with
  | zero => simp [Matrix.vecToNat]
  | succ a ih =>
    rw [List.ofFn_succ, stepVec_cons,
      ih (w := fun i ↦ w i.succ) (u := fun i ↦ u i.succ) fun i ↦ by simpa using h i.succ,
      h 0, if_neg (by simp)]
    simp only [Nat.add_sub_cancel]
    simpa using (Matrix.encode_succ (u 0) (fun i ↦ u i.succ)).symm

/-- One absent-or-zero lookup anywhere kills the fold. -/
lemma stepVec_eq_zero {T : List ℕ} {l : List ℕ} {j : ℕ} (hj : j ∈ l)
    (h : T.getD j 0 = 0) : stepVec T l = 0 := by
  induction l with
  | nil => simp at hj
  | cons b l ih =>
    rw [stepVec_cons]
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact if_pos (Or.inl h)
    · exact if_pos (Or.inr (ih hj'))

-- `primrec` cannot unify `Primrec.list_foldr` with a concrete fold, so its arguments are named.
lemma primrec₂_stepVec : Primrec₂ stepVec :=
  Primrec.list_foldr (β := ℕ) (σ := ℕ)
    (f := fun p : List ℕ × List ℕ ↦ p.2) (g := fun _ ↦ (1 : ℕ))
    (h := fun p x ↦ if p.1.getD x.1 0 = 0 ∨ x.2 = 0 then 0
      else Nat.pair (p.1.getD x.1 0 - 1) (x.2 - 1) + 2)
    Primrec.snd (Primrec.const _) (by aesop (config := primrecConfig) )

@[aesop 10 safe apply (transparency := reducible)]
lemma primrec_stepVec {α : Type*} [Primcodable α] {T l : α → List ℕ}
    (hT : Primrec T) (hl : Primrec l) : Primrec fun a ↦ stepVec (T a) (l a) :=
  primrec₂_stepVec.comp hT hl

variable {L : Language} [L.Encodable] [L.Primcodable] {ξ : Type*} [Primcodable ξ]

/-- The four branches of `Semiterm.ofNat` at the level of codes, with `d + 1` the code being
decoded. Branch `2` is the `func` case: it checks that the argument vector decodes to the recorded
arity, that the function symbol decodes, and that every argument's own decoding succeeded — the
last through `stepVec`, reading the table. -/
def stepBody (n : ℕ) (T : List ℕ) (d : ℕ) : ℕ :=
    if d.unpair.1 = 0 then
      (if d.unpair.2 < n then Nat.pair 0 d.unpair.2 + 2 else 0)
    else if d.unpair.1 = 1 then
      (if (encode (decode d.unpair.2 : Option ξ)) = 0 then 0
        else Nat.pair 1 ((encode (decode d.unpair.2 : Option ξ)) - 1) + 2)
    else if d.unpair.1 = 2 then
      (if (Nat.natToList d.unpair.2.unpair.2.unpair.2).length = d.unpair.2.unpair.1 ∧
          (encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Func d.unpair.2.unpair.1))) ≠ 0 ∧
          stepVec T (Nat.natToList d.unpair.2.unpair.2.unpair.2) ≠ 0 then
        Nat.pair 2 (Nat.pair d.unpair.2.unpair.1
          (Nat.pair ((encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Func d.unpair.2.unpair.1))) - 1)
            (stepVec T (Nat.natToList d.unpair.2.unpair.2.unpair.2) - 1))) + 2
        else 0)
    else 0

/-- One step of the course-of-values recursion, at the level of codes: given the table `T` of the
values `encode (ofNat n j)` for every `j < T.length`, it returns `encode (ofNat n T.length)`. -/
def step (n : ℕ) (T : List ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ ↦ ℕ) T.length 0 (stepBody (L := L) (ξ := ξ) n T)

theorem primrec_step : Primrec₂ (step (L := L) (ξ := ξ)) := by
  unfold step stepBody;
  aesop (config := primrecConfig) 
abbrev table (n e : ℕ) : List ℕ :=
  (List.range e).map fun j ↦ encode (ofNat (L := L) (ξ := ξ) n j)

omit [L.Primcodable] in
@[simp] lemma table_length (n e : ℕ) : (table (L := L) (ξ := ξ) n e).length = e := by simp [table]

omit [L.Primcodable] in
lemma table_getD {n e j : ℕ} (h : j < e) :
    (table (L := L) (ξ := ξ) n e).getD j 0 = encode (ofNat (L := L) (ξ := ξ) n j) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

omit [L.Primcodable] in
/-- On the table of all previously computed values, the step function returns the next one — the
obligation `Primrec.nat_strong_rec` asks for.

Four branches, matching `ofNat`'s; the two atomic ones are arithmetic. In the `func` branch,
`natToVec` succeeding is tested as `natToList` having the recorded length
(`natToVec_isSome_of_length`/`natToVec_eq_none_of_length`), the function symbol's decoding is read
off `encode ∘ decode` being non-zero, and each argument's decoding is read out of the table, so
the branch never reconstructs a term; the argument-vector code comes from `stepVec_ofFn`, and when
an argument fails to decode, its table entry is `0` and `stepVec_eq_zero` collapses the fold,
matching `Matrix.getM` returning `none` on the other side. -/
theorem step_table (n e : ℕ) :
    step (L := L) (ξ := ξ) n (table (L := L) (ξ := ξ) n e) =
      encode (ofNat (L := L) (ξ := ξ) n e) := by
  rw [step, table_length]
  cases e with
  | zero => simp [ofNat]
  | succ d =>
  change stepBody (L := L) (ξ := ξ) n (table (L := L) (ξ := ξ) n (d + 1)) d = _
  rw [stepBody, ofNat]
  by_cases h0 : (Nat.unpair d).1 = 0
  · rw [if_pos h0, h0]
    by_cases hz : (Nat.unpair d).2 < n
    · rw [if_pos hz, dif_pos hz]
      simp [encode_eq_toNat, toNat]
    · rw [if_neg hz, dif_neg hz]
      simp
  by_cases h1 : (Nat.unpair d).1 = 1
  · rw [if_neg h0, if_pos h1, h1]
    rcases hx : (decode (Nat.unpair d).2 : Option ξ) with _ | x
    · simp
    · rw [if_neg (by simp)]
      simp [encode_eq_toNat, toNat]
  by_cases h2 : (Nat.unpair d).1 = 2
  · rw [if_neg h0, if_neg h1, if_pos h2, h2]
    simp only []
    rcases hv : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToVec
        (Nat.unpair (Nat.unpair d).2).1 with _ | v'
    · rw [if_neg ?_]
      · simp
      · rintro ⟨hlen, -, -⟩
        obtain ⟨w, hw⟩ := Nat.natToVec_isSome_of_length hlen
        rw [hw] at hv
        exact absurd hv (by simp)
    · have hl : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList = List.ofFn v' :=
        Nat.natToVec_eq_some_iff.mp hv
      have hlen : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList.length
          = (Nat.unpair (Nat.unpair d).2).1 := by rw [hl]; simp
      have hlt : ∀ i, v' i < d + 1 := fun i ↦
        Nat.lt_succ_iff.mpr <| le_trans (le_of_lt <| Nat.lt_of_eq_natToVec hv i)
          <| le_trans (Nat.unpair_right_le _) <| le_trans (Nat.unpair_right_le _)
          <| Nat.unpair_right_le _
      rcases hf : (decode (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).1 :
          Option (L.Func (Nat.unpair (Nat.unpair d).2).1)) with _ | f
      · rw [if_neg ?_]
        · simp
        · rintro ⟨-, hne, -⟩
          exact hne (by simp)
      · rcases hg : (Matrix.getM fun i ↦ ofNat (L := L) (ξ := ξ) n (v' i)) with _ | t
        · obtain ⟨i₀, hi₀⟩ : ∃ i, ofNat (L := L) (ξ := ξ) n (v' i) = none := by
            by_contra hcon
            push Not at hcon
            choose t ht using fun i ↦ Option.ne_none_iff_exists'.mp (hcon i)
            rw [Matrix.getM_option_eq_some_iff.mpr ht] at hg
            exact absurd hg (by simp)
          rw [if_neg ?_]
          · simp [hg]
          · rintro ⟨-, -, hne⟩
            refine hne (stepVec_eq_zero (j := v' i₀) ?_ ?_)
            · rw [hl]; exact List.mem_ofFn.mpr ⟨i₀, rfl⟩
            · rw [table_getD (hlt i₀), hi₀]; simp
        · have hT : ∀ i, (table (L := L) (ξ := ξ) n (d + 1)).getD (v' i) 0
              = encode (t i) + 1 := fun i ↦ by
            rw [table_getD (hlt i), Matrix.getM_option_eq_some_iff.mp hg i]
            simp
          have hsv : stepVec (table (L := L) (ξ := ξ) n (d + 1))
              (Nat.natToList (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2)
              = Matrix.vecToNat (fun i ↦ encode (t i)) + 1 := by
            rw [hl]; exact stepVec_ofFn hT
          rw [if_pos ⟨hlen, by simp, by rw [hsv]; simp⟩, hsv]
          simp [hg, encode_eq_toNat, toNat]
  · rw [if_neg h0, if_neg h1, if_neg h2]
    match hi : (Nat.unpair d).1 with
    | 0 => exact absurd hi h0
    | 1 => exact absurd hi h1
    | 2 => exact absurd hi h2
    | k + 3 => simp

/-- `fun n e ↦ encode (Semiterm.ofNat n e)` is primitive recursive: the term half of
issue #506. -/
theorem encode_ofNat_primrec :
    Primrec₂ fun n e : ℕ ↦ encode (ofNat (L := L) (ξ := ξ) n e) :=
  Primrec.nat_strong_rec _ (g := fun n T ↦ some (step (L := L) (ξ := ξ) n T))
    (Primrec.option_some.comp primrec_step) fun n e ↦ congrArg some (step_table n e)

@[aesop 10 safe apply (transparency := reducible)]
lemma encode_decode_primrec {α : Type*} [Primcodable α] {n e : α → ℕ}
    (hn : Primrec n) (he : Primrec e) :
    Primrec fun a ↦ encode (decode (e a) : Option (Semiterm L ξ (n a))) :=
  ((encode_ofNat_primrec (L := L) (ξ := ξ)).comp hn he).of_eq fun _ ↦ rfl

/-- The instance sits on the `Encodable` instance already in `Basic/Coding.lean`, so nothing
downstream sees a new `encode`; the examples below check that, and that `decode` is still
`ofNat`. -/
instance primcodable {n : ℕ} : Primcodable (Semiterm L ξ n) where
  toEncodable := Semiterm.encodable
  prim := Primrec.nat_iff.mp <|
    (encode_ofNat_primrec (L := L) (ξ := ξ)).comp (Primrec.const n) Primrec.id

example {n : ℕ} : (Semiterm.primcodable (L := L) (ξ := ξ) (n := n)).toEncodable
    = Semiterm.encodable := by with_reducible_and_instances rfl

example {n : ℕ} (t : Semiterm L ξ n) : encode t = toNat t := rfl

example {n : ℕ} (e : ℕ) : (decode e : Option (Semiterm L ξ n)) = ofNat n e := rfl

example {n : ℕ} (t : Semiterm L ξ n) : (decode (encode t) : Option (Semiterm L ξ n)) = some t :=
  Encodable.encodek t

end Semiterm

namespace Semiformula

open FFL.FirstOrder.Semiterm

variable {L : Language} [L.Encodable] [L.Primcodable] {ξ : Type*} [Primcodable ξ]

/-- The `rel`/`nrel` argument fold, the term-decoding sibling of `Semiterm.stepVec`. Where the
term version reads each argument out of the strong-recursion table, this decodes each argument
code as a term of `Semiterm L ξ n` — the arguments of a relation are terms, not sub-formulas, so
they are in no table. `0` is failure and `r + 1` success, as there. -/
def stepVecT (n : ℕ) (l : List ℕ) : ℕ :=
  l.foldr (fun j acc ↦
    if encode (decode j : Option (Semiterm L ξ n)) = 0 ∨ acc = 0 then 0
    else Nat.pair (encode (decode j : Option (Semiterm L ξ n)) - 1) (acc - 1) + 2) 1

omit [L.Primcodable] in
@[simp] lemma stepVecT_nil (n : ℕ) : stepVecT (L := L) (ξ := ξ) n [] = 1 := rfl

omit [L.Primcodable] in
lemma stepVecT_cons (n : ℕ) (j : ℕ) (l : List ℕ) :
    stepVecT (L := L) (ξ := ξ) n (j :: l) =
      if encode (decode j : Option (Semiterm L ξ n)) = 0 ∨ stepVecT (L := L) (ξ := ξ) n l = 0 then 0
      else Nat.pair (encode (decode j : Option (Semiterm L ξ n)) - 1)
        (stepVecT (L := L) (ξ := ξ) n l - 1) + 2 := rfl

omit [L.Primcodable] in
lemma stepVecT_ofFn {n a : ℕ} {w u : Fin a → ℕ}
    (h : ∀ i, encode (decode (w i) : Option (Semiterm L ξ n)) = u i + 1) :
    stepVecT (L := L) (ξ := ξ) n (List.ofFn w) = Matrix.vecToNat u + 1 := by
  induction a with
  | zero => simp [Matrix.vecToNat]
  | succ a ih =>
    rw [List.ofFn_succ, stepVecT_cons,
      ih (w := fun i ↦ w i.succ) (u := fun i ↦ u i.succ) fun i ↦ by simpa using h i.succ,
      h 0, if_neg (by simp)]
    simp only [Nat.add_sub_cancel]
    simpa using (Matrix.encode_succ (u 0) (fun i ↦ u i.succ)).symm

omit [L.Primcodable] in
lemma stepVecT_eq_zero {n : ℕ} {l : List ℕ} {j : ℕ} (hj : j ∈ l)
    (h : encode (decode j : Option (Semiterm L ξ n)) = 0) : stepVecT (L := L) (ξ := ξ) n l = 0 := by
  induction l with
  | nil => simp at hj
  | cons b l ih =>
    rw [stepVecT_cons]
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact if_pos (Or.inl h)
    · exact if_pos (Or.inr (ih hj'))

-- See `Semiterm.primrec₂_stepVec`.
lemma primrec₂_stepVecT : Primrec₂ (stepVecT (L := L) (ξ := ξ)) :=
  Primrec.list_foldr (β := ℕ) (σ := ℕ)
    (f := fun p : ℕ × List ℕ ↦ p.2) (g := fun _ ↦ (1 : ℕ))
    (h := fun p x ↦ if encode (decode x.1 : Option (Semiterm L ξ p.1)) = 0 ∨ x.2 = 0 then 0
      else Nat.pair (encode (decode x.1 : Option (Semiterm L ξ p.1)) - 1) (x.2 - 1) + 2)
    Primrec.snd (Primrec.const _) (by aesop (config := primrecConfig) )

@[aesop 10 safe apply (transparency := reducible)]
lemma primrec_stepVecT {α : Type*} [Primcodable α] {n : α → ℕ} {l : α → List ℕ}
    (hn : Primrec n) (hl : Primrec l) :
    Primrec fun a ↦ stepVecT (L := L) (ξ := ξ) (n a) (l a) :=
  primrec₂_stepVecT.comp hn hl

/-! ### The formula step function

`Semiformula.ofNat` cannot use `Primrec.nat_strong_rec`: the `∀`/`∃` branches recurse at
`ofNat (n + 1)`, so the arity changes as the recursion descends, while `nat_strong_rec` holds its
parameter fixed and tabulates one arity only. The recursion is therefore run by
`Primrec.nat_omega_rec'` over pairs `(n, e)`, with `e` as the measure and `subArgs` naming the
immediate sub-formulas — two at the same arity for `⋏`/`⋎`, one at the successor arity for
`∀`/`∃`, and none elsewhere. The measure obligation `subArgs_ord` is `ofNat`'s own internal
`< e + 1` bounds read back.

`step` is written with an `if` rather than a `Nat.casesOn`: a `casesOn` adds a level to the tower
of products the ambient argument lives in (`((ℕ × ℕ) × List ℕ) × ℕ` instead of
`(ℕ × ℕ) × List ℕ`), and elaboration of the `Primrec` combinators diverges on it, exactly as it
did on an `Option`-valued fold in the term half. -/

def stepBody (n d : ℕ) (vs : List ℕ) : ℕ :=
    if d.unpair.1 = 0 then
      (if (Nat.natToList d.unpair.2.unpair.2.unpair.2).length = d.unpair.2.unpair.1 ∧
          (encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Rel d.unpair.2.unpair.1))) ≠ 0 ∧
          stepVecT (L := L) (ξ := ξ) n (Nat.natToList d.unpair.2.unpair.2.unpair.2) ≠ 0 then
        Nat.pair 0 (Nat.pair d.unpair.2.unpair.1
          (Nat.pair ((encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Rel d.unpair.2.unpair.1))) - 1)
            (stepVecT (L := L) (ξ := ξ) n (Nat.natToList d.unpair.2.unpair.2.unpair.2) - 1))) + 2
        else 0)
    else if d.unpair.1 = 1 then
      (if (Nat.natToList d.unpair.2.unpair.2.unpair.2).length = d.unpair.2.unpair.1 ∧
          (encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Rel d.unpair.2.unpair.1))) ≠ 0 ∧
          stepVecT (L := L) (ξ := ξ) n (Nat.natToList d.unpair.2.unpair.2.unpair.2) ≠ 0 then
        Nat.pair 1 (Nat.pair d.unpair.2.unpair.1
          (Nat.pair ((encode (decode d.unpair.2.unpair.2.unpair.1 :
            Option (L.Rel d.unpair.2.unpair.1))) - 1)
            (stepVecT (L := L) (ξ := ξ) n (Nat.natToList d.unpair.2.unpair.2.unpair.2) - 1))) + 2
        else 0)
    else if d.unpair.1 = 2 then Nat.pair 2 0 + 2
    else if d.unpair.1 = 3 then Nat.pair 3 0 + 2
    else if d.unpair.1 = 4 then
      (if vs.getD 0 0 = 0 ∨ vs.getD 1 0 = 0 then 0
        else Nat.pair 4 (Nat.pair (vs.getD 0 0 - 1) (vs.getD 1 0 - 1)) + 2)
    else if d.unpair.1 = 5 then
      (if vs.getD 0 0 = 0 ∨ vs.getD 1 0 = 0 then 0
        else Nat.pair 5 (Nat.pair (vs.getD 0 0 - 1) (vs.getD 1 0 - 1)) + 2)
    else if d.unpair.1 = 6 then
      (if vs.getD 0 0 = 0 then 0 else Nat.pair 6 (vs.getD 0 0 - 1) + 2)
    else if d.unpair.1 = 7 then
      (if vs.getD 0 0 = 0 then 0 else Nat.pair 7 (vs.getD 0 0 - 1) + 2)
    else 0

def step (n e : ℕ) (vs : List ℕ) : ℕ :=
  if e = 0 then 0 else stepBody (L := L) (ξ := ξ) n (e - 1) vs

def subArgs (b : ℕ × ℕ) : List (ℕ × ℕ) :=
  Nat.casesOn (motive := fun _ ↦ List (ℕ × ℕ)) b.2 [] fun d ↦
    if d.unpair.1 = 4 ∨ d.unpair.1 = 5 then [(b.1, d.unpair.2.unpair.1), (b.1, d.unpair.2.unpair.2)]
    else if d.unpair.1 = 6 ∨ d.unpair.1 = 7 then [(b.1 + 1, d.unpair.2)]
    else []

omit [L.Primcodable] in
lemma subArgs_succ (n d : ℕ) : subArgs (n, d + 1) =
    (if d.unpair.1 = 4 ∨ d.unpair.1 = 5 then
        [(n, d.unpair.2.unpair.1), (n, d.unpair.2.unpair.2)]
      else if d.unpair.1 = 6 ∨ d.unpair.1 = 7 then [(n + 1, d.unpair.2)] else []) := rfl

omit [L.Primcodable] in
private lemma vs_bin (n d : ℕ) (h : d.unpair.1 = 4 ∨ d.unpair.1 = 5) :
    (subArgs (n, d + 1)).map (fun b ↦ encode (ofNat (L := L) (ξ := ξ) b.1 b.2))
      = [encode (ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.1),
         encode (ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.2)] := by
  rw [subArgs_succ, if_pos h]; simp

omit [L.Primcodable] in
private lemma vs_quant (n d : ℕ) (h45 : ¬(d.unpair.1 = 4 ∨ d.unpair.1 = 5))
    (h : d.unpair.1 = 6 ∨ d.unpair.1 = 7) :
    (subArgs (n, d + 1)).map (fun b ↦ encode (ofNat (L := L) (ξ := ξ) b.1 b.2))
      = [encode (ofNat (L := L) (ξ := ξ) (n + 1) d.unpair.2)] := by
  rw [subArgs_succ, if_neg h45, if_pos h]; simp

lemma subArgs_ord (b : ℕ × ℕ) : ∀ b' ∈ subArgs b, b'.2 < b.2 := by
  rcases b with ⟨n, e⟩
  cases e with
  | zero => simp [subArgs]
  | succ d =>
    rw [subArgs_succ]
    by_cases h4 : d.unpair.1 = 4 ∨ d.unpair.1 = 5
    · rw [if_pos h4]
      intro b' hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
      have h1 : d.unpair.2.unpair.1 ≤ d := le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _)
      have h2 : d.unpair.2.unpair.2 ≤ d := le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)
      rcases hb' with rfl | rfl <;> simp <;> omega
    · rw [if_neg h4]
      by_cases h6 : d.unpair.1 = 6 ∨ d.unpair.1 = 7
      · rw [if_pos h6]
        intro b' hb'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
        have : d.unpair.2 ≤ d := Nat.unpair_right_le _
        rcases hb' with rfl; simp; omega
      · rw [if_neg h6]; simp

omit [L.Primcodable] in
theorem step_correct (n e : ℕ) :
    step (L := L) (ξ := ξ) n e
      ((subArgs (n, e)).map (fun b ↦ encode (ofNat (L := L) (ξ := ξ) b.1 b.2)))
      = encode (ofNat (L := L) (ξ := ξ) n e) := by
  cases e with
  | zero => simp [step, ofNat]
  | succ d =>
  rw [step, if_neg (Nat.succ_ne_zero d), Nat.add_sub_cancel, stepBody, ofNat]
  by_cases h4 : d.unpair.1 = 4
  · rw [vs_bin n d (Or.inl h4), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos h4, h4]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rcases hφ : ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.1 with _ | φ
    · simp
    · rcases hψ : ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.2 with _ | ψ
      · simp
      · rw [if_neg (by simp)]
        simp [encode_eq_toNat, toNat]
  by_cases h5 : d.unpair.1 = 5
  · rw [vs_bin n d (Or.inr h5), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h5, h5]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rcases hφ : ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.1 with _ | φ
    · simp
    · rcases hψ : ofNat (L := L) (ξ := ξ) n d.unpair.2.unpair.2 with _ | ψ
      · simp
      · rw [if_neg (by simp)]
        simp [encode_eq_toNat, toNat]
  by_cases h6 : d.unpair.1 = 6
  · rw [vs_quant n d (by simp [h6]) (Or.inl h6), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos h6, h6]
    simp only [List.getD_cons_zero]
    rcases hφ : ofNat (L := L) (ξ := ξ) (n + 1) d.unpair.2 with _ | φ
    · simp
    · rw [if_neg (by simp)]
      simp [encode_eq_toNat, toNat]
  by_cases h7 : d.unpair.1 = 7
  · rw [vs_quant n d (by simp [h7]) (Or.inr h7), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos h7, h7]
    simp only [List.getD_cons_zero]
    rcases hφ : ofNat (L := L) (ξ := ξ) (n + 1) d.unpair.2 with _ | φ
    · simp
    · rw [if_neg (by simp)]
      simp [encode_eq_toNat, toNat]
  by_cases h2 : d.unpair.1 = 2
  · rw [if_neg (by omega), if_neg (by omega), if_pos h2, h2]
    simp [encode_eq_toNat, toNat]
  by_cases h3 : d.unpair.1 = 3
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos h3, h3]
    simp [encode_eq_toNat, toNat]
  by_cases h0 : d.unpair.1 = 0
  · rw [if_pos h0, h0]
    simp only []
    rcases hv : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToVec
        (Nat.unpair (Nat.unpair d).2).1 with _ | v'
    · rw [if_neg ?_]
      · simp
      · rintro ⟨hlen, -, -⟩
        obtain ⟨w, hw⟩ := Nat.natToVec_isSome_of_length hlen
        rw [hw] at hv; exact absurd hv (by simp)
    · have hl : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList = List.ofFn v' :=
        Nat.natToVec_eq_some_iff.mp hv
      have hlen : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList.length
          = (Nat.unpair (Nat.unpair d).2).1 := by rw [hl]; simp
      rcases hR : (decode (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).1 :
          Option (L.Rel (Nat.unpair (Nat.unpair d).2).1)) with _ | R
      · rw [if_neg ?_]
        · simp
        · rintro ⟨-, hne, -⟩; exact hne (by simp)
      · rcases hg : (Matrix.getM fun i ↦ (decode (v' i) : Option (Semiterm L ξ n))) with _ | t
        · obtain ⟨i₀, hi₀⟩ : ∃ i, (decode (v' i) : Option (Semiterm L ξ n)) = none := by
            by_contra hcon
            push Not at hcon
            choose t ht using fun i ↦ Option.ne_none_iff_exists'.mp (hcon i)
            rw [Matrix.getM_option_eq_some_iff.mpr ht] at hg; exact absurd hg (by simp)
          rw [if_neg ?_]
          · simp [hg]
          · rintro ⟨-, -, hne⟩
            refine hne (stepVecT_eq_zero (j := v' i₀) ?_ ?_)
            · rw [hl]; exact List.mem_ofFn.mpr ⟨i₀, rfl⟩
            · rw [hi₀]; simp
        · have hT : ∀ i, encode (decode (v' i) : Option (Semiterm L ξ n)) = encode (t i) + 1 :=
            fun i ↦ by rw [Matrix.getM_option_eq_some_iff.mp hg i]; simp
          have hsv : stepVecT (L := L) (ξ := ξ) n
              (Nat.natToList (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2)
              = Matrix.vecToNat (fun i ↦ encode (t i)) + 1 := by rw [hl]; exact stepVecT_ofFn hT
          rw [if_pos ⟨hlen, by simp, by rw [hsv]; simp⟩, hsv]
          simp [hg, encode_eq_toNat, toNat]
  by_cases h1 : d.unpair.1 = 1
  · rw [if_neg h0, if_pos h1, h1]
    simp only []
    rcases hv : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToVec
        (Nat.unpair (Nat.unpair d).2).1 with _ | v'
    · rw [if_neg ?_]
      · simp
      · rintro ⟨hlen, -, -⟩
        obtain ⟨w, hw⟩ := Nat.natToVec_isSome_of_length hlen
        rw [hw] at hv; exact absurd hv (by simp)
    · have hl : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList = List.ofFn v' :=
        Nat.natToVec_eq_some_iff.mp hv
      have hlen : (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2.natToList.length
          = (Nat.unpair (Nat.unpair d).2).1 := by rw [hl]; simp
      rcases hR : (decode (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).1 :
          Option (L.Rel (Nat.unpair (Nat.unpair d).2).1)) with _ | R
      · rw [if_neg ?_]
        · simp
        · rintro ⟨-, hne, -⟩; exact hne (by simp)
      · rcases hg : (Matrix.getM fun i ↦ (decode (v' i) : Option (Semiterm L ξ n))) with _ | t
        · obtain ⟨i₀, hi₀⟩ : ∃ i, (decode (v' i) : Option (Semiterm L ξ n)) = none := by
            by_contra hcon
            push Not at hcon
            choose t ht using fun i ↦ Option.ne_none_iff_exists'.mp (hcon i)
            rw [Matrix.getM_option_eq_some_iff.mpr ht] at hg; exact absurd hg (by simp)
          rw [if_neg ?_]
          · simp [hg]
          · rintro ⟨-, -, hne⟩
            refine hne (stepVecT_eq_zero (j := v' i₀) ?_ ?_)
            · rw [hl]; exact List.mem_ofFn.mpr ⟨i₀, rfl⟩
            · rw [hi₀]; simp
        · have hT : ∀ i, encode (decode (v' i) : Option (Semiterm L ξ n)) = encode (t i) + 1 :=
            fun i ↦ by rw [Matrix.getM_option_eq_some_iff.mp hg i]; simp
          have hsv : stepVecT (L := L) (ξ := ξ) n
              (Nat.natToList (Nat.unpair (Nat.unpair (Nat.unpair d).2).2).2)
              = Matrix.vecToNat (fun i ↦ encode (t i)) + 1 := by rw [hl]; exact stepVecT_ofFn hT
          rw [if_pos ⟨hlen, by simp, by rw [hsv]; simp⟩, hsv]
          simp [hg, encode_eq_toNat, toNat]
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
      if_neg h5, if_neg h6, if_neg h7]
    match hi : d.unpair.1 with
    | 0 => exact absurd hi h0
    | 1 => exact absurd hi h1
    | 2 => exact absurd hi h2
    | 3 => exact absurd hi h3
    | 4 => exact absurd hi h4
    | 5 => exact absurd hi h5
    | 6 => exact absurd hi h6
    | 7 => exact absurd hi h7
    | k + 8 => simp

theorem primrec_subArgs : Primrec subArgs := by
  unfold subArgs;
  aesop (config := primrecConfig) 
theorem primrec_step :
    Primrec fun q : (ℕ × ℕ) × List ℕ ↦ step (L := L) (ξ := ξ) q.1.1 q.1.2 q.2 := by
  unfold step stepBody;
  aesop (config := primrecConfig) 
/-- `fun n e ↦ encode (Semiformula.ofNat n e)` is primitive recursive. With
`Semiterm.encode_ofNat_primrec` this closes issue #506: `Primcodable` instances for both
`Semiterm L ξ n` and `Semiformula L ξ n`, for every language satisfying the uniform-in-arity
condition `Language.Primcodable`. -/
theorem encode_ofNat_primrec :
    Primrec₂ fun n e : ℕ ↦ encode (ofNat (L := L) (ξ := ξ) n e) :=
  Primrec.nat_omega_rec' (fun b : ℕ × ℕ ↦ encode (ofNat (L := L) (ξ := ξ) b.1 b.2))
    (m := fun b ↦ b.2) (l := subArgs)
    (g := fun b vs ↦ some (step (L := L) (ξ := ξ) b.1 b.2 vs))
    Primrec.snd primrec_subArgs (Primrec.option_some.comp primrec_step)
    subArgs_ord (fun b ↦ congrArg some (step_correct b.1 b.2))

/-- As with the term instance, this sits on `Semiformula.encodable` rather than introducing a
second `Encodable`; the examples below check that, and that `encode` and `decode` are still
`toNat` and `ofNat` definitionally. -/
instance primcodable {n : ℕ} : Primcodable (Semiformula L ξ n) where
  toEncodable := Semiformula.encodable
  prim := Primrec.nat_iff.mp <|
    (encode_ofNat_primrec (L := L) (ξ := ξ)).comp (Primrec.const n) Primrec.id

example {n : ℕ} : (Semiformula.primcodable (L := L) (ξ := ξ) (n := n)).toEncodable
    = Semiformula.encodable := by with_reducible_and_instances rfl

example {n : ℕ} (φ : Semiformula L ξ n) : encode φ = toNat φ := rfl

example {n : ℕ} (e : ℕ) : (decode e : Option (Semiformula L ξ n)) = ofNat n e := rfl

example {n : ℕ} (φ : Semiformula L ξ n) :
    (decode (encode φ) : Option (Semiformula L ξ n)) = some φ := Encodable.encodek φ

-- `encode`, not `toNat`: the two differ at `reducible` transparency.
theorem primrec₂_and {n : ℕ} : Primrec₂ (fun φ ψ : Semiformula L ξ n ↦ φ ⋏ ψ) :=
  Primrec₂.encode_iff.mp <| Primrec₂.of_eq
    (f := fun φ ψ : Semiformula L ξ n ↦ Nat.pair 4 ((encode φ).pair (encode ψ)) + 1)
    (by aesop (config := primrecConfig) ) fun φ ψ ↦ (encode_and φ ψ).symm

theorem primrec₂_or {n : ℕ} : Primrec₂ (fun φ ψ : Semiformula L ξ n ↦ φ ⋎ ψ) :=
  Primrec₂.encode_iff.mp <| Primrec₂.of_eq
    (f := fun φ ψ : Semiformula L ξ n ↦ Nat.pair 5 ((encode φ).pair (encode ψ)) + 1)
    (by aesop (config := primrecConfig) ) fun φ ψ ↦ (encode_or φ ψ).symm

end Semiformula

end FFL.FirstOrder

end
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.Fixpoint (from Foundation/FirstOrder/Arithmetic/HFS/Fixpoint.lean) -/


section
/-!

# Fixpoint Construction

This is a version of the Knaster-Tarski theorem on fixpoints for $\mathsf I\Sigma_1$.

This is described in theorems 2.15 – 2.16 of [NS26].

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace Fixpoint

-- `Fixpoint` is intentionally re-opened here even though the ambient namespace
-- already contains it; renaming would break the widely-used public API
-- (`Arithmetic.Fixpoint.*`). Suppress the new dupNamespace linter for the
-- declarations in this namespace (the option is scoped by `namespace`/`end` and
-- reverts automatically at `end Fixpoint`).
set_option linter.dupNamespace false

structure Blueprint (k : ℕ) where
  core : 𝚫ᴬ₁.Semisentence (k + 2)

namespace Blueprint

variable {k} (φ : Blueprint k)

instance : Coe (Blueprint k) (𝚫ᴬ₁.Semisentence (k + 2)) := ⟨Blueprint.core⟩

def succDef : 𝚺ᴬ₁.Semisentence (k + 3) := .mkSigma
  (Semiformula.ballLT ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 2, Semiterm.numeral 1])])) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 0, Semiterm.bvar 1])) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 0, Semiterm.bvar 3])) ((φ.core.sigma ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 4))))))))) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 0, Semiterm.bvar 3])) ((φ.core.pi ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 4))))))) ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 0, Semiterm.bvar 1]))))))

def prBlueprint : PR.Blueprint k where
  zero := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])
  succ := φ.succDef

def limSeqDef : 𝚺ᴬ₁.Semisentence (k + 2) := (φ.prBlueprint).resultDef

def fixpointDef : 𝚺ᴬ₁.Semisentence (k + 1) :=
  .mkSigma (∃¹ (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((φ.limSeqDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 3))))) ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 2, Semiterm.bvar 0])))))

def fixpointDefΔ₁ : 𝚫ᴬ₁.Semisentence (k + 1) := .mkDelta
  (.mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((φ.limSeqDef ⇜ (Semiterm.bvar 0 :> ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1]) :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 2))))) ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 1, Semiterm.bvar 0])))))
  (.mkPi (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((φ.limSeqDef ⇜ (Semiterm.bvar 0 :> ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1]) :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 2))))) ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 1, Semiterm.bvar 0])))))

end Blueprint

variable (V)

structure Construction {k : ℕ} (φ : Blueprint k) where
  /-- `c.Φ v Y x` states that `x ∈ Φ(Y)`. -/
  Φ : (Fin k → V) → Set V → V → Prop
  defined : 𝚫ᴬ₁.Defined (fun v ↦ Φ (v ·.succ.succ) {x | x ∈ v 1} (v 0)) φ.core
  monotone {C C' : Set V} (h : C ⊆ C') {v x} : Φ v C x → Φ v C' x

class Construction.Finite {k : ℕ} {φ : Blueprint k} (c : Construction V φ) where
  finite {C : Set V} {v x} : c.Φ v C x → ∃ m, c.Φ v {y ∈ C | y < m} x

class Construction.StrongFinite {k : ℕ} {φ : Blueprint k} (c : Construction V φ) where
  strong_finite {C : Set V} {v x} : c.Φ v C x → c.Φ v {y ∈ C | y < x} x

instance {k : ℕ} {φ : Blueprint k} (c : Construction V φ) [c.StrongFinite] : c.Finite where
  finite {_ _ x} := fun h ↦ ⟨x, Construction.StrongFinite.strong_finite h⟩

variable {V}

namespace Construction

variable {k : ℕ} {φ : Blueprint k} (c : Construction V φ) (v : Fin k → V)

lemma eval_formula (v : Fin k.succ.succ → V) :
    φ.core.val.Evalb v ↔ c.Φ (v ·.succ.succ) {x | x ∈ v 1} (v 0) := c.defined.iff

lemma succ_existsUnique (s ih : V) :
    ∃! u : V, ∀ x, (x ∈ u ↔ x ≤ s ∧ c.Φ v {z | z ∈ ih} x) := by
  have : 𝚺ᴬ₁-Predicate fun x ↦ x ≤ s ∧ c.Φ v {z | z ∈ ih} x := by
    apply Bounding.HierarchySymbol.Definable.and (by aesop (config := { terminal := true }))
      ⟨φ.core.sigma.rew <| Rew.embSubsts (#0 :> &ih :> fun i ↦ &(v i)),
        by intro x; simp [Bounding.HierarchySymbol.Semiformula.val_sigma, c.eval_formula]⟩
  exact finite_comprehension₁! this
    ⟨s + 1, fun i ↦ by rintro ⟨hi, _⟩; exact lt_succ_iff_le.mpr hi⟩

noncomputable def succ (s ih : V) : V := Classical.choose! (c.succ_existsUnique v s ih)

variable {v}

lemma mem_succ_iff {v : Fin k → V} {s ih x : V} :
    x ∈ c.succ v s ih ↔ x ≤ s ∧ c.Φ v {z | z ∈ ih} x :=
  Classical.choose!_spec (c.succ_existsUnique v s ih) x

private lemma succ_graph {u v s ih} :
    u = c.succ v s ih ↔ ∀ x < u + (s + 1), x ∈ u ↔ x ≤ s ∧ c.Φ v {z | z ∈ ih} x :=
  ⟨by rintro rfl x _; simp [mem_succ_iff], by
    intro h; apply mem_ext
    intro x; constructor
    · intro hx; exact c.mem_succ_iff.mpr <| h x (lt_of_lt_of_le (lt_of_mem hx) (by simp)) |>.mp hx
    · intro hx
      exact h x (lt_of_lt_of_le (lt_succ_iff_le.mpr (c.mem_succ_iff.mp hx).1)
        (by simp)) |>.mpr (c.mem_succ_iff.mp hx)⟩

lemma succ_defined : 𝚺ᴬ₁.DefinedFunction
    (fun v : Fin (k + 2) → V ↦ c.succ (v ·.succ.succ) (v 1) (v 0)) φ.succDef :=
  .mk fun v ↦ by
  simp [Blueprint.succDef, succ_graph, Bounding.HierarchySymbol.Semiformula.val_sigma,
    c.eval_formula,
    c.defined.proper.iff', -and_imp,  BinderNotation.finSuccItr]
  grind

lemma eval_succDef (v : Fin (k + 3) → V) :
    φ.succDef.val.Evalb v ↔ v 0 = c.succ (v ·.succ.succ.succ) (v 2) (v 1) := c.succ_defined.iff

noncomputable def prConstruction : PR.Construction V φ.prBlueprint where
  zero := fun _ ↦ ∅
  succ := c.succ
  zero_defined := .mk fun v ↦ by simp [Blueprint.prBlueprint, emptyset_def]
  succ_defined := .mk fun v ↦ by simp [Blueprint.prBlueprint, c.eval_succDef]

variable (v)

noncomputable def limSeq (s : V) : V := c.prConstruction.result v s

variable {v}

@[simp] lemma limSeq_zero : c.limSeq v 0 = ∅ := by simp [limSeq, prConstruction]

lemma limSeq_succ (s : V) : c.limSeq v (s + 1) = c.succ v s (c.limSeq v s) := by
  simp [limSeq, prConstruction]

lemma termSet_defined : 𝚺ᴬ₁.DefinedFunction (fun v ↦ c.limSeq (v ·.succ) (v 0)) φ.limSeqDef := .mk
  fun v ↦ by simp [c.prConstruction.result_defined_iff, Blueprint.limSeqDef]; rfl

@[simp] lemma eval_limSeqDef (v : Fin (k + 2) → V) :
    φ.limSeqDef.val.Evalb v ↔ v 0 = c.limSeq (v ·.succ.succ) (v 1) := c.termSet_defined.iff

instance limSeq_definable :
  𝚺ᴬ₁.DefinableFunction (fun v ↦ c.limSeq (v ·.succ) (v 0)) := c.termSet_defined.to_definable

@[simp, aesop 10 safe] instance limSeq_definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1].DefinableFunction (fun v ↦ c.limSeq (v ·.succ) (v 0)) :=
  c.limSeq_definable.of_sigmaOne

lemma mem_limSeq_succ_iff {x s : V} :
    x ∈ c.limSeq v (s + 1) ↔ x ≤ s ∧ c.Φ v {z | z ∈ c.limSeq v s} x := by
  simp [limSeq_succ, mem_succ_iff]

lemma limSeq_cumulative {s s' : V} : s ≤ s' → c.limSeq v s ⊆ c.limSeq v s' := by
  induction s' using ISigma1.sigma1_succ_induction generalizing s
  · apply Bounding.HierarchySymbol.Definable.arithmetic_ball_le (by aesop (config := { terminal := true }))
    apply Bounding.HierarchySymbol.Definable.comp₂
    · exact ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #1 :> fun i ↦ &(v i)),
      by intro v; simp [c.eval_limSeqDef]⟩
    · exact ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #2 :> fun i ↦ &(v i)),
      by intro v; simp [c.eval_limSeqDef]⟩
  case zero =>
    simp only [nonpos_iff_eq_zero, limSeq_zero]; rintro rfl; simp
  case succ s' ih =>
    intro hs u hu
    rcases zero_or_succ s with (rfl | ⟨s, rfl⟩)
    · simp at hu
    have hs : s ≤ s' := by simpa using hs
    rcases c.mem_limSeq_succ_iff.mp hu with ⟨hu, Hu⟩
    exact c.mem_limSeq_succ_iff.mpr ⟨_root_.le_trans hu hs, c.monotone (fun z hz ↦ ih hs hz) Hu⟩

lemma mem_limSeq_self [c.StrongFinite] {u s : V} :
    u ∈ c.limSeq v s → u ∈ c.limSeq v (u + 1) := by
  induction u using ISigma1.pi1_order_induction generalizing s
  · apply Bounding.HierarchySymbol.Definable.all
    apply Bounding.HierarchySymbol.Definable.imp
    · apply Bounding.HierarchySymbol.Definable.comp₂
        ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #1 :> fun i ↦ &(v i)),
          by intro v; simp [c.eval_limSeqDef]⟩
        (by aesop (config := { terminal := true }))
    · apply Bounding.HierarchySymbol.Definable.comp₂
        ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 2, Semiterm.numeral 1]) :> fun i ↦ &(v i)),
          by intro v; simp [c.eval_limSeqDef]⟩
        (by aesop (config := { terminal := true }))
  case ind u ih =>
    rcases zero_or_succ s with (rfl | ⟨s, rfl⟩)
    · simp
    intro hu
    rcases c.mem_limSeq_succ_iff.mp hu with ⟨_, Hu⟩
    have : c.Φ v {z | z ∈ c.limSeq v s ∧ z < u} u := StrongFinite.strong_finite Hu
    have : c.Φ v {z | z ∈ c.limSeq v u} u :=
      c.monotone (by
        simp only [Set.ofPred_subset_ofPred, and_imp]
        intro z hz hzu
        exact c.limSeq_cumulative (succ_le_iff_lt.mpr hzu) (ih z hzu hz))
        this
    exact c.mem_limSeq_succ_iff.mpr ⟨by rfl, this⟩

variable (v)

/-- `c.Fixpoint v x` states that `x ∈ Φ_Fix` (for a specific witness `Φ_Fix`). -/
def Fixpoint (x : V) : Prop := ∃ s, x ∈ c.limSeq v s

variable {v}

lemma fixpoint_iff [c.StrongFinite] {x : V} : c.Fixpoint v x ↔ x ∈ c.limSeq v (x + 1) :=
  ⟨by rintro ⟨s, hs⟩; exact c.mem_limSeq_self hs, fun h ↦ ⟨x + 1, h⟩⟩

lemma fixpoint_iff_succ {x : V} : c.Fixpoint v x ↔ ∃ u, x ∈ c.limSeq v (u + 1) :=
  ⟨by
    rintro ⟨u, h⟩
    rcases zero_or_succ u with (rfl | ⟨u, rfl⟩)
    · simp at h
    · exact ⟨u, h⟩, by rintro ⟨u, h⟩; exact ⟨u + 1, h⟩⟩

lemma finite_upperbound (m : V) : ∃ s, ∀ z < m, c.Fixpoint v z → z ∈ c.limSeq v s := by
  have : ∃ F : V, ∀ x, x ∈ F ↔ x < m ∧ c.Fixpoint v x := by
    have : 𝚺ᴬ₁-Predicate fun x ↦ x < m ∧ c.Fixpoint v x :=
      Bounding.HierarchySymbol.Definable.and (by aesop (config := { terminal := true }))
        (Bounding.HierarchySymbol.Definable.exs
          (Bounding.HierarchySymbol.Definable.comp₂
            ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #1 :> fun i ↦ &(v i)),
              by intro v; simp [c.eval_limSeqDef]⟩
            (by aesop (config := { terminal := true }))))
    exact finite_comprehension₁! this ⟨m, fun i hi ↦ hi.1⟩ |>.exists
  rcases this with ⟨F, hF⟩
  have : ∀ x ∈ F, ∃ u, x ∈ c.limSeq v u := by
    intro x hx; exact hF x |>.mp hx |>.2
  have : ∃ f, IsMapping f ∧ domain f = F ∧ ∀ (x y : V), (pair (x) (y)) ∈ f →
      x ∈ c.limSeq v y := sigmaOne_skolem
    (by apply Bounding.HierarchySymbol.Definable.comp₂
          ⟨φ.limSeqDef.rew <| Rew.embSubsts (#0 :> #2 :> fun i ↦ &(v i)),
            by intro v; simp [c.eval_limSeqDef]⟩
          (by aesop (config := { terminal := true }))) this
  rcases this with ⟨f, mf, rfl, hf⟩
  exact ⟨f, by
    intro z hzm hz
    have : ∃ u, (pair (z) (u)) ∈ f := mf.get_exists_uniq ((hF z).mpr ⟨hzm, hz⟩) |>.exists
    rcases this with ⟨u, hu⟩
    have : z ∈ c.limSeq v u := hf z u hu
    exact c.limSeq_cumulative (le_of_lt <| lt_of_mem_rng hu) this⟩

theorem case [c.Finite] {x : V} : c.Fixpoint v x ↔ c.Φ v {z | c.Fixpoint v z} x :=
  ⟨by intro h
      rcases c.fixpoint_iff_succ.mp h with ⟨u, hu⟩
      have : c.Φ v {z | z ∈ c.limSeq v u} x := (c.mem_limSeq_succ_iff.mp hu).2
      exact c.monotone (fun z hx ↦ by exact ⟨u, hx⟩) this,
   by intro hx
      rcases Finite.finite hx with ⟨m, hm⟩
      have : ∃ s, ∀ z < m, c.Fixpoint v z → z ∈ c.limSeq v s := c.finite_upperbound m
      rcases this with ⟨s, hs⟩
      have : c.Φ v {z | z ∈ c.limSeq v s} x :=
        c.monotone (by
          simp only [Set.ofPred_subset_ofPred, and_imp]
          intro z hz hzm; exact hs z hzm hz)
          hm
      exact ⟨max s x + 1,
        c.mem_limSeq_succ_iff.mpr <| ⟨by simp,
          c.monotone (fun z hz ↦ c.limSeq_cumulative (by simp) hz) this⟩⟩⟩

section

lemma fixpoint_defined : 𝚺ᴬ₁.Defined (fun v ↦ c.Fixpoint (v ·.succ) (v 0)) φ.fixpointDef :=
  .mk fun v ↦ by
  simp [Blueprint.fixpointDef, c.eval_limSeqDef]; rfl

@[simp] lemma eval_fixpointDef (v : Fin (k + 1) → V) :
    φ.fixpointDef.val.Evalb v ↔ c.Fixpoint (v ·.succ) (v 0) := c.fixpoint_defined.iff

lemma fixpoint_definedΔ₁ [c.StrongFinite] :
    𝚫ᴬ₁.Defined (fun v ↦ c.Fixpoint (v ·.succ) (v 0)) φ.fixpointDefΔ₁ :=
  ⟨by intro v; simp [Blueprint.fixpointDefΔ₁, c.eval_limSeqDef],
   by intro v; simp [Blueprint.fixpointDefΔ₁, c.eval_limSeqDef, fixpoint_iff]⟩

@[simp] lemma eval_fixpointDefΔ₁ [c.StrongFinite] (v : Fin (k + 1) → V) :
    φ.fixpointDefΔ₁.val.Evalb v ↔ c.Fixpoint (v ·.succ) (v 0) := c.fixpoint_definedΔ₁.iff

end

theorem induction [c.StrongFinite] {Γ : Polarity} {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (H : ∀ C : Set V, (∀ x ∈ C, c.Fixpoint v x ∧ P x) → ∀ x, c.Φ v C x → P x) :
    ∀ x, c.Fixpoint v x → P x := by
  apply InductionOnHierarchy.order_induction_sigma (Γ := Γ) (s := 1)
    (P := fun x ↦ c.Fixpoint v x → P x)
  · apply Bounding.HierarchySymbol.Definable.imp
      (Bounding.HierarchySymbol.DefinablePred.comp
        (by
          apply Bounding.HierarchySymbol.Definable.of_deltaOne
          exact ⟨φ.fixpointDefΔ₁.rew <| Rew.embSubsts <| #0 :> fun x ↦ &(v x),
            c.fixpoint_definedΔ₁.proper.rew' _,
            by intro v; simp [c.eval_fixpointDefΔ₁]⟩)
        (by aesop (config := { terminal := true })))
      (by aesop (config := { terminal := true }))
  intro x ih hx
  have : c.Φ v {y | c.Fixpoint v y ∧ y < x} x := StrongFinite.strong_finite (c.case.mp hx)
  exact H {y | c.Fixpoint v y ∧ y < x} (by intro y ⟨hy, hyx⟩; exact ⟨hy, ih y hyx hy⟩) x this

end Construction

attribute [irreducible] Blueprint.fixpointDef

end Fixpoint

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.Vec (from Foundation/FirstOrder/Arithmetic/HFS/Vec.lean) -/


section
set_option autoImplicit true
/-!

# Vec

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section adjoin

noncomputable instance : Adjoin V V := ⟨((pair · ·) + 1)⟩





lemma adjoin_def (x v : V) : adjoin x v = (pair (x) (v)) + 1 := rfl

@[simp] lemma fstIdx_adjoin (x v : V) : fstIdx (adjoin x v) = x := by simp [adjoin_def, fstIdx]

@[simp] lemma sndIdx_adjoin (x v : V) : sndIdx (adjoin x v) = v := by simp [adjoin_def, sndIdx]

lemma succ_eq_adjoin (x : V) : x + 1 = adjoin (pi₁ x) (pi₂ x) := by simp [adjoin_def]

@[simp] lemma lt_adjoin (x v : V) : x < adjoin x v := by simp [adjoin_def, lt_succ_iff_le]

@[simp] lemma lt_adjoin' (x v : V) : v < adjoin x v := by simp [adjoin_def, lt_succ_iff_le]

@[simp] lemma zero_lt_adjoin (x v : V) : 0 < adjoin x v := by simp [adjoin_def]

@[simp] lemma adjoin_ne_zero (x v : V) : adjoin x v ≠ 0 := by simp [adjoin_def]

@[simp] lemma zero_ne_adjoin (x v : V) : 0 ≠ adjoin x v := by symm; simp [adjoin_def]

lemma nil_or_adjoin (z : V) : z = 0 ∨ ∃ x v, z = adjoin x v := by
  rcases zero_or_succ z with (rfl | ⟨z, rfl⟩)
  · left; rfl
  · right; exact ⟨pi₁ z, pi₂ z, by simp [succ_eq_adjoin]⟩

@[simp] lemma adjoin_inj (x₁ x₂ v₁ v₂ : V) :
    adjoin x₁ v₁ = adjoin x₂ v₂ ↔ x₁ = x₂ ∧ v₁ = v₂ := by simp [adjoin_def]

lemma adjoin_le_adjoin {x₁ x₂ v₁ v₂ : V} (hx : x₁ ≤ x₂) (hv : v₁ ≤ v₂) :
    adjoin x₁ v₁ ≤ adjoin x₂ v₂ := by simpa [adjoin_def] using pair_le_pair hx hv

section

def _root_.FFL.FirstOrder.Arithmetic.adjoinDef : 𝚺ᴬ₀.Semisentence 3 :=
  .mkSigma (Semiformula.bexsLT (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 0, Semiterm.numeral 1])]))))

instance adjoin_defined : 𝚺ᴬ₀-Function₂ (adjoin : V → V → V) via adjoinDef := .mk fun v ↦ by
  simp_all [adjoinDef, adjoin_def]

instance adjoin_definable : 𝚺ᴬ₀-Function₂ (adjoin : V → V → V) := adjoin_defined.to_definable

instance adjoin_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (adjoin : V → V → V) := adjoin_definable.of_zero

def _root_.FFL.FirstOrder.Arithmetic.mkVec₁Def : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  (adjoinDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.numeral 0 :> ![]))))

instance mkVec₁_defined : 𝚺ᴬ₀-Function₁ (fun x : V ↦ (adjoin x 0)) via mkVec₁Def := .mk fun v ↦ by
  simp [mkVec₁Def]

instance mkVec₁_definable : 𝚺ᴬ₀-Function₁ (fun x : V ↦ (adjoin x 0)) := mkVec₁_defined.to_definable

instance mkVec₁_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (fun x : V ↦ (adjoin x 0)) := mkVec₁_definable.of_zero

def _root_.FFL.FirstOrder.Arithmetic.mkVec₂Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((mkVec₁Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))) ((adjoinDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 0 :> ![])))))))

instance mkVec₂_defined : 𝚺ᴬ₁-Function₂ (fun x y : V ↦ adjoin x (adjoin y 0)) via mkVec₂Def := .mk fun v ↦ by
  simp [mkVec₂Def]

instance mkVec₂_definable : 𝚺ᴬ₁-Function₂ (fun x y : V ↦ adjoin x (adjoin y 0)) := mkVec₂_defined.to_definable

instance mkVec₂_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (fun x y : V ↦ adjoin x (adjoin y 0)) :=
  mkVec₂_definable.of_sigmaOne

end

end adjoin

/-!

### N-th element of List

-/

namespace Nth

def Phi (C : Set V) (pr : V) : Prop :=
  (∃ v, pr = (pair (v) (pair (0) (fstIdx v)))) ∨ (∃ v i x, pr = (pair (v) (pair (i + 1) (x))) ∧ (pair (sndIdx v) (pair (i) (x))) ∈ C)

private lemma phi_iff (C pr : V) :
    Phi {x | x ∈ C} pr ↔
    (∃ v ≤ pr, ∃ fst ≤ v, fst = fstIdx v ∧ pr = (pair (v) (pair (0) (fst)))) ∨
    (∃ v ≤ pr, ∃ i ≤ pr, ∃ x ≤ pr, pr = (pair (v) (pair (i + 1) (x))) ∧
      ∃ snd ≤ v, snd = sndIdx v ∧ ∃ six < C, six = (pair (snd) (pair (i) (x))) ∧ six ∈ C) := by
  constructor
  · rintro (⟨v, rfl⟩ | ⟨v, i, x, rfl, hC⟩)
    · left; exact ⟨v, by simp, _, by simp, rfl, rfl⟩
    · right; exact ⟨v, by simp,
        i, le_trans (le_trans (by simp) (le_pair_left _ _)) (le_pair_right _ _),
        x, le_trans (by simp) (le_pair_right _ _), rfl, _, by simp, rfl, _, lt_of_mem hC, rfl, hC⟩
  · rintro (⟨v, _, _, _, rfl, rfl⟩ | ⟨v, _, i, _, x, _, rfl, _, _, rfl, _, _, rfl, hC⟩)
    · left; exact ⟨v, rfl⟩
    · right; exact ⟨v, i, x, rfl, hC⟩

def blueprint : Fixpoint.Blueprint 0 where
  core := .ofZero
    (.mkSigma (@HVee.hVee _ _ _ Vee.instHVee ((Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 0) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((fstIdxDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))) ((pair₃Def ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> (Semiterm.numeral 0 :> (Semiterm.bvar 0 :> ![])))))))))) ((Semiformula.bexsLTSucc (Semiterm.bvar 0) (Semiformula.bexsLTSucc (Semiterm.bvar 1) (Semiformula.bexsLTSucc (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pair₃Def ⇜ (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> ((Semiterm.Operator.Add.add.operator ![Semiterm.bvar 1, Semiterm.numeral 1]) :> (Semiterm.bvar 0 :> ![])))))) ((Semiformula.bexsLTSucc (Semiterm.bvar 2) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((sndIdxDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))) ((Semiformula.bexsLT (Semiterm.bvar 5) (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pair₃Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> ![])))))) ((Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![Semiterm.bvar 0, Semiterm.bvar 6]))))))))))))))
    (by simp))
    _

def adjointruction : Fixpoint.Construction V blueprint where
  Φ := fun _ ↦ Phi
  defined := .of_zero <| .mk fun v ↦ by simp [phi_iff]
  monotone := by
    rintro C C' hC _ x (h | ⟨v, i, x, rfl, h⟩)
    · left; exact h
    · right; exact ⟨v, i, x, rfl, hC h⟩

instance : adjointruction.Finite V where
  finite := by
    rintro C v x (h | ⟨v, i, x, rfl, h⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨(pair (sndIdx v) (pair (i) (x))) + 1, Or.inr ⟨v, i, x, rfl, h, by simp⟩⟩

def Graph : V → Prop := adjointruction.Fixpoint ![]

section

def graphDef : 𝚺ᴬ₁.Semisentence 1 := blueprint.fixpointDef

instance graph_defined : 𝚺ᴬ₁-Predicate (Graph : V → Prop) via graphDef :=
  adjointruction.fixpoint_defined

instance graph_definable : 𝚺ᴬ₁-Predicate (Graph : V → Prop) := graph_defined.to_definable

instance graph_definable' : 𝚺ᴬ_[0 + 1]-Predicate (Graph : V → Prop) := graph_definable

end

/-- TODO: move -/
@[simp] lemma zero_ne_add_one (x : V) : 0 ≠ x + 1 := ne_of_lt (by simp)

lemma graph_case {pr : V} :
    Graph pr ↔
    (∃ v, pr = (pair (v) (pair (0) (fstIdx v)))) ∨ (∃ v i x, pr = (pair (v) (pair (i + 1) (x))) ∧ Graph (pair (sndIdx v) (pair (i) (x)))) :=
  adjointruction.case

lemma graph_zero {v x : V} :
    Graph (pair (v) (pair (0) (x))) ↔ x = fstIdx v := by
  constructor
  · intro h
    rcases graph_case.mp h with (⟨w, h⟩ | ⟨w, i, x, h, _⟩)
    · rcases show v = w ∧ x = fstIdx w by simpa using h with ⟨rfl, rfl, rfl⟩; rfl
    · simp at h
  · rintro rfl; exact graph_case.mpr <| Or.inl ⟨v, rfl⟩

lemma graph_succ {v i x : V} :
    Graph (pair (v) (pair (i + 1) (x))) ↔ Graph (pair (sndIdx v) (pair (i) (x))) := by
  constructor
  · intro h
    rcases graph_case.mp h with (⟨w, h⟩ | ⟨w, j, y, h, hw⟩)
    · simp at h
    · rcases show v = w ∧ i = j ∧ x = y by simpa using h with ⟨rfl, rfl, rfl⟩; exact hw
  · intro h; exact graph_case.mpr <| Or.inr ⟨v, i, x, rfl, h⟩

lemma graph_exists (v i : V) : ∃ x, Graph (pair (v) (pair (i) (x))) := by
  suffices ∀ i' ≤ i, ∀ v' ≤ v, ∃ x, Graph (pair (v') (pair (i') (x))) from this i (by simp) v (by simp)
  intro i' hi'
  induction i' using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case zero =>
    intro v' _
    exact ⟨fstIdx v', graph_case.mpr <| Or.inl ⟨v', rfl⟩⟩
  case succ i' ih =>
    intro v' hv'
    rcases ih (le_trans le_self_add hi') (sndIdx v') (le_trans (by simp) hv') with ⟨x, hx⟩
    exact ⟨x, graph_case.mpr <| Or.inr ⟨v', i', x, rfl, hx⟩⟩

lemma graph_unique {v i x₁ x₂ : V} : Graph (pair (v) (pair (i) (x₁))) → Graph (pair (v) (pair (i) (x₂))) → x₁ = x₂ := by
  induction i using ISigma1.pi1_succ_induction generalizing v x₁ x₂
  · aesop (config := { terminal := true })
  case zero =>
    simp only [graph_zero]
    rintro rfl rfl; rfl
  case succ i ih =>
    simp only [graph_succ]
    exact ih

lemma graph_existsUnique (v i : V) : ∃! x, Graph (pair (v) (pair (i) (x))) := by
  rcases graph_exists v i with ⟨x, hx⟩
  exact ExistsUnique.intro x hx (fun y hy ↦ graph_unique hy hx)

end Nth

section nth

open Nth

noncomputable def nth (v i : V) : V := Classical.choose! (graph_existsUnique v i)


lemma nth_graph (v i : V) : Graph (pair (v) (pair (i) ((nth v i)))) :=
  Classical.choose!_spec (graph_existsUnique v i)

lemma nth_eq_of_graph {v i x : V} (h : Graph (pair (v) (pair (i) (x)))) : nth v i = x :=
  graph_unique (nth_graph v i) h

lemma nth_zero (v : V) : (nth v 0) = fstIdx v := nth_eq_of_graph (graph_zero.mpr rfl)

lemma nth_succ (v i : V) : (nth v (i + 1)) = (nth (sndIdx v) i) :=
  nth_eq_of_graph (graph_succ.mpr <| nth_graph _ _)

@[simp] lemma nth_adjoin_zero (x v : V) : (nth (adjoin x v) 0) = x := by
  simp [nth_zero]

@[simp] lemma nth_adjoin_succ (x v i : V) : (nth (adjoin x v) (i + 1)) = (nth v i) := by
  simp [nth_succ]

@[simp] lemma nth_adjoin_one (x v : V) : (nth (adjoin x v) 1) = (nth v 0) := by
  simpa using nth_adjoin_succ x v 0

@[simp] lemma nth_adjoin_two (x v : V) : (nth (adjoin x v) 2) = (nth v 1) := by
  simpa [-nth_adjoin_succ, one_add_one_eq_two] using nth_adjoin_succ x v 1

lemma adjoin_cases (x : V) : x = 0 ∨ ∃ y v, x = adjoin y v := by
  rcases zero_or_succ x with (rfl | ⟨z, rfl⟩)
  · simp
  · right; exact ⟨pi₁ z, pi₂ z, by simp [adjoin]⟩

lemma adjoin_induction (Γ) {P : V → Prop} (hP : Γᴬ_[1]-Predicate P)
    (nil : P 0) (adjoin : ∀ x v, P v → P (adjoin x v)) : ∀ v, P v :=
  ISigma1.order_induction Γ hP (by
    intro v ih
    rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩)
    · exact nil
    · exact adjoin _ _ (ih v (by simp)))


lemma adjoin_ISigma1.sigma1_succ_induction {P : V → Prop} (hP : 𝚺ᴬ₁-Predicate P)
    (nil : P 0) (adjoin : ∀ x v, P v → P (adjoin x v)) : ∀ v, P v :=
  adjoin_induction 𝚺 hP nil adjoin


lemma adjoin_ISigma1.pi1_succ_induction {P : V → Prop} (hP : 𝚷ᴬ₁-Predicate P)
    (nil : P 0) (adjoin : ∀ x v, P v → P (adjoin x v)) : ∀ v, P v :=
  adjoin_induction 𝚷 hP nil adjoin

section

def _root_.FFL.FirstOrder.Arithmetic.nthDef : 𝚺ᴬ₁.Semisentence 3 :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pair₃Def ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![])))))) ((graphDef ⇜ (Semiterm.bvar 0 :> ![])))))

set_option linter.flexible false in
instance nth_defined : 𝚺ᴬ₁-Function₂ (nth : V → V → V) via nthDef := .mk fun v ↦ by
  simp [nthDef]
  constructor
  · intro h; simp [nth_eq_of_graph h]
  · intro h; rw [h]; exact nth_graph _ _

instance nth_definable : 𝚺ᴬ₁-Function₂ (nth : V → V → V) := nth_defined.to_definable

instance nth_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (nth : V → V → V) := nth_definable.of_sigmaOne

end

lemma adjoin_absolute (a v : ℕ) : ((adjoin a v : ℕ) : V) = adjoin (a : V) (v : V) := by
  simpa using DefinedFunction.sigmaZero_absolute_func V adjoin_defined adjoin_defined ![a, v]

/-- TODO: move -/
lemma pi₁_zero : pi₁ (0 : V) = 0 := nonpos_iff_eq_zero.mp (pi₁_le_self 0)

lemma pi₂_zero : pi₂ (0 : V) = 0 := nonpos_iff_eq_zero.mp (pi₂_le_self 0)

@[simp] lemma nth_zero_idx (i : V) : (nth (0) i) = 0 := by
  induction i using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case zero => simp [nth_zero, fstIdx, pi₁_zero]
  case succ i ih => simp [nth_succ, sndIdx, pi₂_zero, ih]

lemma nth_lt_of_pos {v} (hv : 0 < v) (i : V) : (nth v i) < v := by
  induction i using ISigma1.pi1_succ_induction generalizing v
  · aesop (config := { terminal := true })
  case zero =>
    rcases zero_or_succ v with (rfl | ⟨v, rfl⟩)
    · simp at hv
    · simp [succ_eq_adjoin]
  case succ i ih =>
    rcases zero_or_succ v with (rfl | ⟨v, rfl⟩)
    · simp at hv
    · simp only [succ_eq_adjoin v, nth_adjoin_succ]
      rcases eq_zero_or_pos (pi₂ v) with (h | h)
      · simp [h]
      · exact lt_trans (ih h) (by simp)

@[simp] lemma nth_le (v i : V) : (nth v i) ≤ v := by
  rcases eq_zero_or_pos v with (h | h)
  · simp [h]
  · exact le_of_lt <| nth_lt_of_pos h i

end nth


/-!

### Inductivly Construction of Function on List

-/

namespace VecRec

structure Blueprint (arity : ℕ) where
  nil : 𝚺ᴬ₁.Semisentence (arity + 1)
  adjoin : 𝚺ᴬ₁.Semisentence (arity + 4)

namespace Blueprint

variable {arity : ℕ} (β : Blueprint arity)

def blueprint : Fixpoint.Blueprint arity where
  core := .mkDelta
    (.mkSigma (@HVee.hVee _ _ _ Vee.instHVee ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((β.nil ⇜ (Semiterm.bvar 0 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 3)))) ((pairDef ⇜ (Semiterm.bvar 1 :> (Semiterm.numeral 0 :> (Semiterm.bvar 0 :> ![])))))))) ((Semiformula.bexsLT (Semiterm.bvar 0) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 3) (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((adjoinDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> ![]))))) ((∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((β.adjoin ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 7))))))) ((pairDef ⇜ (Semiterm.bvar 5 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))))) (memRelOpr.operator ![Semiterm.bvar 6, Semiterm.bvar 3, Semiterm.bvar 2])))))))))))
      (by simp))
    (.mkPi (@HVee.hVee _ _ _ Vee.instHVee ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((β.nil ⇜ (Semiterm.bvar 0 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 3)))) ((pairDef ⇜ (Semiterm.bvar 1 :> (Semiterm.numeral 0 :> (Semiterm.bvar 0 :> ![])))))))) ((Semiformula.bexsLT (Semiterm.bvar 0) (Semiformula.bexsLT (Semiterm.bvar 1) (Semiformula.bexsLT (Semiterm.bvar 3) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((adjoinDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> ![]))))) ((∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((β.adjoin ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 3 :> (Semiterm.bvar 2 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 7))))))) ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 5 :> (Semiterm.bvar 1 :> (Semiterm.bvar 0 :> ![]))))) (memRelOpr.operator ![Semiterm.bvar 6, Semiterm.bvar 3, Semiterm.bvar 2])))))))))))))
      (by simp))

def graphDef : 𝚺ᴬ₁.Semisentence (arity + 1) := β.blueprint.fixpointDef

def resultDef : 𝚺ᴬ₁.Semisentence (arity + 2) :=
  .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((pairDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> (Semiterm.bvar 1 :> ![]))))) ((β.graphDef ⇜ (Semiterm.bvar 0 :> fun x ↦ Semiterm.bvar (BinderNotation.finSuccItr x 3))))))

end Blueprint

variable (V)

structure Construction {arity : ℕ} (β : Blueprint arity) where
  nil (param : Fin arity → V) : V
  adjoin (param : Fin arity → V) (x xs ih) : V
  nil_defined : 𝚺ᴬ₁.DefinedFunction nil β.nil
  adjoin_defined :
    𝚺ᴬ₁.DefinedFunction (fun v ↦ adjoin (v ·.succ.succ.succ) (v 0) (v 1) (v 2)) β.adjoin

variable {V}

namespace Construction

variable {arity : ℕ} {β : Blueprint arity} (c : Construction V β)

def Phi (param : Fin arity → V) (C : Set V) (pr : V) : Prop :=
  pr = (pair (0) (c.nil param)) ∨ (∃ x xs ih, pr = (pair (Adjoin.adjoin x xs) (c.adjoin param x xs ih)) ∧ (pair (xs) (ih)) ∈ C)

private lemma phi_iff (param : Fin arity → V) (C pr : V) :
    c.Phi param {x | x ∈ C} pr ↔
    pr = (pair (0) (c.nil param)) ∨
    (∃ x < pr, ∃ xs < pr, ∃ ih < C, pr = (pair (Adjoin.adjoin x xs) (c.adjoin param x xs ih)) ∧ (pair (xs) (ih)) ∈ C) := by
  constructor
  · rintro (h | ⟨x, xs, ih, rfl, hC⟩)
    · left; exact h
    · right
      exact ⟨x, lt_of_lt_of_le (by simp) (le_pair_left _ _),
        xs, lt_of_lt_of_le (by simp) (le_pair_left _ _), ih, lt_of_mem_rng hC, rfl , hC⟩
  · rintro (h | ⟨x, _, xs, _, ih, _, rfl, hC⟩)
    · left; exact h
    · right; exact ⟨x, xs, ih, rfl, hC⟩

def adjointruction : Fixpoint.Construction V β.blueprint where
  Φ := c.Phi
  defined := .mk ⟨by
    intro v; simp [Blueprint.blueprint, c.nil_defined.iff, c.adjoin_defined.iff], by
    intro v
    symm
    simpa [Blueprint.blueprint, c.nil_defined.iff, c.adjoin_defined.iff] using c.phi_iff _ _ _⟩
  monotone := by
    rintro C C' hC _ x (h | ⟨v, i, hv, rfl, h⟩)
    · left; exact h
    · right; exact ⟨v, i, hv, rfl, hC h⟩

instance : c.adjointruction.Finite V where
  finite := by
    rintro C v x (h | ⟨x, xs, ih, rfl, h⟩)
    · exact ⟨0, Or.inl h⟩
    · exact ⟨(pair (xs) (ih)) + 1, Or.inr ⟨x, xs, ih, rfl, h, by simp⟩⟩

variable (param : Fin arity → V)

def Graph : V → Prop := c.adjointruction.Fixpoint param

section

lemma graph_defined : 𝚺ᴬ₁.Defined (fun v ↦ c.Graph (v ·.succ) (v 0)) β.graphDef :=
  c.adjointruction.fixpoint_defined

instance graph_definable : 𝚺ᴬ₁.Definable (fun v ↦ c.Graph (v ·.succ) (v 0)) :=
  c.graph_defined.to_definable

instance graph_definable' (param) : 𝚺ᴬ₁-Predicate (c.Graph param) := by
  simpa using Bounding.HierarchySymbol.Definable.retractiont (n := 1)
    c.graph_definable (#0 :> fun i ↦ &(param i))

instance graph_definable'' (param) : 𝚺ᴬ_[0 + 1]-Predicate (c.Graph param) :=
  c.graph_definable' param

end

variable {param}

lemma graph_case {pr : V} :
    c.Graph param pr ↔ pr = (pair (0) (c.nil param)) ∨
      (∃ x xs ih, pr = (pair (Adjoin.adjoin x xs) (c.adjoin param x xs ih)) ∧ c.Graph param (pair (xs) (ih))) :=
  c.adjointruction.case

lemma graph_nil {l : V} :
    c.Graph param (pair (0) (l)) ↔ l = c.nil param := by
  constructor
  · intro h
    rcases c.graph_case.mp h with (h | ⟨x, xs, ih, h, _⟩)
    · rcases show l = c.nil param by simpa using h with ⟨rfl, rfl⟩; rfl
    · simp at h
  · rintro rfl; exact c.graph_case.mpr <| Or.inl rfl

lemma graph_adjoin {x xs y : V} :
    c.Graph param (pair (Adjoin.adjoin x xs) (y)) ↔ ∃ y', y = c.adjoin param x xs y' ∧ c.Graph param (pair (xs) (y')) := by
  constructor
  · intro h
    rcases c.graph_case.mp h with (h | ⟨z, zs, v, h, hg⟩)
    · simp at h
    · rcases show (x = z ∧ xs = zs) ∧ y = c.adjoin param z zs v by simpa using h with
        ⟨⟨rfl, rfl⟩, rfl⟩
      exact ⟨v, rfl, hg⟩
  · rintro ⟨y, rfl, h⟩; exact c.graph_case.mpr <| Or.inr ⟨x, xs, y, rfl, h⟩

variable (param)

lemma graph_exists (xs : V) : ∃ y, c.Graph param (pair (xs) (y)) := by
  induction xs using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case nil =>
    exact ⟨c.nil param, c.graph_nil.mpr rfl⟩
  case adjoin x xs ih =>
    · rcases ih with ⟨y, hy⟩
      exact ⟨c.adjoin param x xs y, c.graph_adjoin.mpr ⟨y, rfl, hy⟩⟩

variable {param}

lemma graph_unique {xs y₁ y₂ : V} : c.Graph param (pair (xs) (y₁)) → c.Graph param (pair (xs) (y₂)) → y₁ = y₂ := by
  induction xs using adjoin_ISigma1.pi1_succ_induction generalizing y₁ y₂
  · aesop (config := { terminal := true })
  case nil =>
    simp only [graph_nil]; rintro rfl rfl; rfl
  case adjoin x v ih =>
    simp only [graph_adjoin, forall_exists_index, and_imp]
    rintro l₁ rfl h₁ l₂ rfl h₂
    rcases ih h₁ h₂; rfl

variable (param)

lemma graph_existsUnique (xs : V) : ∃! y, c.Graph param (pair (xs) (y)) := by
  rcases c.graph_exists param xs with ⟨y, hy⟩
  exact ExistsUnique.intro y hy (fun y' hy' ↦ c.graph_unique hy' hy)

noncomputable def result (xs : V) : V := Classical.choose! (c.graph_existsUnique param xs)

lemma result_graph (xs : V) : c.Graph param (pair (xs) (c.result param xs)) :=
  Classical.choose!_spec (c.graph_existsUnique param xs)

lemma result_eq_of_graph {xs y : V} (h : c.Graph param (pair (xs) (y))) : c.result param xs = y :=
  c.graph_unique (c.result_graph param xs) h

@[simp] lemma result_nil : c.result param (0 : V) = c.nil param :=
  c.result_eq_of_graph param (c.graph_nil.mpr rfl)

@[simp] lemma result_adjoin (x xs : V) :
    c.result param (Adjoin.adjoin x xs) = c.adjoin param x xs (c.result param xs) :=
  c.result_eq_of_graph param (c.graph_adjoin.mpr ⟨_, rfl, c.result_graph param xs⟩)

section

set_option linter.flexible false in
lemma result_defined :
    𝚺ᴬ₁.DefinedFunction (fun v ↦ c.result (v ·.succ) (v 0)) β.resultDef := .mk fun v ↦ by
  simp [Blueprint.resultDef, c.graph_defined.iff]
  constructor
  · intro h; symm; simpa using c.result_eq_of_graph _ h
  · intro h; rw [h]; exact c.result_graph _ _

@[simp] lemma eval_resultDef (v : Fin (arity + 2) → V) :
    β.resultDef.val.Evalb v ↔ v 0 = c.result (v ·.succ.succ) (v 1) := c.result_defined.iff

instance result_definable : 𝚺ᴬ₁.DefinableFunction (fun v ↦ c.result (v ·.succ) (v 0)) :=
  c.result_defined.to_definable

instance result_definable' (Γ m) :
    Γᴬ_[m + 1].DefinableFunction (fun v ↦ c.result (v ·.succ) (v 0)) :=
  c.result_definable.of_sigmaOne

end

end Construction

end VecRec

/-!

### Length of List

-/

namespace Len

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])
  adjoin := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, (Semiterm.Operator.Add.add.operator ![Semiterm.bvar 3, Semiterm.numeral 1])])

def adjointruction : VecRec.Construction V blueprint where
  nil _ := 0
  adjoin _ _ _ ih := ih + 1
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end Len

section len

open Len

noncomputable def len (v : V) : V := adjointruction.result ![] v

@[simp] lemma len_nil : len (0 : V) = 0 := by simp [len, adjointruction]

@[simp] lemma len_adjoin (x v : V) : len (adjoin x v) = len v + 1 := by simp [len, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.lenDef : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance len_defined : 𝚺ᴬ₁-Function₁ (len : V → V) via lenDef := adjointruction.result_defined

instance len_definable : 𝚺ᴬ₁-Function₁ (len : V → V) := len_defined.to_definable

instance len_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (len : V → V) := len_definable.of_sigmaOne

end

@[simp] lemma len_zero_iff_eq_nil {v : V} : len v = 0 ↔ v = 0 := by
  rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩) <;> simp

lemma nth_lt_len {v i : V} (hl : len v ≤ i) : (nth v i) = 0 := by
  induction v using adjoin_ISigma1.pi1_succ_induction generalizing i
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin x v ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp at hl
    simpa using ih (by simpa using hl)

@[simp] lemma len_le (v : V) : len v ≤ v := by
  induction v using adjoin_ISigma1.pi1_succ_induction
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin x v ih =>
    have h1 : len v + 1 ≤ v + 1 := by exact add_le_add_left ih 1
    have h2 : v + 1 ≤ (pair x v) + 1 := by exact add_le_add_left (le_pair_right x v) 1
    have h3 : len v + 1 ≤ (pair x v) + 1 := le_trans h1 h2
    rw [len_adjoin]
    exact h3

end len

lemma nth_ext {v₁ v₂ : V} (hl : len v₁ = len v₂) (H : ∀ i < len v₁, (nth v₁ i) = (nth v₂ i)) : v₁ = v₂ := by
  induction v₁ using adjoin_ISigma1.pi1_succ_induction generalizing v₂
  · aesop (config := { terminal := true })
  case nil =>
    exact Eq.symm <| len_zero_iff_eq_nil.mp (by simp [←hl])
  case adjoin x₁ v₁ ih =>
    rcases nil_or_adjoin v₂ with (rfl | ⟨x₂, v₂, rfl⟩)
    · simp at hl
    have hx : x₁ = x₂ := by simpa using H 0 (by simp)
    have hv : v₁ = v₂ :=
      ih (by simpa using hl) (by intro i hi; simpa using H (i + 1) (by simpa using hi))
    simp [hx, hv]

lemma nth_ext' (l : V) {v₁ v₂ : V} (hl₁ : len v₁ = l) (hl₂ : len v₂ = l)
    (H : ∀ i < l, (nth v₁ i) = (nth v₂ i)) : v₁ = v₂ := by
  rcases hl₂; exact nth_ext hl₁ (by simpa [hl₁] using H)

lemma le_of_nth_le_nth {v₁ v₂ : V} (hl : len v₁ = len v₂) (H : ∀ i < len v₁, (nth v₁ i) ≤ (nth v₂ i)) :
    v₁ ≤ v₂ := by
  induction v₁ using adjoin_ISigma1.pi1_succ_induction generalizing v₂
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin x₁ v₁ ih =>
    rcases nil_or_adjoin v₂ with (rfl | ⟨x₂, v₂, rfl⟩)
    · simp at hl
    have hx : x₁ ≤ x₂ := by simpa using H 0 (by simp)
    have hv : v₁ ≤ v₂ :=
      ih (by simpa using hl) (by intro i hi; simpa using H (i + 1) (by simpa using hi))
    exact adjoin_le_adjoin hx hv

lemma nth_lt_self {v i : V} (hi : i < len v) : (nth v i) < v := by
  induction v using adjoin_ISigma1.pi1_succ_induction generalizing i
  · aesop (config := { terminal := true })
  case nil => simp at hi
  case adjoin x v ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simpa using lt_trans (ih (by simpa using hi)) (by simp)

theorem sigmaOne_skolem_vec {R : V → V → Prop} (hP : 𝚺ᴬ₁-Relation R) {l}
    (H : ∀ x < l, ∃ y, R x y) : ∃ v, len v = l ∧ ∀ i < l, R i (nth v i) := by
  have : ∀ k ≤ l, ∃ v, len v = k ∧ ∀ i < k, R (l - k + i) (nth v i) := by
    intro k hk
    induction k using ISigma1.sigma1_succ_induction
    · aesop (config := { terminal := true })
    case zero => exact ⟨0, by simp⟩
    case succ k ih =>
      rcases ih (le_trans (by simp) hk) with ⟨v, hvk, hv⟩
      have : ∃ y, R (l - (k + 1)) y := H (l - (k + 1)) (by simp [tsub_lt_iff_left hk])
      rcases this with ⟨y, hy⟩
      exact ⟨adjoin y v, by simp [hvk], fun i hi ↦ by
        rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
        · simpa using hy
        · simpa [sub_succ_add_succ (succ_le_iff_lt.mp hk) i] using hv i (by simpa using hi)⟩
  simpa using this l (by rfl)

lemma eq_singleton_iff_len_eq_one {v : V} : len v = 1 ↔ ∃ x, v = (adjoin x 0) := by
  constructor
  · intro h; exact ⟨(nth v 0), nth_ext (by simp [h]) (by simp [h])⟩
  · rintro ⟨x, rfl⟩; simp

lemma eq_doubleton_of_len_eq_two {v : V} : len v = 2 ↔ ∃ x y, v = adjoin x (adjoin y 0) := by
  constructor
  · intro h; exact ⟨(nth v 0), (nth v 1),
      nth_ext (by simp [h, one_add_one_eq_two])
        (by simp [lt_two_iff_le_one, le_one_iff_eq_zero_or_one, h])⟩
  · rintro ⟨x, y, rfl⟩; simp [one_add_one_eq_two]


/-!

### Maximum of List

-/

namespace ListMax

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])
  adjoin := .mkSigma (max.dfn ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 3 :> ![]))))

noncomputable def adjointruction : VecRec.Construction V blueprint where
  nil _ := 0
  adjoin _ x _ ih := max x ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end ListMax

section listMax

open ListMax

noncomputable def listMax (v : V) : V := adjointruction.result ![] v

@[simp] lemma listMax_nil : listMax (0 : V) = 0 := by simp [listMax, adjointruction]

@[simp] lemma listMax_adjoin (x v : V) : listMax (adjoin x v) = max x (listMax v) := by
  simp [listMax, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.listMaxDef : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance listMax_defined : 𝚺ᴬ₁-Function₁ (listMax : V → V) via listMaxDef :=
  adjointruction.result_defined

instance listMax_definable : 𝚺ᴬ₁-Function₁ (listMax : V → V) := listMax_defined.to_definable

instance listMax_definable' (Γ m) : Γᴬ_[m + 1]-Function₁ (listMax : V → V) :=
  listMax_definable.of_sigmaOne

end

lemma nth_le_listMax {i v : V} (h : i < len v) : (nth v i) ≤ listMax v := by
  induction v using adjoin_ISigma1.pi1_succ_induction generalizing i
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin x v ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simp [ih (by simpa using h)]

lemma listMaxss_le {v z : V} (h : ∀ i < len v, (nth v i) ≤ z) : listMax v ≤ z := by
  induction v using adjoin_ISigma1.pi1_succ_induction
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin x v ih =>
    simp only [listMax_adjoin, max_le_iff]
    constructor
    · simpa using h 0 (by simp)
    · exact ih (fun i hi ↦ by simpa using h (i + 1) (by simp [hi]))

lemma listMaxss_le_iff {v z : V} : listMax v ≤ z ↔ ∀ i < len v, (nth v i) ≤ z := by
  constructor
  · intro h i hi; exact le_trans (nth_le_listMax hi) h
  · exact listMaxss_le

/-
lemma nth_le_listMaxs (v : V) (hv : v ≠ 0) : ∃ i < len v, (nth v i) = listMax v := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case nil => simp at hv
  case adjoin x v ih =>
    simp
-/

end listMax

/-!

### Take Last k-Element

-/

namespace TakeLast

def blueprint : VecRec.Blueprint 1 where
  nil := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])
  adjoin := .mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((@HWedge.hWedge _ _ _ Wedge.instHWedge ((lenDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> ![])))) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LT.lt ![Semiterm.bvar 0, Semiterm.bvar 5])) ((adjoinDef ⇜ (Semiterm.bvar 1 :> (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> ![]))))))))) ((@HArrow.hArrow _ _ _ Arrow.instHArrow ((Semiformula.Operator.operator Semiformula.Operator.LE.le ![Semiterm.bvar 5, Semiterm.bvar 0])) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 1, Semiterm.bvar 4]))))))

noncomputable def adjointruction : VecRec.Construction V blueprint where
  nil _ := 0
  adjoin (param x xs ih) := if len xs < param 0 then adjoin x xs else ih
  nil_defined := .mk fun v ↦ by simp [blueprint]
  adjoin_defined := .mk fun v ↦ by
    suffices
      (len (v 2) < v 4 → v 0 = adjoin (v 1) (v 2)) ∧ (v 4 ≤ len (v 2) → v 0 = v 3) ↔
      (v 0 = if len (v 2) < v 4 then adjoin (v 1) (v 2) else v 3) by
      simpa [blueprint, Fin.isValue]
    rcases lt_or_ge (len (v 2)) (v 4) with (hv | hv)
    · simp [hv]
    · simp [hv, not_lt_of_ge hv]

end TakeLast

section takeLast

open TakeLast

noncomputable def takeLast (v k : V) : V := adjointruction.result ![k] v

@[simp] lemma takeLast_nil : takeLast (0 : V) k = 0 := by simp [takeLast, adjointruction]

lemma takeLast_adjoin (x v : V) :
    takeLast (adjoin x v) k = if len v < k then adjoin x v else takeLast v k := by
  simp [takeLast, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.takeLastDef : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultDef

instance takeLast_defined : 𝚺ᴬ₁-Function₂ (takeLast : V → V → V) via takeLastDef :=
  adjointruction.result_defined

instance takeLast_definable : 𝚺ᴬ₁-Function₂ (takeLast : V → V → V) := takeLast_defined.to_definable

instance takeLast_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (takeLast : V → V → V) :=
  takeLast_definable.of_sigmaOne

end

lemma len_takeLast {v k : V} (h : k ≤ len v) : len (takeLast v k) = k := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case nil => simp_all
  case adjoin x v ih =>
    have : k = len v + 1 ∨ k ≤ len v := by
      rcases eq_or_lt_of_le h with (h | h)
      · left; simpa using h
      · right; simpa [lt_succ_iff_le] using h
    rcases this with (rfl | hkv)
    · simp [takeLast_adjoin]
    · simp [takeLast_adjoin, not_lt_of_ge hkv, ih hkv]

@[simp] lemma takeLast_len_self (v : V) : takeLast v (len v) = v := by
  rcases nil_or_adjoin v with (rfl | ⟨x, v, rfl⟩) <;> simp [takeLast_adjoin]

/-- TODO: move -/
@[simp] lemma add_sub_add (a b c : V) : (a + c) - (b + c) = a - b :=
  add_tsub_add_eq_tsub_right a c b

@[simp] lemma takeLast_zero (v : V) : takeLast v 0 = 0 := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin x v ih => simp [takeLast_adjoin, ih]

lemma takeLast_succ_of_lt {i v : V} (h : i < len v) :
    takeLast v (i + 1) = adjoin ((nth v (len v - (i + 1)))) (takeLast v i) := by
  induction v using adjoin_ISigma1.sigma1_succ_induction generalizing i
  · aesop (config := { terminal := true })
  case nil => simp at h
  case adjoin x v ih =>
    rcases show i = len v ∨ i < len v from eq_or_lt_of_le (by simpa [lt_succ_iff_le] using h) with
      (rfl | hi)
    · simp [takeLast_adjoin]
    · have : len v - i = len v - (i + 1) + 1 := by
        rw [←Arithmetic.sub_sub, sub_add_self_of_le (le_tsub_of_add_le_left (lt_iff_succ_le.mp hi))]
      simpa [takeLast_adjoin, lt_succ_iff_le, not_le_of_gt hi, this, not_lt_of_gt hi] using ih hi

end takeLast

/-!

### Concatation

-/

namespace Concat

def blueprint : VecRec.Blueprint 1 where
  nil := .mkSigma (adjoinDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.numeral 0 :> ![]))))
  adjoin := .mkSigma (adjoinDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 3 :> ![]))))

noncomputable def adjointruction : VecRec.Construction V blueprint where
  nil param := (pair (param 0) 0) + 1
  adjoin (_ x _ ih) := (pair x ih) + 1
  nil_defined := .mk fun v ↦ by simp [blueprint, adjoin_def]
  adjoin_defined := .mk fun v ↦ by simp [blueprint, Fin.isValue, adjoin_def]

end Concat

section concat

open Concat

noncomputable def concat (v z : V) : V := adjointruction.result ![z] v

@[simp] lemma concat_nil (z : V) : concat 0 z = adjoin z 0 := by simp [concat, adjointruction, adjoin_def]

@[simp] lemma concat_adjoin (x v z : V) : concat (adjoin x v) z = adjoin x (concat v z) := by
  have h : adjointruction.result ![z] (adjoin x v) = (pair x (adjointruction.result ![z] v)) + 1 := by
    rw [VecRec.Construction.result_adjoin]
    rfl
  exact h

section

def _root_.FFL.FirstOrder.Arithmetic.concatDef : 𝚺ᴬ₁.Semisentence 3 := blueprint.resultDef

instance concat_defined : 𝚺ᴬ₁-Function₂ (concat : V → V → V) via concatDef :=
  adjointruction.result_defined

instance concat_definable : 𝚺ᴬ₁-Function₂ (concat : V → V → V) := concat_defined.to_definable

instance concat_definable' (Γ m) : Γᴬ_[m + 1]-Function₂ (concat : V → V → V) :=
  concat_definable.of_sigmaOne

end

@[simp] lemma len_concat (v z : V) : len (concat v z) = len v + 1 := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin x v ih => simp [ih]

lemma concat_nth_lt (v z : V) {i} (hi : i < len v) : (nth (concat v z) i) = (nth v i) := by
  induction v using adjoin_ISigma1.sigma1_succ_induction generalizing i
  · aesop (config := { terminal := true })
  case nil => simp at hi
  case adjoin x v ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simp [ih (by simpa using hi)]

@[simp] lemma concat_nth_len (v z : V) : (nth (concat v z) (len v)) = z := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin x v ih => simp [ih]

lemma concat_nth_len' (v z : V) {i} (hi : len v = i) : (nth (concat v z) i) = z := by
  rcases hi; simp

end concat

/-!

### Membership

-/

section vec_membership

def MemVec (x v : V) : Prop := ∃ i < len v, x = (nth v i)


@[simp] lemma not_memVec_empty (x : V) : ¬(MemVec x 0) := by rintro ⟨i, h, _⟩; simp at h

lemma nth_mem_memVec {i v : V} (h : i < len v) : MemVec ((nth v i)) v := ⟨i, by simp [h]⟩

@[simp] lemma memVec_insert_fst {x v : V} : MemVec x (adjoin x v) := ⟨0, by simp⟩

@[simp] lemma memVec_adjoin_iff {x y v : V} : MemVec x (adjoin y v) ↔ x = y ∨ MemVec x v := by
  constructor
  · rintro ⟨i, h, rfl⟩
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · right; simpa using nth_mem_memVec (by simpa using h)
  · rintro (rfl | hx)
    · simp
    · rcases hx with ⟨i, hi, rfl⟩
      exact ⟨i + 1, by simp [hi]⟩

lemma le_of_memVec {x v : V} (h : MemVec x v) : x ≤ v := by
  rcases h with ⟨i, _, rfl⟩; simp

section

def _root_.FFL.FirstOrder.Arithmetic.memVecDef : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (∃¹ (@HWedge.hWedge _ _ _ Wedge.instHWedge ((lenDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))) ((Semiformula.bexsLT (Semiterm.bvar 0) (nthDef ⇜ (Semiterm.bvar 2 :> (Semiterm.bvar 3 :> (Semiterm.bvar 0 :> ![])))))))))
  (.mkPi (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((lenDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))) ((Semiformula.bexsLT (Semiterm.bvar 0) (∀¹ (@HArrow.hArrow _ _ _ Arrow.instHArrow ((nthDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 4 :> (Semiterm.bvar 1 :> ![]))))) ((Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 3, Semiterm.bvar 0])))))))))

instance memVec_defined : 𝚫ᴬ₁-Relation (MemVec : V → V → Prop) via memVecDef :=
  ⟨by intro v; simp [memVecDef], by intro v; simp [memVecDef, MemVec]⟩

instance memVec_definable : 𝚫ᴬ₁-Relation (MemVec : V → V → Prop) := memVec_defined.to_definable

instance memVec_definable' (Γ m) : Γᴬ_[m + 1]-Relation (MemVec : V → V → Prop) :=
  memVec_definable.of_deltaOne

end

end vec_membership

/-!

### Subset

-/

section vec_subset

def SubsetVec (v w : V) : Prop := ∀ x, MemVec x v → MemVec x w


@[simp, refl] lemma SubsetVec.refl (v : V) : SubsetVec v v := fun _ hx ↦ hx

@[simp] lemma subsetVec_insert_tail (x v : V) : SubsetVec v (adjoin x v) := by intro y hy; simp [hy]

section

def _root_.FFL.FirstOrder.Arithmetic.subsetVecDef : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma (Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow ((memVecDef.pi ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))) ((memVecDef.sigma ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))))))
  (.mkPi (Semiformula.ballLTSucc (Semiterm.bvar 0) (@HArrow.hArrow _ _ _ Arrow.instHArrow ((memVecDef.sigma ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> ![])))) ((memVecDef.pi ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 2 :> ![])))))))

set_option linter.flexible false in
instance subsetVec_defined : 𝚫ᴬ₁-Relation (SubsetVec : V → V → Prop) via subsetVecDef :=
  ⟨by intro v; simp [subsetVecDef, Bounding.HierarchySymbol.Semiformula.val_sigma,
    memVec_defined.proper.iff'],
   by intro v
      simp [subsetVecDef, Bounding.HierarchySymbol.Semiformula.val_sigma,
        memVec_defined.proper.iff']
      constructor
      · intro h x hx; exact h x (le_of_memVec hx) hx
      · intro h x _; exact h x⟩

instance subsetVec_definable : 𝚫ᴬ₁-Relation (SubsetVec : V → V → Prop) :=
  subsetVec_defined.to_definable

instance subsetVec_definable' (Γ m) : Γᴬ_[m + 1]-Relation (SubsetVec : V → V → Prop) :=
  subsetVec_definable.of_deltaOne

end

end vec_subset

/-!

### Repeat

-/

section repaetVec

def repeatVec.blueprint : PR.Blueprint 1 where
  zero := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])
  succ := .mkSigma (adjoinDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 3 :> (Semiterm.bvar 1 :> ![]))))

noncomputable def repeatVec.adjointruction : PR.Construction V repeatVec.blueprint where
  zero := fun _ ↦ 0
  succ := fun x _ ih ↦ adjoin (x 0) ih
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

/-- `repeatVec x k = adjoin x (adjoin x (adjoin x (... k times ... (adjoin 0))))` -/
noncomputable def repeatVec (x k : V) : V := repeatVec.adjointruction.result ![x] k

@[simp] lemma repeatVec_zero (x : V) : repeatVec x 0 = 0 := by
  simp [repeatVec, repeatVec.adjointruction]

@[simp] lemma repeatVec_succ (x k : V) : repeatVec x (k + 1) = adjoin x (repeatVec x k) := by
  simp [repeatVec, repeatVec.adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.repeatVecDef : 𝚺ᴬ₁.Semisentence 3 :=
  repeatVec.blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance repeatVec_defined : 𝚺ᴬ₁-Function₂ (repeatVec : V → V → V) via repeatVecDef := .mk
  fun v ↦ by simp [repeatVec.adjointruction.result_defined_iff, repeatVecDef]; rfl

instance repeatVec_definable : 𝚺ᴬ₁-Function₂ (repeatVec : V → V → V) :=
  repeatVec_defined.to_definable

instance repeatVec_definable' (Γ) : Γᴬ_[m + 1]-Function₂ (repeatVec : V → V → V) :=
  repeatVec_definable.of_sigmaOne

end

@[simp] lemma len_repeatVec (x k : V) : len (repeatVec x k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case zero => simp
  case succ k ih => simp [ih]

@[simp] lemma le_repaetVec (x k : V) : k ≤ repeatVec x k := by
  simpa using len_le (repeatVec x k)

lemma nth_repeatVec (x k : V) {i} (h : i < k) : (nth (repeatVec x k) i) = x := by
  induction k using ISigma1.sigma1_succ_induction generalizing i
  · aesop (config := { terminal := true })
  case zero => simp at h
  case succ k ih =>
    rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
    · simp
    · simpa using ih (by simpa using h)

lemma len_repeatVec_of_nth_le {v m : V} (H : ∀ i < len v, (nth v i) ≤ m) : v ≤ repeatVec m (len v) :=
  le_of_nth_le_nth (by simp) (fun i hi ↦ by simp [nth_repeatVec m (len v) hi, H i hi])

end repaetVec

/-!

### Convert to Set

-/

namespace VecToSet

def blueprint : VecRec.Blueprint 0 where
  nil := .mkSigma (Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![Semiterm.bvar 0, Semiterm.numeral 0])
  adjoin := .mkSigma (insertDef ⇜ (Semiterm.bvar 0 :> (Semiterm.bvar 1 :> (Semiterm.bvar 3 :> ![]))))

noncomputable def adjointruction : VecRec.Construction V blueprint where
  nil _ := ∅
  adjoin (_ x _ ih) := insert x ih
  nil_defined := .mk fun v ↦ by simp [blueprint, emptyset_def]
  adjoin_defined := .mk fun v ↦ by simp [blueprint]

end VecToSet

section vecToSet

open VecToSet

noncomputable def vecToSet (v : V) : V := adjointruction.result ![] v

@[simp] lemma vecToSet_nil : vecToSet (0 : V) = ∅ := by simp [vecToSet, adjointruction]

@[simp] lemma vecToSet_adjoin (x v : V) :
    vecToSet (adjoin x v) = insert x (vecToSet v) := by simp [vecToSet, adjointruction]

section

def _root_.FFL.FirstOrder.Arithmetic.vecToSetDef : 𝚺ᴬ₁.Semisentence 2 := blueprint.resultDef

instance vecToSet_defined : 𝚺ᴬ₁-Function₁ (vecToSet : V → V) via vecToSetDef :=
  adjointruction.result_defined

instance vecToSet_definable : 𝚺ᴬ₁-Function₁ (vecToSet : V → V) := vecToSet_defined.to_definable

instance vecToSet_definable' (Γ) : Γᴬ_[m + 1]-Function₁ (vecToSet : V → V) :=
  vecToSet_definable.of_sigmaOne

end

lemma mem_vecToSet_iff {v x : V} : x ∈ vecToSet v ↔ ∃ i < len v, x = (nth v i) := by
  induction v using adjoin_ISigma1.sigma1_succ_induction
  · aesop (config := { terminal := true })
  case nil => simp
  case adjoin y v ih =>
    simp only [vecToSet_adjoin, mem_bitInsert_iff, ih, len_adjoin]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨i + 1, by simp [hi]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases zero_or_succ i with (rfl | ⟨i, rfl⟩)
      · simp
      · right; exact ⟨i, by simpa using hi, by simp⟩

@[simp] lemma nth_mem_vecToSet {v i : V} (h : i < len v) : (nth v i) ∈ vecToSet v :=
  mem_vecToSet_iff.mpr ⟨i, h, rfl⟩

end vecToSet

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS.Coding (from Foundation/FirstOrder/Arithmetic/HFS/Coding.lean) -/


section
namespace FFL.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def finsetArithmetizeAux : List V → V
  |      [] => ∅
  | x :: xs => insert x (finsetArithmetizeAux xs)

@[simp] lemma finsetArithmetizeAux_nil : finsetArithmetizeAux ([] : List V) = ∅ := rfl

@[simp] lemma finsetArithmetizeAux_cons (x : V) (xs) :
    finsetArithmetizeAux (x :: xs) = insert x (finsetArithmetizeAux xs) := rfl

@[simp] lemma mem_finsetArithmetizeAux_iff {x : V} {s : List V} :
    x ∈ finsetArithmetizeAux s ↔ x ∈ s := by induction s <;> simp [*]

noncomputable def _root_.Finset.arithmetize (s : Finset V) : V := finsetArithmetizeAux s.toList

@[simp] lemma mem_finsetArithmetize_iff {x : V} {s : Finset V} :
    x ∈ s.arithmetize ↔ x ∈ s := by
  simp [Finset.arithmetize]

@[simp] lemma finset_empty_arithmetize : (∅ : Finset V).arithmetize = ∅ := by
  simp [Finset.arithmetize]

@[simp] lemma finset_insert_arithmetize (a : V) (s : Finset V) :
    (insert a s).arithmetize = insert a s.arithmetize := mem_ext <| by
  intro x; simp

end FFL.FirstOrder.Arithmetic
end

section
/-! unit: Foundation.FirstOrder.Arithmetic.HFS (from Foundation/FirstOrder/Arithmetic/HFS.lean) -/

end


