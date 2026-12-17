-- Prove2me | Definitions.hex_27.hex_0a.Def_SqrtCDS_Rewriting
-- name    : SqrtCDS_Rewriting
-- status  : Definition
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:21:01.886716+00:00
-- url     : https://prove2.me/theorems/270ae549-e7b6-550f-8641-99ca5cf800b9
-- title:
--   Replacement and expansion in the patch grammar
-- statement:
--   A context records the surrounding grammar when one component is selected. Replacement, resetting and expansion describe the operations used to turn a patch into a compressed description.
-- source:
--   https://github.com/kevinbogner/sqrt-CDS/blob/37edfaced1acb1d52d74996767aa7fc4be917118/vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarProject.lean#L29-L31 · Adapted from OpenAI math (Apache 2.0), commit 0a7d702ba75db81ba09de7600adeefcd637588c1.

import Definitions.hex_53.hex_64.Def_SqrtCDS_Grammar
import Definitions.hex_89.hex_cf.Def_SqrtCDS_Separator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarProject.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

namespace Knit

/-- Area potential, additively summed over records (temperature is its log). -/
def mass (L : Knit b D) (base : ℕ) (m : Multiset L.R) : ℕ :=
  (m.map fun r => base ^ L.heat r).sum

/-- A projection. -/
structure Proj (U L : Knit b D) where
  forget : U.R → L.R
  terminal (r : U.R) : L.terminal (forget r) = U.terminal r
  bit (r : U.R) : L.bit (forget r) = U.bit r
  charge (r : U.R) : L.charge (forget r) = U.charge r
  heat (r : U.R) : L.heat (forget r) = U.heat r
  compatible {r s : U.R} {i j : Port}
    (h : U.sock r i = (U.sock s j).swap) :
    L.sock (forget r) i = (L.sock (forget s) j).swap

namespace Proj

variable {U L : Knit b D} {V : Type} (p : U.Proj L)

variable {x : Fin b → Bool}

end Proj

end Knit

namespace Kit

namespace Refines

variable {I : Type} [Fintype I] {b : I → ℕ} {U L : ∀ i, Kit (b i) D}

end Refines

end Kit

/-- Equivalence of socket markings. -/
def SameMatches {X K K' : Type} (s : X → Port → Socket K)
    (t : X → Port → Socket K') : Prop :=
  ∀ {x i y j}, s x i = (s y j).swap ↔ t x i = (t y j).swap

namespace Kit

/-- Trim the alphabet to keys used on some record. -/
def trim (U : Kit b D) : Kit b D := by
  let key (z : U.R × Port × Bool) :=
    if z.2.2 then (U.sock z.1 z.2.1).1 else (U.sock z.1 z.2.1).2
  let snd (p : Socket (Set.range key)) : Socket U.K := (p.1,p.2)
  refine { U with
    K := Set.range key
    sock := fun r i => (⟨_,⟨(r,i,true), rfl⟩⟩, ⟨_,⟨(r,i,false), rfl⟩⟩)
    sound := ?_
  }
  intro V _ hne G f hm hr
  have hm' : G.Match (onPorts U.sock f) := fun d => congrArg snd (hm d)
  obtain ⟨hi,hp⟩ := U.sound hne G f hm' hr
  exact ⟨fun _ _ h => hi (congrArg snd h), hp⟩

instance (U : Kit b D) : Finite U.trim.K := Set.finite_range _

end Kit

/-- A two-layer kit. Bottom layer is the structure; the remaining
freedom is the choice of local states on that structure. -/
structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap (r : R) (s : (rule r).state) : |(rule r).wt s| ≤ 1

end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarZipper.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

/-- Matching on an index set. -/
def Fits (φ : I → I) (s : I → Socket K) : Prop := ∀ i, s (φ i) = (s i).swap

namespace Window

variable {k : I → ℕ}

open Map (embedDart)

def Inside {n : ℕ} (w : Window b n) (s : Dart w.V → Socket K) : Prop :=
  ∀ d, d ∉ Set.range w.stub → s (w.G.flip d) = (s d).swap

/-- Type of stubs, given family of window arities. -/
abbrev Stubs (k : I → ℕ) := (i : I) × Fin (k i)

variable (w : ∀ i, Window b (k i))

end Window

namespace Grammar.Zipper

open Window

variable {T : Type} {k : T → ℕ} (w : ∀ t, Window b (k t))
  (edge : ∀ t, Fin (k t) → Socket K)

section

open Classical

end

variable (f : I → T)

end Grammar.Zipper

namespace Window

variable {k : I → ℕ} (w : ∀ i, Window b (k i))

/-- Boundary messages of width `l`, compatible with the wiring. -/
@[ext] structure Boundary (φ : Stubs k → Stubs k) (l : ℕ) where
  msg : Stubs k → Socket ℕ
  fits : Fits φ msg
  small : ∀ s, (msg s).1 < 2^l ∧ (msg s).2 < 2^l

namespace Boundary

variable {φ : Stubs k → Stubs k} {l : ℕ}

def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)

instance [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _

end Boundary

open Classical

/-- Open partition function on one window. -/
def part {n : ℕ} (W : Window b n) (r : W.V → LocalRule) : (Fin n → Socket ℕ) → ℤ :=
  W.G.partition r W.stub

variable [Fintype I]

end Window

variable {Y D : Type}

/-- Multiset of observations at terminals. -/
def observations (terminal : X → Option (Fin b)) (bit : X → Bool) (m : Multiset X) :
    Multiset (Fin b × Bool) :=
  m.bind fun r => (terminal r).elim 0 fun i => {(i,bit r)}

section

variable (t : X → Option (Fin b)) (β : X → Bool)

end

namespace Knit

variable (L : Knit b D) {x : Fin b → Bool}

def obs (m : Multiset L.R) := observations L.terminal L.bit m

def terms (m : Multiset L.R) := (L.obs m).card

end Knit

namespace Grammar

theorem finite_card_list [Finite X] {f : Y → List X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).length ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  let read (y : Y) (i : Fin n) := (f y)[i.val]?
  have hi : Injective read := by
    intro y z h
    apply hf
    refine List.ext_getElem? fun i => ?_
    by_cases he : i < n
    · exact congrFun h ⟨i,he⟩
    · simp [List.getElem?_eq_none ((hn y).trans (not_lt.mp he)),
        List.getElem?_eq_none ((hn z).trans (not_lt.mp he))]
  exact ⟨Finite.of_injective _ hi, by simpa [Nat.card_fun] using Nat.card_le_card_of_injective _ hi⟩

theorem finite_card_soup [Finite X] {f : Y → Multiset X} (hf : Injective f)
    {n : ℕ} (hn : ∀ y, (f y).card ≤ n) :
    Finite Y ∧ Nat.card Y ≤ (Nat.card X + 1)^n := by
  have inj : Injective (Multiset.toList (α := X)) :=
    LeftInverse.injective (g := (↑·)) (fun _ => by simp)
  exact finite_card_list (inj.comp hf) fun y => by simpa using hn y

end Grammar
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReplace.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function Window

/-- Deck decorated with a good partition. -/
structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own (r : R) (p : Port) : peer (sock r p).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (hv : toKnit.Valid x (Multiset.tab f))
      {G : Map V} (hm : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap

namespace CutDeck

variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
    (L : CutDeck b D rate cap)

def outer (s : Socket L.K) : Prop := L.peer s.1 ≠ L.peer s.2

/-- Layout of a part as a window. -/
structure Layout where
  k : ℕ
  W : Window b k
  row : W.V → L.R
  id : L.Id
  part (v : W.V) : L.part (row v) = id
  leader : ∃ v, L.name (row v) = id
  term (v : W.V) : W.terminal v = L.terminal (row v)
  small : Nat.card W.V ≤ cap
  cross (d : Dart W.V) : L.outer (onPorts L.sock row d) ↔ d ∈ Set.range W.stub
  inside : W.Inside (onPorts L.sock row)
  lift : W.G.OpenLift (List.ofFn W.stub)
  pos : (∀ v, W.terminal v = none) → 0 < k

@[ext] structure Desc where
  rows : Multiset L.R
  spec : ∃ a : L.Layout, Multiset.tab a.row = rows

variable {L}

namespace Desc

variable (d : L.Desc)

def layout : L.Layout := d.spec.choose

abbrev k := d.layout.k

abbrev W : Window b d.k := d.layout.W

abbrev row (v : d.W.V) : L.R := d.layout.row v

theorem tab_row : Multiset.tab d.row = d.rows := d.spec.choose_spec

/-- Boundary sockets. -/
def edge (s : Fin d.k) := onPorts L.sock d.row (d.W.stub s)

abbrev rule (v : d.W.V) : LocalRule := L.rule (d.row v)

abbrev size := d.rows.card

abbrev terms := L.terms d.rows

abbrev mass (q : ℕ) := L.mass q d.rows

abbrev cost := L.cost d.rows

theorem card : Nat.card d.W.V = d.size := by
  rw [size, ← d.tab_row, Multiset.card_tab]

theorem small : d.size ≤ cap := d.card ▸ d.layout.small

end Desc

instance : Finite L.Desc := (finite_card_soup (fun _ _ => Desc.ext) Desc.small).1

/-- Flatten a multiset of descriptors. -/
def flat (p : Multiset L.Desc) := p.bind Desc.rows

section

variable {I : Type} (d : I → L.Desc)

abbrev arity (i : I) := (d i).k

abbrev stubs (s : Stubs (arity d)) := (d s.1).edge s.2

variable [Finite I]

end

/-- A presentation by descriptors, together with wiring. -/
structure Exhibit (L : CutDeck b D rate cap) (c : L.Cfg x) where
  I : Type
  [finite : Fintype I]
  d : I → L.Desc
  rows : flat (Multiset.tab d) = c.rows
  φ : Stubs (arity d) → Stubs (arity d)
  inv : Involutive φ
  fits : Fits φ (stubs d)

attribute [instance] Exhibit.finite

namespace Exhibit

variable {c : L.Cfg x} (P : L.Exhibit c)

end Exhibit

def Desc.value (d : L.Desc) : (Fin d.k → Socket ℕ) → ℤ :=
  d.W.part d.rule

/-- A single alternative. -/
structure Alt (d : L.Desc) where
  W : Window b d.k
  subs : d.W.Subs W
  bit : W.V → Bool
  obs : observations W.terminal bit (Multiset.tab id) = L.obs d.rows
  heat : W.V → ℕ
  rule : W.V → LocalRule
  cheap (v : W.V) (s : (rule v).state) : |(rule v).wt s| ≤ 1
  e : ℤ

namespace Alt

variable {d : L.Desc} (a : Alt d)

def size := Nat.card a.W.V

def mass (q : ℕ) := (Multiset.tab fun v => q ^ a.heat v).sum

def value : (Fin d.k → Socket ℕ) → ℤ :=
  a.W.part a.rule

end Alt

structure Catalog (L : CutDeck b D rate cap) (E : Type) where
  count : L.Desc → ℕ
  alt : (d : L.Desc) → Fin (count d) → Alt d
  charge : (d : L.Desc) → Fin (count d) → (E → ℤ)

namespace Catalog

variable {E : Type} (C : L.Catalog E)

abbrev J (d : L.Desc) := Fin (C.count d)

end Catalog
end CutDeck
end Grammar
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarReset.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open Function

variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

/-- Per-kit invariant.

In particular, a record with temperature `h` is allowed width `(h+1)*w` in bits. -/
structure Well (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat (r : U.R) : U.heat r ≤ K
  charge (r : U.R) (d : D) : |U.charge r d| ≤ Z
  records (h : ℕ) : Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)

/-- Conditions needed for a round of surgery.

The basic width for clean records, `2*w`, will be the width used in the patch rule.
For liminal alternatives (high or low exponent), new temperatures will be large
upon replacement and we will spend several rounds cooling these back to zero
before applying any more replacements there. -/
structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat (r : L.R) : L.heat r ≤ K
  charge (r : L.R) (d : D) : |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small (r : L.R) : (L.rule r).Small ((K+1)*(2*w))
  clean (r : L.R) (h : L.heat r = 0) : (L.rule r).Small (2*w)
  states (r : L.R) : Nat.card (L.rule r).state ≤ 2^((L.heat r + 1)*w)

/-- Label cost ceiling for planning the reset. Here `n` controls both panel size
and number of terminals; `e` is a separator label exponent and `d` is the
number of charge dimensions. -/
def overhead (K e n Z d : ℕ) : ℕ :=
  let prof := (n+1) * (2 * ((K+1) * (2*Z+1)^d))
  let label := prof * ((n+n+2)^1000 * (n+2)^e)
  (label * (label * 4)^4 + 2)^K

section

variable [NeZero b] {U : Kit b D}

structure Reset (U : Kit b D) (rate K w Z n : ℕ) where
  well : Well U K w Z n
  cert : PanelCert n b
  sep : SepScheme n rate K
  send : U.R → Port → Socket ℕ
  same : SameMatches U.sock send
  max_send (r : U.R) (p : Port) :
    max (send r p).1 (send r p).2 < 2^((K+1)*(2*w))
  max_clean (r : U.R) (h : U.heat r = 0) (p : Port) :
    max (send r p).1 (send r p).2 < 2^(2*w)

namespace Reset

variable (p : Reset U rate K w Z n)

variable {V : Type}

variable [Finite D]

end Reset

end

namespace Init

variable (S : Slab b)

variable {V : Type}

variable (hb : 0 < b) {n u : ℕ} (hs : S.Small n u)

end Init

variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}

def volume {L : ∀ i, Knit (b i) D} (q : ℕ) (c : ∀ i, (L i).Cfg (x i)) : ℕ :=
  ∑ i, (L i).mass q (c i).rows

def bill {L : ∀ i, Knit (b i) D} (c : ∀ i, (L i).Cfg (x i)) : D → ℤ :=
  ∑ i, (L i).cost (c i).rows

section

variable {U L : ∀ i, Knit (b i) D} (p : ∀ i, (U i).Proj (L i))

end

/-- Resource accounting invariant on a bundle. The condition `P`
can impose a lower bound on the exponent. -/
def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop) : Prop :=
  ∀ c : ∀ i, (U i).Cfg (x i), G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j (bill c))

end Grammar
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/Clip.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I : Type} [Fintype I]

open Finset

/-- Keep an expansion term if the input exponent wasn't too deep, not too many
factors are low, and the final exponent is nonpositive. -/
def Clip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Prop :=
  -(L : ℤ)*w*N ≤ d ∧ B * #{i | 2*e i ≤ -(L : ℤ)*w} ≤ N ∧ d + ∑ i, e i ≤ 0

instance (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarExpand.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

open CutDeck

/-- Fixed parameters across all rounds. `K` is both part cap
and maximal temperature. `a` is the targeted volume shrink factor.
`M` comes from the patch rule. -/
structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K

/-- Patch width. -/
def patchBits (w : ℕ) := 2*w

namespace Params

variable (p : Params)

/-- Cut parameter. -/
def rate := 12*p.a

/-- Volume contribution of a record will be `q` to the power of its temperature. -/
def q := 4*p.a*(p.K+1)

/-- Damage allowance for a high or low alternative. -/
def damage := 48*p.a*p.K * p.q^p.K

/-- Density denominator for each exceptional tail. -/
def B := 2*p.damage

/-- Wide state-count and message budget multiplier. -/
def F := 1000*(p.K+1)

/-- Factor cost multiplier including slack for unions over configurations
and boundary data. -/
def C := p.F*(12*p.K) + 2*p.F + 4

/-- Low patch window. -/
def L := max (8*p.B*(p.C+2)) (2*p.M+1)

/-- High patch window. -/
def H := 2*p.B*p.L

/-- Common wide bit bound. -/
def bits (w : ℕ) := p.F * patchBits w

def low (w : ℕ) (e : ℤ) : ℕ :=
  if 2*e ≤ -(p.L:ℤ) * patchBits w then 1 else 0

def high (w : ℕ) (e : ℤ) : ℕ :=
  if 2*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0

end Params

variable {D : Type}

/-- Limits and slopes bounded; exponent coordinate always clips positive exponents. -/
structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope (d : D) : |G.slope d| ≤ 1
  limit (d : D) : |G.limit d| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq

instance : Fintype Field4 :=
  ⟨{.vol, .neg, .low, .exponent}, fun x => by cases x <;> simp⟩

abbrev Extended (D : Type) := D ⊕ Field4

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e

namespace Params

variable (p : Params)

def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)

/-- Budget paid for exponent depth in this round. -/
def depth (w N : ℕ) := 2*p.L * patchBits w * N

section

variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)

end

variable {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

/-- Estimate on the volume coming from one part. -/
def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k +
    p.damage * (p.low w e + p.high w e)

structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ) * patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M) * patchBits w
  size : a.size ≤ 12 * d.size
  heat (v : a.W.V) : a.heat v ≤ p.K
  small (v : a.W.V) : (a.rule v).Small (p.bits w)
  states (v : a.W.V) :
    Nat.card (a.rule v).state ≤ 2^(1000 * (a.heat v + 1) * patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e

section

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))

end

def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)

/-- Conditions relating an old deck, its catalog, and the gate. -/
structure Correct (w Z n : ℕ) (G : CostGate D) (A : U.Catalog (Extended D)) : Prop where
  ready : Ready U w Z n
  count (d : U.Desc) : A.count d ≤ 2^(2 * patchBits w)
  alt (d : U.Desc) (i : A.J d) : p.AltBounds w (A.alt d i)
  exact_expansion (d : U.Desc) (y : Fin d.k → Socket ℕ) :
    (d.value y : ℝ) = ∑ i : A.J d, (2:ℝ) ^ (A.alt d i).e * (A.alt d i).value y
  charge (d : U.Desc) (i : A.J d) :
    A.charge d i = p.tariff w G d.cost (d.mass p.q) (A.alt d i).e

/-- Enough charge headroom on the old side to cleanly state the update. -/
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w

end Params
end Grammar
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/GrammarStep.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar

namespace Step

open Classical CutDeck

variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D))
    {x : ∀ i, Fin (b i) → Bool}

variable {c : ∀ i, (L i).Cfg (x i)}
  (P : ∀ i, (L i).Exhibit (c i))

variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]

variable {A} (h : ∀ i, p.Correct w Z n G (A i))

include h

variable [HasOpenLift]

variable [SparseGenus]

end Step

namespace Params

variable (p : Params)

/-- Area allowance per slab, after `r` rounds. -/
def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m

def width (t : ℕ) (s : Scale) (r : ℕ) := 4096^r * s.B (t+1)

def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)

def dim (r : ℕ) := 1 + 4*r

def terminals (z : ℕ) (s : Scale) := s.N * s.B z

def quota (z : ℕ) (s : Scale) (r : ℕ) :=
  p.a^(s.T-r) * (terminals z s * s.B 1)

/-- All fixed-scale conditions we will need, on top of the graphical inputs
and patch and separator rules. The shrink factor will be `2^(m+1)`.
Depth, buffer (lower bound on charge cap), overhead of certificates
are checked at worst parameter settings. -/
structure Plan (m z t : ℕ) (s : Scale) (e : ℕ) : Prop where
  shrink : p.a = 2^(m+1)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels :
    overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch (w : ℕ) : s.B (t+1) ≤ w → p.CanPatch w
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1) * width t s s.T + 3 ≤ s.B (t+100)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

variable (m z t : ℕ) (s : Scale)

namespace Plan

variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)

include π

end Plan

variable {X : Type} {b : X → ℕ}
  (S : ∀ x, Slab (b x))

structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ x, Kit (b x) D
  well (x : X) : Well (U x) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X)
      (ha : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

attribute [instance] Stage.finite

end Params
end Grammar
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


-- vendor/OAI/NumberTheory/Transcendence/Tensor/Diagonal/DSLArithmetic.lean

section

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}

variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

namespace Low

variable {x y : σ → ℤ}

end Low

namespace Digits

variable {x y : σ → ℤ}

end Digits

namespace Codec

end Codec

namespace NDigits

variable {x y : σ → ℕ}

end NDigits

namespace Codec

end Codec

theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]

namespace Codec

variable (c : Codec α)

def pos : c.idx ≃ Fin c.len := Finite.equivFin _

def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'

abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective

end Codec
end Diagonal
end Tensor
end Transcendence
end NumberTheory
end OAI
end
end
end


