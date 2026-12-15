-- Prove2me | Definitions.hex_06.hex_70.Def_NCEntropy06
-- name    : NCEntropy06
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:25:34.438836+00:00
-- url     : https://prove2.me/theorems/067072c2-95cd-52d4-8f54-a2d1d80ed6be
-- title:
--   Finite types, nominations and residual registers
-- statement:
--   Relabeling the active types of a finite test preserves its short cycles and the defect recorded by each word. The public law specifies which ports may nominate one another and which words or surjective hashes they report. Conditional output states keep the unreported registers, allowing later comparisons to use the same measurement outcomes.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.RelabelCycles, Noncomputability.RelabelTest, Noncomputability.RelabelRejection, Noncomputability.ShortCycles.

import Definitions.hex_55.hex_37.Def_NCEntropy05
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

/- Noncomputability.RelabelCycles -/
section
/-! # Preservation of short cycles when numbering the active labels -/

namespace Noncomputability.PermutationTest.Relations

private def mapEntry {A B : Type} [DecidableEq B] (s : Finset A) (h : A → B)
    (x : ↥s) : ↥(s.image h) :=
  ⟨h x.val, Finset.mem_image.mpr ⟨x.val, x.property, rfl⟩⟩

private theorem mapEntry_onto {A B : Type} [DecidableEq B] (s : Finset A) (h : A → B) :
    Function.Surjective (mapEntry s h) := by
  rintro ⟨y,hy⟩
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  exact ⟨⟨x,hx⟩,rfl⟩

variable {V W : Type} [DecidableEq W] (R : Relations V) (f : V → W)

/-- Keep the relation and the position in it, changing only the vertex names. -/
private def mapDart : R.Dart → (R.relabel f).Dart
  | .forward p => .forward (mapEntry R.pairs (fun e => (f e.1,f e.2)) p)
  | .backward p => .backward (mapEntry R.pairs (fun e => (f e.1,f e.2)) p)
  | .first t => .first (mapEntry R.triples (fun e => (f e.1,f e.2.1,f e.2.2)) t)
  | .second t => .second (mapEntry R.triples (fun e => (f e.1,f e.2.1,f e.2.2)) t)
  | .third t => .third (mapEntry R.triples (fun e => (f e.1,f e.2.1,f e.2.2)) t)

private theorem mapDart_onto : Function.Surjective (mapDart R f) := by
  have hp := mapEntry_onto R.pairs (fun e => (f e.1,f e.2))
  have ht := mapEntry_onto R.triples (fun e => (f e.1,f e.2.1,f e.2.2))
  intro d
  cases d with
  | forward p =>
      obtain ⟨x,rfl⟩ := hp p
      exact ⟨.forward x,rfl⟩
  | backward p =>
      obtain ⟨x,rfl⟩ := hp p
      exact ⟨.backward x,rfl⟩
  | first t =>
      obtain ⟨x,rfl⟩ := ht t
      exact ⟨.first x,rfl⟩
  | second t =>
      obtain ⟨x,rfl⟩ := ht t
      exact ⟨.second x,rfl⟩
  | third t =>
      obtain ⟨x,rfl⟩ := ht t
      exact ⟨.third x,rfl⟩

private theorem mapDart_endpoints (d : R.Dart) :
    (R.relabel f).endpoints (mapDart R f d) = Prod.map f f (R.endpoints d) := by
  cases d <;> rfl

private theorem recover_endpoints (g : W → V) (recover : R.Recovers f g) (d : R.Dart) :
    Prod.map g g ((R.relabel f).endpoints (mapDart R f d)) = R.endpoints d := by
  cases d with
  | forward p =>
      obtain ⟨a,b⟩ := recover.pair p.val p.property
      exact Prod.ext a b
  | backward p =>
      obtain ⟨a,b⟩ := recover.pair p.val p.property
      exact Prod.ext b a
  | first t =>
      obtain ⟨a,b,_⟩ := recover.triple t.val t.property
      exact Prod.ext a b
  | second t =>
      obtain ⟨_,b,c⟩ := recover.triple t.val t.property
      exact Prod.ext b c
  | third t =>
      obtain ⟨a,_,c⟩ := recover.triple t.val t.property
      exact Prod.ext c a

private theorem recover_arrow (g : W → V) (recover : R.Recovers f g)
    {x y : W} (h : (R.relabel f).Arrow x y) :
    R.Arrow (g x) (g y) ∧ f (g x) = x ∧ f (g y) = y := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨d,rfl⟩ := mapDart_onto R f d
  have old : R.endpoints d = (g x,g y) :=
    (recover_endpoints R f g recover d).symm.trans (congrArg (Prod.map g g) hd)
  rw [mapDart_endpoints, old] at hd
  exact ⟨⟨d,old⟩,congrArg Prod.fst hd,congrArg Prod.snd hd⟩

/-- Unused labels of either alphabet do not participate in any dart. -/
theorem relabel_short (g : W → V) (recover : R.Recovers f g) (short : R.ShortCycles) :
    (R.relabel f).ShortCycles := by
  have pair {x y : W} (hx : f (g x) = x) (hy : f (g y) = y)
      (h : (g x,g y) ∈ R.pairs) : (x,y) ∈ (R.relabel f).pairs := by
    change (x,y) ∈ R.pairs.image (fun e => (f e.1,f e.2))
    exact Finset.mem_image.mpr ⟨(g x,g y),h,Prod.ext hx hy⟩
  have triple {x y z : W} (hx : f (g x) = x) (hy : f (g y) = y) (hz : f (g z) = z)
      (h : (g x,g y,g z) ∈ R.triples) : (x,y,z) ∈ (R.relabel f).triples := by
    change (x,y,z) ∈ R.triples.image (fun e => (f e.1,f e.2.1,f e.2.2))
    exact Finset.mem_image.mpr ⟨(g x,g y,g z),h,Prod.ext hx (Prod.ext hy hz)⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro x h
    exact short.loopless (g x) (recover_arrow R f g recover h).1
  · intro d e h
    obtain ⟨a,rfl⟩ := mapDart_onto R f d
    obtain ⟨b,rfl⟩ := mapDart_onto R f e
    apply congrArg (mapDart R f)
    apply short.simple
    exact (recover_endpoints R f g recover a).symm.trans
      ((congrArg (Prod.map g g) h).trans (recover_endpoints R f g recover b))
  · intro x y
    constructor
    · rintro ⟨xy,yx⟩
      obtain ⟨a,hx,hy⟩ := recover_arrow R f g recover xy
      rcases (short.two _ _).mp ⟨a,(recover_arrow R f g recover yx).1⟩ with h|h
      · exact Or.inl (pair hx hy h)
      · exact Or.inr (pair hy hx h)
    · rintro (h|h)
      · exact ⟨⟨.forward ⟨_,h⟩,rfl⟩,⟨.backward ⟨_,h⟩,rfl⟩⟩
      · exact ⟨⟨.backward ⟨_,h⟩,rfl⟩,⟨.forward ⟨_,h⟩,rfl⟩⟩
  · intro x y z
    constructor
    · rintro ⟨xy,yz,zx⟩
      obtain ⟨a,hx,hy⟩ := recover_arrow R f g recover xy
      obtain ⟨b,_,hz⟩ := recover_arrow R f g recover yz
      rcases (short.three _ _ _).mp ⟨a,b,(recover_arrow R f g recover zx).1⟩ with h|h|h
      · exact Or.inl (triple hx hy hz h)
      · exact Or.inr (Or.inl (triple hy hz hx h))
      · exact Or.inr (Or.inr (triple hz hx hy h))
    · rintro (h|h|h)
      · exact ⟨⟨.first ⟨_,h⟩,rfl⟩,⟨.second ⟨_,h⟩,rfl⟩,⟨.third ⟨_,h⟩,rfl⟩⟩
      · exact ⟨⟨.third ⟨_,h⟩,rfl⟩,⟨.first ⟨_,h⟩,rfl⟩,⟨.second ⟨_,h⟩,rfl⟩⟩
      · exact ⟨⟨.second ⟨_,h⟩,rfl⟩,⟨.third ⟨_,h⟩,rfl⟩,⟨.first ⟨_,h⟩,rfl⟩⟩

end Noncomputability.PermutationTest.Relations
end

/- Noncomputability.RelabelTest -/
section
/-! # Transporting word certificates and defect sums to numbered types -/

namespace Noncomputability.PermutationTest.Relations
open Finset

variable {V W : Type} [DecidableEq W] (R : Relations V) (f : V → W)

private theorem send_pair {x y : V} (h : (x,y) ∈ R.pairs) :
    (f x,f y) ∈ (R.relabel f).pairs :=
  mem_image_of_mem (fun e : V × V => (f e.1,f e.2)) h

private theorem send_link {x a : V} (h : R.Linked x a) :
    (R.relabel f).Linked (f x) (f a) := by
  obtain ⟨y,h₁,h₂⟩ := h
  exact ⟨f y,send_pair R f h₁,send_pair R f h₂⟩

private theorem send_inverse {a b : V} (h : R.Inverse a b) :
    (R.relabel f).Inverse (f a) (f b) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := h
  exact ⟨f x,f y,send_link R f hx,send_link R f hy,send_pair R f hxy⟩

private theorem send_product {a b c : V} (h : R.Product a b c) :
    (R.relabel f).Product (f a) (f b) (f c) := by
  obtain ⟨x,y,z,d,hx,hy,hz,hxyz,hd⟩ := h
  exact ⟨f x,f y,f z,f d,send_link R f hx,send_link R f hy,send_link R f hz,
    mem_image_of_mem (fun e : V × V × V => (f e.1,f e.2.1,f e.2.2)) hxyz,
    send_inverse R f hd⟩

private theorem send_word (T : PermutationTest) (a : Fin T.generators → V)
    {w : List T.Letter} {x : V} (h : R.Represents T a w x) :
    (R.relabel f).Represents T (f ∘ a) w (f x) := by
  induction h with
  | positive i => exact .positive i
  | negative i b inv => exact .negative i (f b) (send_inverse R f inv)
  | product _ _ prod left right => exact .product left right (send_product R f prod)

/-- Relabel every symbol in the existing derivation. Empty words
still use the absent representative. -/
theorem relabel_covers (T : PermutationTest) (a : Fin T.generators → V)
    (r : Fin T.queries → Option V) (h : R.Covers T a r) :
    (R.relabel f).Covers T (f ∘ a) (Option.map f ∘ r) := by
  intro i
  have hi := h i
  simp only [Function.comp_apply]
  cases eq : r i with
  | none =>
    rw [eq] at hi
    exact hi
  | some x =>
    rw [eq] at hi
    change R.Represents T a (T.words i) x at hi
    exact send_word R f T a hi

/-- Recovery prevents two different relations from merging under the
finite image and restores the action at each symbol of every relation. -/
theorem relabel_defects (g : W → V) (recover : R.Recovers f g) {m : ℕ}
    (σ : V → Perm m) :
    (R.relabel f).D₂ (σ ∘ g) = R.D₂ σ ∧ (R.relabel f).D₃ (σ ∘ g) = R.D₃ σ := by
  constructor
  · have back (e) (he : e ∈ R.pairs) : (g (f e.1),g (f e.2)) = e :=
      Prod.ext (recover.pair e he).1 (recover.pair e he).2
    have inj : Set.InjOn (fun e : V × V => (f e.1,f e.2)) R.pairs := by
      intro e he t ht eq
      have same := congrArg (fun u : W × W => (g u.1,g u.2)) eq
      exact (back e he).symm.trans (same.trans (back t ht))
    simp only [D₂,relabel,sum_image inj]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨h₁,h₂⟩ := recover.pair e he
    simp only [Function.comp_apply,h₁,h₂]
  · have back (e) (he : e ∈ R.triples) : (g (f e.1),g (f e.2.1),g (f e.2.2)) = e := by
      obtain ⟨h₁,h₂,h₃⟩ := recover.triple e he
      exact Prod.ext h₁ (Prod.ext h₂ h₃)
    have inj : Set.InjOn (fun e : V × V × V => (f e.1,f e.2.1,f e.2.2)) R.triples := by
      intro e he t ht eq
      have same := congrArg (fun u : W × W × W => (g u.1,g u.2.1,g u.2.2)) eq
      exact (back e he).symm.trans (same.trans (back t ht))
    simp only [D₃,relabel,sum_image inj]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨h₁,h₂,h₃⟩ := recover.triple e he
    simp only [Function.comp_apply,h₁,h₂,h₃]

end Noncomputability.PermutationTest.Relations
end

/- Noncomputability.RelabelRejection -/
section
/-! # Relabeling the representatives of a finite permutation test -/

namespace Noncomputability.Repair
open PermutationTest Finset

variable {V W : Type} [DecidableEq V] [DecidableEq W]

private theorem rep_image (T : PermutationTest) (r : Fin T.queries → Option V) (f : V → W) :
    repSet T (Option.map f ∘ r) = (repSet T r).image f := by
  unfold repSet
  ext w
  constructor
  · intro hw
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hw
    change w ∈ ((r j).map f).toFinset at h
    cases hr : r j with
    | none => simp [hr] at h
    | some v =>
      rw [hr] at h
      refine mem_image.mpr ⟨v,mem_biUnion.mpr ⟨j,hj,by simp [hr]⟩,?_⟩
      exact (mem_singleton.mp (show w ∈ ({f v} : Finset W) from h)).symm
  · intro hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hv
    have hr : r j = some v := Option.mem_toFinset.mp h
    exact mem_biUnion.mpr ⟨j,hj,by simp [hr]⟩

/-- Only representatives that occur in the queries need to be recovered.
The induced bijection of the label arrays preserves every query at every
site, including repeated representatives and empty words. -/
theorem relabel_rejection (T : PermutationTest) (r : Fin T.queries → Option V)
    (f : V → W) (g : W → V) (recover : ∀ v ∈ repSet T r, g (f v) = v)
    {m : ℕ} (σ : V → Perm m) (d : ℕ) :
    (repSet T (Option.map f ∘ r)).card = (repSet T r).card ∧
      pairRejection T (Option.map f ∘ r) (σ ∘ g) d = pairRejection T r σ d := by
  let P := repSet T r
  let Q := repSet T (Option.map f ∘ r)
  have image : Q = P.image f := rep_image T r f
  have forward (v) (hv : v ∈ P) : f v ∈ Q := by
    rw [image]
    exact mem_image_of_mem f hv
  have back (w) (hw : w ∈ Q) : g w ∈ P ∧ f (g w) = w := by
    rw [image] at hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    rw [recover v hv]
    exact ⟨hv,rfl⟩
  let e : ↥P ≃ ↥Q :=
    { toFun := fun v => ⟨f v.val,forward v.val v.property⟩
      invFun := fun w => ⟨g w.val,(back w.val w.property).1⟩
      left_inv := fun v => Subtype.ext (recover v.val v.property)
      right_inv := fun w => Subtype.ext (back w.val w.property).2 }
  constructor
  · simpa only [Fintype.card_coe] using Fintype.card_congr e.symm
  let labels : Labels m Q d ≃ Labels m P d :=
    { toFun := fun X i => X (i.1,e i.2)
      invFun := fun Y i => Y (i.1,e.symm i.2)
      left_inv := by
        intro X
        funext i
        exact congrArg X (Prod.ext rfl (e.apply_symm_apply i.2))
      right_inv := by
        intro Y
        funext i
        exact congrArg Y (Prod.ext rfl (e.symm_apply_apply i.2)) }
  have same (X : Labels m Q d) (u : Site m) :
      readBits T (Option.map f ∘ r) (pairBits Q (σ ∘ g) X) u =
        readBits T r (pairBits P σ (labels X)) u := by
    funext j
    cases hr : r j with
    | none => simp [readBits,hr]
    | some v =>
      have hv : v ∈ P := mem_biUnion.mpr ⟨j,mem_univ _,by simp [hr]⟩
      simp only [readBits,Function.comp_apply,hr]
      change pairBits Q (σ ∘ g) X (u,f v) = pairBits P σ (labels X) (u,v)
      unfold pairBits
      dsimp only [Function.comp_apply]
      rw [dif_pos (forward v hv),dif_pos hv]
      simp only [recover v hv]
      rfl
  let old (Y : Labels m P d) := rejection T r (pairBits P σ Y)
  let new (X : Labels m Q d) := rejection T (Option.map f ∘ r) (pairBits Q (σ ∘ g) X)
  have terms (X : Labels m Q d) : new X = old (labels X) := by
    simp only [new,old,rejection,same]
  change (∑ X, new X) / Fintype.card (Labels m Q d) =
    (∑ Y, old Y) / Fintype.card (Labels m P d)
  rw [Fintype.card_congr labels, ← Equiv.sum_comp labels old]
  exact congrArg (fun a : ℝ => a / Fintype.card (Labels m P d))
    (sum_congr rfl fun X _ => terms X)

end Noncomputability.Repair
end

/- Noncomputability.ShortCycles -/
section
/-!
# Short cycles of the canonical network

An occurrence and its private helper receive separate colors for each
slot. Forgetting the words leaves a fixed small directed graph. Every
closed walk of length two or three already has the right shape there.
For triangles we recover the word from the middle occurrence, ensuring
that the two successive arrows belong to the same designated triple.
-/

namespace Noncomputability.PermutationTest.Canonical
open Relations

variable {T : PermutationTest}

private inductive Color where
  | symbol
  | helper (j : ℕ)
  | port (j : ℕ)

private def color : Vertex T → Color
  | .symbol _ => .symbol
  | .occurrence _ _ j true => .helper j.val
  | .occurrence _ _ j false => .port j.val

private inductive Role where
  | forward | backward | first | second | third

private def role {R : Network T} : R.Dart → Role
  | .forward _ => .forward
  | .backward _ => .backward
  | .first _ => .first
  | .second _ => .second
  | .third _ => .third

/-- One color for all symbols is sufficient. The helper must remember
its occurrence slot, or the coloring would introduce spurious triangles. -/
private inductive Step : Role → Color → Color → Prop where
  | link (j : ℕ) : Step .forward (.port j) (.helper j)
  | base (j : ℕ) : Step .forward (.helper j) .symbol
  | inverse : Step .forward (.port 0) (.port 1)
  | unlink (j : ℕ) : Step .backward (.helper j) (.port j)
  | unbase (j : ℕ) : Step .backward .symbol (.helper j)
  | reverse : Step .backward (.port 1) (.port 0)
  | first : Step .first (.port 2) (.port 3)
  | second : Step .second (.port 3) (.port 4)
  | third : Step .third (.port 4) (.port 2)

namespace Step

variable {r s t : Role} {x y z : Color}

private theorem flip (h : Step .forward x y) : Step .backward y x := by
  cases h
  · exact .unlink _
  · exact .unbase _
  · exact .reverse

private theorem irreflexive (h : Step r x x) : False := by cases h

private theorem unique (h : Step r x y) (g : Step s x y) : r = s := by
  cases h <;> cases g <;> rfl

private theorem two (h : Step r x y) (g : Step s y x) :
    r = .forward ∨ r = .backward := by
  cases h <;> cases g <;> simp

private theorem three (f : Step r x y) (g : Step s y z) (h : Step t z x) :
    (r = .first ∧ s = .second) ∨ (s = .first ∧ t = .second) ∨
      (t = .first ∧ r = .second) := by
  cases f <;> cases g <;> cases h <;> simp

end Step

/-- Since canonical products split off the initial letter, their whole
triple is determined by the product word. -/
private def triangle (k : Word T) : Vertex T × Vertex T × Vertex T :=
  (occ k (k.take 1, false) 2, occ k (k.drop 1, false) 3, occ k (k, true) 4)

private structure Layout (R : Network T) : Prop where
  pairs : ∀ p ∈ R.pairs, Step .forward (color p.1) (color p.2)
  triples : ∀ t ∈ R.triples, ∃ k, t = triangle k

namespace Layout

private theorem merge {R S : Network T} (h : Layout R) (k : Layout S) :
    Layout (R.merge S) := by
  constructor
  · intro p hp
    exact (Finset.mem_union.mp hp).elim (h.pairs p) (k.pairs p)
  · intro t ht
    exact (Finset.mem_union.mp ht).elim (h.triples t) (k.triples t)

private theorem empty : Layout (T := T) ⟨∅,∅⟩ := by
  constructor <;> simp

private theorem inverse (k : Word T) (a b : Symbol T) : Layout (inverseChecks k a b) := by
  constructor
  · intro p hp
    simp only [inverseChecks, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact .inverse
    · exact .link _
    · exact .base _
    · exact .link _
    · exact .base _
  · simp [inverseChecks]

private theorem product (a : T.Letter) (w : Word T) : Layout (productChecks [a] w) := by
  refine merge ?_ (inverse _ _ _)
  constructor
  · intro p hp
    simp only [tripleChecks, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .link _
    · exact .base _
    · exact .link _
    · exact .base _
    · exact .link _
    · exact .base _
  · intro t ht
    exact ⟨a :: w, Finset.mem_singleton.mp ht⟩

private theorem letter (a : T.Letter) : Layout (letterChecks a) := by
  unfold letterChecks
  split
  · exact inverse _ _ _
  · exact empty

private theorem word (w : Word T) : Layout (checks w) := by
  induction w using checks.induct with
  | case1 => exact empty
  | case2 a => exact letter a
  | case3 a b w ih => exact (letter a).merge (ih.merge (product a (b :: w)))

private theorem canonical (T : PermutationTest) : Layout (network T) := by
  constructor
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (word (T.words i)).pairs p hi
  · intro t ht
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    exact (word (T.words i)).triples t hi

end Layout

namespace Layout

variable {R : Network T} (h : Layout R)

private def key : Vertex T → Word T
  | .symbol a => a.1
  | .occurrence k _ _ _ => k

include h

/-- Any one of the three occurrences recovers the entire triple. -/
private theorem recover (t : ↥R.triples) :
    triangle (key t.val.1) = t.val ∧ triangle (key t.val.2.1) = t.val ∧
      triangle (key t.val.2.2) = t.val := by
  obtain ⟨k,hk⟩ := h.triples t.val t.property
  rw [hk]
  exact ⟨rfl,rfl,rfl⟩

private theorem shape (d : R.Dart) :
    Step (role d) (color (R.endpoints d).1) (color (R.endpoints d).2) := by
  cases d with
  | forward p => exact h.pairs p.val p.property
  | backward p => exact (h.pairs p.val p.property).flip
  | first t =>
    obtain ⟨k,hk⟩ := h.triples t.val t.property
    change Step .first (color t.val.1) (color t.val.2.1)
    rw [hk]
    exact .first
  | second t =>
    obtain ⟨k,hk⟩ := h.triples t.val t.property
    change Step .second (color t.val.2.1) (color t.val.2.2)
    rw [hk]
    exact .second
  | third t =>
    obtain ⟨k,hk⟩ := h.triples t.val t.property
    change Step .third (color t.val.2.2) (color t.val.1)
    rw [hk]
    exact .third

private theorem classify {d : R.Dart} {x y : Vertex T} (hd : R.endpoints d = (x,y)) :
    Step (role d) (color x) (color y) := by
  have s := h.shape d
  rw [hd] at s
  exact s

/-- Even when checks occur in multiple tested words, an ordered pair of
endpoints identifies the relation and its slot uniquely. -/
private theorem simple : Function.Injective R.endpoints := by
  intro d e he
  have hs := h.shape e
  rw [← he] at hs
  have eq := (h.shape d).unique hs
  cases d <;> cases e <;> simp [role] at eq
  case forward.forward p q => exact congrArg Dart.forward (Subtype.ext he)
  case backward.backward p q =>
    have hp : p.val = q.val := congrArg Prod.swap he
    exact congrArg Dart.backward (Subtype.ext hp)
  case first.first t u =>
    have hp := congrArg (triangle ∘ key ∘ Prod.fst) he
    change triangle (key t.val.1) = triangle (key u.val.1) at hp
    rw [(h.recover t).1, (h.recover u).1] at hp
    exact congrArg Dart.first (Subtype.ext hp)
  case second.second t u =>
    have hp := congrArg (triangle ∘ key ∘ Prod.fst) he
    change triangle (key t.val.2.1) = triangle (key u.val.2.1) at hp
    rw [(h.recover t).2.1, (h.recover u).2.1] at hp
    exact congrArg Dart.second (Subtype.ext hp)
  case third.third t u =>
    have hp := congrArg (triangle ∘ key ∘ Prod.fst) he
    change triangle (key t.val.2.2) = triangle (key u.val.2.2) at hp
    rw [(h.recover t).2.2, (h.recover u).2.2] at hp
    exact congrArg Dart.third (Subtype.ext hp)

private theorem consecutive {d e : R.Dart} {x y z : Vertex T}
    (hd : R.endpoints d = (x,y)) (he : R.endpoints e = (y,z))
    (roles : role d = .first ∧ role e = .second) : (x,y,z) ∈ R.triples := by
  obtain ⟨h₁,h₂⟩ := roles
  cases d <;> simp [role] at h₁
  case first t =>
    cases e <;> simp [role] at h₂
    case second u =>
      change (t.val.1,t.val.2.1) = (x,y) at hd
      change (u.val.2.1,u.val.2.2) = (y,z) at he
      have hmid := (Prod.mk.inj hd).2.trans (Prod.mk.inj he).1.symm
      have eq : t = u := Subtype.ext ((h.recover t).2.1.symm.trans
        ((congrArg (triangle ∘ key) hmid).trans (h.recover u).2.1))
      subst u
      have ht : t.val = (x,y,z) := Prod.ext (Prod.mk.inj hd).1 he
      exact (congrArg (· ∈ R.triples) ht).mp t.property

omit h in
private theorem triple_arrows {x y z : Vertex T} (ht : (x,y,z) ∈ R.triples) :
    R.Arrow x y ∧ R.Arrow y z ∧ R.Arrow z x :=
  ⟨⟨.first ⟨_,ht⟩,rfl⟩, ⟨.second ⟨_,ht⟩,rfl⟩, ⟨.third ⟨_,ht⟩,rfl⟩⟩

private theorem short : R.ShortCycles := by
  refine ⟨?_, h.simple, ?_, ?_⟩
  · rintro x ⟨d,hd⟩
    exact (h.classify hd).irreflexive
  · intro x y
    constructor
    · rintro ⟨⟨d,hd⟩,⟨e,he⟩⟩
      have hr := (h.classify hd).two (h.classify he)
      cases d <;> simp [role] at hr
      case forward p =>
        exact Or.inl ((congrArg (· ∈ R.pairs) hd).mp p.property)
      case backward p =>
        have hp : p.val = (y,x) := congrArg Prod.swap hd
        exact Or.inr ((congrArg (· ∈ R.pairs) hp).mp p.property)
    · rintro (hp | hp)
      · exact ⟨⟨.forward ⟨_,hp⟩,rfl⟩, ⟨.backward ⟨_,hp⟩,rfl⟩⟩
      · exact ⟨⟨.backward ⟨_,hp⟩,rfl⟩, ⟨.forward ⟨_,hp⟩,rfl⟩⟩
  · intro x y z
    constructor
    · rintro ⟨⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩⟩
      rcases (h.classify hd).three (h.classify he) (h.classify hf) with r | r | r
      · exact Or.inl (h.consecutive hd he r)
      · exact Or.inr (Or.inl (h.consecutive he hf r))
      · exact Or.inr (Or.inr (h.consecutive hf hd r))
    · rintro (ht | ht | ht)
      · exact triple_arrows ht
      · obtain ⟨a,b,c⟩ := triple_arrows ht
        exact ⟨c,a,b⟩
      · obtain ⟨a,b,c⟩ := triple_arrows ht
        exact ⟨b,c,a⟩

end Layout

/-- Section III for the actual finite set of canonical checks. -/
theorem shortCycles (T : PermutationTest) : (network T).ShortCycles :=
  (Layout.canonical T).short

end Noncomputability.PermutationTest.Canonical

namespace Noncomputability.PermutationTest.Relations

variable {V : Type} (R : Relations V)

/-- The ambient alphabet of word names may be infinite. Only indices of
relations actually present in the two finite sets are needed. -/
instance (priority := low) finiteDarts : Fintype R.Dart := derive_fintype% _

theorem card_darts : Fintype.card R.Dart = 2 * R.pairs.card + 3 * R.triples.card := by
  rw [← Fintype.card_congr (proxy_equiv% R.Dart)]
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

theorem ShortCycles.edge_count [DecidableEq V] (h : R.ShortCycles) :
    (Finset.univ.image R.endpoints).card = 2 * R.pairs.card + 3 * R.triples.card := by
  rw [Finset.card_image_of_injective _ h.simple, Finset.card_univ, card_darts]

end Noncomputability.PermutationTest.Relations
end

/- Noncomputability.NumberedTypes -/
section
/-! # One finite type alphabet for the converse and Bell inputs -/

namespace Noncomputability.PermutationTest.Canonical
open Finset
set_option maxHeartbeats 1200000

/-- Include a dummy type so that the alphabet is nonempty even for a
test without letters. Only names in S need to round-trip through Fin k. -/
private theorem number {V : Type} [DecidableEq V] (a : V) (S : Finset V) :
    ∃ (k : ℕ) (f : V → Fin k) (g : Fin k → V),
      0 < k ∧ Function.LeftInverse f g ∧ ∀ v ∈ S, g (f v) = v := by
  let U := insert a S
  let e := U.equivFin
  have ha : a ∈ U := mem_insert_self _ _
  let lift := fun v => if h : v ∈ U then (⟨v,h⟩ : ↥U) else ⟨a,ha⟩
  have left (v : ↥U) : lift v.val = v := by simp [lift,v.property]
  refine ⟨U.card,fun v => e (lift v),fun i => (e.symm i).val,
    card_pos.mpr ⟨a,ha⟩,fun i => ?_,fun v hv => ?_⟩
  · exact (congrArg e (left (e.symm i))).trans (e.apply_symm_apply i)
  · have h : v ∈ U := mem_insert_of_mem hv
    simp [lift,h]

/-- One numbering works at every blocklength and every label width.
Distinct representatives remain distinct even when words are repeated. -/
theorem numbered_types (T : PermutationTest) :
    ∃ (k : ℕ) (f : Vertex T → Fin k) (g : Fin k → Vertex T),
      0 < k ∧ Function.LeftInverse f g ∧
      (∀ i, g (f (generator T i)) = generator T i) ∧
      (∀ v ∈ Repair.repSet T (representatives T), g (f v) = v) ∧
      ((network T).relabel f).Covers T (f ∘ generator T) (Option.map f ∘ representatives T) ∧
      ((network T).relabel f).ShortCycles ∧
      (Repair.repSet T (Option.map f ∘ representatives T)).card =
        (Repair.repSet T (representatives T)).card ∧
      ∀ (m : ℕ) (σ : Vertex T → Perm m) (d : ℕ),
        ((network T).relabel f).D₂ (σ ∘ g) = (network T).D₂ σ ∧
        ((network T).relabel f).D₃ (σ ∘ g) = (network T).D₃ σ ∧
        Repair.pairRejection T (Option.map f ∘ representatives T) (σ ∘ g) d =
          Repair.pairRejection T (representatives T) σ d := by
  let R := network T
  let U := Repair.repSet T (representatives T)
  let P := R.pairs.biUnion fun e => ({e.1,e.2} : Finset (Vertex T))
  let Q := R.triples.biUnion fun e => ({e.1,e.2.1,e.2.2} : Finset (Vertex T))
  let S := (P ∪ Q) ∪ (U ∪ univ.image (generator T))
  obtain ⟨k,f,g,hk,left,back⟩ := number (base ([],false) : Vertex T) S
  have recover : R.Recovers f g := by
    constructor
    · intro e he
      have hit (v) (hv : v ∈ ({e.1,e.2} : Finset (Vertex T))) : g (f v) = v :=
        back v (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨e,he,hv⟩)))
      exact ⟨hit _ (by simp),hit _ (by simp)⟩
    · intro e he
      have hit (v) (hv : v ∈ ({e.1,e.2.1,e.2.2} : Finset (Vertex T))) : g (f v) = v :=
        back v (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨e,he,hv⟩)))
      exact ⟨hit _ (by simp),hit _ (by simp),hit _ (by simp)⟩
  have rep (v) (hv : v ∈ U) : g (f v) = v :=
    back v (mem_union_right _ (mem_union_left _ hv))
  have rejection {m : ℕ} (σ : Vertex T → Perm m) (d : ℕ) :=
    Repair.relabel_rejection T (representatives T) f g rep σ d
  refine ⟨k,f,g,hk,left,fun i => back _ (mem_union_right _ (mem_union_right _
    (mem_image_of_mem _ (mem_univ i)))),rep,
    R.relabel_covers f T (generator T) (representatives T) (covers T),
    R.relabel_short f g recover (shortCycles T),?_,?_⟩
  · exact (rejection (m := 0) (fun _ => 1) 1).1
  · intro m σ d
    have h := R.relabel_defects f g recover σ
    exact ⟨h.1,h.2,(rejection σ d).2⟩

end Noncomputability.PermutationTest.Canonical
end

/- Noncomputability.OfferBudget -/
section
/-! # Nomination probabilities and the degree budget -/

namespace Noncomputability.Sampling.Pivot.OfferGraph
open Finset
open scoped Classical

variable {n Δ : ℕ} (g : OfferGraph n Δ) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1)
include hq

theorem rate_bounds (i j : Fin n) : g.rate q i j ∈ Set.Icc (0:ℝ) q := by
  unfold rate
  split
  · exact ⟨hq.1, le_rfl⟩
  · split
    · exact ⟨pow_nonneg hq.1 _, pow_le_of_le_one hq.1 hq.2 (by decide)⟩
    · exact ⟨le_rfl, hq.1⟩

private theorem incident_bound (i j : Fin n) :
    g.rate q i j ≤ if incident g.H g.S i j then q else 0 := by
  split
  · exact (g.rate_bounds hq i j).2
  · next h =>
    obtain ⟨noEdge, noCheck⟩ := not_or.mp h
    simp [rate, noEdge, noCheck]

theorem row_budget (i : Fin n) : (∑ j, g.rate q i j) ≤ (Δ:ℝ)*q := by
  refine (sum_le_sum (s := univ) fun j _ => g.incident_bound hq i j).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (g.outdeg i)) hq.1

theorem column_budget (j : Fin n) : (∑ i, g.rate q i j) ≤ (Δ:ℝ)*q := by
  refine (sum_le_sum (s := univ) fun i _ => g.incident_bound hq i j).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (g.indeg j)) hq.1

end Noncomputability.Sampling.Pivot.OfferGraph
end

/- Noncomputability.ExactOffers -/
section
/-! # Exact nominations and the supported comparisons -/

namespace Noncomputability.Sampling.Pivot.OfferGraph
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n Δ b : ℕ} {D : Type} [Fintype D] (g : OfferGraph n Δ)
    (A : ArraySource D b n) (p : ℝ) (t : Fin n → ℝ)

theorem exact_checks : (g.test A p t).ExactChecks g.S (p^5) := by
  constructor
  · intro z i j
    simp only [test, lists, executes, ordinary, checks, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h, _, a, b⟩
      rcases h with edge | ⟨rfl, check⟩
      · exact Or.inl ⟨edge, a, b⟩
      · exact Or.inr ⟨rfl, check, a, b⟩
    · rintro (⟨edge, a, b⟩ | ⟨rfl, check, a, b⟩)
      · exact ⟨Or.inl edge, Or.inl edge, a, b⟩
      · exact ⟨Or.inr ⟨rfl, check⟩, Or.inr ⟨rfl, check⟩, a, b⟩
  · intro w i hi he
    exact g.apart i (mem_filter.mp hi).1 (mem_filter.mp he).1
  · intro i hi
    simp [test, portMass, rate, g.apart i hi, hi]
  · intro i hi
    simp [test, portMass, rate, g.apart i hi, hi]

theorem exact_arrows : (g.test A p t).ExactArrows g.H (p^5) := by
  constructor
  · exact fun _ _ => mem_filter
  · rintro ⟨i,j⟩ h
    simp [test, portMass, rate, h]
  · rintro ⟨i,j⟩ h
    simp [test, portMass, rate, h]

private theorem factors (z : Noncomputability.Sampling.Nomination.Trial D n) (hz : (g.test A p t).w z ≠ 0) :
    (∀ i, (g.test A p t).p i (z.2.1 i) ≠ 0) ∧
    (∀ j, (g.test A p t).r j (z.2.2 j) ≠ 0) := by
  unfold Test.w Nomination.mass at hz
  obtain ⟨left, right⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hz).2
  exact ⟨fun i h => left (prod_eq_zero (mem_univ i) h),
    fun j h => right (prod_eq_zero (mem_univ j) h)⟩

private theorem incident_of_rate (q : ℝ) (i j : Fin n) (h : g.rate q i j ≠ 0) :
    incident g.H g.S i j := by
  by_contra no
  obtain ⟨e, c⟩ := not_or.mp no
  exact h (by rw [rate, if_neg e, if_neg c])

theorem binary_second : (g.test A p t).BinarySecond := by
  intro z hz j h
  have nz := (factors g A p t z hz).2 j
  unfold Test.right post secondW at h
  split at h
  · contradiction
  cases hj : z.2.2 j with
  | inr i => simp [hj, Noncomputability.Sampling.Nomination.width] at h
  | inl d =>
    rw [hj] at h nz
    change d = some false at h
    subst d
    exact nz rfl

theorem support : ∀ z, (g.test A p t).w z ≠ 0 →
    (∀ i j, z.2.1 i = .inr j → j ∈ (g.test A p t).G.first i) ∧
    (∀ j i, z.2.2 j = .inr i → i ∈ (g.test A p t).G.second j) := by
  intro z hz
  obtain ⟨left, right⟩ := factors g A p t z hz
  constructor
  · intro i j hij
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have nz := left i
    rw [hij] at nz
    exact incident_of_rate g (p^5) i j nz
  · intro j i hji
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have nz := right j
    rw [hji] at nz
    exact incident_of_rate g (p^5) i j nz

theorem executed :
    ∀ z : Noncomputability.Sampling.Nomination.Trial D n, ∀ e ∈ (g.test A p t).arrows z.2, executes (g.test A p t).G z e.1 e.2 := by
  intro z e he
  exact ((exact_checks g A p t).rule z e.1 e.2).mpr (Or.inl he)

end Noncomputability.Sampling.Pivot.OfferGraph
end

/- Noncomputability.FullHash -/
section
/-! # Full-rank hashes at every word length -/

namespace Noncomputability.Switching
open Sharing

theorem Hash.map_onto {b : ℕ} (h : Hash b) : Function.Surjective h.map :=
  h.property

/-- The projection onto the first half of the coordinates is surjective,
including when the output word is empty. -/
theorem hash_nonempty (b : ℕ) : Nonempty (Hash b) := by
  let f : Word b →ₗ[ZMod 2] Word (b/2) :=
    { toFun := fun x i => x (Fin.castLE (Nat.div_le_self b 2) i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨⟨f, fun y => ?_⟩⟩
  refine ⟨fun i => if hi : i.val < b/2 then y ⟨i,hi⟩ else 0, ?_⟩
  funext i
  exact dif_pos i.isLt

end Noncomputability.Switching
end

/- Noncomputability.SubsetPorts -/
section
/-! # Uniform subsets split into independent uniform port subsets -/
namespace Noncomputability.Mask

/-- The slices determine the set, and arbitrary finite slices can be
assembled even if the underlying block index type is infinite. -/
theorem portSet_bijective {Ω : Type} [DecidableEq Ω] (n : ℕ) :
    Function.Bijective (portSet (Ω := Ω) (n := n)) := by
  constructor
  · intro S T h
    apply Finset.ext
    rintro ⟨i,j⟩
    rw [← mem_portSet, ← mem_portSet, h]
  · intro s
    refine ⟨Finset.univ.biUnion (fun i => ({i} : Finset (Fin n)) ×ˢ s i), ?_⟩
    funext i
    apply Finset.ext
    intro j
    simp [mem_portSet]

/-- The reindexing applies to every joint statistic of the slices. -/
theorem subsets_product {Ω : Type} [Fintype Ω] [DecidableEq Ω] (n : ℕ)
    (F : (Fin n → Finset Ω) → ℝ) :
    (∑ S : Finset (Fin n × Ω), F (portSet S)) / Fintype.card (Finset (Fin n × Ω)) =
      (∑ s : Fin n → Finset Ω, F s) / ((Fintype.card (Finset Ω) : ℝ)^n) := by
  let e := Equiv.ofBijective _ (portSet_bijective (Ω := Ω) n)
  refine congrArg₂ (· / ·) (e.sum_comp F) ?_
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

end Noncomputability.Mask
end

/- Noncomputability.ReportRates -/
section
/-! # Frequencies of the two report types before activation -/

namespace Noncomputability.Switching
open Graph Finset

private theorem uniform_at {X A : Type} [Fintype X] [Fintype A] [DecidableEq A]
    {n : ℕ} (e : X ≃ (Fin n → A)) (i : Fin n) (t : A) (r : ℝ) :
    (∑ x : X, if e x i = t then r / (Fintype.card X : ℝ) else 0) =
      r / (Fintype.card A : ℝ) := by
  let E := e.trans (Equiv.funSplitAt i A)
  letI : Nonempty A := ⟨t⟩
  refine (E.sum_comp (fun z => if z.1 = t then r / (Fintype.card X : ℝ) else 0)).trans ?_
  rw [Fintype.sum_prod_type, Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul]
  rw [sum_comm]
  simp only [Fintype.sum_ite_eq', sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- A report of either type requires that the port be absent from the
upgrade, all sixty sites be absent from the fair subset, and the fair
bit select that type. Only the one-port marginal of the upgrade is used. -/
theorem report_rates {n : ℕ} (up : Law n (3/5)) (i : Fin n) (t : Bool) :
    (∑ S : Finset (Fin n × Site), ∑ U : Finset (Fin n), ∑ a : Fin n → Bool,
      if i ∉ U ∧ (∀ j, (i,j) ∉ S) ∧ a i = t then
        up.mass U / (Fintype.card (Finset (Fin n × Site)) : ℝ) /
          (Fintype.card (Fin n → Bool) : ℝ) else 0) = (2 : ℝ)^(-60 : ℤ)/5 := by
  let e := Equiv.ofBijective _ (Mask.portSet_bijective (Ω := Site) n)
  have empty (S : Finset (Fin n × Site)) : (∀ j, (i,j) ∉ S) ↔ e S i = ∅ := by
    change _ ↔ Mask.portSet S i = ∅
    simp only [← Mask.mem_portSet, eq_empty_iff_forall_notMem]
  have off : (∑ U, if i ∉ U then up.mass U else 0) = 2/5 := by
    have aux (U) : (if i ∉ U then up.mass U else 0) =
        up.mass U - (if i ∈ U then up.mass U else 0) := by
      by_cases h : i ∈ U <;> simp [h]
    simp_rw [aux, sum_sub_distrib, up.one, up.marginal]
    norm_num
  rw [sum_comm]
  have sites : Fintype.card Site = 60 := by simp [Site]
  calc
    _ = ∑ U, (if i ∉ U then up.mass U else 0) / 2 / (Fintype.card (Finset Site) : ℝ) := by
      refine sum_congr rfl fun U _ => ?_
      rw [← uniform_at e i ∅]
      refine sum_congr rfl fun S _ => ?_
      by_cases hu : i ∈ U
      · simp [hu]
      by_cases hs : e S i = ∅
      · simp only [empty, hs, hu, not_false_eq_true, true_and, if_true]
        refine (uniform_at (Equiv.refl (Fin n → Bool)) i t _).trans ?_
        rw [Fintype.card_bool, Nat.cast_ofNat, div_right_comm]
      · simp only [empty, hs]
        simp
    _ = _ := by
      rw [← sum_div, ← sum_div, off, Fintype.card_finset, sites]
      norm_num

end Noncomputability.Switching
end

/- Noncomputability.AssignmentMass -/
section
/-! # The probability law of preassigned observations -/

namespace Noncomputability.Switching
open Finset

private theorem uniform_sum {X : Type} [Fintype X] [Nonempty X] (r : ℝ) :
    (∑ _ : X, r / (Fintype.card X : ℝ)) = r := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Sampling the hashes in advance leaves both assignment rates unchanged. -/
theorem assignment_law (b : ℕ) {n : ℕ} (up : Law n (3/5)) :
    (∀ t : Assignment b n, 0 ≤ assignmentMass up t) ∧
    (∑ t : Assignment b n, assignmentMass up t) = 1 ∧
    ∀ (a : Bool) (i : Fin n),
      (∑ t : Assignment b n, if i ∈ assigned a t then assignmentMass up t else 0) =
        (2 : ℝ)^(-60 : ℤ)/5 := by
  letI := hash_nonempty b
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold assignmentMass
    have h := up.nonneg t.2.1
    positivity
  · simp only [Fintype.sum_prod_type, assignmentMass]
    simp only [uniform_sum]
    simp_rw [← sum_div, up.one]
    rw [sum_div, uniform_sum]
  · intro a i
    rw [← report_rates up i a]
    simp only [Fintype.sum_prod_type, assigned, mem_filter, mem_univ, true_and, assignmentMass]
    refine sum_congr rfl fun S _ => sum_congr rfl fun U _ => sum_congr rfl fun t _ => ?_
    by_cases h : i ∉ U ∧ (∀ j, (i,j) ∉ S) ∧ t i = a
    · simp only [if_pos h, uniform_sum]
    · simp only [if_neg h, sum_const_zero]

end Noncomputability.Switching
end

/- Noncomputability.BellReportLaw -/
section
/-! # Eligibility and report probabilities before deletion -/

namespace Noncomputability.Sampling.Pivot.BellDraw
open Switching Finset

/-- The activation coin can produce a report only at a port with an
empty provisional mask. -/
theorem eligible {b n : ℕ} (ω : BellDraw b n) (i : Fin n) (h : report ω i ≠ none) :
    mask ω i = ∅ := by
  have ok : i ∈ assigned (ω.1.2.2.1 i) ω.1 := by
    by_contra hi
    exact h (by simp [report, draw, hi])
  obtain ⟨hu, hs, _⟩ := (mem_filter.mp ok).2
  refine eq_empty_iff_forall_notMem.mpr fun j hj => ?_
  exact (mem_filter.mp hj).2.elim hu (hs j)

/-- Both raw and hashed reports have the same rate. Only the one-port
marginal of the activation coins enters the calculation. -/
theorem report_rate {b n : ℕ} {p : ℝ} (up : Switching.Law n (3/5))
    (act : Switching.Law n p) (i : Fin n) (a : Bool) :
    (∑ t : Assignment b n, ∑ V, if (draw t V i).1 = some a then
      assignmentMass up t * act.mass V else 0) = rawRate p := by
  have split (t : Assignment b n) (V : Finset (Fin n)) :
      (if (draw t V i).1 = some a then assignmentMass up t * act.mass V else 0) =
        (if i ∈ assigned a t then assignmentMass up t else 0) *
          (if i ∈ V then act.mass V else 0) := by
    by_cases ha : i ∈ assigned a t
    · have ht := (mem_filter.mp ha).2.2.2
      by_cases hv : i ∈ V <;> simp [draw, ht, ha, hv]
    · have absent : (draw t V i).1 ≠ some a := by
        simp only [draw]
        split
        · next h =>
          intro e
          apply ha
          rw [← Option.some.inj e]
          exact h.2
        · simp
      rw [if_neg absent, if_neg ha, zero_mul]
  simp_rw [split, ← mul_sum, act.marginal]
  rw [← sum_mul, (assignment_law b up).2.2 a i, rawRate, mul_comm _ p, mul_div_assoc]

end Noncomputability.Sampling.Pivot.BellDraw
end

/- Noncomputability.CopyMaps -/
section
/-! # Linear observations of paired symbols before and after comparison -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- On a pair, a zero report means that both of its visible parts vanish. -/
theorem copy_reports_zero {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) (x : Rows b n) :
    copyReports σ a c h x = 0 ↔
      (∀ i, readWord (a i) (h.1 i) (x i) = 0) ∧
      (∀ j, readWord (c j) (h.2 j) (x (σ.symm j)) = 0) := by
  constructor
  · intro eq
    exact ⟨fun i => congrFun (congrArg Prod.fst eq) i,
      fun j => congrFun (congrArg Prod.snd eq) j⟩
  · rintro ⟨left,right⟩
    exact Prod.ext (funext left) (funext right)

/-- The kernel after comparison consists of arrays constant on each
component and invisible at the unused ports. -/
theorem copy_after_zero {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) (E : Edges n) (x : Rows b n) :
    copyAfter σ a c h E x = 0 ↔
      (∀ e ∈ E, x e.1 = x (σ.symm e.2)) ∧
      (∀ i ∉ E.image Prod.fst, readWord (a i) (h.1 i) (x i) = 0) ∧
      (∀ j ∉ E.image Prod.snd, readWord (c j) (h.2 j) (x (σ.symm j)) = 0) := by
  constructor
  · intro eq
    have d := congrArg Prod.fst eq
    have m := (copy_reports_zero σ (post a (E.image Prod.fst)) (post c (E.image Prod.snd))
      h x).mp (congrArg Prod.snd eq)
    refine ⟨fun e he => ?_,fun i hi => ?_,fun j hj => ?_⟩
    · have zero : diffs E x (x ∘ σ.symm) e = 0 := congrFun d e
      simpa only [diffs,if_pos he,Function.comp_apply,sub_eq_zero] using zero
    · simpa only [post,if_neg hi] using m.1 i
    · simpa only [post,if_neg hj] using m.2 j
  · rintro ⟨d,f,g⟩
    apply Prod.ext
    · funext e
      change diffs E x (x ∘ σ.symm) e = 0
      by_cases he : e ∈ E
      · simp only [diffs,if_pos he,Function.comp_apply,d e he,sub_self]
      · exact if_neg he
    · apply (copy_reports_zero σ (post a (E.image Prod.fst)) (post c (E.image Prod.snd))
        h x).mpr
      constructor
      · intro i
        by_cases hi : i ∈ E.image Prod.fst
        · simp [post,hi,readWord]
        · simpa only [post,if_neg hi] using f i hi
      · intro j
        by_cases hj : j ∈ E.image Prod.snd
        · simp [post,hj,readWord]
        · simpa only [post,if_neg hj] using g j hj

theorem copy_refines {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) (E : Edges n)
    (full : ∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true)
    (x : Rows b n) (zero : copyReports σ a c h x = 0) : copyAfter σ a c h E x = 0 := by
  obtain ⟨f,g⟩ := (copy_reports_zero σ a c h x).mp zero
  refine (copy_after_zero σ a c h E x).mpr ⟨?_,fun i _ => f i,fun j _ => g j⟩
  intro e he
  have left := f e.1
  have right := g e.2
  simp [readWord,(full e he).1] at left
  simp [readWord,(full e he).2] at right
  exact left.trans right.symm

variable {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n) (h : Tables b n)

theorem copy_reports_add (x y : Rows b n) :
    copyReports σ a c h (x+y) = copyReports σ a c h x + copyReports σ a c h y := by
  apply Prod.ext
  · exact funext fun i => map_add (readWord (a i) (h.1 i)) (x i) (y i)
  · exact funext fun j => map_add (readWord (c j) (h.2 j)) (x (σ.symm j)) (y (σ.symm j))

theorem copy_after_add (E : Edges n) (x y : Rows b n) :
    copyAfter σ a c h E (x+y) = copyAfter σ a c h E x + copyAfter σ a c h E y := by
  apply Prod.ext
  · funext e
    change diffs E (x+y) ((x+y) ∘ σ.symm) e =
      diffs E x (x ∘ σ.symm) e + diffs E y (y ∘ σ.symm) e
    by_cases he : e ∈ E
    · simp only [diffs,if_pos he,Function.comp_apply,Pi.add_apply]
      abel
    · simp [diffs,he]
  · exact copy_reports_add σ _ _ h x y

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ReportSide -/
section
/-! # Entropy of a report and its residual state -/

namespace Noncomputability.Sampling
open ReferencePurity Control Finset

/-- A report determines the residual state even if several samples give
that report. Labels outside the range have zero weight. -/
theorem report_side {X Y B : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    [Fintype B] [DecidableEq B] (q : X → ℝ) (pos : ∀ x, 0 ≤ q x)
    (f : X → Y) (R : X → QIT.State B)
    (constant : ∀ x y, f x = f y → R x = R y) (ρ : QIT.State (Y × B))
    (blocks : ∀ i j, block ρ.matrix i j =
      if i = j then ∑ x, if f x = i then q x • (R x).matrix else 0 else 0) :
    ρ.vonNeumann = bits (law q f) + ∑ x, q x * (R x).vonNeumann := by
  have desc (i : Y) : ∃ σ : QIT.State B, ∀ x, f x = i → R x = σ := by
    by_cases h : ∃ y, f y = i
    · obtain ⟨y,rfl⟩ := h
      exact ⟨R y, fun x => constant x y⟩
    · exact ⟨ρ.marginalB, fun x hx => (h ⟨x,hx⟩).elim⟩
  choose σ hσ using desc
  have pos' (i) : 0 ≤ law q f i :=
    sum_nonneg fun x _ => ite_nonneg (pos x) le_rfl
  have diag (i) : block ρ.matrix i i = law q f i • (σ i).matrix := by
    rw [blocks, if_pos rfl, law, sum_smul]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : f x = i
    · rw [if_pos hx, if_pos hx, hσ i x hx]
    · simp [hx]
  have swap : (ρ.reindex (Equiv.prodComm Y B)).matrix =
      Matrix.blockDiagonal fun i => (law q f i : ℂ) • (σ i).matrix := by
    ext ⟨u,i⟩ ⟨v,j⟩ : 1
    by_cases h : i = j
    · subst j
      have eq := congrFun (congrFun (diag i) u) v
      simpa [QIT.State.reindex_matrix,block,Matrix.blockDiagonal_apply,
        Matrix.smul_apply,Complex.real_smul] using eq
    · have off : block ρ.matrix i j = 0 := (blocks i j).trans (if_neg h)
      simpa [QIT.State.reindex_matrix,block,Matrix.blockDiagonal_apply,h] using
        congrFun (congrFun off u) v
  rw [← QIT.State.vonNeumann_reindex ρ (Equiv.prodComm Y B),
    QIT.State.vonNeumann_eq_shannon_add_average_of_blockDiagonal _ (law q f) σ pos' swap]
  refine congrArg (fun r => bits (law q f) + r) ?_
  simp only [law, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [hσ (f x) x rfl]

end Noncomputability.Sampling
end

/- Noncomputability.BellBefore -/
section
/-! # The original reports and the residual state at one public outcome -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- After deleting any two masks, erasing checked pairs and replacing
ordinary comparisons by differences, the record is still a function of
the original reports. Only the original full widths at arrows matter. -/
theorem records_refine {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) (E : Edges n) (C I J : Masks n)
    (full : ∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true)
    (x y : Rows b n) (eq : copyReports σ a c h x = copyReports σ a c h y) :
    copyAfter σ (post (post a I) C) (post (post c J) C) h E x =
      copyAfter σ (post (post a I) C) (post (post c J) C) h E y := by
  let f := AddMonoidHom.mk' (copyReports σ a c h) (copy_reports_add σ a c h)
  let g := AddMonoidHom.mk' (copyAfter σ (post (post a I) C) (post (post c J) C) h E)
    (copy_after_add σ _ _ h E)
  have zero : f (x-y) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact eq
  have old := (copy_reports_zero σ a c h (x-y)).mp zero
  have arrows := ((copy_after_zero σ a c h E (x-y)).mp
    (copy_refines σ a c h E full (x-y) zero)).1
  have keep (z : Widths n) (M : Masks n) (i) (l : Hash b) (u : Word b)
      (hz : readWord (z i) l u = 0) : readWord (post (post z M) C i) l u = 0 := by
    by_cases hc : i ∈ C
    · simp [post,hc,readWord]
    by_cases hm : i ∈ M
    · simp [post,hc,hm,readWord]
    simpa only [post,if_neg hc,if_neg hm] using hz
  change g x = g y
  rw [← sub_eq_zero,← map_sub]
  exact (copy_after_zero σ _ _ h E (x-y)).mpr
    ⟨arrows,fun i _ => keep a I i _ _ (old.1 i), fun j _ => keep c J j _ _ (old.2 j)⟩

/-- The average residual entropy cancels between the two records.
The original record may distinguish more symbols than the surviving one. -/
theorem BellBranch.initial {m k b n : ℕ} {Y Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {f : Rows b n → Y} {s : Finset (Slot m k)} {t : ℝ}
    (d : BellBranch f s t) (g : Rows b n → Z)
    (refine : ∀ x y, g x = g y → f x = f y) :
    letI := d.fa
    letI := d.fb
    letI := d.fc
    letI := d.db
    ∀ (ρ : QIT.State (Z × d.B)) (r : ℝ),
      (∀ i j, ReferencePurity.block ρ.matrix i j = if i = j then
        ∑ x, if g x = i then (Fintype.card (Rows b n) : ℝ)⁻¹ • (d.R x).matrix else 0 else 0) →
      ρ.vonNeumann + QIT.log2 (Fintype.card d.C) = r + QIT.log2 (Fintype.card d.A) →
      d.rest + copyBits g = r := by
  letI := d.fa
  letI := d.fb
  letI := d.fc
  letI := d.db
  intro ρ r blocks entropy
  have eq := report_side (fun _ : Rows b n => (Fintype.card (Rows b n) : ℝ)⁻¹)
    (fun _ => by positivity) g d.R (fun x y h => d.constant x y (refine x y h)) ρ blocks
  unfold rest copyBits
  linarith only [eq,entropy]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.ProductEntropy -/
section
/-! # Entropy and averaging on tuple-indexed product outputs

The conditional states may depend on all the individual flag values.
The entropy calculation only uses the stated product of matrix entries.
-/
noncomputable section
namespace Noncomputability.Smoothing
open Nonadditivity Entropy Channels Finset
open scoped ComplexOrder

variable {O : Type} [Fintype O] [DecidableEq O] {n : ℕ}

/-- Construct the product directly in tuple coordinates, including the
one-dimensional state for the empty tuple. -/
theorem product_state (ρ : Fin n → DensityMatrix O) :
    ∃ σ : DensityMatrix (Fin n → O),
      (∀ x y, σ.matrix x y = ∏ j, (ρ j).matrix (x j) (y j)) ∧
      σ.vonNeumann = ∑ j, (ρ j).vonNeumann := by
  induction n with
  | zero =>
    let σ : DensityMatrix (Fin 0 → O) :=
      ⟨1, Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
    refine ⟨σ, fun x y => ?_, ?_⟩
    · simp [σ, Matrix.one_apply, Subsingleton.elim x y]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact le_antisymm (by simpa using σ.vonNeumann_le_log_dim) σ.vonNeumann_nonneg
  | succ n ih =>
    obtain ⟨τ, hτ, he⟩ := ih (fun j => ρ j.succ)
    let e : O × (Fin n → O) ≃ (Fin (n+1) → O) :=
      Fin.consEquiv (fun _ : Fin (n+1) => O)
    refine ⟨((ρ 0).tensor τ).reindex e, fun x y => ?_, ?_⟩
    · change (ρ 0).matrix (x 0) (y 0) *
        τ.matrix (fun j => x j.succ) (fun j => y j.succ) = _
      rw [hτ, Fin.prod_univ_succ]
    · rw [DensityMatrix.reindex_entropy, DensityMatrix.tensor_entropy, he, Fin.sum_univ_succ]

/-- Entropy additivity in nats for the actual output of a block. -/
theorem block_entropy (ρ : Fin n → DensityMatrix O) (σ : DensityMatrix (Fin n → O))
    (h : ∀ x y, σ.matrix x y = ∏ j, (ρ j).matrix (x j) (y j)) :
    σ.vonNeumann = ∑ j, (ρ j).vonNeumann := by
  obtain ⟨τ, hτ, he⟩ := product_state ρ
  have eq : σ = τ := densityMatrix_ext _ _ (Matrix.ext fun x y => (h x y).trans (hτ x y).symm)
  exact eq.symm ▸ he

/-- A sum of local observables under a product of normalized laws. -/
theorem mean_sum_product {J F : Type} [Fintype J] [DecidableEq J] [Fintype F]
    (p : J → F → ℝ) (one : ∀ j, ∑ f, p j f = 1) (x : J → F → ℝ) :
    (∑ g : J → F, (∏ j, p j (g j)) * (∑ j, x j (g j))) =
      ∑ j, ∑ f, p j f * x j f := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let w (j : J) (f : F) := p j f * (if i = j then x j f else 1)
  have mass (j) : ∑ f, w j f = if i = j then ∑ f, p j f * x j f else 1 := by
    by_cases hij : i = j <;> simp [w, hij, one]
  have term (g : J → F) : ∏ j, w j (g j) = (∏ j, p j (g j)) * x i (g i) := by
    unfold w
    rw [prod_mul_distrib]
    simp
  simp_rw [← term]
  rw [← Fintype.prod_sum w]
  simp [mass]

theorem mean_sum {F : Type} [Fintype F] (p : F → ℝ) (one : ∑ f, p f = 1)
    (x : F → ℝ) (n : ℕ) :
    (∑ g : Fin n → F, (∏ j, p (g j)) * (∑ j, x (g j))) = n * ∑ f, p f * x f := by
  simpa using mean_sum_product (fun _ : Fin n => p) (fun _ => one) (fun _ => x)

end Noncomputability.Smoothing
end
end

/- Noncomputability.ResidualProduct -/
section
/-! # Products of reports with residual quantum states

For each fixed public branch, a port can have its own reporter and residual
state. The input words are independent and uniform. Multiple words can
produce the same report.
-/

namespace Noncomputability.Sampling
open Sharing Survival ReferencePurity Purity Nonadditivity Finset

private theorem uniform_weight (b n : ℕ) :
    (∏ _ : Fin n, (Fintype.card (Word b) : ℝ)⁻¹) = (Fintype.card (Rows b n) : ℝ)⁻¹ := by
  simp only [Rows, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]

variable {b n : ℕ} {B : Type} [Fintype B] [DecidableEq B]

/-- The expected residual entropy in bits is the sum of the port averages. -/
theorem mean_residual_bits (R : Fin n → Word b → QIT.State B)
    (T : Rows b n → QIT.State (Fin n → B))
    (prod : ∀ x i j, (T x).matrix i j = ∏ t, (R t (x t)).matrix (i t) (j t)) :
    (∑ x, (Fintype.card (Rows b n) : ℝ)⁻¹ * (T x).vonNeumann) =
      ∑ t, ∑ y, (Fintype.card (Word b) : ℝ)⁻¹ * (R t y).vonNeumann := by
  have transfer {A : Type} [Fintype A] [DecidableEq A] (ρ : QIT.State A) :
      ρ.vonNeumann * Real.log 2 = (density ρ).vonNeumann :=
    FlagEntropy.toState_entropy (density ρ)
  have bits (x) : (T x).vonNeumann = ∑ t, (R t (x t)).vonNeumann := by
    apply mul_right_cancel₀ (Real.log_pos one_lt_two).ne'
    rw [sum_mul]
    simp only [transfer]
    exact Smoothing.block_entropy (fun t => density (R t (x t))) (density (T x)) (prod x)
  let q (_ : Fin n) (_ : Word b) := (Fintype.card (Word b) : ℝ)⁻¹
  have one : ∀ t, ∑ y, q t y = 1 := by
    intro t
    rw [show q t = fun _ => (Fintype.card (Word b) : ℝ)⁻¹ from rfl,
      sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  refine Eq.trans ?_ (Smoothing.mean_sum_product q one (fun t y => (R t y).vonNeumann))
  exact sum_congr rfl fun x _ => congrArg₂ (· * ·) (uniform_weight b n).symm (bits x)

/-- The product of the local report blocks has one block for each report
array. Its diagonal block sums over the whole fibre of the array reporter. -/
theorem report_product {Y : Type} [Fintype Y] [DecidableEq Y] (f : Fin n → Word b → Y)
    (R : Fin n → Word b → QIT.State B) (T : Rows b n → QIT.State (Fin n → B))
    (prod : ∀ x i j, (T x).matrix i j = ∏ t, (R t (x t)).matrix (i t) (j t))
    (ρ : Fin n → QIT.State (Y × B))
    (localBlocks : ∀ t i j, block (ρ t).matrix i j =
      if i = j then ∑ x, if f t x = i then (Fintype.card (Word b) : ℝ)⁻¹ • (R t x).matrix
        else 0 else 0)
    (σ : QIT.State ((Fin n → Y) × (Fin n → B)))
    (tensor : ∀ (i j : Fin n → Y) (u v : Fin n → B),
      σ.matrix (i,u) (j,v) = ∏ t, (ρ t).matrix (i t,u t) (j t,v t))
    (i j : Fin n → Y) :
    block σ.matrix i j = if i = j then
      ∑ x : Rows b n, if (fun t => f t (x t)) = i then
        (Fintype.card (Rows b n) : ℝ)⁻¹ • (T x).matrix else 0 else 0 := by
  ext u v : 1
  change σ.matrix (i,u) (j,v) = _
  rw [tensor]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, Matrix.sum_apply]
    let g (t : Fin n) (x : Word b) :=
      if f t x = i t then (Fintype.card (Word b) : ℝ)⁻¹ • (R t x).matrix (u t) (v t)
      else 0
    have each (t : Fin n) : (ρ t).matrix (i t,u t) (i t,v t) = ∑ x, g t x := by
      change block (ρ t).matrix (i t) (i t) (u t) (v t) = _
      rw [localBlocks, if_pos rfl, Matrix.sum_apply]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : f t x = i t <;> simp [g, h]
    simp_rw [each]
    rw [Fintype.prod_sum g]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : (fun t => f t (x t)) = i
    · have all (t) : f t (x t) = i t := congrFun hx t
      simp only [g, if_pos (all _), if_pos hx, Matrix.smul_apply, Complex.real_smul,
        prod_mul_distrib, prod]
      rw [← Complex.ofReal_prod, uniform_weight]
    · obtain ⟨t,ht⟩ := not_forall.mp (fun h => hx (funext h))
      rw [if_neg hx, prod_eq_zero (mem_univ t) (show g t (x t) = 0 from if_neg ht)]
      rfl
  · obtain ⟨t,ht⟩ := not_forall.mp (fun h => hij (funext h))
    rw [if_neg hij]
    refine prod_eq_zero (mem_univ t) ?_
    change block (ρ t).matrix (i t) (j t) (u t) (v t) = 0
    rw [localBlocks, if_neg ht]
    rfl

end Noncomputability.Sampling
end

/- Noncomputability.LocalMeasurement -/
section
/-! # Local readouts and restriction to subtuples

A single channel records all the symbols. Discarding any set of them gives
the output of the channel recording the remaining symbols directly, even
in the presence of a quantum reference.
-/

namespace Noncomputability.Switching
open ReferencePurity Cyclic Finset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A deterministic label of a computational-basis measurement leaves the
sum of the corresponding diagonal blocks on the untouched register. -/
theorem local_measurement {W : Type} [Fintype W] [DecidableEq W] (f : I → W) :
    ∃ Φ : QIT.Channel I W, ∀ (B : Type) [Fintype B] [DecidableEq B]
      (ρ : QIT.State (I × B)) (x y : W),
      block ((Φ.prod (QIT.Channel.idChannel B)).applyState ρ).matrix x y =
        if x = y then ∑ i, if f i = x then block ρ.matrix i i else 0 else 0 := by
  let Φ := QIT.Channel.prepare (fun i => QIT.Classical.basisState (f i))
  refine ⟨Φ, ?_⟩
  intro B _ _ ρ x y
  ext u v : 1
  change QIT.MatrixMap.kron Φ.map (QIT.Channel.idChannel B).map ρ.matrix (x,u) (y,v) = _
  unfold Φ
  rw [QIT.MatrixMap.kron_idChannel_apply_slice]
  erw [QIT.Channel.prepare_map _ (Matrix.of fun i j => ρ.matrix (i,u) (j,v)), Matrix.sum_apply]
  by_cases h : x = y
  · subst y
    rw [if_pos rfl, Matrix.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : f i = x <;>
      simp [Matrix.smul_apply, Matrix.single, block, hi]
  · rw [if_neg h, Matrix.zero_apply]
    refine sum_eq_zero fun i _ => ?_
    have ne : ¬(f i = x ∧ f i = y) := fun a => h (a.1.symm.trans a.2)
    simp [Matrix.smul_apply, Matrix.single, ne]

variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ}

/-- Measuring all symbols and retaining only the selected tuple has the
same joint output with the reference as measuring that tuple alone. -/
theorem readout_measurement (r : I → Fin n → D) :
    ∃ Φ : QIT.Channel I (Fin n → D), ∀ S : Finset (Fin n),
      ∃ Ψ : QIT.Channel I (Words D S), ∀ (B : Type) [Fintype B] [DecidableEq B]
        (ρ : QIT.State (I × B)),
        readoutState ((Φ.prod (QIT.Channel.idChannel B)).applyState ρ) S =
          (Ψ.prod (QIT.Channel.idChannel B)).applyState ρ ∧
        ∀ x y, block ((Ψ.prod (QIT.Channel.idChannel B)).applyState ρ).matrix x y =
          if x = y then ∑ i, if (cut D S (r i)).1 = x then block ρ.matrix i i else 0 else 0 := by
  obtain ⟨Φ, hΦ⟩ := local_measurement r
  refine ⟨Φ, fun S => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := local_measurement (fun i => (cut D S (r i)).1)
  refine ⟨Ψ, ?_⟩
  intro B _ _ ρ
  refine ⟨?_, hΨ B ρ⟩
  let σ := (Φ.prod (QIT.Channel.idChannel B)).applyState ρ
  have restrict (x y : Words D S) :
      block (readoutState σ S).matrix x y =
        ∑ z : Words D Sᶜ, block σ.matrix ((cut D S).symm (x,z)) ((cut D S).symm (y,z)) := by
    ext a b : 1
    rw [Matrix.sum_apply]
    rfl
  have blocks (x y : Words D S) :
      block (readoutState σ S).matrix x y =
        block ((Ψ.prod (QIT.Channel.idChannel B)).applyState ρ).matrix x y := by
    rw [restrict, hΨ]
    simp only [σ, hΦ, Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_true]
    by_cases h : x = y
    · subst y
      simp only [if_true, ← Equiv.apply_eq_iff_eq_symm_apply, Prod.ext_iff]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : (cut D S (r i)).1 = x <;> simp [hi]
    · simp [h]
  apply QIT.State.ext
  ext ⟨x,u⟩ ⟨y,v⟩ : 1
  exact congrArg (fun X => X u v) (blocks x y)

end Noncomputability.Switching
end

/- Noncomputability.CoarsenOutcome -/
section
/-! # Coarsening a classical outcome with an untouched quantum register -/

namespace Noncomputability.Sampling
open ReferencePurity Finset

/-- The channel uses only the relabeling h. All samples in the same
output fiber contribute their original unnormalized reference states. -/
theorem coarsen_outcome {Y Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (h : Y → Z) :
    ∃ Φ : QIT.Channel Y Z, ∀ (X B : Type) [Fintype X] [Fintype B] [DecidableEq B]
      (q : X → ℝ) (f : X → Y) (R : X → QIT.State B) (ρ : QIT.State (Y × B)),
      (∀ i j, block ρ.matrix i j =
        if i = j then ∑ x, if f x = i then q x • (R x).matrix else 0 else 0) →
      ∀ i j, block ((Φ.prod (QIT.Channel.idChannel B)).applyState ρ).matrix i j =
        if i = j then ∑ x, if h (f x) = i then q x • (R x).matrix else 0 else 0 := by
  obtain ⟨Φ,action⟩ := Switching.local_measurement h
  refine ⟨Φ,?_⟩
  intro X B _ _ _ q f R ρ blocks i j
  rw [action]
  by_cases eq : i = j
  · rw [if_pos eq,if_pos eq]
    have fiber (y : Y) :
        (if h y = i then block ρ.matrix y y else 0) =
        ∑ x, if f x = y then (if h y = i then q x • (R x).matrix else 0) else 0 := by
      rw [blocks,if_pos rfl]
      by_cases hit : h y = i <;> simp [hit]
    simp_rw [fiber]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by simp
  · rw [if_neg eq,if_neg eq]

end Noncomputability.Sampling
end

/- Noncomputability.ResidualReadout -/
section
/-! # Residual states and the classical processing of Bell records -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- A residual state can depend on a word only if the final record
still contains the whole word. -/
theorem residual_constant {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) (E : Edges n) {B : Type} [Fintype B] [DecidableEq B]
    (R : Fin n → Word b → QIT.State B) (T : Rows b n → QIT.State (Fin n → B))
    (prod : ∀ x i j, (T x).matrix i j = ∏ t, (R t (x t)).matrix (i t) (j t))
    (visible : ∀ i, (a i = some true ∧ i ∉ E.image Prod.fst) ∨ ∀ y, R i y = R i 0)
    (x y : Rows b n) (eq : copyAfter σ a c h E x = copyAfter σ a c h E y) :
    T x = T y := by
  let F := AddMonoidHom.mk' (copyAfter σ a c h E) (copy_after_add σ a c h E)
  have zero : F (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact eq
  have kept := ((copy_after_zero σ a c h E (x-y)).mp zero).2.1
  apply QIT.State.ext
  ext i j : 1
  rw [prod, prod]
  refine prod_congr rfl fun t _ => ?_
  rcases visible t with ⟨full,free⟩ | const
  · have val := kept t free
    have same : x t = y t := by simpa [readWord,full,sub_eq_zero] using val
    rw [same]
  · rw [const (x t), const (y t)]

/-- Initial reports can be indexed by pairs, even when the second
ports occur in a different order. -/
theorem local_reports_refine {b n : ℕ} (σ : Equiv.Perm (Fin n)) (a c : Widths n)
    (h : Tables b n) (E : Edges n) (C I J : Masks n)
    (full : ∀ e ∈ E, a e.1 = some true ∧ c e.2 = some true) :
    Function.FactorsThrough
      (copyAfter σ (post (post a I) C) (post (post c J) C) h E)
      (fun x : Rows b n => fun i =>
        (readWord (a i) (h.1 i) (x i), readWord (c (σ i)) (h.2 (σ i)) (x i))) := by
  intro x y eq
  apply records_refine σ a c h E C I J full x y
  apply Prod.ext
  · funext i
    exact congrArg Prod.fst (congrFun eq i)
  · funext j
    have right := congrArg Prod.snd (congrFun eq (σ.symm j))
    simp only [Equiv.apply_symm_apply] at right
    exact right

/-- A single channel on the initial classical records works uniformly
for all choices of the residual states. -/
theorem residual_channel {b n : ℕ} {Y Z : Type} [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] (f : Fin n → Word b → Y) (g : Rows b n → Z)
    (refines : Function.FactorsThrough g (fun x : Rows b n => fun i => f i (x i))) :
    ∃ Φ : QIT.Channel (Fin n → Y) Z, ∀ (B : Type) [Fintype B] [DecidableEq B]
      (R : Fin n → Word b → QIT.State B) (T : Rows b n → QIT.State (Fin n → B)),
      (∀ x i j, (T x).matrix i j = ∏ t, (R t (x t)).matrix (i t) (j t)) →
      ∀ (ρ : Fin n → QIT.State (Y × B)),
        (∀ t i j, ReferencePurity.block (ρ t).matrix i j =
          if i = j then ∑ x, if f t x = i then
            (Fintype.card (Word b) : ℝ)⁻¹ • (R t x).matrix else 0 else 0) →
        ∀ (τ : QIT.State ((Fin n → Y) × (Fin n → B))),
          (∀ (i j : Fin n → Y) (u v : Fin n → B),
            τ.matrix (i,u) (j,v) = ∏ t, (ρ t).matrix (i t,u t) (j t,v t)) →
          ∀ i j, ReferencePurity.block
              ((Φ.prod (QIT.Channel.idChannel (Fin n → B))).applyState τ).matrix i j =
            if i = j then ∑ x, if g x = i then
              (Fintype.card (Rows b n) : ℝ)⁻¹ • (T x).matrix else 0 else 0 := by
  let F := fun x : Rows b n => fun i => f i (x i)
  let h := Function.extend F g (fun _ => g 0)
  have eq (x) : h (F x) = g x := refines.extend_apply _ x
  obtain ⟨Φ, action⟩ := coarsen_outcome h
  refine ⟨Φ, ?_⟩
  intro B _ _ R T prod ρ blocks τ tensor i j
  have out := action (Rows b n) (Fin n → B) (fun _ => (Fintype.card (Rows b n) : ℝ)⁻¹)
    F T τ (report_product f R T prod ρ blocks τ tensor) i j
  simp_rw [eq] at out
  exact out

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BellVisibility -/
section
/-! # Words retained outside the comparison sources -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace BellPlan
variable {m k Δ b : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)

/-- A full word that was never nominated is neither checked nor consumed by
an arrow. No support restriction on the public flag is necessary. -/
theorem retained_visible (w : Flags r.n) (i : Fin r.n)
    (passive : w.1 i = .inl (some true)) :
    post (width ∘ w.1) (checks r.S w) i = some true ∧ i ∉ (r.T.arrows w).image Prod.fst := by
  have free : i ∉ checks r.S w := by
    intro hi
    have mark := (mem_filter.mp hi).2.1
    rw [passive] at mark
    contradiction
  refine ⟨?_, ?_⟩
  · simp [post, free, passive, Noncomputability.Sampling.Nomination.width]
  · intro hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    have mark := ((r.ordinary.rule w e).mp he).2.1
    rw [passive] at mark
    contradiction

/-- Deletions may remove a raw activation or a switched symbol. Both
endpoints of every executed comparison must still have full width. -/
theorem readout_refines (w : Flags r.n) (h : Tables b r.n)
    (a c : Widths r.n) (I J : Masks r.n)
    (first : width ∘ w.1 = post a I) (second : width ∘ w.2 = post c J) :
    Function.FactorsThrough (r.record w h)
      (fun x : Rows b r.n => fun i =>
        (readWord (a i) (h.1 i) (x i), readWord (c (r.π i)) (h.2 (r.π i)) (x i))) := by
  have lift (a : Widths r.n) (I : Masks r.n) (i : Fin r.n)
      (full : post a I i = some true) : a i = some true := by
    by_cases hi : i ∈ I <;> simp [post, hi] at full
    exact full
  unfold record
  rw [first, second]
  apply local_reports_refine
  intro e he
  obtain ⟨_, left, right⟩ := (r.ordinary.rule w e).mp he
  constructor
  · apply lift a I
    rw [← first, Function.comp_apply, left]
    rfl
  · apply lift c J
    rw [← second, Function.comp_apply, right]
    rfl

theorem residual_visible (w : Flags r.n) (h : Tables b r.n)
    {B : Type} [Fintype B] [DecidableEq B] (T : Fin r.n → Word b → QIT.State B)
    (D : Rows b r.n → QIT.State (Fin r.n → B))
    (prod : ∀ x i j, (D x).matrix i j = ∏ l, (T l (x l)).matrix (i l) (j l))
    (passive : ∀ i, w.1 i = .inl (some true) ∨ ∀ y, T i y = T i 0) :
    Function.FactorsThrough D (r.record w h) := by
  intro x y eq
  refine residual_constant r.π (post (width ∘ w.1) (checks r.S w))
    (post (width ∘ w.2) (checks r.S w)) h (r.T.arrows w) T D prod ?_ x y eq
  intro i
  exact (passive i).imp_left (r.retained_visible w i)

end BellPlan

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BellDecisions -/
section
/-! # The two deletion plans and the visibility of a retained payload -/

namespace Noncomputability.Sampling.Pivot.BellDraw
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ}

theorem offer_width (d : Option Bool) (ok : Bool) (u : Option (Fin n)) :
    width (offer d ok u) = d := by
  cases d with
  | none => cases ok <;> rfl
  | some a => cases a <;> cases ok <;> cases u <;> rfl

section Widths
variable (ω : BellDraw b n) (M N I J : Masks n) (u v : Fin n → Option (Fin n))

theorem first_width :
    width ∘ (flags ω M N I J u v).1 = post (firstWidth ω) (dropFirst ω M I) := by
  funext i
  exact offer_width _ _ _

theorem second_width :
    width ∘ (flags ω M N I J u v).2 = post (secondWidth ω) (dropSecond ω N J) := by
  funext i
  exact offer_width _ _ _

/-- Raw reports and retained payloads cannot occur at the same port.
The assertion also holds for outcomes of probability zero. -/
theorem retained_passive (i : Fin n) (hi : .inr () ∈ mask ω i) :
    (flags ω M N I J u v).1 i = .inl (some true) := by
  have no : i ∉ raw ω := by
    intro hr
    have h : report ω i = some true := (mem_filter.mp hr).2
    rw [eligible ω i (by rw [h]; simp)] at hi
    exact (notMem_empty _) hi
  have keep : i ∉ dropFirst ω M I := fun h =>
    no (mem_inter.mp (mem_sdiff.mp h).1).2
  simp [flags, post, firstWidth, initialFirst, hi, keep, no, offer]

theorem first_plan :
    markPlan (firstMarks ω M) = (draws (firstWidth ω) ω.1.2.2.2, M ∩ raw ω) := by
  refine Prod.ext rfl ?_
  ext i
  simp only [markPlan, isMarked, firstMarks, mem_filter, mem_univ, true_and,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have hit : report ω i = some true := (mem_filter.mp (mem_inter.mp h).2).2
  simp [firstWidth, initialFirst, hit]

theorem second_plan (h : Fin n → Hash b) :
    markPlan (secondMarks ω N h) = (draws (secondWidth ω) h, N ∩ switches ω) := by
  refine Prod.ext rfl ?_
  ext i
  simp only [markPlan, isMarked, secondMarks, mem_filter, mem_univ, true_and,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨And.right, fun e => ⟨?_, e⟩⟩
  simp [secondWidth, initialSecond, (mem_inter.mp e).2]

private theorem survive_draws (a : Widths n) (h : Fin n → Hash b) (A I : Masks n) :
    surviving (draws a h, A) I = draws (post a (A \ I)) h := by
  funext i
  by_cases d : i ∈ A ∧ i ∉ I <;> simp [surviving, post, draws, d]

theorem first_surviving :
    surviving (markPlan (firstMarks ω M)) I =
      draws (width ∘ (flags ω M N I J u v).1) ω.1.2.2.2 := by
  rw [first_plan, first_width]
  exact survive_draws _ _ _ _

theorem second_surviving (h : Fin n → Hash b) :
    surviving (markPlan (secondMarks ω N h)) J =
      draws (width ∘ (flags ω M N I J u v).2) h := by
  rw [second_plan, second_width]
  exact survive_draws _ _ _ _

end Widths

section Visibility
variable {m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (α : BellDraw b r.n) (M N I J : Masks r.n) (u v : Fin r.n → Option (Fin r.n))
    (h : Tables b r.n)

theorem readout_refines :
    Function.FactorsThrough (r.record (flags α M N I J u v) h)
      (fun x : Rows b r.n => fun i =>
        (readWord (firstWidth α i) (h.1 i) (x i),
         readWord (secondWidth α (r.π i)) (h.2 (r.π i)) (x i))) :=
  r.readout_refines _ h _ _ _ _ (first_width α M N I J u v) (second_width α M N I J u v)

theorem residual_visible {B : Type} [Fintype B] [DecidableEq B]
    (T : Fin r.n → Word b → QIT.State B) (D : Rows b r.n → QIT.State (Fin r.n → B))
    (prod : ∀ x i j, (D x).matrix i j = ∏ l, (T l (x l)).matrix (i l) (j l))
    (free : ∀ i, .inr () ∉ mask α i → ∀ y, T i y = T i 0) :
    Function.FactorsThrough D (r.record (flags α M N I J u v) h) := by
  apply r.residual_visible _ h T D prod
  intro i
  by_cases hi : .inr () ∈ mask α i
  · exact .inl (retained_passive α M N I J u v i hi)
  · exact .inr (free i hi)

end Visibility
end Noncomputability.Sampling.Pivot.BellDraw
end

/- Noncomputability.PortDecision -/
section
/-! # From conditional proposals to the public port distribution -/

namespace Noncomputability.Sampling.Pivot.BellDraw
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {n : ℕ}

private theorem proposal_mass (e : ℝ) (π : Fin n → ℝ) :
    ∑ z, proposal e π z = 1 := by
  rw [Fintype.sum_option]
  simp only [proposal, ← sum_div]
  ring

theorem decision_law (a t d : ℝ) (π : Fin n → ℝ)
    (pos : 0 < eligibleRate a t d) (budget : ∑ j, π j ≤ eligibleRate a t d)
    (nn : ∀ j, 0 ≤ π j) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    (∀ z, 0 ≤ decisionMass a t d π z) ∧ ∑ z, decisionMass a t d π z = 1 := by
  constructor
  · rintro ⟨m, k, j⟩
    have hm : 0 ≤ (if m then t else 1-t) := by split <;> linarith [ht.1, ht.2]
    have hk : 0 ≤ (if k then 1-d else d) := by split <;> linarith [hd.1, hd.2]
    apply mul_nonneg (mul_nonneg hm hk)
    cases j with
    | none => exact sub_nonneg.mpr ((div_le_one pos).mpr budget)
    | some j => exact div_nonneg (nn j) pos.le
  · simp only [Fintype.sum_prod_type, decisionMass, ← mul_sum, proposal_mass,
      Fintype.sum_bool, Bool.false_eq_true, if_false, if_true]
    ring

theorem decision_mean (θ a u t d : ℝ) (π : Fin n → ℝ)
    (pos : 0 < eligibleRate a t d) (f : Noncomputability.Sampling.Nomination.Port n → ℝ) :
    (∑ v, modeMass θ a u v * ∑ z, decisionMass a t d π z * f (decision v z)) =
      ∑ x, portMass θ (eligibleRate a t d) u π x * f x := by
  let e := eligibleRate a t d
  let H := ∑ j, π j * f (.inr j)
  have raw : (∑ z : Option (Fin n), proposal e π z * f (offer (some true) true z)) =
      (1 - (∑ j, π j) / e) * f (.inl (some true)) + H / e := by
    rw [Fintype.sum_option]
    congr 1
    unfold H
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ => div_mul_eq_mul_div (π j) e (f (.inr j))
  have stable (v : Noncomputability.Sampling.Nomination.Port n) :
      (∑ z : Option (Fin n), proposal e π z * f v) = f v := by
    rw [← sum_mul, proposal_mass, one_mul]
  have he : e ≠ 0 := pos.ne'
  let G (v : Mode) := ∑ z, decisionMass a t d π z * f (decision v z)
  have fixed (v : Mode) (w : Noncomputability.Sampling.Nomination.Port n) (h : ∀ z : Decision n, decision v z = w) :
      G v = f w := by
    simp only [G, h, Fintype.sum_prod_type, decisionMass, mul_assoc, ← mul_sum,
      show eligibleRate a t d = e from rfl, stable, Fintype.sum_bool, Bool.false_eq_true,
      if_true, if_false]
    ring
  have full : G (.inl (some true)) = t*d*f (.inl none) +
      (1-t*d) * ((1 - (∑ j, π j) / e) * f (.inl (some true)) + H / e) := by
    simp only [G, Fintype.sum_prod_type, Fintype.sum_bool, decisionMass, decision,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      if_true, if_false, mul_assoc, ← mul_sum, show eligibleRate a t d = e from rfl, stable, raw]
    ring
  change (∑ v, modeMass θ a u v * G v) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_option, Fintype.sum_bool, Fintype.sum_unique,
    modeMass, portMass, full, fixed (.inr ()) (.inl (some true)) (fun _ => rfl),
    fixed (.inl none) (.inl none) (fun _ => rfl),
    fixed (.inl (some false)) (.inl (some false)) (fun _ => rfl)]
  have paid : a * G (.inl (some true)) = a * t*d*f (.inl none) +
      (e - ∑ j, π j) * f (.inl (some true)) + H := by
    rw [full, mul_add, ← mul_assoc a (1-t*d)]
    change _ + e * _ = _
    rw [mul_add e, ← mul_assoc e, mul_sub, mul_one, mul_div_cancel₀ _ he, mul_div_cancel₀ _ he]
    ring
  rw [← full, paid]
  dsimp only [H, e, eligibleRate]
  ring

theorem decision_flags {b : ℕ} (ω : BellDraw b n) (x y : Fin n → Decision n) :
    finalFlags ω x y =
      (fun i => decision (modeX ω i) (x i), fun j => decision (modeY ω j) (y j)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · by_cases h : Sum.inr () ∈ mask ω i
    · exact retained_passive ω (marked x) (marked y) (kept x) (kept y)
        (proposed x) (proposed y) i h |>.trans (by simp [modeX, h, decision])
    · rcases hx : x i with ⟨m,k,j⟩
      cases hr : report ω i with
      | none => simp [finalFlags, flags, post, firstWidth, initialFirst, h, raw, whole, dropFirst,
          modeX, hr, offer, decision]
      | some r =>
        cases r <;> cases m <;> cases k <;>
          simp [finalFlags, flags, post, firstWidth, initialFirst, h, raw, whole, dropFirst,
            modeX, hr, offer, decision, marked, kept, proposed, hx]
  · rcases hy : y i with ⟨m,k,j⟩
    by_cases h : i ∈ switches ω <;> cases m <;> cases k <;>
      simp [finalFlags, flags, post, secondWidth, initialSecond, h, dropSecond,
        modeY, offer, decision, marked, kept, proposed, hy]

theorem port_total (θ e u : ℝ) (π : Fin n → ℝ) :
    ∑ z, portMass θ e u π z = 1 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, portMass]
  ring

theorem port_width (θ e u : ℝ) (π : Fin n → ℝ) :
    (∑ z, portMass θ e u π z * fraction (width z)) = θ + e + u/2 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool, portMass, Noncomputability.Sampling.Nomination.width,
    Sum.elim_inl, Sum.elim_inr, id_eq, fraction, mul_one, mul_zero]
  ring

end Noncomputability.Sampling.Pivot.BellDraw
end


