-- Prove2me | Definitions.hex_cf.hex_6c.Def_SQChunk040
-- name    : SQChunk040
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:37:19.70655+00:00
-- url     : https://prove2.me/theorems/cf6cb09a-82e5-5bd1-9d64-8ec6fb7aaf2b
-- title:
--   SquareExp chunk 040
-- statement:
--   SquareExp chunk 040, the next block in the tensor-spectrum multiplicative theory, following the established staged handoff under handoffs/squareexp. Formalization note: staged handoff, sandbox lake build OK wall 20.2s; the chunk imports its declared predecessors incl. Def_SQChunk039 (L9).
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_40.lean (gate run122).

import Definitions.hex_7a.hex_b2.Def_SQChunk003
import Definitions.hex_05.hex_a4.Def_SQChunk009
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_89.hex_6b.Def_SQChunk016
import Definitions.hex_49.hex_48.Def_SQChunk020
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Definitions.hex_42.hex_73.Def_SQChunk035
import Definitions.hex_27.hex_68.Def_SQChunk037
import Definitions.hex_03.hex_0e.Def_SQChunk039
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.ViaEmbedding

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Routing.GeometryEfficient -/
/-!
# Near-linear controllers on packed addresses

An input permutation and each output permutation are extended by
the identity outside the label set. Circuits may depend on the
height and the fixed address format. Their cost exponent is uniform.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open scoped Classical
open Equiv

variable {F J : Type} [Field F] {X : J → Type} {h : J → ℕ} {e : ∀ j, X j ↪ B (h j)}

abbrev Family (X : J → Type) := ∀ j, Equiv.Perm (X j) → Equiv.Perm (X j)

abbrev pack {T : Type} {h : ℕ} (i : T ↪ B h) (g : Equiv.Perm T) : (Perm h).obj :=
  ⇑(Equiv.Perm.viaEmbeddingHom i g)

def Efficient (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j)) (g : Family X) : Prop :=
  ∃ c : ℕ, ∀ j, ∃ f, Cheap F (h j) (h j) (Perm (h j)) (Perm (h j)) f c ∧
    ∀ p, f (pack (e j) p) = pack (e j) (g j p)

private theorem perm_width (h : ℕ) : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  simp [Perm]

theorem efficient_fixed (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j))
    (g : ∀ j, Equiv.Perm (X j)) : Efficient F e (fun j _ => g j) :=
  ⟨2, fun j => ⟨_, Cheap.const F (perm_width _) (perm_width _) (pack (e j) (g j)), fun _ => rfl⟩⟩

theorem efficient_target (F : Type) [Field F] (e : ∀ j, X j ↪ B (h j)) :
    Efficient F e (fun _ p => p) :=
  ⟨2, fun _ => ⟨_, Cheap.id F (perm_width _), fun _ => rfl⟩⟩

variable {g g' : Family X}

theorem Efficient.mul (hg : Efficient F e g) (hg' : Efficient F e g') : Efficient F e (g * g') := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨d, hd⟩ := hg'
  refine ⟨max (max c d + 1) 8 + 1, fun j => ?_⟩
  obtain ⟨u, hu, he⟩ := hc j
  obtain ⟨v, hv, hf⟩ := hd j
  refine ⟨_, (hu.pair hv).comp (Cheap.lookup F (h j) (h j) (.addr (h j)) le_rfl (by simp)), ?_⟩
  intro p
  simp only [Function.comp_apply, he, hf, Pi.mul_apply, pack, map_mul]
  rfl

private def clean {T : Type} {n : ℕ} (i : T ↪ B n) (x : (Perm n).obj) (a : B n) :=
  if a ∈ Set.range i then x a else a

private theorem cheap_clean {T : Type} {n : ℕ} (i : T ↪ B n) :
    Cheap F n n (Perm n) (Perm n) (clean i) 2 := by
  have he (x : (Perm n).pins → Bool) (a : B n) (b : slots (word n)) :
      ((Perm n).code ∘ clean i ∘ (Perm n).code.symm) x (a, b) =
        if a ∈ Set.range i then x (a, b) else (Format.addr n).code a b := by
    change (Format.addr n).code (clean i ((Perm n).code.symm x) a) b = _
    unfold clean
    split
    · exact congrFun ((Perm n).code.apply_symm_apply x) (a, b)
    · rfl
  have hc : Install.Depends ((Perm n).code ∘ clean i ∘ (Perm n).code.symm) 1 := by
    rintro ⟨a, b⟩
    refine ⟨{(a, b)}, by simp, fun x y h => ?_⟩
    rw [he, he, h (a, b) (Finset.mem_singleton_self _)]
  refine ⟨_, hc.bnet F, ?_⟩
  change (Perm n).width + (Perm n).width + ((Perm n).width + 34 * (Perm n).width) ≤ _
  simp only [Perm, Format.width_vec, Format.width_addr]
  calc
    _ = 2 ^ n * (37 * n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

theorem efficient_of_on
    {c : ℕ} (hh : ∀ j, ∃ f, Cheap F (h j) (h j) (Perm (h j)) (Perm (h j)) f c ∧
      ∀ p a, f (pack (e j) p) (e j a) = e j (g j p a)) : Efficient F e g := by
  refine ⟨max c 2 + 1, fun j => ?_⟩
  obtain ⟨f, hf, he⟩ := hh j
  refine ⟨_, hf.comp (cheap_clean (e j)), fun p => ?_⟩
  funext a
  change clean (e j) _ a = (g j p).viaEmbedding (e j) a
  unfold clean
  split
  · rename_i ha
    obtain ⟨b, rfl⟩ := ha
    rw [Equiv.Perm.viaEmbedding_apply]
    exact he _ _
  · exact (Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ ‹_›).symm

variable [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

/-- A single output circuit for all valid inputs induces three
permutation families, each with a uniform polynomial overhead. -/
theorem Efficient.factor {C A D : J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (D j)]
    (s : ∀ j, X j ≃ C j × (A j × D j)) {c : ℕ} (H : Factors F c) (hg : Efficient F e g)
    (hf : ∀ j p x, (s j (g j p x)).1 = (s j x).1) :
    ∃ u v w : Family X, Efficient F e u ∧ Efficient F e v ∧ Efficient F e w ∧ g = u * v * w ∧
      (∀ j p x, (s j (u j p x)).1 = (s j x).1 ∧ (s j (u j p x)).2.1 = (s j x).2.1) ∧
      (∀ j p x, (s j (v j p x)).1 = (s j x).1 ∧ (s j (v j p x)).2.2 = (s j x).2.2) ∧
      (∀ j p x, (s j (w j p x)).1 = (s j x).1 ∧ (s j (w j p x)).2.1 = (s j x).2.1) := by
  have (j : J) : Finite (C j) := Finite.of_surjective (fun x => (s j x).1) (by
    intro a
    exact ⟨(s j).symm (a, (s j (Classical.arbitrary _)).2), by simp⟩)
  let (j : J) : Fintype (C j) := Fintype.ofFinite _
  choose f hc he using fun j => H (h j) _ _ _ _ (s j) (e j)
  obtain ⟨d, hd⟩ := hg
  choose f' hc' he' using hd
  have hy (j) (p : Equiv.Perm (X j)) (x : X j) :
      f' j (pack (e j) p) (e j x) = e j (g j p x) := by
    rw [he']
    exact Equiv.Perm.viaEmbedding_apply _ _ _
  choose u v w heq hu hv hw hu' hv' hw' using
    fun j p => he j (g j p) (hf j p) _ (hy j p)
  have hb (j) := (hc' j).comp (hc j)
  refine ⟨u, v, w, ?_, ?_, ?_, funext (fun j => funext (heq j)), hu, hv, hw⟩
  · exact efficient_of_on (fun j => ⟨_, (hb j).fst, hu' j⟩)
  · exact efficient_of_on (fun j => ⟨_, (hb j).snd.fst, hv' j⟩)
  · exact efficient_of_on (fun j => ⟨_, (hb j).snd.snd, hw' j⟩)

end OAI.LinearAlgebra.MatrixExponent.Coloring

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Routing.GeometryControl -/
/-!
# The permutation group for finite detection

A world chooses one input permutation at each height. Evaluation at
these inputs is a group homomorphism. The choice of a controller
depends on the height but is independent of the input.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

open scoped Classical
variable {F J : Type} [Field F] {X : J → Type} {h : J → ℕ} {e : ∀ j, X j ↪ B (h j)}

theorem Efficient.inv {g : Family X} (hg : Efficient F e g) : Efficient F e g⁻¹ := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨max c 100 + 1, fun j => ?_⟩
  obtain ⟨f, hf, he⟩ := hc j
  obtain ⟨v, hv, hi⟩ := cheap_inverse F (h j)
  refine ⟨_, hf.comp hv, fun p => ?_⟩
  simp only [Function.comp_apply, he, pack, Pi.inv_apply, map_inv]
  exact hi _

variable (F e)

def controllers : Subgroup (Family X) where
  carrier := {g | Efficient F e g}
  one_mem' := efficient_fixed F e 1
  mul_mem' := Efficient.mul
  inv_mem' := Efficient.inv

def target : controllers F e := ⟨fun _ p => p, efficient_target F e⟩

def read (t : ∀ j, Equiv.Perm (X j)) : controllers F e →* (∀ j, Equiv.Perm (X j)) where
  toFun g j := g.val j (t j)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- At a fixed height and a given input the group acts directly on the
labels. The distinguished target acts by that input permutation. -/
def run (j : J) (p : Equiv.Perm (X j)) : controllers F e →* Equiv.Perm (X j) where
  toFun g := g.val j p
  map_one' := rfl
  map_mul' _ _ := rfl

variable [∀ j, Fintype (X j)] [∀ j, Nonempty (X j)]

def system {c : ℕ} (H : Factors F c) : Routing.PermSystem X (controllers F e) where
  World := ∀ j, Equiv.Perm (X j)
  read := read F e
  fixed g := ⟨fun j _ => g j, efficient_fixed F e g⟩
  read_fixed _ _ := rfl
  factor s g hg := by
    have hf (j : J) (p : Equiv.Perm (X j)) (x : X j) :
        (s j (g.val j p x)).1 = (s j x).1 := by
      let t := Function.update (fun j => (1 : Equiv.Perm (X j))) j p
      have he := hg t j x
      change (s j (g.val j (t j) x)).1 = _ at he
      simpa [t] using he
    obtain ⟨u, v, w, hu, hv, hw, he, hu', hv', hw'⟩ := Efficient.factor s H g.property hf
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩, Subtype.ext he,
      fun t j => hu' j (t j), fun t j => hv' j (t j), fun t j => hw' j (t j)⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

/-!
# Efficient hops and local price tests for tagged routing

A member of the fixed hop menu computes its permutation from the
input permutation by a controller of near-linear size. Its groups
are fixed before the input is given.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Spectral Coloring
open scoped Pointwise BigOperators Classical

structure Routes (F : Type) [Field F] (m : ℕ) where
  labels : ℕ → Type
  [finiteLabels : ∀ h, Fintype (labels h)]
  [inhabitedLabels : ∀ h, Nonempty (labels h)]
  size : ∀ h, 2 ^ h ≤ Fintype.card (labels h) ∧ Fintype.card (labels h) < 2 ^ (h + 1)
  embed : ∀ h, labels h ↪ Coloring.B (h + 1)
  base : ∀ h, Coloring.B h ↪ labels h
  initial : ∀ h i, (embed h (base h i)).val = i.val
  Plane : Type
  moves : Plane → Subgroup (controllers F embed)
  params : Parameters F moves (Coloring.target F embed)⁻¹
  overhead : ℕ
  groups : ∀ g ∈ params.core, ∀ h : ℕ, ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B)
    (f : labels h ≃ A × B), Fintype.card B ≤ 2 ^ (h / m + overhead) ∧
      ∀ σ i, (f (g.val h σ i)).1 = (f i).1

attribute [instance] Routes.finiteLabels Routes.inhabitedLabels

variable {F : Type} [Field F] {m : ℕ}

abbrev Routes.onLabels (T : Routes F m) (h : ℕ) (σ : Equiv.Perm (T.labels h)) :
    MulAction (controllers F T.embed) (Coloring.B (h + 1)) :=
  MulAction.compHom _ ((Equiv.Perm.viaEmbeddingHom (T.embed h)).comp (Coloring.run F T.embed h σ))

abbrev Routes.action (T : Routes F m) (h : ℕ) (σ : Equiv.Perm (Coloring.B h)) :
    MulAction (controllers F T.embed) (Coloring.B (h + 1)) :=
  T.onLabels h (σ.viaEmbedding (T.base h))

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-!
# Computing the finite menu of routes

Pad a listed permutation by fixed points. For a fixed number of
controllers, parallel evaluation has near-linear size in the input.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Coloring
open scoped Classical

private def extendWord : (h : ℕ) → Val (word h) → Val (word (h + 1))
  | 0, _ => (false, ())
  | h + 1, x => (x.1, extendWord h x.2)

private theorem extend_value (h : ℕ) (x : Val (word h)) :
    Lookup.value (h + 1) (extendWord h x) = Lookup.value h x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change _ + 2 * Lookup.value (h + 1) (extendWord h x.2) = _
    rw [ih]
    rfl

private theorem extend_bits (h : ℕ) (j : slots (word (h + 1))) :
    (∃ i : slots (word h), ∀ x, bits (word (h + 1)) (extendWord h x) j = bits (word h) x i) ∨
      ∀ x, bits (word (h + 1)) (extendWord h x) j = false := by
  induction h with
  | zero =>
    right
    cases j with
    | inl => exact fun _ => rfl
    | inr a => exact a.elim
  | succ h ih =>
    cases j with
    | inl a => exact .inl ⟨.inl a, fun _ => rfl⟩
    | inr j =>
      rcases ih j with ⟨i, hi⟩ | hi
      · exact .inl ⟨.inr i, fun x => hi x.2⟩
      · exact .inr (fun x => hi x.2)

private theorem lower_code (h : ℕ) (k : B h) :
    (Format.addr (h + 1)).code (lowerHalf h k) =
      bits (word (h + 1)) (extendWord h ((Control.index h).symm k)) := by
  apply (Control.decode (h + 1)).injective
  rw [show (Format.addr (h + 1)).code = (Control.decode (h + 1)).symm from rfl,
    Equiv.apply_symm_apply, Control.decode, Equiv.trans_apply, Equiv.symm_apply_apply]
  apply Fin.ext
  change k.val = Lookup.value _ (extendWord _ _)
  rw [extend_value]
  exact (Lookup.value_bits k.isLt).symm

private theorem cheap_inflate (F : Type) [Field F] (h : ℕ) :
    Cheap F (h + 1) (h + 1) (Perm h) (Perm (h + 1)) (inflate h) 2 := by
  let f := (Perm (h + 1)).code ∘ inflate h ∘ (Perm h).code.symm
  have hc : Install.Depends f 1 := by
    rintro ⟨a, b⟩
    have he (x) : f x (a, b) = (Format.addr (h + 1)).code (inflate h ((Perm h).code.symm x) a) b := rfl
    by_cases ha : a.val < 2 ^ h
    · let k : B h := ⟨a.val, ha⟩
      have he' (x) : f x (a, b) =
          bits (word (h + 1)) (extendWord h ((Control.index h).symm (((Perm h).code.symm x) k))) b := by
        rw [he, inflate, dif_pos ha, lower_code]
      rcases extend_bits h b with ⟨i, hi⟩ | hi
      · have hh (x) : f x (a, b) = x (k, i) := by
          rw [he', hi]
          exact congrFun ((Perm h).code.apply_symm_apply x) (k, i)
        refine ⟨{(k, i)}, by simp, fun x y hxy => ?_⟩
        rw [hh, hh, hxy _ (Finset.mem_singleton_self _)]
      · exact ⟨∅, by simp, fun _ _ _ => by rw [he', he', hi, hi]⟩
    · exact ⟨∅, by simp, fun _ _ _ => by rw [he, he, inflate, inflate, dif_neg ha, dif_neg ha]⟩
  refine ⟨_, hc.bnet F, ?_⟩
  change (Perm h).width + (Perm (h + 1)).width + ((Perm h).width + 34 * (Perm (h + 1)).width) ≤ _
  simp only [Perm, Format.width_vec, Format.width_addr]
  rw [Format.width_addr (h + 1)]
  have hh : 2 ^ h * h ≤ 2 ^ (h + 1) * (h + 1) := by gcongr <;> omega
  calc
    _ ≤ 37 * (2 ^ (h + 1) * (h + 1)) := by nlinarith only [hh]
    _ = 2 ^ (h + 1) * (37 * (h + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nlinarith)

variable {F : Type} [Field F] {m : ℕ} (T : Routes F m)

theorem Routes.embed_base (h : ℕ) (i : B h) : T.embed h (T.base h i) = lowerHalf h i :=
  Fin.ext (T.initial _ _)

theorem Routes.pack_eq (h : ℕ) (π : Equiv.Perm (B h)) :
    pack (T.embed h) (π.viaEmbedding (T.base h)) = inflate h π := by
  funext a
  change (π.viaEmbedding (T.base h)).viaEmbedding (T.embed h) a = inflate h π a
  unfold inflate
  split
  · rename_i ha
    let i : B h := ⟨a, ha⟩
    have eq : a = T.embed h (T.base h i) := (Fin.ext (T.initial h i)).symm
    change _ = lowerHalf h (π i)
    rw [eq, Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply, T.embed_base]
  · rename_i ha
    by_cases he : a ∈ Set.range (T.embed h)
    · obtain ⟨b, rfl⟩ := he
      have hb : b ∉ Set.range (T.base h) := by
        rintro ⟨i, rfl⟩
        exact ha ((T.initial h i).trans_lt i.isLt)
      rw [Equiv.Perm.viaEmbedding_apply, Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hb]
    · exact Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ he

theorem Routes.target_action (h : ℕ) (π : Equiv.Perm (B h)) (i : B (h + 1)) :
    (T.action h π).smul (Coloring.target F T.embed) i = inflate h π i :=
  congrFun (T.pack_eq h π) i

theorem Routes.controllers_net (t : ℕ) (f : B t → controllers F T.embed) :
    ∃ c : ℕ, ∀ h : ℕ, 2 ^ t ≤ h + 1 →
      ∃ v, Cheap F (h + 1) (h + 1) (Perm h) (.vec t (Perm (h + 1))) v c ∧
        ∀ π : Equiv.Perm (B h), ∀ i j, v π i j = (T.action h π).smul (f i) j := by
  have he (i : B t) : Efficient F T.embed (f i).val := (f i).property
  choose c hc using he
  let C := Finset.univ.sup c
  refine ⟨max 2 (C + 2) + 1, fun h ht => ?_⟩
  choose u hu hu' using fun i => hc i h
  have hall (i : B t) : Cheap F (h + 1) (h + 1) (Perm (h + 1)) (Perm (h + 1)) (u i) C :=
    (hu i).mono (Finset.le_sup (Finset.mem_univ i))
  refine ⟨_, (cheap_inflate F h).comp (Cheap.share u hall ht), ?_⟩
  intro π i j
  change u i (inflate h π) j = _
  rw [← T.pack_eq, hu']
  rfl

end OAI.LinearAlgebra.MatrixExponent.Routing
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.Computability -/
section
/-!
# Straight-line word programs with indexed loads

Data are single bits, bounded unsigned words, pairs, and dyadic
arrays. Pairs and arrays are immutable and can be shared by address.
A program is independent of its input. Tabulation writes a fresh
array in increasing index order, with the program for each index
included in the instruction count. A literal, including a static
index, occupies one word. Boolean gates have four-bit truth tables.

The rules give the denotation and charge of a program simultaneously.
The width bounds apply to arithmetic operands and literals. To address
storage one may take the maximum of this width and the binary length
of the input and the allocated words. There is no unit-cost primitive
for evaluating large tables, searching, or sorting.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
open Coloring

inductive RAM (w : ℕ) : {A D : Type} → (A → D) → ℕ → Prop
  | id {A} : RAM w (_root_.id : A → A) 1
  | fst {A D} : RAM w (Prod.fst : A × D → A) 1
  | snd {A D} : RAM w (Prod.snd : A × D → D) 1
  | comp {A D E} {f : A → D} {g : D → E} {m n} :
      RAM w f m → RAM w g n → RAM w (g ∘ f) (m + n)
  | pair {A D E} {f : A → D} {g : A → E} {m n} :
      RAM w f m → RAM w g n → RAM w (fun x => (f x, g x)) (m + n + 1)
  | select {A} : RAM w (fun x : Bool × A × A => if x.1 then x.2.1 else x.2.2) 1
  | tab {A D} {h m : ℕ} (hh : h ≤ w) (f : B h → A → D) (hf : ∀ i, RAM w (f i) m) :
      RAM w (fun x i => f i x) (2 ^ h * (m + 1))
  | «at» {A} {h : ℕ} (hh : h ≤ w) (i : B h) : RAM w (fun x : B h → A => x i) 1
  | read {A} {h : ℕ} (hh : h ≤ w) : RAM w (fun x : (B h → A) × B h => x.1 x.2) 1
  | bit {A} (b : Bool) : RAM w (fun _ : A => b) 1
  | lit {A} {h : ℕ} (hh : h ≤ w) (i : B h) : RAM w (fun _ : A => i) 1
  | gate (f : Bool × Bool → Bool) : RAM w f 1
  | lt {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h × B h => decide (x.1 < x.2)) 1
  | eq {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h × B h => decide (x.1 = x.2)) 1
  | add {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h × B h => x.1 + x.2) 1
  | resize {h k : ℕ} (hh : h ≤ w) (hk : k ≤ w) : RAM w (fun x : B h => Fin.ofNat (2 ^ k) x.val) 1
  | odd {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h => decide (x.val % 2 = 1)) 1
  | halve {h : ℕ} (hh : h ≤ w) : RAM w (fun x : B h =>
      (⟨x.val / 2, (Nat.div_le_self ..).trans_lt x.isLt⟩ : B h)) 1
  | mono {A D} {f : A → D} {m n} : RAM w f m → m ≤ n → RAM w f n

namespace RAM
variable {w h k m n : ℕ} {A D E : Type}

theorem widen {f : A → D} (h : RAM w f n) {v : ℕ} (hw : w ≤ v) : RAM v f n := by
  induction h with
  | id => exact .id
  | fst => exact .fst
  | snd => exact .snd
  | comp _ _ h j => exact h.comp j
  | pair _ _ h j => exact h.pair j
  | select => exact .select
  | tab hh f _ ih => exact .tab (hh.trans hw) f ih
  | «at» h i => exact .at (h.trans hw) i
  | read h => exact .read (h.trans hw)
  | bit b => exact .bit b
  | lit h i => exact .lit (h.trans hw) i
  | gate g => exact .gate g
  | lt h => exact .lt (h.trans hw)
  | eq h => exact .eq (h.trans hw)
  | add h => exact .add (h.trans hw)
  | resize h k => exact .resize (h.trans hw) (k.trans hw)
  | odd h => exact .odd (h.trans hw)
  | halve h => exact .halve (h.trans hw)
  | mono _ hn ih => exact ih.mono hn

theorem keep {f : A → D} (h : RAM w f n) : RAM w (fun x => (x, f x)) (1 + n + 1) := RAM.id.pair h

theorem gather (hh : h ≤ w) (hk : k ≤ w) :
    RAM w (fun x : (B h → A) × (B k → B h) => x.1 ∘ x.2) (2 ^ k * 6) :=
  .tab hk _ (fun i => (RAM.fst.pair (RAM.snd.comp (.at hk i))).comp (.read hh))

end RAM

def Computable (h : ℕ) (f : (B h → B h) → (B h → B h)) (c : ℕ) :=
  RAM (3 * h + 10) f (2 ^ h * (100 + h) ^ c)

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

section
/-! # Bounds for near-linear word programs -/

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm

theorem budget_mono (h w : ℕ) {c d : ℕ} (hc : c ≤ d) :
    2 ^ h * (100 + w) ^ c ≤ 2 ^ h * (100 + w) ^ d :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hc)

theorem budget_step (h w c : ℕ) :
    100 * (2 ^ h * (100 + w) ^ c) ≤ 2 ^ h * (100 + w) ^ (c + 1) := by
  rw [pow_succ, ← mul_assoc (2 ^ h), mul_comm 100]
  exact Nat.mul_le_mul_left _ (by omega)

theorem budget_base (h w c : ℕ) : 2 ^ h ≤ 2 ^ h * (100 + w) ^ c := by
  simpa using budget_mono h w (Nat.zero_le c)

theorem budget_width (h c : ℕ) :
    2 ^ h * (100 + (3 * h + 10)) ^ c ≤ 2 ^ h * (100 + h) ^ (2 * c) := by
  rw [pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by ring_nf; omega) _)

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

section
/-! # Extracting deterministic code and a bound on its advice and working memory -/

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
open Coloring

namespace Code
variable {w h : ℕ} {A D : Type}

theorem tabulate_eq (hh : h ≤ w) (f : B h → Code w A D) : tabulate hh f = tab hh f := by
  unfold tabulate
  apply congrArg (tab hh)
  funext i
  exact Vector.getElem_ofFn i.isLt

/-- The time allowance covers both the program words and the scratch
allocation, including the extra words of all tabulations. -/
theorem advice_scratch (c : Code w A D) : c.advice + c.scratch ≤ c.time := by
  change charge 8 1 c + charge 8 1 c ≤ charge 16 4 c
  rw [← two_mul]
  induction c <;> try {simp only [charge]; omega}
  case tab hh f ih =>
    simp only [charge, mul_add, Finset.mul_sum]
    apply Nat.add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    have := ih i
    omega

end Code

variable {A D : Type} {w m : ℕ} {f : A → D}

private theorem code_size (hf : RAM w f m) :
    ∃ c : Code w A D, c.eval = f ∧
      ∀ a ≤ 16, ∀ b ≤ 4, Code.charge a b c + 16 ≤ 32 * m := by
  have leaf : ∀ a ≤ 16, ∀ _b : ℕ, _b ≤ 4 → a + 16 ≤ 32 * 1 := by omega
  induction hf with
  | id => exact ⟨.id, rfl, leaf⟩
  | fst => exact ⟨.fst, rfl, leaf⟩
  | snd => exact ⟨.snd, rfl, leaf⟩
  | comp _ _ ih ih' =>
    obtain ⟨x, rfl, hx⟩ := ih
    obtain ⟨y, rfl, hy⟩ := ih'
    refine ⟨.comp x y, rfl, fun a ha b hb => ?_⟩
    change a + Code.charge a b x + Code.charge a b y + 16 ≤ _
    have := hx a ha b hb
    have := hy a ha b hb
    omega
  | pair _ _ ih ih' =>
    obtain ⟨x, rfl, hx⟩ := ih
    obtain ⟨y, rfl, hy⟩ := ih'
    refine ⟨.pair x y, rfl, fun a ha b hb => ?_⟩
    change a + Code.charge a b x + Code.charge a b y + 16 ≤ _
    have := hx a ha b hb
    have := hy a ha b hb
    omega
  | select => exact ⟨.select, rfl, leaf⟩
  | @tab A D h m hh f _ ih =>
    choose c hc he using ih
    refine ⟨Code.tabulate hh c, ?_⟩
    rw [Code.tabulate_eq]
    constructor
    · funext x i
      change (Vector.ofFn (fun j => (c j).eval x))[i.val] = _
      rw [Vector.getElem_ofFn, hc]
    · intro a ha b hb
      have e (i) : b + Code.charge a b (c i) ≤ 32 * m := by
        have := he i a ha b hb
        omega
      change a + (∑ i, (b + Code.charge a b (c i))) + 16 ≤ _
      have es : (∑ i, (b + Code.charge a b (c i))) ≤ 2 ^ h * (32 * m) := calc
        _ ≤ ∑ _i : B h, 32 * m := Finset.sum_le_sum (fun i _ => e i)
        _ = _ := by simp
      nlinarith only [es, ha, Nat.two_pow_pos h]
  | «at» hh i => exact ⟨.at hh i, rfl, leaf⟩
  | read hh => exact ⟨.read hh, rfl, leaf⟩
  | bit b => exact ⟨.bit b, rfl, leaf⟩
  | lit hh i => exact ⟨.lit hh i, rfl, leaf⟩
  | gate g =>
    refine ⟨.gate (g (false, false)) (g (false, true)) (g (true, false)) (g (true, true)), ?_, leaf⟩
    funext x
    rcases x with ⟨_ | _, _ | _⟩ <;> rfl
  | lt hh => exact ⟨.lt hh, rfl, leaf⟩
  | eq hh => exact ⟨.eq hh, rfl, leaf⟩
  | add hh => exact ⟨.add hh, rfl, leaf⟩
  | resize hh hk => exact ⟨.resize hh hk, rfl, leaf⟩
  | odd hh => exact ⟨.odd hh, rfl, leaf⟩
  | halve hh => exact ⟨.halve hh, rfl, leaf⟩
  | mono _ hn ih =>
    obtain ⟨c, hc, he⟩ := ih
    exact ⟨c, hc, fun a ha b hb => (he a ha b hb).trans (Nat.mul_le_mul_left _ hn)⟩

/-- One fixed program handles every input. Its time, static advice and
scratch allocation are linear in the original charge. -/
theorem RAM.code (hf : RAM w f m) :
    ∃ c : Code w A D, c.eval = f ∧ c.time ≤ 32 * m ∧ c.advice ≤ 32 * m := by
  obtain ⟨c, hc, he⟩ := code_size hf
  exact ⟨c, hc, (Nat.le_add_right _ _).trans (he 16 le_rfl 4 le_rfl),
    (Nat.le_add_right _ _).trans (he 8 (by decide) 1 (by decide))⟩

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

section
/-! # Counting active dummy edges by colour

The scan can be unrolled before the input is known. A counter has
h+1 bits, so even a count of all 2^h indices fits without overflow.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.RAM
open Coloring

variable {h w : ℕ}

private abbrev Masks (h : ℕ) := (B h → Bool) × (B h → Bool)

private def countBits (δ : B h → Bool) (b : Bool) (s : Finset (B h)) (x : Masks h) : B (h + 1) :=
  Fin.ofNat _ (s.filter (fun i => δ i = true ∧ x.1 i = true ∧ x.2 i = b)).card

private theorem countBits_val (δ : B h → Bool) (b : Bool) (s : Finset (B h)) (x : Masks h) :
    (countBits δ b s x).val = (s.filter (fun i => δ i = true ∧ x.1 i = true ∧ x.2 i = b)).card := by
  apply Nat.mod_eq_of_lt
  refine (Finset.card_le_univ _).trans_lt ?_
  simp only [Fintype.card_fin, pow_succ]
  have := Nat.two_pow_pos h
  omega

private theorem counters (hh : h + 1 ≤ w) (δ : B h → Bool) (b : Bool) (s : Finset (B h)) :
    RAM w (countBits δ b s) (1 + 16 * s.card) := by
  have hr : h ≤ w := by omega
  induction s using Finset.induction_on with
  | empty =>
    have e : countBits δ b ∅ = fun _ => (0 : B (h + 1)) := by
      funext x
      simp [countBits]
    rw [e, Finset.card_empty]
    exact .lit hh _
  | @insert i s hi ih =>
    have g : RAM w (fun x : Masks h => decide (δ i = true ∧ x.1 i = true ∧ x.2 i = b)) 6 :=
      ((RAM.fst.comp (.at hr i)).pair (RAM.snd.comp (.at hr i))).comp
        (.gate (fun y => decide (δ i = true ∧ y.1 = true ∧ y.2 = b)))
    have inc := (g.pair ((RAM.lit hh 1).pair (RAM.lit hh 0))).comp RAM.select
    have H := (ih.pair inc).comp (.add hh)
    have e : countBits δ b (insert i s) = fun x => countBits δ b s x +
        if decide (δ i = true ∧ x.1 i = true ∧ x.2 i = b) then 1 else 0 := by
      funext x
      by_cases hv : δ i = true ∧ x.1 i = true ∧ x.2 i = b
      · simp only [countBits, Finset.filter_insert, decide_eq_true_eq, if_pos hv]
        rw [Finset.card_insert_of_notMem (fun he => hi (Finset.mem_filter.mp he).1)]
        apply Fin.ext
        exact Nat.add_mod _ _ _
      · simp only [countBits, Finset.filter_insert, decide_eq_true_eq, if_neg hv, add_zero]
    rw [e, Finset.card_insert_of_notMem hi]
    exact H.mono (by omega)

theorem minority (hh : h + 1 ≤ w) (δ : B h → Bool) :
    RAM w (fun x : (B h → Bool) × (B h → Bool) => Coloring.minority δ x.1 x.2)
      (2 ^ h * (100 + w) ^ 10) := by
  have C := ((counters hh δ false Finset.univ).pair (counters hh δ true Finset.univ)).comp (.lt hh)
  have neg : RAM w (fun b : Bool => !b) 4 := (RAM.id.pair RAM.id).comp (.gate (fun x => !x.1))
  have he : (fun x : Masks h => Coloring.minority δ x.1 x.2) =
      fun x => !(decide (countBits δ false Finset.univ x < countBits δ true Finset.univ x)) := by
    funext x
    rw [Bool.eq_iff_iff]
    simp [Coloring.minority, Fin.lt_def, countBits_val]
  rw [he]
  apply (C.comp neg).mono
  simp only [Finset.card_univ, Fintype.card_fin]
  have M := budget_step h w 0
  have N := budget_mono h w (by decide : 1 ≤ 10)
  simp only [pow_zero, mul_one, Nat.zero_add] at M
  have := Nat.two_pow_pos h
  omega

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.RAM
end

section
/-! # Controller operations on tables of addresses -/

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm

open Coloring

abbrev Endo (h : ℕ) := (B h → B h) → (B h → B h)

/-- The cost bounds are independent of the height and the fixed tables.
The inverse need only be correct on permutations. -/
structure Computability (P : ∀ h, Endo h → ℕ → Prop) : Prop where
  ident : ∃ c, ∀ h, P h id c
  const : ∃ c, ∀ h (x : B h → B h), P h (fun _ => x) c
  comp : ∀ c d, ∃ a, ∀ h (f g : Endo h), P h f c → P h g d → P h (g ∘ f) a
  point : ∀ c d, ∃ a, ∀ h (f g : Endo h), P h f c → P h g d →
    P h (fun x => f x ∘ g x) a
  mask : ∃ c, ∀ h (m : B h → Bool), P h (fun x i => if m i then x i else i) c
  charts : ∃ c d, ∀ h, ∃ inv : Endo h, P h inv c ∧
    (∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) ∧ ∀ p : Coloring.Chart h,
      P h (fun x => (p.run inv x).1) d ∧
      P h (fun x => (p.run inv x).2.1) d ∧
      P h (fun x => (p.run inv x).2.2) d

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm
end

/-!
# Compiling local observations

The list of group elements and the table on their coincidences are
fixed before the height or the permutation is given.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Root
open Coloring

private theorem Local.table {G : Type} [Group G] {q : ℕ} {f : Root G → B q} (hf : Local f) :
    ∃ (t : ℕ) (g : B t → G) (b : (B t → B t → Bool) → B q),
      ∀ r, b (fun i j => r.see (g i) (g j)) = f r := by
  classical
  obtain ⟨E, hE⟩ := hf
  let e := encode ↥E
  let g := Function.extend e (fun i : ↥E => i.val) (fun _ => 1)
  have hg (x : G) (hx : x ∈ E) : g (e ⟨x, hx⟩) = x :=
    e.injective.extend_apply _ _ _
  let obs (r : Root G) i j := r.see (g i) (g j)
  have same (r s : Root G) (he : obs r = obs s) : f r = f s := by
    apply hE
    intro i hi j hj
    simpa only [obs, hg] using congrFun (congrFun he (e ⟨i, hi⟩)) (e ⟨j, hj⟩)
  let b z := if h : ∃ r, obs r = z then f h.choose else 0
  refine ⟨_, g, b, fun r => ?_⟩
  have ex : ∃ s, obs s = obs r := ⟨r, rfl⟩
  change b (obs r) = _
  simp only [b, dif_pos ex]
  exact same _ _ ex.choose_spec

theorem Local.compile {F : Type} [Field F] {m q : ℕ} {T : Routes F m}
    {V : Type*} {f : Root (controllers F T.embed) → V} (hf : Local f) (e : V ↪ B q) :
    ∃ c k₀ : ℕ, ∀ h ≥ k₀, ∃ v,
      Cheap F (h + 1) (h + 1) (Perm h) (.vec (h + 1) (.addr q)) v c ∧
      ∀ π : Equiv.Perm (B h), ∀ i, v π i = e (f (@Root.mk _ _ (B (h + 1)) (T.action h π) i)) := by
  obtain ⟨t, g, b, hb⟩ := (hf.map e).table
  obtain ⟨c, hc⟩ := T.controllers_net t g
  obtain ⟨k, hk⟩ := Cheap.equalityTable F t q
  refine ⟨max c 30 + 1, max (2 ^ t) k, fun h hh => ?_⟩
  obtain ⟨v, hv, he⟩ := hc h (by omega)
  have net := hv.comp (hk (h + 1) (h + 1) le_rfl (by omega) b)
  refine ⟨_, net, fun π i => ?_⟩
  let r := @Root.mk _ _ (B (h + 1)) (T.action h π) i
  refine Eq.trans ?_ (hb r)
  apply congrArg b
  funext j l
  rw [Bool.eq_iff_iff]
  simp only [see, decide_eq_true_eq, he]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Routing.Root
end

/-!
# Compiling local functions of marked sites

The permutation determines the addresses. Compare them and gather the
marks there before applying the fixed local table.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Decor
open Coloring

private abbrev pattern (t : ℕ) := B t → B t → Bool

private abbrev frame (t q : ℕ) :=
  Format.pair (.addr (Fintype.card (pattern t))) (.vec t (.addr q))

private def observe {G : Type} [Group G] {t q : ℕ} (g : B t → G) (r : Decor G q) :
    (frame t q).obj :=
  (encode (pattern t) (fun i j => r.toRoot.see (g i) (g j)), fun i => r.mark (r.toRoot.label (g i)))

private theorem Local.table {G : Type} [Group G] {q l : ℕ} {V : Type*} {f : Decor G q → V}
    (hf : Local f) (enc : V ↪ B l) :
    ∃ (t : ℕ) (g : B t → G) (b : (frame t q).obj → B l),
      ∀ r, b (observe g r) = enc (f r) := by
  classical
  obtain ⟨E, hE⟩ := hf
  let e := encode ↥E
  let g := Function.extend e (fun i : ↥E => i.val) (fun _ => 1)
  have hg (x : G) (hx : x ∈ E) : g (e ⟨x, hx⟩) = x :=
    e.injective.extend_apply _ _ _
  have same (r s : Decor G q) (he : observe g r = observe g s) : f r = f s := by
    apply hE
    · intro i hi j hj
      have hp := (encode _).injective (congrArg Prod.fst he)
      simpa only [hg] using congrFun (congrFun hp (e ⟨i, hi⟩)) (e ⟨j, hj⟩)
    · intro i hi
      simpa only [observe, hg] using congrFun (congrArg Prod.snd he) (e ⟨i, hi⟩)
  let b z := if h : ∃ r, observe g r = z then enc (f h.choose) else 0
  refine ⟨_, g, b, fun r => ?_⟩
  have ex : ∃ s, observe g s = observe g r := ⟨r, rfl⟩
  simp only [b, dif_pos ex]
  exact congrArg enc (same _ _ ex.choose_spec)

theorem Local.compile {F : Type} [Field F] {m l q : ℕ} {T : Routes F m}
    {V : Type*} {f : Decor (controllers F T.embed) q → V} (hf : Local f) (e : V ↪ B l) :
    ∃ c k₀ : ℕ, ∀ h ≥ k₀, ∃ v,
      Cheap F (h + 1) (h + 1) (.pair (Perm h) (.vec (h + 1) (.addr q))) (.vec (h + 1) (.addr l)) v c ∧
      ∀ π : Equiv.Perm (B h), ∀ z i,
        v (π, z) i = e (f ⟨@Root.mk _ _ (B (h + 1)) (T.action h π) i, z⟩) := by
  obtain ⟨t, g, b, hb⟩ := hf.table e
  obtain ⟨c, hc⟩ := T.controllers_net t g
  obtain ⟨k, hk⟩ := Cheap.equalityTable F t (Fintype.card (pattern t))
  let Y := frame t q
  let cost := 2 * Y.width + (Format.addr l).width + Install.localCost Y.width * (Format.addr l).width
  refine ⟨c + 50, 2 ^ t + k + q + cost, fun h hh => ?_⟩
  have ht := Nat.two_pow_pos t
  let X := Format.pair (Perm h) (.vec (h + 1) (.addr q))
  have hw : X.width ≤ 2 ^ (h + 1) * (100 + (h + 1)) ^ 2 := by
    simp only [X, Format.width_pair, Format.width_vec, Format.width_addr]
    have hu := Nat.mul_le_mul_left (2 ^ (h + 1)) (show q ≤ h by omega)
    ring_nf at hu ⊢
    omega
  have input := Cheap.id F hw
  obtain ⟨v, hv, he⟩ := hc h (by omega)
  have addr := input.fst.comp hv
  have eqs := addr.comp (hk (h + 1) (h + 1) le_rfl (by omega) (encode (pattern t)))
  have marks := (input.snd.pair addr).comp (Cheap.neighbors F (.addr q) (h + 1) (h + 1) t
    le_rfl (by rw [Format.width_addr]; omega) (by omega))
  have tab : Cheap F 0 (h + 1) Y (.addr l) b 1 :=
    Cheap.fixed F b (show cost ≤ h + 1 by omega)
  have net := (eqs.pair marks).zip.comp (Cheap.map _ (fun _ => tab))
  refine ⟨_, net.mono (by omega), fun π z i => ?_⟩
  let r : Decor (controllers F T.embed) q := ⟨@Root.mk _ _ (B (h + 1)) (T.action h π) i, z⟩
  refine Eq.trans ?_ (hb r)
  apply congrArg b
  apply Prod.ext
  · apply congrArg (encode (pattern t))
    funext j l
    rw [Bool.eq_iff_iff]
    simp only [Root.see, decide_eq_true_eq, Function.comp_apply, id_eq, he]
    rfl
  · funext j
    exact congrArg z (he π j i)

end OAI.LinearAlgebra.MatrixExponent.Routing.Decor
end

section
/-!
# Dispatching to an action chosen at each site

A local decision names a member of a fixed list of actions. To
materialize one address bit the circuit needs only the encoded decision
and the corresponding bit of each candidate address.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Routing.Decor
open Coloring

abbrev Plan (l p k : ℕ) := B l × (B p → Bool × Bool × B k × B p)

def resolve {l p k h : ℕ} (x : Plan l p k) (a : B k → B (h + 1)) :
    B l × (B p → (Transport.Command h p).obj) :=
  (x.1, fun j => let t := x.2 j; (t.1, t.2.1, a t.2.2.1, t.2.2.2))

private abbrev Row (h p l : ℕ) := Format.pair (.addr l) (.vec p (Transport.Command h p))
private abbrev Source (h k s : ℕ) := Format.pair (.vec (h + 1) (.addr s)) (.vec k (Perm (h + 1)))

variable {l p k h s : ℕ}

private theorem resolve_bit (z : (Row h p l).pins) :
    ∃ d : slots (word (h + 1)), ∀ (x : Plan l p k) (a b : B k → B (h + 1)),
      (∀ i, (Format.addr (h + 1)).code (a i) d = (Format.addr (h + 1)).code (b i) d) →
      (Row h p l).code (resolve x a) z = (Row h p l).code (resolve x b) z := by
  rcases z with z | ⟨j, z | z | z | z⟩
  · exact ⟨.inl (), fun _ _ _ _ => rfl⟩
  · exact ⟨.inl (), fun _ _ _ _ => rfl⟩
  · exact ⟨.inl (), fun _ _ _ _ => rfl⟩
  · exact ⟨z, fun x a b he => he ((x.2 j).2.2.1)⟩
  · exact ⟨.inl (), fun _ _ _ _ => rfl⟩

private def select (g : B s → Plan l p k) (x : (Source h k s).obj) :
    (Transport.Controls h p (.addr l)).obj :=
  fun i => resolve (g (x.1 i)) (fun j => x.2 j i)

private theorem select_depends (g : B s → Plan l p k) :
    Install.Depends ((Transport.Controls h p (.addr l)).code ∘ select g ∘
      (Source h k s).code.symm) (s + 2 ^ k) := by
  classical
  rintro ⟨i, z⟩
  obtain ⟨d, hd⟩ := resolve_bit (k := k) z
  let key (u : slots (word s)) : (Source h k s).pins := .inl (i, u)
  let val (u : B k) : (Source h k s).pins := .inr (u, i, d)
  refine ⟨Finset.univ.image key ∪ Finset.univ.image val, ?_, fun x y he => ?_⟩
  · apply (Finset.card_union_le _ _).trans
    have hl := Finset.card_image_le (s := Finset.univ) (f := key)
    have hr := Finset.card_image_le (s := Finset.univ) (f := val)
    simpa only [Finset.card_univ, card_slots, wd_word, Fintype.card_fin] using Nat.add_le_add hl hr
  · let a := (Source h k s).code.symm x
    let b := (Source h k s).code.symm y
    have hl : a.1 i = b.1 i := by
      apply congrArg (Control.decode s)
      funext u
      exact he (key u) (by simp)
    have hr (j : B k) : (Format.addr (h + 1)).code (a.2 j i) d =
        (Format.addr (h + 1)).code (b.2 j i) d := by
      change (Source h k s).code a (val j) = (Source h k s).code b (val j)
      simp only [a, b, Equiv.apply_symm_apply]
      exact he (val j) (by simp)
    change (Row h p l).code (resolve (g (a.1 i)) (fun j => a.2 j i)) z =
      (Row h p l).code (resolve (g (b.1 i)) (fun j => b.2 j i)) z
    rw [hl]
    exact hd _ _ _ hr

private theorem cheap_select (F : Type) [Field F] (g : B s → Plan l p k) :
    ∃ k₀ : ℕ, ∀ h ≥ k₀, Cheap F (h + 1) (h + 1) (Source h k s)
      (Transport.Controls h p (.addr l)) (select g) 5 := by
  let C := Install.localCost (s + 2 ^ k)
  refine ⟨max s (max l (max p (max (2 ^ k) (max (2 ^ p) C)))), fun h hb => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hb
  obtain ⟨hs, hl, hp, hk, hr, hc⟩ := hb
  refine ⟨_, (select_depends (h := h) g).bnet F, ?_⟩
  change (Source h k s).width + (Transport.Controls h p (.addr l)).width +
    ((Source h k s).width + C * (Transport.Controls h p (.addr l)).width) ≤ _
  simp only [Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, Format.width_addr (h + 1)]
  calc
    _ = 2 ^ (h + 1) * (2 * (s + 2 ^ k * (h + 1)) + (C + 1) * (l + 2 ^ p * (2 + (h + 1) + p))) := by ring
    _ ≤ 2 ^ (h + 1) * (2 * (h + h * (h + 1)) + (h + 1) * (h + h * (2 + (h + 1) + h))) := by gcongr
    _ ≤ _ := by gcongr; ring_nf; omega

theorem Local.dispatch {F : Type} [Field F] {m q : ℕ} {T : Routes F m}
    {f : Decor (controllers F T.embed) q → Plan l p k} (hf : Local f)
    (w : B k → controllers F T.embed) :
    ∃ c k₀ : ℕ, ∀ h ≥ k₀, ∃ v,
      Cheap F (h + 1) (h + 1) (.pair (Perm h) (.vec (h + 1) (.addr q))) (Transport.Controls h p (.addr l)) v c ∧
      ∀ π : Equiv.Perm (B h), ∀ z i,
        v (π, z) i = resolve (f ⟨@Root.mk _ _ (B (h + 1)) (T.action h π) i, z⟩)
          (fun j => (T.action h π).smul (w j) i) := by
  let e := encode (Plan l p k)
  let g := Function.invFun e
  obtain ⟨c, h₀, hl⟩ := hf.compile e
  obtain ⟨c', hr⟩ := T.controllers_net k w
  obtain ⟨h₁, hs⟩ := cheap_select F g
  refine ⟨c + c' + 10, max h₀ (max h₁ (2 ^ k)), fun h hh => ?_⟩
  obtain ⟨u, hu, eu⟩ := hl h (by omega)
  obtain ⟨v, hv, ev⟩ := hr h (by omega)
  let X := Format.pair (Perm h) (.vec (h + 1) (.addr q))
  have hx : X.width ≤ 2 ^ (h + 1) * (100 + (h + 1)) ^ c := by
    obtain ⟨_, _, hw⟩ := hu
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hw)
  have addresses := (Cheap.id F hx).fst.comp hv
  have net := (hu.pair addresses).comp (hs h (by omega))
  refine ⟨_, net.mono (by omega), fun π z i => ?_⟩
  change resolve (g (u (π, z) i)) (fun j => v π j i) = _
  rw [eu, show ∀ x, g (e x) = x from Function.leftInverse_invFun e.injective]
  exact congrArg _ (funext fun j => ev π j i)

end OAI.LinearAlgebra.MatrixExponent.Routing.Decor
end

/-!
# A fixed decision table for a local action program

The input to this table contains only equality bits and selector marks.
Its shape is independent of the height. Compile by exhaustive tests
against its finitely many possible inputs, charging for every test.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.RAM
open Coloring
open scoped Classical

variable {w t p q l : ℕ} {A D : Type}

private def Tested (w : ℕ) (A : Type) [DecidableEq A] : Prop :=
  ∀ a : A, ∃ c, RAM w (fun x : A => decide (x = a)) c

private theorem tested_bool : Tested w Bool := by
  intro a
  exact ⟨_, (RAM.id.pair RAM.id).comp (.gate (fun x => decide (x.1 = a)))⟩

private theorem tested_word (hq : q ≤ w) : Tested w (B q) := by
  intro a
  exact ⟨_, (RAM.id.pair (.lit hq a)).comp (.eq hq)⟩

private theorem Tested.prod [DecidableEq A] [DecidableEq D] (ha : Tested w A) (hd : Tested w D) :
    Tested w (A × D) := by
  rintro ⟨a, d⟩
  obtain ⟨c, hf⟩ := ha a
  obtain ⟨d', hg⟩ := hd d
  have H := ((RAM.fst.comp hf).pair (RAM.snd.comp hg)).comp (.gate (fun x => x.1 && x.2))
  refine ⟨1 + c + (1 + d') + 1 + 1, ?_⟩
  convert H using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [Prod.ext_iff]

private theorem Tested.arr [DecidableEq A] (ha : Tested w A) (ht : t ≤ w) :
    Tested w (B t → A) := by
  intro a
  have scan (s : Finset (B t)) :
      ∃ c, RAM w (fun x : B t → A => decide (∀ i ∈ s, x i = a i)) c := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_⟩
      simpa using (RAM.bit (w := w) (A := B t → A) true)
    | insert i s hi ih =>
      obtain ⟨c, hf⟩ := ha (a i)
      obtain ⟨d, hg⟩ := ih
      have H := (((RAM.at ht i).comp hf).pair hg).comp (.gate (fun x => x.1 && x.2))
      refine ⟨1 + c + d + 1 + 1, ?_⟩
      convert H using 1
      funext x
      rw [Bool.eq_iff_iff]
      simp
  obtain ⟨c, hc⟩ := scan Finset.univ
  refine ⟨c, ?_⟩
  convert hc using 1
  funext x
  rw [Bool.eq_iff_iff]
  simp [funext_iff]

private theorem fixed_lookup [Fintype A] [Nonempty A] [DecidableEq A] (ha : Tested w A)
    (hd : ∀ d : D, ∃ c, RAM w (fun _ : A => d) c) (f : A → D) : ∃ c, RAM w f c := by
  have scan (s : Finset A) : ∃ c g, RAM w g c ∧ ∀ a ∈ s, g a = f a := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨c, hc⟩ := hd (f (Classical.arbitrary A))
      exact ⟨c, _, hc, by simp⟩
    | insert i s hi ih =>
      obtain ⟨c, g, hg, he⟩ := ih
      obtain ⟨_, ht⟩ := ha i
      obtain ⟨_, hv⟩ := hd (f i)
      refine ⟨_, _, (ht.pair (hv.pair hg)).comp RAM.select, fun a h => ?_⟩
      by_cases ha' : a = i
      · simp [ha']
      · simpa [ha'] using he a ((Finset.mem_insert.mp h).resolve_left ha')
  obtain ⟨c, g, hg, he⟩ := scan Finset.univ
  rw [funext fun i => he i (Finset.mem_univ i)] at hg
  exact ⟨c, hg⟩

private theorem literal_plan (hl : l ≤ w) (hp : p ≤ w) (v : Decor.Plan l p p) :
    ∃ c, RAM w (fun _ : A => v) c := by
  have H : RAM w (fun _ : A => v.2) (2 ^ p * 8) :=
    .tab hp _ (fun i => (RAM.bit (v.2 i).1).pair ((RAM.bit (v.2 i).2.1).pair
      ((RAM.lit hp (v.2 i).2.2.1).pair (RAM.lit hp (v.2 i).2.2.2))))
  exact ⟨_, (RAM.lit hl v.1).pair H⟩

abbrev Observation (t q : ℕ) := (B t → B t → Bool) × (B t → B q)

variable {G : Type} [Group G]

def observe (g : B t → G) (r : Decor G q) : Observation t q :=
  (fun i j => r.see (g i) (g j), fun i => r.mark (r.label (g i)))

theorem menu {f : Decor G q → Decor.Plan l p p} (hf : Decor.Local f) :
    ∃ (t : ℕ) (g : B t → G) (b : Observation t q → Decor.Plan l p p) (w c : ℕ),
      RAM w b c ∧ ∀ r, b (observe g r) = f r := by
  obtain ⟨E, hE⟩ := hf
  let e := Coloring.encode ↥E
  let g := Function.extend e (fun i : ↥E => i.val) (fun _ => 1)
  have hg (x : G) (hx : x ∈ E) : g (e ⟨x, hx⟩) = x := e.injective.extend_apply _ _ _
  have same (r s : Decor G q) (he : observe g r = observe g s) : f r = f s := by
    apply hE
    · intro i hi j hj
      simpa only [observe, hg] using congrFun (congrFun (congrArg Prod.fst he) (e ⟨i, hi⟩)) (e ⟨j, hj⟩)
    · intro i hi
      simpa only [observe, hg] using congrFun (congrArg Prod.snd he) (e ⟨i, hi⟩)
  let b z := if h : ∃ r, observe g r = z then f h.choose else Classical.arbitrary (Decor.Plan l p p)
  let t := Fintype.card ↥E
  let w := t + q + l + p
  have ht : t ≤ w := by unfold w; omega
  have hq : q ≤ w := by unfold w; omega
  have H : Tested w (Observation t q) :=
    ((tested_bool.arr ht).arr ht).prod ((tested_word hq).arr ht)
  obtain ⟨c, hc⟩ := fixed_lookup H (literal_plan (l := l) (p := p) (by unfold w; omega)
    (by unfold w; omega)) b
  refine ⟨t, g, b, w, c, hc, fun r => ?_⟩
  have ex : ∃ s, observe g s = observe g r := ⟨r, rfl⟩
  simp only [b, dif_pos ex]
  exact same _ _ ex.choose_spec

end OAI.LinearAlgebra.MatrixExponent.Routing.Algorithm.RAM
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Spectrum.Gadget -/
section
/-! # Uniform exponent savings on the spectrum -/

open scoped NNReal
open Set

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

private theorem amplify {x y z : ℝ≥0} (h : x < y) (hz : 0 < z) :
    ∃ m : ℕ, x ^ m * z < y ^ m := by
  have hy : 0 < y := zero_le.trans_lt h
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hz) ((div_lt_one hy).mpr h)
  rw [div_pow, div_lt_div_iff₀ (pow_pos hy m) hz, one_mul] at hm
  exact ⟨m, hm⟩

private theorem extend_gain {x y z : ℝ≥0} {m n : ℕ} (h : x < y)
    (hm : x ^ m * z < y ^ m) (hmn : m ≤ n) : x ^ n * z < y ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, pow_add, mul_right_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h.le k) zero_le).trans_lt
    (mul_lt_mul_of_pos_right hm (pow_pos (zero_le.trans_lt h) k))

/-- The supplier may depend on the point. A finite subcover lets us pay
for any prescribed number of discarded copies with a common exponent. -/
theorem uniform_margin {S I : Type*} [CommSemiring S] [PartialOrder S]
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (D : S) (W : I → S) (d : ℕ) (hd : 0 < d)
    (hW : ∀ i, (1 : S) ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d) (L : ℕ) :
    ∃ n p : ℕ, 0 < n ∧ p + L < d * n ∧ ∀ g : S →+* ℝ≥0, Monotone g →
      ∃ i, g D ^ n < g (W i) ^ p := by
  classical
  let V (j : I × ℕ) := {v : S → ℝ≥0 | v D < v (W j.1) ^ d ∧
    v D ^ j.2 * v (W j.1) ^ (L + 1) < (v (W j.1) ^ d) ^ j.2}
  have hopen (j : I × ℕ) : IsOpen (V j) := by
    unfold V
    rw [ofPred_and]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hcover : points S ⊆ ⋃ j, V j := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨i, hi⟩ := hgap g hg
    have hw : 1 ≤ g (W i) := by simpa only [map_one] using hg (hW i)
    obtain ⟨m, hm⟩ := amplify hi (pow_pos (zero_lt_one.trans_le hw) (L + 1))
    exact mem_iUnion.mpr ⟨(i, m), hi, hm⟩
  obtain ⟨U, hU⟩ := (compact_points hbound).elim_finite_subcover V hopen hcover
  let n := U.sup Prod.snd + L + 1
  have hn : L + 1 ≤ n := by unfold n; omega
  have hdn := hn.trans (Nat.le_mul_of_pos_left n hd)
  refine ⟨n, d * n - (L + 1), by omega, by omega, ?_⟩
  intro g hg
  obtain ⟨⟨i, m⟩, hj, hi, hm⟩ := mem_iUnion₂.mp (hU ⟨g, hg, rfl⟩)
  have hmn : m ≤ U.sup Prod.snd := Finset.le_sup (f := Prod.snd) hj
  have h := extend_gain hi hm (show m ≤ n by unfold n; omega)
  refine ⟨i, lt_of_mul_lt_mul_right (a := g (W i) ^ (L + 1)) ?_ zero_le⟩
  rw [pow_sub_mul_pow _ hdn, pow_mul]
  exact h

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

section
/-!
# Tensor powers with a finite menu of supply profiles

Round the multiplicity of each supply upwards after dividing by the
power. The product of all supplies dominates two, so a fixed extra
allocation per supply can pay for all selector words.
-/

open scoped NNReal
open Finset

namespace OAI.LinearAlgebra.MatrixExponent.Spectrum

variable {S I : Type*} [CommSemiring S] [PartialOrder S] [Fintype I]

private theorem profile_bound [AddLeftMono S] [MulLeftMono S]
    (hzero : ∀ a : S, 0 ≤ a) (W : I → S) (hW : ∀ i, (1 : S) ≤ W i)
    (hconn : (2 : S) ≤ ∏ i, W i) (p : ℕ) :
    ∃ H : Finset (I → ℕ), (∀ h ∈ H, ∑ i, h i ≤ p + Fintype.card I * (Fintype.card I + 1)) ∧
      ∀ z : ℕ, 0 < z → (∑ i, W i ^ p) ^ z ≤ ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  classical
  let k := Fintype.card I
  let B := p + k * (k + 1)
  let H := (Fintype.piFinset (fun _ : I => range (B + 1))).filter
    (fun h => (∀ i, k ≤ h i) ∧ ∑ i, h i ≤ B)
  refine ⟨H, fun _ hh => (mem_filter.mp hh).2.2, fun z hz => ?_⟩
  let A := ∑ h ∈ H, ∏ i, W i ^ ((h i - k) * z)
  have term (f : Fin z → I) : (∏ j, W (f j) ^ p) ≤ A := by
    let count (i : I) := (univ.filter (fun j => f j = i)).card
    have hc : ∑ i, count i = z := by
      simpa only [card_univ, Fintype.card_fin] using
        (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := f) (by simp)).symm
    let h (i : I) := p * count i / z + (k + 1)
    have hform (i : I) : h i = k + (p * count i / z + 1) :=
      Nat.add_left_comm _ _ _
    have hs : ∑ i, h i ≤ B := by
      have hh : ∑ i, p * count i / z ≤ p := by
        apply Nat.le_of_mul_le_mul_right _ hz
        rw [sum_mul]
        calc
          _ ≤ ∑ i, p * count i := sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
          _ = _ := by rw [← mul_sum, hc]
      simpa only [h, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id, ← mul_add]
        using Nat.add_le_add_right hh (k * (k + 1))
    have hh : h ∈ H := by
      have hk (i : I) : k ≤ h i := by rw [hform]; exact Nat.le_add_right _ _
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, hk, hs⟩
      intro i
      exact mem_range.mpr (Nat.lt_succ_of_le ((single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_univ i)).trans hs))
    calc
      _ = ∏ i, W i ^ (p * count i) := by
        rw [← prod_fiberwise' univ f (fun i => W i ^ p)]
        simp only [prod_const, pow_mul, count]
      _ ≤ ∏ i, W i ^ ((h i - k) * z) := by
        apply prod_le_prod'
        intro i _
        apply pow_le_pow_right' (hW i)
        rw [hform, Nat.add_sub_cancel_left, mul_comm _ z]
        exact (Nat.lt_mul_div_succ _ hz).le
      _ ≤ A := single_le_sum (f := fun h => ∏ i, W i ^ ((h i - k) * z))
        (fun _ _ => hzero _) hh
  have hk : (k : S) ≤ (∏ i, W i) ^ k := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self (n := k)).le
    calc
      (k : S) ≤ (k : S) + (t : S) := by simpa using add_le_add_right (hzero (t : S)) (k : S)
      _ = (2 : S) ^ k := by rw [← Nat.cast_add, ← ht, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ _ := pow_le_pow_left' hconn k
  calc
    _ = ∑ f : Fin z → I, ∏ j, W (f j) ^ p := Fintype.sum_pow _ _
    _ ≤ ∑ _f : Fin z → I, A := sum_le_sum fun f _ => term f
    _ = (k : S) ^ z * A := by simp [k, nsmul_eq_mul]
    _ ≤ ((∏ i, W i) ^ k) ^ z * A := mul_le_mul_left (pow_le_pow_left' hk z) A
    _ = _ := by
      unfold A
      rw [← pow_mul, ← prod_pow, mul_sum]
      apply sum_congr rfl
      intro h hh
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      rw [← pow_add, ← Nat.add_mul, Nat.add_sub_of_le ((mem_filter.mp hh).2.1 i)]

/-- A strict spectral advantage yields exact comparisons with a common
budget and a finite list of profiles independent of the tensor power. -/
theorem powered_gadget [Nontrivial S] [Nonempty I]
    (hadd : ∀ a b c : S, a ≤ b → a + c ≤ b + c)
    (hmul : ∀ a b c : S, a ≤ b → c * a ≤ c * b)
    (hzero : ∀ a : S, 0 ≤ a) (hunit : ∀ a : S, a ≠ 0 → 1 ≤ a)
    (hbound : ∀ a : S, ∃ n : ℕ, a ≤ (n : S)) (D : S) (W : I → S) (d : ℕ) (hd : 0 < d)
    (hW : ∀ i, (1 : S) ≤ W i)
    (hgap : ∀ g : S →+* ℝ≥0, Monotone g → ∃ i, g D < g (W i) ^ d)
    (hconn : (2 : S) ≤ ∏ i, W i) :
    ∃ (b C : ℕ) (H : Finset (I → ℕ)), 0 < b ∧ (∀ h ∈ H, ∑ i, h i < d * b) ∧
      ∀ z : ℕ, 0 < z → D ^ (b * z) ≤ (C : S) * ∑ h ∈ H, ∏ i, W i ^ (h i * z) := by
  let : AddLeftMono S := ⟨fun c a b h => by simpa only [add_comm] using hadd a b c h⟩
  let : MulLeftMono S := ⟨fun c a b h => hmul a b c h⟩
  obtain ⟨b, p, hb, hp, hprice⟩ :=
    uniform_margin hbound D W d hd hW hgap (Fintype.card I * (Fintype.card I + 1))
  have hy : (∑ i, W i ^ p) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have h : (1 : S) ≤ W i ^ p := by simpa using pow_le_pow_left' (hW i) p
    exact ne_of_gt ((lt_of_le_of_ne (hzero 1) zero_ne_one).trans_le
      (h.trans (single_le_sum (f := fun i => W i ^ p) (fun _ _ => hzero _) (mem_univ i))))
  obtain ⟨C, hC⟩ := strictComparison hadd hmul (x := D ^ b) hzero hunit hbound hy (by
    intro g hg
    obtain ⟨i, hi⟩ := hprice g hg
    simp only [map_pow, map_sum]
    exact hi.trans_le (single_le_sum (f := fun i => g (W i) ^ p) (fun _ _ => zero_le) (mem_univ i)))
  obtain ⟨H, hs, he⟩ := profile_bound hzero W hW hconn p
  refine ⟨b, C, H, hb, fun h hh => (hs h hh).trans_lt hp, fun z hz => ?_⟩
  rw [pow_mul]
  exact (hC z).trans (hmul _ _ _ (he z hz))

end OAI.LinearAlgebra.MatrixExponent.Spectrum
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Spectral.CubeGadget -/
section
/-! # A strict comparison at six sites -/

open scoped NNReal

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable (K : Type) [Field K]

/-- The sites are A, B, C, D, M, N in that order. -/
def sixPair : Fin 8 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 4), (2, 4), (3, 5), (1, 2), (1, 5), (2, 5), (3, 4)]

def sixDemand : Tensor K (Fin 6) := wire K 0 1 2 * wire K 2 3 2

def sixSupply (i : Fin 8) : Tensor K (Fin 6) :=
  wire K (sixPair i).1 (sixPair i).2 2

private def edge (i : Fin 8) : Finset (Fin 6) := {(sixPair i).1, (sixPair i).2}

private theorem six_connected : (2 : Tensor K (Fin 6)) ≤ ∏ i, sixSupply K i := by
  let covered (U : Finset (Fin 8)) := shared K (U.biUnion edge) 2 ≤ ∏ i ∈ U, sixSupply K i
  have extend {U : Finset (Fin 8)} (h : covered U) (i : Fin 8) (s : Fin 6)
      (hi : i ∉ U) (hs : s ∈ edge i) (ht : s ∈ U.biUnion edge) : covered (insert i U) := by
    unfold covered
    rw [Finset.biUnion_insert, Finset.prod_insert hi]
    exact (shared_join K hs ht 2).trans (mul_le_mul_left _ _ _ h)
  have h0 : covered {0} := by simp [covered, edge, sixSupply, wire]
  have h1 := extend h0 1 0 (by decide) (by decide) (by decide)
  have h2 := extend h1 4 2 (by decide) (by decide) (by decide)
  have h3 := extend h2 5 1 (by decide) (by decide) (by decide)
  have h4 := extend h3 3 5 (by decide) (by decide) (by decide)
  unfold covered at h4
  rw [show ({3, 5, 4, 1, 0} : Finset (Fin 8)).biUnion edge = Finset.univ by decide,
    shared_all, Nat.cast_ofNat] at h4
  let : MulLeftMono (Tensor K (Fin 6)) := ⟨fun c a b h => mul_le_mul_left a b c h⟩
  exact h4.trans (Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
    (fun _ _ _ => one_le_wire K _ _ (by decide)))

/-- Equality would put M and N at the midpoint of CD and then both
C and M at the midpoint of AB. All eight supply lengths would vanish. -/
private theorem six_gap (f : Tensor K (Fin 6) →+* ℝ) (hf : Monotone f) :
    ∃ i, f (sixDemand K) < f (sixSupply K i) ^ 4 := by
  by_contra! bad
  let d := dist f
  let l := (d 0 1 + d 2 3) / 4
  have edge_le (i : Fin 8) : d (sixPair i).1 (sixPair i).2 ≤ l := by
    have h := bad i
    simp only [sixDemand, sixSupply, f.map_mul, price_wire f hf _ _ (n := 2) (by decide),
      Nat.cast_ofNat, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at h
    have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h
    unfold l d
    linarith
  have tri : ∀ a b c, d a c ≤ d a b + d b c := dist_triangle f hf
  have sym : ∀ a b, d a b = d b a := dist_comm f
  have ac : d 0 2 ≤ l := edge_le 0
  have am : d 0 4 ≤ l := edge_le 1
  have cm : d 2 4 ≤ l := edge_le 2
  have nd : d 5 3 ≤ l := (sym 5 3).le.trans (edge_le 3)
  have cb : d 2 1 ≤ l := (sym 2 1).le.trans (edge_le 4)
  have nb : d 5 1 ≤ l := (sym 5 1).le.trans (edge_le 5)
  have cn : d 2 5 ≤ l := edge_le 6
  have md : d 4 3 ≤ l := (sym 4 3).le.trans (edge_le 7)
  have ab : d 0 1 = 2 * l := by
    have : 4 * l = d 0 1 + d 2 3 := by unfold l; ring
    linarith [tri 0 2 1, tri 2 4 3]
  have cd : d 2 3 = 2 * l := by unfold l at ab ⊢; linarith
  have mid {a b c x} (hab : d a b = 2 * l) (h₁ : d a c ≤ l) (h₂ : d c b ≤ l)
      (h₃ : d a x ≤ l) (h₄ : d x b ≤ l) : d c x = 0 := by
    have h (z : Fin 6) (ha : d a z ≤ l) (hb : d z b ≤ l) :
        d a z = d a b / 2 ∧ d z b = d a b / 2 := by
      constructor <;> linarith [tri a z b]
    exact unique_midpoint f hf (h c h₁ h₂).1 (h c h₁ h₂).2 (h x h₃ h₄).1 (h x h₃ h₄).2
  have mn := mid cd cm md cn nd
  have mb : d 4 1 ≤ l := by linarith [tri 4 5 1]
  have h := mid ab ac cb am mb
  have hl : l = 0 := by linarith [tri 2 4 3]
  have hu (i : Fin 8) : f (sixSupply K i) = 1 := by
    have he := le_antisymm ((edge_le i).trans_eq hl) (dist_nonneg f hf _ _)
    unfold d at he
    rw [sixSupply, price_wire f hf _ _ (by decide), he, Real.rpow_zero]
  have := hf (six_connected K)
  simp only [map_ofNat, map_prod, hu, Finset.prod_const_one] at this
  norm_num at this

/-- Two demands can be supplied with strictly fewer than four wires
per block, up to a bounded direct sum independent of the power. -/
theorem six_site :
    ∃ (b C : ℕ) (H : Finset (Fin 8 → ℕ)), 0 < b ∧ (∀ h ∈ H, ∑ i, h i < 4 * b) ∧
      ∀ z : ℕ, 0 < z → sixDemand K ^ (b * z) ≤
        (C : Tensor K (Fin 6)) * ∑ h ∈ H, ∏ i, sixSupply K i ^ (h i * z) := by
  refine Spectrum.powered_gadget add_le_add_right mul_le_mul_left zero_le one_le exists_bound
    _ _ _ (by decide) (fun _ => one_le_wire K _ _ (by decide)) ?_ (six_connected K)
  intro g hg
  obtain ⟨i, hi⟩ := six_gap K (NNReal.toRealHom.comp g) (fun a b h => hg h)
  exact ⟨i, NNReal.coe_lt_coe.mp hi⟩

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end
end

/-!
# A uniform gap for metric squares

Placement preserves products and can only lower the price of a direct
sum. Taking powers removes the fixed overhead in the six-site comparison.
Identifying two pairs of sites gives a saving for squares at every scale.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

private theorem remove_factor {x y C : ℝ} (hy : 0 < y)
    (h : ∀ z : ℕ, 0 < z → x ^ z ≤ C * y ^ z) : x ≤ y := by
  by_contra! bad
  obtain ⟨z, hz⟩ := pow_unbounded_of_one_lt (max C 1) ((one_lt_div hy).mpr bad)
  have hz' : 0 < z := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, pow_zero] at hz
    exact not_lt_of_ge (le_max_right _ _) hz
  rw [div_pow] at hz
  exact not_lt_of_ge (h z hz') ((lt_div_iff₀ (pow_pos hy z)).mp ((le_max_left C 1).trans_lt hz))

variable {K S : Type} [Field K] [Fintype S] [DecidableEq S]

private theorem placed_bound
    {b C : ℕ} {H : Finset (Fin 8 → ℕ)} (hbudget : ∀ h ∈ H, ∑ i, h i < 4 * b)
    (hcomp : ∀ z : ℕ, 0 < z → sixDemand K ^ (b * z) ≤
      (C : Tensor K (Fin 6)) * ∑ h ∈ H, ∏ i, sixSupply K i ^ (h i * z))
    (f : Tensor K S →+* ℝ) (hf : Monotone f) (p : Fin 6 → S) (m : ℝ) (hm : 0 ≤ m)
    (hs : ∀ i, dist f (p (sixPair i).1) (p (sixPair i).2) ≤ m) :
    (dist f (p 0) (p 1) + dist f (p 2) (p 3)) * b ≤ m * (4 * b - 1 : ℕ) := by
  classical
  let g : Tensor K (Fin 6) →* ℝ :=
    { toFun := fun X => f (place p X)
      map_one' := by rw [place_one, f.map_one]
      map_mul' := fun X Y => by rw [place_mul, f.map_mul] }
  have mono : Monotone g := hf.comp (place_mono p)
  have gz : g 0 = 0 := by change f (place p 0) = 0; rw [place_zero, f.map_zero]
  have pos (X) : 0 ≤ g X := gz ▸ mono (zero_le X)
  have sum_le (U : Finset (Fin 8 → ℕ)) (F : (Fin 8 → ℕ) → Tensor K (Fin 6)) :
      g (∑ h ∈ U, F h) ≤ ∑ h ∈ U, g (F h) := by
    induction U using Finset.induction_on with
    | empty => simp [gz]
    | insert h U hh ih =>
      rw [Finset.sum_insert hh, Finset.sum_insert hh]
      refine le_trans ?_ (add_le_add le_rfl ih)
      exact (hf (place_add_le p _ _)).trans_eq (f.map_add _ _)
  have gw (i j : Fin 6) : g (wire K i j 2) = (2 : ℝ) ^ dist f (p i) (p j) := by
    change f (place p _) = _
    rw [place_wire, price_wire f hf _ _ (by decide), Nat.cast_ofNat]
  let R := (2 : ℝ) ^ m
  have hr : 1 ≤ R := Real.one_le_rpow (by norm_num) hm
  have hwire (i) : g (sixSupply K i) ≤ R := by
    rw [sixSupply, gw]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (hs i)
  have h : g (sixDemand K) ^ b ≤ R ^ (4 * b - 1) := by
    apply remove_factor (C := g C * H.card) (by positivity)
    intro z hz
    let F (h : Fin 8 → ℕ) := ∏ i, sixSupply K i ^ (h i * z)
    have term (h) (hh : h ∈ H) : g (F h) ≤ (R ^ (4 * b - 1)) ^ z := by
      unfold F
      rw [map_prod]
      simp only [map_pow]
      calc
        _ ≤ ∏ i, R ^ (h i * z) := Finset.prod_le_prod
          (fun i _ => pow_nonneg (pos _) _) (fun i _ => pow_le_pow_left₀ (pos _) (hwire i) _)
        _ = R ^ ((∑ i, h i) * z) := by rw [Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
        _ ≤ _ := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hr (Nat.mul_le_mul_right z (Nat.le_sub_one_of_lt (hbudget h hh)))
    rw [← pow_mul, ← map_pow, mul_assoc]
    refine (mono (hcomp z hz)).trans ?_
    rw [g.map_mul]
    apply mul_le_mul_of_nonneg_left _ (pos _)
    refine (sum_le H F).trans ?_
    simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul H (fun h => g (F h)) _ term
  rw [sixDemand, g.map_mul, gw, gw, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at h
  unfold R at h
  simp only [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h

/-- A gap relative to the longest side gives a squared gap. The loss
controls both the variance of the four sides and the diagonal deficit. -/
private theorem squared_gap {a b c d x y δ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hδ : 0 ≤ δ)
    (hx' : 2 * x ≤ a + b + c + d) (hy' : 2 * y ≤ a + b + c + d)
    (hgap : x + y ≤ (4 - δ) * max (max a b) (max c d)) :
    x ^ 2 + y ^ 2 ≤ (2 - δ ^ 2 / 80) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  let m := max (max a b) (max c d)
  let u := a + b + c + d
  let v := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  let e := 2 * v - (x ^ 2 + y ^ 2)
  change x + y ≤ (4 - δ) * m at hgap
  change 2 * x ≤ u at hx'
  change 2 * y ≤ u at hy'
  have ham : a ≤ m := (le_max_left a b).trans (le_max_left _ _)
  have hbm : b ≤ m := (le_max_right a b).trans (le_max_left _ _)
  have hcm : c ≤ m := (le_max_left c d).trans (le_max_right _ _)
  have hdm : d ≤ m := (le_max_right c d).trans (le_max_right _ _)
  have hv : v ≤ 4 * m ^ 2 := by
    unfold v
    linarith only [pow_le_pow_left₀ ha ham 2, pow_le_pow_left₀ hb hbm 2,
      pow_le_pow_left₀ hc hcm 2, pow_le_pow_left₀ hd hdm 2]
  have dev : (4 * m - u) ^ 2 ≤ 4 * (4 * v - u ^ 2) := by
    have eqn : 4 * (4 * v - u ^ 2) = (4 * a - u) ^ 2 + (4 * b - u) ^ 2 + (4 * c - u) ^ 2 + (4 * d - u) ^ 2 := by
      unfold v u
      ring
    rw [eqn]
    have h (s t : ℝ) : (4 * max s t - u) ^ 2 ≤ (4 * s - u) ^ 2 + (4 * t - u) ^ 2 := by
      rcases le_total s t with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)
    unfold m
    linarith only [h (max a b) (max c d), h a b, h c d]
  have loss : (4 * v - u ^ 2) + (u - x - y) ^ 2 ≤ 2 * e := by
    unfold e
    nlinarith only [mul_le_mul_of_nonneg_left hx' hx, mul_le_mul_of_nonneg_left hy' hy,
      mul_nonneg (show 0 ≤ u - x - y by linarith) (add_nonneg hx hy)]
  have hp := mul_nonneg hδ (ha.trans ham)
  have hs := pow_le_pow_left₀ hp (show δ * m ≤ 4 * m - x - y by linarith only [hgap]) 2
  have hh : (δ * m) ^ 2 ≤ 20 * e := by
    nlinarith only [hs, loss, dev, sq_nonneg (4 * m - u), sq_nonneg (u - x - y),
      sq_nonneg ((4 * m - u) - (u - x - y))]
  unfold e at hh
  change _ ≤ _ * v
  nlinarith only [hh, mul_le_mul_of_nonneg_left hv (sq_nonneg δ)]

/-- A single constant works for every spectral point on every finite site set. -/
theorem square (K : Type) [Field K] :
    ∃ κ : ℝ, 1 < κ ∧ κ < 2 ∧
      ∀ (S : Type) [Fintype S] [Nonempty S] [DecidableEq S]
        (f : Tensor K S →+* ℝ), Monotone f → ∀ a b c d : S,
        (dist f a c) ^ 2 + (dist f b d) ^ 2 ≤
          κ * ((dist f a b) ^ 2 + (dist f b c) ^ 2 + (dist f c d) ^ 2 + (dist f d a) ^ 2) := by
  obtain ⟨n, C, H, hn, hbudget, hcomp⟩ := six_site K
  let δ := (n : ℝ)⁻¹
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp : 0 < δ := inv_pos.mpr hn'
  have hle : δ ≤ 1 := (inv_le_one₀ hn').mpr (by exact_mod_cast hn)
  refine ⟨2 - δ ^ 2 / 80, by nlinarith, by nlinarith, ?_⟩
  intro S _ _ _ f hf a b c d
  let r := dist f
  have tri : ∀ a b c, r a c ≤ r a b + r b c := dist_triangle f hf
  have sym : ∀ a b, r a b = r b a := dist_comm f
  have nn : ∀ a b, 0 ≤ r a b := dist_nonneg f hf
  refine squared_gap (nn a b) (nn b c) (nn c d) (nn d a) (nn a c) (nn b d) hp.le ?_ ?_ ?_
  · linarith [tri a b c, tri c d a, sym a c]
  · linarith [tri b c d, tri d a b, sym b d]
  let m := max (max (r a b) (r b c)) (max (r c d) (r d a))
  have h₁ : r a b ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : r b c ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : r c d ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : r d a ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm := (nn a b).trans h₁
  let p : Fin 6 → S := ![a, c, b, d, a, c]
  have hs (i : Fin 8) : r (p (sixPair i).1) (p (sixPair i).2) ≤ m := by
    fin_cases i
    · exact h₁
    · exact (dist_self f a).le.trans hm
    · exact (sym b a).le.trans h₁
    · exact (sym d c).le.trans h₃
    · exact (sym c b).le.trans h₂
    · exact (dist_self f c).le.trans hm
    · exact h₂
    · exact h₄
  have hh : (r a c + r b d) * n ≤ m * (4 * n - 1 : ℕ) :=
    placed_bound hbudget hcomp f hf p m hm hs
  rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hh
  apply (mul_le_mul_iff_left₀ hn').mp
  change (r a c + r b d) * n ≤ (4 - δ) * m * n
  refine hh.trans_eq ?_
  unfold δ
  field_simp

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-!
# Simultaneous antipodal wires on a binary cube

Take all ordered antipodal pairs. Their aggregate cost, divided by
the dimension and number of pairs, can be made arbitrarily small.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable (K : Type) [Field K]

def cubeDemand (n : ℕ) : Tensor K (Cube n) :=
  ∏ x, wire K x (Cube.flip Finset.univ x) 2

def cubeSupply (n : ℕ) (i : Cube n × Fin n) : Tensor K (Cube n) :=
  wire K i.1 (Cube.flip {i.2} i.1) 2

private theorem cube_gap {κ : ℝ} (hk : 0 ≤ κ) (k L : ℕ)
    (hs : (L : ℝ) ^ 2 * (2 * κ) ^ k < ((2 : ℝ) ^ k) ^ 2)
    (f : Tensor K (Cube (2 ^ k)) →+* ℝ) (hf : Monotone f)
    (hq : ∀ a b c e, (dist f a c) ^ 2 + (dist f b e) ^ 2 ≤
      κ * ((dist f a b) ^ 2 + (dist f b c) ^ 2 + (dist f c e) ^ 2 + (dist f e a) ^ 2)) :
    ∃ i, f (cubeDemand K (2 ^ k) ^ L) < f (cubeSupply K (2 ^ k) i) ^ (2 ^ k * Fintype.card (Cube (2 ^ k))) := by
  let n := 2 ^ k
  let N := Fintype.card (Cube n)
  let D := ∑ x, dist f x (Cube.flip Finset.univ x)
  let w (i : Cube n × Fin n) := dist f i.1 (Cube.flip {i.2} i.1)
  have hN : (0 : ℝ) < N := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube n))
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by unfold n; positivity)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have he (j) : w j ≤ w i := hi j (Finset.mem_univ _)
  have hw : 0 < w i := by
    by_contra! bad
    have hz (j : Cube n × Fin n) : dist f j.1 (Cube.flip {j.2} j.1) = 0 :=
      le_antisymm ((he j).trans bad) (dist_nonneg f hf _ _)
    have hp (j : Cube n × Fin n) : f (wire K j.1 (Cube.flip {j.2} j.1) 2) = 1 := by
      rw [price_wire f hf _ _ (by decide), hz, Real.rpow_zero]
    have h := hf (cube_connected K n)
    simp only [map_ofNat, map_prod, hp, Finset.prod_const_one] at h
    norm_num at h
  have hbound := Cube.energy_bound (dist f) hq hk (m := (w i) ^ 2)
    (fun x j => pow_le_pow_left₀ (dist_nonneg f hf _ _) (he (x, j)) _) k Finset.univ (by simp)
  have hcauchy : D ^ 2 ≤ N * Cube.energy (dist f) Finset.univ := by
    simpa [D, N, Cube.energy] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Cube n => (1 : ℝ)) (fun x => dist f x (Cube.flip Finset.univ x))
  have h : ((L : ℝ) * D) ^ 2 < ((n : ℝ) * N * w i) ^ 2 := calc
    _ ≤ (L : ℝ) ^ 2 * (N * ((2 * κ) ^ k * N * (w i) ^ 2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hcauchy.trans (mul_le_mul_of_nonneg_left hbound hN.le))
        (sq_nonneg _)
    _ = ((L : ℝ) ^ 2 * (2 * κ) ^ k) * ((N : ℝ) * w i) ^ 2 := by ring
    _ < ((2 : ℝ) ^ k) ^ 2 * ((N : ℝ) * w i) ^ 2 := mul_lt_mul_of_pos_right hs (by positivity)
    _ = _ := by unfold n; push_cast; ring
  have hl : (L : ℝ) * D < (n : ℝ) * N * w i := by
    by_contra! bad
    exact h.not_ge (pow_le_pow_left₀ (by positivity) bad _)
  refine ⟨i, ?_⟩
  simp only [cubeDemand, cubeSupply, map_pow, map_prod, price_wire f hf _ _ (n := 2) (by decide),
    Nat.cast_ofNat, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mpr
  rw [Nat.cast_mul]
  exact (mul_comm D _).trans_lt (hl.trans_eq (mul_comm _ _))

private theorem cube_dimension {κ : ℝ} (h1 : 1 < κ) (h2 : κ < 2) (L k₀ : ℕ) :
    ∃ k ≥ k₀, (L : ℝ) ^ 2 * (2 * κ) ^ k < ((2 : ℝ) ^ k) ^ 2 := by
  have hr : 1 < 4 / (2 * κ) := (one_lt_div (by positivity)).mpr (by linarith)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((L : ℝ) ^ 2) hr
  refine ⟨max j k₀, le_max_right _ _, ?_⟩
  have hg := hj.trans_le (pow_le_pow_right₀ hr.le (le_max_left j k₀))
  rw [div_pow, lt_div_iff₀ (by positivity)] at hg
  simpa only [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Nat.mul_comm] using hg

theorem cube_site (L k₀ : ℕ) (hL : 0 < L) :
    ∃ n ≥ k₀, ∃ (b C : ℕ) (H : Finset (Cube n × Fin n → ℕ)), 0 < b ∧
      (∀ h ∈ H, L * ∑ i, h i < n * Fintype.card (Cube n) * b) ∧
      ∀ z : ℕ, 0 < z → cubeDemand K n ^ (b * z) ≤
        (C : Tensor K (Cube n)) * ∑ h ∈ H, ∏ i, cubeSupply K n i ^ (h i * z) := by
  obtain ⟨κ, h1, h2, hq⟩ := square K
  obtain ⟨k, hk, hs⟩ := cube_dimension h1 h2 L k₀
  let n := 2 ^ k
  have hn : 0 < n := by unfold n; positivity
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hsize : 0 < n * Fintype.card (Cube n) := Nat.mul_pos hn Fintype.card_pos
  obtain ⟨b, C, H, hb, hcost, hcomp⟩ := Spectrum.powered_gadget
    add_le_add_right mul_le_mul_left zero_le one_le exists_bound
    (cubeDemand K n ^ L) (cubeSupply K n) _ hsize
    (fun _ => one_le_wire K _ _ (by decide)) (by
      intro g hg
      let f := NNReal.toRealHom.comp g
      have hf : Monotone f := fun _ _ h => hg h
      obtain ⟨i, hi⟩ := cube_gap K (by linarith) k L hs f hf (hq _ f hf)
      exact ⟨i, NNReal.coe_lt_coe.mp hi⟩) (cube_connected K n)
  refine ⟨n, hk.trans (Nat.lt_two_pow_self (n := k)).le, L * b, C, H, Nat.mul_pos hL hb, ?_, ?_⟩
  · intro h hh
    exact (Nat.mul_lt_mul_of_pos_left (hcost h hh) hL).trans_eq (by ring)
  · intro z hz
    rw [Nat.mul_assoc, pow_mul]
    exact hcomp z hz

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Spectral.Packets -/
/-!
# Exact six-site and cube packets

The selector set is independent of the common bundle width `z`. Within
a summand, a permitted pair receives a whole number of width-`z` bundles.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor

variable (K : Type) [Field K]

private theorem expand_profile {S I J : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype I] [Fintype J] (A : I → S × S) (hA : ∀ i, (A i).1 ≠ (A i).2)
    (B : J → S × S) (w C : ℕ) (H : Finset (J → ℕ)) (z : ℕ)
    (h : (∏ i, wire K (A i).1 (A i).2 2) ^ w ≤
      (C : Tensor K S) * ∑ q ∈ H, ∏ j, wire K (B j).1 (B j).2 2 ^ (q j * z)) :
    Packet K (fun e : I × Fin w => A e.1)
      (fun i : Fin C × ↥H => fun e : Σ j : J, Fin (i.2.1 j * z) => B e.1) := by
  classical
  apply packet_of_restriction _ (fun e => hA e.1)
  simp only [Fintype.prod_prod_type, Fintype.prod_sigma, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow, Fintype.sum_prod_type, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_coe_sort H (fun q => ∏ j, wire K (B j).1 (B j).2 2 ^ (q j * z))]
  exact h

def sixDemandPair : Fin 2 → Fin 6 × Fin 6 := ![(0, 1), (2, 3)]

theorem six_packets :
    ∃ (b C : ℕ) (H : Finset (Fin 8 → ℕ)), 0 < b ∧
      (∀ h ∈ H, ∑ i, h i < 4 * b) ∧ ∀ z : ℕ, 0 < z →
        Packet K (fun e : Fin 2 × Fin (b * z) => sixDemandPair e.1)
          (fun i : Fin C × ↥H => fun e : Σ j : Fin 8, Fin (i.2.1 j * z) => sixPair e.1) := by
  obtain ⟨b, C, H, hb, hcost, h⟩ := six_site K
  refine ⟨b, C, H, hb, hcost, fun z hz => ?_⟩
  apply expand_profile K sixDemandPair (by decide) sixPair
  rw [Fin.prod_univ_two]
  exact h z hz

theorem cube_packets (L k₀ : ℕ) (hL : 0 < L) :
    ∃ n ≥ k₀, ∃ (b C : ℕ) (H : Finset (Cube n × Fin n → ℕ)), 0 < b ∧
      (∀ h ∈ H, L * ∑ i, h i < n * Fintype.card (Cube n) * b) ∧ ∀ z : ℕ, 0 < z →
        Packet K (fun e : Cube n × Fin (b * z) => (e.1, Cube.flip Finset.univ e.1))
          (fun i : Fin C × ↥H => fun e : Σ j : Cube n × Fin n, Fin (i.2.1 j * z) =>
            (e.1.1, Cube.flip {e.1.2} e.1.1)) := by
  obtain ⟨n, hn, b, C, H, hb, hcost, h⟩ := cube_site K L (k₀ + 1) hL
  refine ⟨n, by omega, b, C, H, hb, hcost, fun z hz => ?_⟩
  have ha (x : Cube n) : x ≠ Cube.flip Finset.univ x := by
    intro he
    have := congrFun he (⟨0, by omega⟩ : Fin n)
    simp [Cube.flip] at this
  refine expand_profile K (fun x : Cube n => (x, Cube.flip Finset.univ x)) ha
    (fun i : Cube n × Fin n => (i.1, Cube.flip {i.2} i.1)) (b * z) C H z ?_
  exact h z hz

end OAI.LinearAlgebra.MatrixExponent.Spectral.Tensor


