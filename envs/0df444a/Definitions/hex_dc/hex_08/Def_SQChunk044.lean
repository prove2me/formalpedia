-- Prove2me | Definitions.hex_dc.hex_08.Def_SQChunk044
-- name    : SQChunk044
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T00:00:10.976822+00:00
-- url     : https://prove2.me/theorems/dc0893e8-8974-5405-8a56-c6c68ce022e9
-- title:
--   SQChunk044
-- statement:
--   SQChunk044 following staged handoff handoffs/squareexp/chunk_44.lean. Imports include Definitions.Def_SQChunk043 (predecessor chunk 43) plus earlier SQChunk definitions; metadata STAGED-READY-DO-NOT-SUBMIT-BY-LANE, sandbox lake build Definitions.Def_SQChunk044 OK (wall 30.7s lake-tree, 16.8s direct lean); depends_on_chunks [1,2,11,14,15,17,18,19,34,41,43].
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_44.lean (gate run131).

import Definitions.hex_ec.hex_b3.Def_SQChunk001
import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_da.hex_47.Def_SQChunk014
import Definitions.hex_a4.hex_b5.Def_SQChunk015
import Definitions.hex_a8.hex_5a.Def_SQChunk017
import Definitions.hex_58.hex_bb.Def_SQChunk018
import Definitions.hex_08.hex_7d.Def_SQChunk019
import Definitions.hex_1c.hex_60.Def_SQChunk034
import Definitions.hex_ea.hex_04.Def_SQChunk041
import Definitions.hex_24.hex_db.Def_SQChunk043
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Processor.Labels -/
section
/-! # Products of weights on disjoint sets of named bits -/

namespace OAI.LinearAlgebra.MatrixExponent.Install

private def optionSlots {V : Type} (I : Option V → Type) :
    I none ⊕ (Σ v : V, I (some v)) ≃ (Σ v, I v) where
  toFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  invFun
    | ⟨none, i⟩ => .inl i
    | ⟨some v, i⟩ => .inr ⟨v, i⟩
  left_inv := by rintro (i|⟨v, i⟩) <;> rfl
  right_inv := by rintro ⟨_|v, i⟩ <;> rfl

/-- Parallel deterministic circuits with disjoint local inputs. -/
theorem BNet.sigma {F : Type} [Field F] {V : Type} [Fintype V]
    {I J : V → Type} [∀ v, Fintype (I v)] [∀ v, Fintype (J v)]
    (f : ∀ v, (I v → Bool) → J v → Bool) {m : V → ℕ} (h : ∀ v, BNet F (f v) (m v)) :
    BNet F (fun (x : (Σ v, I v) → Bool) (j : Σ v, J v) =>
      f j.1 (fun i => x ⟨j.1, i⟩) j.2) (∑ v, m v) := by
  classical
  revert V
  apply Fintype.induction_empty_option
  · intro A B _ e ih I J _ _ f m h
    let := Fintype.ofEquiv B e.symm
    have k := ih (fun v => f (e v)) (fun v => h (e v))
    rw [← e.sum_comp m]
    let p := Equiv.sigmaCongrLeft (β := J) e
    convert k.rename (Equiv.sigmaCongrLeft e) p using 1
    funext x j
    obtain ⟨y, rfl⟩ := p.surjective j
    let g (z : Σ v, J (e v)) := f (e z.1) (fun i => x ⟨e z.1, i⟩) z.2
    exact congrArg g (p.symm_apply_apply y).symm
  · intro I J _ _ f m h
    let : IsEmpty (Σ v, I v) := ⟨fun p => p.1.elim⟩
    let : IsEmpty (Σ v, J v) := ⟨fun p => p.1.elim⟩
    apply BNet.of_layout (a := .unit) (b := .unit) (Equiv.equivEmpty _) (Equiv.equivEmpty _)
    rw [Fintype.sum_empty]
    exact DNet.id F .unit
  · intro V _ ih I J _ _ f m h
    have k := ih (fun v => f (some v)) (fun v => h (some v))
    rw [Fintype.sum_option]
    convert ((h none).parallel k).rename (optionSlots I) (optionSlots J) using 1
    funext x j
    rcases j with ⟨_|v, j⟩ <;> rfl

/-- Read a common input into an arbitrary finite collection of circuits. -/
theorem BNet.collect {F I J V : Type} [Field F] [Fintype I] [Fintype J] [Fintype V]
    (f : V → (I → Bool) → J → Bool) {m : ℕ} (h : ∀ v, BNet F (f v) m) :
    BNet F (fun x (t : V × J) => f t.1 x t.2)
      (Fintype.card I + Fintype.card V * (2 * Fintype.card I + m)) := by
  have k := ((BNet.sigma f h).pull (fun p => p.2)).rename (Equiv.refl I) (Equiv.sigmaEquivProd V J)
  apply k.mono
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  exact le_of_eq (by ring)

namespace Weight

/-- The cost of a disjoint product is at most the sum of local costs,
even if each factor uses its own set of coordinates. -/
theorem sigma_prod {F : Type} [Field F] {V : Type} [Fintype V]
    {I : V → Type} [∀ v, Fintype (I v)]
    (f : ∀ v, (I v → Bool) → F) {m : V → ℕ} (h : ∀ v, Weight F (f v) (m v)) :
    Weight F (fun x : (Σ v, I v) → Bool => ∏ v, f v (fun i => x ⟨v, i⟩)) (∑ v, m v) := by
  classical
  revert V
  apply Fintype.induction_empty_option
  · intro A B _ e ih I _ f m h
    let := Fintype.ofEquiv B e.symm
    have k := ih (fun v => f (e v)) (fun v => h (e v))
    rw [← e.sum_comp m]
    convert k.rename (Equiv.sigmaCongrLeft e) using 1
    funext x
    rw [← e.prod_comp]
    rfl
  · intro I _ f m h
    have : IsEmpty (Σ v, I v) := ⟨fun p => p.1.elim⟩
    apply of_layout (a := .unit) (Equiv.equivEmpty _)
    exact ⟨0, Nat.zero_le _, by simpa using (Net.empty (F := F))⟩
  · intro V _ ih I _ f m h
    have k := ih (fun v => f (some v)) (fun v => h (some v))
    rw [Fintype.sum_option]
    convert ((h none).parallel k).rename (optionSlots I) using 1
    funext x
    rw [Fintype.prod_option]
    rfl

/-- Enable a factor with one control bit. On the inactive branch its
weight is one, independently of its private assignments. -/
theorem branch {F I : Type} [Field F] [Fintype I] {f : (I → Bool) → F} {m : ℕ}
    (h : Weight F f m) :
    Weight F (fun x : Unit ⊕ I → Bool => if x (.inl ()) then f (x ∘ Sum.inr) else 1)
      (1000 * (m + Fintype.card I + 1)) := by
  have hf (b : Unit → Bool) :
      Weight F (fun x => if b () then f x else 1) (m + Fintype.card I) := by
    by_cases hb : b () = true
    · simpa [hb] using h.mono (Nat.le_add_right m (Fintype.card I))
    · intro a i
      obtain ⟨v, hv, hs⟩ := DNet.discard F a
      refine ⟨v, ?_, ?_⟩
      · rw [Fintype.card_congr i, card_slots]
        omega
      · simpa [hb] using hs
  apply (switch _ hf).mono
  simp [switchCost, localCost]
  omega

end Weight
end OAI.LinearAlgebra.MatrixExponent.Install
end

section
/-!
# Efficient high-arity tables

A diagram may use a high-arity table if its scalar entries have a
trivalent realization of size quasilinear in its arity. The processor
needs only a circuit description for this table.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install
variable {F : Type} [Field F] {a b : Wire}

def arity (T : Table F) : ℕ := wd T.1 + wd T.2.1

def Cheap (F : Type) [Field F] (K q : ℕ) : Set (Table F) :=
  {T | ∃ m ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + arity T)) ^ q, Net F T.1 T.2.1 T.2.2 m}

abbrev PortsOf (T : Table F) := slots T.1 ⊕ slots T.2.1

def weight (T : Table F) (s : PortsOf T → Bool) : F :=
  T.2.2 ((bits T.1).symm (s ∘ Sum.inl)) ((bits T.2.1).symm (s ∘ Sum.inr))

private theorem of_net {k : Val a → Val b → F} {m : ℕ} (h : Net F a b k m) :
    Weight F (weight ⟨a, b, k⟩) (m + wd b) := by
  have t := ((h.par (Tagged.cap b)).pre (.assoc a b b)).post (.swap _ _)
  apply Weight.of_layout (a := .pair a b) (.refl _)
  refine ⟨m + wd b, le_rfl, ?_⟩
  convert t.trace using 1
  funext x y
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change k ((bits a).symm (bits a x.1)) ((bits b).symm (bits b x.2)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- A common overhead bound for each argument and vertex. -/
def rate (K q D : ℕ) := 2 + K * (1 + Nat.clog 2 (1 + D)) ^ q

theorem weight_cheap {T : Table F} {K q D : ℕ} (hd : arity T ≤ D)
    (ht : arity T ≤ 3 ∨ T ∈ Cheap F K q) :
    Weight F (weight T) ((1 + arity T) * rate K q D) := by
  have hi : wd T.2.1 ≤ arity T := Nat.le_add_left _ _
  rcases ht with ht | ⟨m, hm, hn⟩
  · refine (of_net (Net.table _ _ T.2.2 ht)).mono ?_
    unfold rate
    exact (Nat.add_le_add_left hi 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine (of_net hn).mono ?_
    calc
      _ ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + arity T)) ^ q + arity T := Nat.add_le_add hm hi
      _ ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + D)) ^ q + arity T := by gcongr
      _ ≤ _ := by unfold rate; ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-!
# Arithmetic on count fields in public reports

A fixed nonnegative linear combination of input bits requires only
linear work times the register width. The output is modulo the size
of the register. Comparisons below require explicit no-overflow bounds.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install Coloring
variable {F I J : Type} [Field F] {w m n : ℕ}

def digits (w k : ℕ) : slots (word w) → Bool := (Control.decode w).symm (Fin.ofNat (2 ^ w) k)

def Register (F : Type) [Field F] (w : ℕ) (f : (I → Bool) → ℕ) (m : ℕ) :=
  BNet F (fun x => digits w (f x)) m

namespace Register

variable {f : (I → Bool) → ℕ}

theorem mono (h : Register F w f m) (le : m ≤ n) : Register F w f n := BNet.mono h le

theorem rename (h : Register F w f m) (e : I ≃ J) :
    Register F w (fun x => f (x ∘ e)) m := BNet.rename h e (.refl _)

theorem const [Fintype I] (k : ℕ) :
    Register F w (fun _ : I → Bool => k) (Fintype.card I + 16 * w) := by
  have h : Depends (fun _ : I → Bool => digits w k) 0 :=
    fun _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
  simpa [Register, localCost] using h.bnet F

private theorem of_bit (k : ℕ) :
    Register F w (fun x : Unit → Bool => if x () then k else 0) (1 + 34 * w) := by
  have h : Depends (fun x : Unit → Bool => digits w (if x () then k else 0)) 1 := by
    intro i
    exact ⟨{()}, by simp, fun x y h => by simp only [h () (by simp)]⟩
  simpa [Register, localCost] using h.bnet F

theorem add_disjoint [Fintype I] [Fintype J] {g : (J → Bool) → ℕ}
    (h : Register F w f m) (k : Register F w g n) :
    Register F w (fun x => f (x ∘ Sum.inl) + g (x ∘ Sum.inr)) (m + n + 10000 * (1 + w)) := by
  have hb := (BNet.parallel h k).comp (numeric_add F w)
  unfold Register
  convert hb using 1
  funext x
  let i := f (x ∘ Sum.inl)
  let j := g (x ∘ Sum.inr)
  change digits w (i + j) = (Control.decode w).symm
    (Control.decode w (digits w i) + Control.decode w (digits w j))
  simp only [digits, Equiv.apply_symm_apply]
  exact congrArg _ (Fin.ext (Nat.add_mod i j (2 ^ w)))

private def optionEquiv (I : Type) : Unit ⊕ I ≃ Option I :=
  ⟨Sum.elim (fun _ => none) some, fun x => x.elim (.inl ()) Sum.inr,
    by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩

theorem weighted [Fintype I] (F : Type) [Field F] (w : ℕ) (k : I → ℕ) :
    Register F w (fun x => ∑ i, if x i then k i else 0)
      (20000 * (1 + Fintype.card I) * (1 + w)) := by
  classical
  revert I
  apply Fintype.induction_empty_option
  · intro A B _ e ih k
    let _ := Fintype.ofEquiv B e.symm
    rw [← Fintype.card_congr e]
    convert (ih (k ∘ e)).rename e using 1
    funext x
    rw [← e.sum_comp]
    rfl
  · intro k
    simp only [Fintype.sum_empty]
    exact (const 0).mono (by simp; omega)
  · intro I _ ih k
    have h := ((of_bit (F := F) (w := w) (k none)).add_disjoint (ih (k ∘ some))).rename (optionEquiv I)
    simp_rw [Fintype.sum_option]
    apply h.mono
    rw [Fintype.card_option]
    ring_nf
    omega

theorem less [Fintype I] {g : (I → Bool) → ℕ}
    (h : Register F w f m) (k : Register F w g n)
    (hf : ∀ x, f x < 2 ^ w) (hg : ∀ x, g x < 2 ^ w) :
    BNet F (fun x (_ : Unit) => decide (f x < g x)) (5 * Fintype.card I + m + n + 1000 * (1 + w)) := by
  have hb := (BNet.pair h k).comp (numeric_lt F w)
  convert hb using 1
  funext x i
  change _ = decide (Control.decode w (digits w (f x)) < Control.decode w (digits w (g x)))
  simp only [digits, Equiv.apply_symm_apply]
  change _ = decide (f x % 2 ^ w < g x % 2 ^ w)
  rw [Nat.mod_eq_of_lt (hf x), Nat.mod_eq_of_lt (hg x)]

end Register
end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-! # Addresses in a concatenation of variable-width records -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Finset
variable {J : Type} [Fintype J] [LinearOrder J] (w : J → ℕ)

/-- Zero-based start position in the concatenation. -/
def start (j : J) := ∑ i ∈ univ.filter (fun i => i < j), w i

theorem start_le (j : J) (s : Finset J) (h : ∀ i ≤ j, i ∈ s) :
    start w j + w j ≤ ∑ i ∈ s, w i := by
  let t := univ.filter (fun i => i < j)
  have ht : insert j t ⊆ s := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact h _ le_rfl
    · exact h i (mem_filter.mp hi).2.le
  have hh := sum_le_sum_of_subset (f := w) ht
  rw [sum_insert (by simp [t])] at hh
  exact (Nat.add_comm _ _).le.trans hh

theorem start_left (i j : J) (h : i < j) : start w i + w i ≤ start w j :=
  start_le w i _ (fun _ hk => mem_filter.mpr ⟨mem_univ _, hk.trans_lt h⟩)

theorem serial_rank {t : ℕ} (ht : Fintype.card (Lex (Σ i, Fin (w i))) = t)
    (s : Lex (Σ i, Fin (w i))) :
    ((Fintype.orderIsoFinOfCardEq _ ht).symm s).val = start w s.1 + s.2.val := by
  let f (p : Lex (Σ i, Fin (w i))) : Fin t := ⟨start w p.1 + p.2.val, by
    have h := start_le w p.1 univ (fun _ _ => mem_univ _)
    have he : ∑ i, w i = t := by simpa using ht
    exact (Nat.add_lt_add_left p.2.isLt _).trans_le (h.trans_eq he)⟩
  have hm : StrictMono f := by
    intro p q hp
    rcases Sigma.Lex.lt_def.mp hp with hl|⟨he, hl⟩
    · exact ((Nat.add_lt_add_left p.2.isLt _).trans_le (start_left w _ _ hl)).trans_le
        (Nat.le_add_right _ _)
    · obtain ⟨i, u⟩ := p
      obtain ⟨j, v⟩ := q
      change i = j at he
      subst j
      exact Nat.add_lt_add_left hl _
  have hs := (Fintype.bijective_iff_injective_and_card f).2 ⟨hm.injective, by simpa using ht⟩
  rw [Subsingleton.elim (Fintype.orderIsoFinOfCardEq _ ht).symm
    (StrictMono.orderIsoOfSurjective f hm hs.2)]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dictionary -/
/-!
# Compact initial stacks

Use one product table at each original station in each block. Keep all
old wires, including loops, and expose the copies in the original order.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Finset Packing Transcript
open scoped Classical

variable {F : Type} [Field F] {a b : Wire} {h u n : ℕ}

abbrev tensor (B : Table F) (u : ℕ) : Table F :=
  ⟨copies B.1 u, copies B.2.1 u, fun x y => ∏ i : Fin u,
    B.2.2 ((bits B.1).symm (fun k => bits (copies B.1 u) x ((Diagonal.port B.1 u).symm (i, k))))
      ((bits B.2.1).symm (fun k => bits (copies B.2.1 u) y ((Diagonal.port B.2.1 u).symm (i, k))))⟩

def pin (B : Table F) (u : ℕ) : Ports (tensor B u) ≃ Fin u × Ports B :=
  ((Diagonal.port B.1 u).sumCongr (Diagonal.port B.2.1 u)).trans
    (Equiv.prodSumDistrib _ _ _).symm

theorem sample_tensor (B : Table F) (u : ℕ) (z : Ports (tensor B u) → Bool) :
    sample (tensor B u) z = ∏ i : Fin u, sample B (fun p => z ((pin B u).symm (i, p))) := by
  unfold sample tensor
  simp only [Equiv.apply_symm_apply]
  rfl

variable (G : Diagram F a b) (c : Cell h × Fin u ≃ Fin n)

private def unpack (W : G.V → Wire) :
    (Σ v : Cell h × G.V, slots (copies (W v.2) u)) ≃
      (Σ v : (Cell h × Fin u) × G.V, slots (W v.2)) where
  toFun q :=
    let p := Diagonal.port (W q.1.2) u q.2
    ⟨((q.1.1, p.1), q.1.2), p.2⟩
  invFun q := ⟨(q.1.1.1, q.1.2), (Diagonal.port (W q.1.2) u).symm (q.1.1.2, q.2)⟩
  left_inv q := by simp
  right_inv q := by obtain ⟨⟨⟨i, t⟩, v⟩, k⟩ := q; simp

abbrev gathered : Diagram F (copies a n) (copies b n) where
  V := Cell h × G.V
  E := (G.replicate c).E
  table v := tensor (G.table v.2) u
  src := (unpack G (fun v => (G.table v).1)).trans (G.replicate c).src
  dst := (unpack G (fun v => (G.table v).2.1)).trans (G.replicate c).dst

private theorem gather_src (i : Cell h) (t : Fin u) (v : G.V) (p : slots (G.table v).1) :
    (gathered G c).src ⟨(i, v), (Diagonal.port (G.table v).1 u).symm (t, p)⟩ =
      (G.replicate c).src ⟨((i, t), v), p⟩ := by simp [gathered, unpack, Equiv.trans_apply]

private theorem gather_dst (i : Cell h) (t : Fin u) (v : G.V) (p : slots (G.table v).2.1) :
    (gathered G c).dst ⟨(i, v), (Diagonal.port (G.table v).2.1 u).symm (t, p)⟩ =
      (G.replicate c).dst ⟨((i, t), v), p⟩ := by simp [gathered, unpack, Equiv.trans_apply]

private theorem vertex_gathered (x : Val (copies a n)) (y : Val (copies b n))
    (z : (G.replicate c).E → Bool) (i : Cell h) (v : G.V) :
    (gathered G c).vertex x y z (i, v) = ∏ t, (G.replicate c).vertex x y z ((i, t), v) := by
  unfold Diagram.vertex
  dsimp only [gathered, tensor]
  simp only [Equiv.apply_symm_apply]
  refine prod_congr rfl fun t _ => ?_
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext p
  · exact congrArg _ (gather_src G c i t v p)
  · exact congrArg _ (gather_dst G c i t v p)

theorem eval_gathered : (gathered G c).eval = (G.replicate c).eval := by
  funext x y
  unfold Diagram.eval
  refine sum_congr rfl fun z _ => ?_
  simp only [Fintype.prod_prod_type, vertex_gathered]
  exact prod_congr rfl fun _ _ => prod_comm

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

section
/-!
# Sorting services for the diagonal descent

Large sorting tables are permitted only if their entries themselves
have efficient trivalent realizations. Column sorting lifts both kinds
of network while charging each layer for every constituent short sort.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

variable (F : Type) [Field F]

def Fast (a : Wire) [L : LinearOrder (Val a)] : Prop :=
  DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) (10000 * (wd a + 1))

theorem select_net (a : Wire) :
    DNet F (.pair (.pair a a) .bit) a (fun x => if x.2 then x.1.1 else x.1.2) (10 * wd a + 2) := by
  obtain ⟨f, hf, _⟩ := Rewire.exists_of_width (a := a) (b := word (wd a)) (wd_word _).symm
  obtain ⟨g, hg, he⟩ := hf.inverse
  have k := ((selectWord F (wd a)).pre ((hf.par hf).par (.id _))).post hg
  convert k using 1
  funext ⟨⟨x, y⟩, b⟩
  cases b <;> exact (he _ _).mp rfl

variable (a : Wire) [LinearOrder (Val a)]

theorem Fast.exchange (h : Fast F a) :
    DNet F (.pair a a) (.pair a a) (fun x => (min x.1 x.2, max x.1 x.2)) (11000 * (wd a + 1)) := by
  have lo := select_net F a
  have hi := lo.pre ((Rewire.swap a a).par (.id .bit))
  have k := ((DNet.id F (.pair a a)).pair h).comp (lo.pair hi)
  convert k.mono (n := 11000 * (wd a + 1)) (by simp only [wd]; omega) using 1
  funext ⟨x, y⟩
  by_cases hh : x < y
  · simp [hh, min_eq_left hh.le, max_eq_right hh.le]
  · simp [hh, min_eq_right (le_of_not_gt hh), max_eq_left (le_of_not_gt hh)]

def sorter (j : ℕ) : Table F :=
  ⟨tree j a, tree j a, fun x y => if sortTree j x = y then 1 else 0⟩

@[simp] theorem arity_sorter (j : ℕ) : Processor.arity (sorter F a j) = 2 * 2 ^ j * wd a := by
  simp [Processor.arity, sorter, wd_tree]
  ring

theorem sort_cheap (hf : Fast F a) (j : ℕ) (hb : 1 ≤ wd a) :
    sorter F a j ∈ Processor.Cheap F 50000 2 := by
  obtain ⟨m, hm, h⟩ := sortTree_net (Fast.exchange F a hf) j
  refine ⟨m, ?_, h⟩
  simp only [arity_sorter]
  have hj : j ≤ Nat.clog 2 (1 + 2 * 2 ^ j * wd a) := by
    calc
      _ = Nat.clog 2 (2 ^ j) := (Nat.clog_pow 2 j (by decide)).symm
      _ ≤ _ := Nat.clog_mono_right 2 (by have := Nat.le_mul_of_pos_right (2 * 2 ^ j) hb; omega)
  calc
    _ ≤ 2 ^ j * (j + 1) ^ 2 * (50000 * wd a) := hm.trans (by gcongr; omega)
    _ = (2 ^ j * wd a) * 50000 * (1 + j) ^ 2 := by ring
    _ ≤ _ := by gcongr; nlinarith [Nat.zero_le (2 ^ j)]

/-- Lift cheap sorting gates of short length to a whole long sort. -/
theorem sort_wide (hf : Fast F a) (j l D k : ℕ) (hb : 1 ≤ wd a) (hj : 2 ≤ j)
    (harity : 2 * 2 ^ j * wd a ≤ D) (hl : 2 ^ k * (j + l - 2) ≤ 3 ^ k * (j - 2)) :
    DWide F D (Processor.Cheap F 50000 2) (tree (j + l) a) (tree (j + l) a)
      (sortTree (j + l)) (4 ^ k * (2 ^ l * (1 + 2 * 2 ^ j * wd a))) := by
  have h : DWide F D (Processor.Cheap F 50000 2) (tree j a) (tree j a)
      (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    have ha := arity_sorter F a j
    change wd (tree j a) + wd (tree j a) = _ at ha
    rw [← ha]
    exact ⟨_, le_rfl, Wide.table _ _ _ (ha.trans_le harity) (.inr (sort_cheap F a hf j hb))⟩
  exact (DWide.columnModel F D (Processor.Cheap F 50000 2)).sort_lift_iterate hj k hl (h.many (2 ^ l))

theorem sort_trivalent (hf : Fast F a) (w l m k : ℕ) (hw : 2 ≤ w) (hb : wd a ≤ 4 * w)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hl : 2 ^ k * (w + l - 2) ≤ 3 ^ k * (w - 2)) :
    DNet F (tree (w + l) a) (tree (w + l) a)
      (sortTree (w + l)) (4 ^ k * (2 ^ l * (4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1)))) := by
  have h := Tagged.sort_one tag hb hf
  let n := 4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1)
  have many (t : ℕ) : DNet F (copies (tree w a) t) (copies (tree w a) t)
      (mapCopies (sortTree w) t) (t * n) := by
    induction t with
    | zero => exact ⟨0, Nat.zero_le _, Net.empty⟩
    | succ t ih => rw [Nat.succ_mul, Nat.add_comm (t * n)]; exact h.par ih
  exact Columns.sort_lift_iterate hw k hl (many (2 ^ l))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# A trivalent network with its exterior bits held fixed

Use two host positions per original station. One holds all copies
in the current block, the other holds their exterior ends. The
frozen charge is exactly the number of exterior bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Classical Finset Packing Rounds.Stack

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private theorem other_other (e : G.End) : other G (other G e) = e := by
  rcases e with (i|e)|(i|e) <;> rfl

def near (v : G.V) : Finset G.V :=
  insert v ((univ.filter (fun e => G.station e = v)).image (fun e => G.station (other G e)))

theorem near_symm (v w : G.V) (h : w ∈ near G v) : v ∈ near G w := by
  simp only [near, mem_insert, mem_image, mem_filter, mem_univ, true_and] at h ⊢
  rcases h with rfl|⟨e, hv, hw⟩
  · exact .inl rfl
  · exact .inr ⟨other G e, hw, by rw [other_other, hv]⟩

theorem card_near (v : G.V) : (near G v).card ≤ G.arity v + 1 := by
  rw [← G.degree, Fintype.card_subtype]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

theorem target_mem (e : G.E) : G.target e ∈ near G (G.source e) :=
  mem_insert_of_mem (mem_image.mpr ⟨.inl (.inr e), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)

def adjacent (v : G.V × Bool) := (near G v.1) ×ˢ (univ : Finset Bool)

theorem adj_symm (v w) (h : w ∈ adjacent G v) : v ∈ adjacent G w :=
  mem_product.mpr ⟨near_symm G _ _ (mem_product.mp h).1, mem_univ _⟩

theorem adj_size (ht : G.Trivalent) (v) : (adjacent G v).card ≤ 8 := by
  rw [adjacent, card_product, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 ((card_near G v.1).trans (Nat.add_le_add_right (ht v.1) 1))

abbrev Outer (a b : Wire) := slots a ⊕ slots b

def fringe (a b : Wire) : Fringe a b (Outer a b) where
  tensor := id
  charge _ := 1
  cover t := by simp
  scale := 1
  pos := zero_lt_one
  le := le_rfl

theorem fringe_total (a b : Wire) : (fringe a b).Z = wd a + wd b := by
  simp [Fringe.Z, Fringe.reserve, fringe, Outer]

variable [Field F] {h n u : ℕ} (c : Cell h × Fin u ≃ Fin n)

def locate (s : Bool) (v : (gathered G c).V) : (G.V × Bool) × Cell h := ((v.2, s), v.1)

def groups : HostNet F (fringe (copies a n) (copies b n)) h u where
  diagram := gathered G c
  V := G.V × Bool
  E := G.E × Cell h
  src e := (G.source e.1, false)
  dst e := (G.target e.1, false)
  ix := Prod.snd
  units := {
    place := locate G c false
    bits := (Equiv.prodComm _ _).trans (Equiv.prodAssoc _ _ _).symm
    left := fun ⟨_, _⟩ => rfl
    right := fun ⟨_, _⟩ => rfl }
  park := locate G c true ∘ portEnd (gathered G c)
  frozen p := p.2 = true
  N := adjacent G
  C := adjacent G
  ns := adj_symm G
  cs := adj_symm G
  sub _ := Subset.rfl
  kept _ := rfl
  core _ := ⟨Bool.false_ne_true, Bool.false_ne_true⟩
  edge e := mem_product.mpr ⟨target_mem G e.1, mem_univ _⟩
  tether _ := ⟨Bool.false_ne_true, rfl, mem_product.mpr ⟨mem_insert_self _ _, mem_univ _⟩⟩

private theorem arity_sum (ht : G.Trivalent) (s : Bool) (v : (G.V × Bool) × Cell h) :
    push (locate G c s) (fun i => ((gathered G c).arity i : ℝ)) v ≤
      if s = v.1.2 then 3 * u else 0 := by
  have bound (i : (gathered G c).V) : ((gathered G c).arity i : ℝ) ≤ 3 * u := by
    have he : (gathered G c).arity i = u * G.arity i.2 := by
      simp only [Diagram.arity, wd_copies, mul_add]
    rw [he, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ht i.2)) (Nat.cast_nonneg _)
  refine (push_le_push _ bound v).trans ?_
  unfold push
  change (∑ i : Cell h × G.V, @ite ℝ (((i.2, s), i.1) = v) (propDecidable _) (3 * u) 0) ≤ _
  obtain ⟨⟨z, r⟩, i⟩ := v
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  by_cases eq : s = r <;> simp [eq, ite_and]

theorem bounded (ht : G.Trivalent) : (groups G c).Bounded 8 8 (3 * u) := by
  refine ⟨adj_size G ht, adj_size G ht, fun v i => ?_⟩
  rw [(groups G c).load_eq (v, i)]
  simp only [show (groups G c).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero]
  change push (locate G c false) _ (v, i) +
    1 * push (locate G c true ∘ portEnd (gathered G c)) (fun _ => 1) (v, i) ≤ _
  rw [one_mul, ← port_load]
  have h₁ := arity_sum G c ht false (v, i)
  have h₂ := arity_sum G c ht true (v, i)
  rw [site_arity] at h₂
  refine (add_le_add h₁ ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h₂)).trans_eq ?_
  cases v.2 <;> simp

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

section
/-!
# Sorting on the exceptional length sequence

One version uses trivalent tables and pays for the exceptional tag
verifier. The other uses cheap sorting tables of bounded arity and has
a constant cost per bit. All exponents below refer to bit lengths.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter

variable {F : Type} [Field F]

/-- One cost measured in two models at the same length. -/
def Service (F : Type) [Field F] (w : ℕ) (C : ℝ) (a b : Wire)
    (k : Val a → Val b → F) (budget : ℕ) : Prop :=
  (∃ v, Net F a b k v ∧ (v : ℝ) ≤ C * budget) ∧
    ∃ s ≤ budget, Wide F (2 ^ (w / 2)) (Processor.Cheap F 50000 2) a b k s

theorem arity_cap (w : ℕ) : (2 ^ (w / 2)) ^ 2 ≤ 2 ^ w := by
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  omega

private theorem row_cap {w : ℕ} (hw : 64 ≤ w) : 8 * w ≤ 2 ^ (w / 4) := by
  have aux (n : ℕ) (hn : 16 ≤ n) : 32 * (n + 1) ≤ 2 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k _ ih => rw [pow_succ]; omega
  have := aux (w / 4) (by omega)
  omega

theorem cheap_arity {w b : ℕ} (hw : 64 ≤ w) (hb : b ≤ 4 * w) :
    2 * 2 ^ (w / 4) * b ≤ 2 ^ (w / 2) := by
  calc
    _ ≤ 2 ^ (w / 4) * (8 * w) := by
      rw [show 2 * 2 ^ (w / 4) * b = 2 ^ (w / 4) * (2 * b) by ring]
      exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 ^ (w / 4) * 2 ^ (w / 4) := Nat.mul_le_mul_left _ (row_cap hw)
    _ ≤ _ := by rw [← pow_add]; apply Nat.pow_le_pow_right (by decide); omega

/-- Four to the sixth is an upper bound on the number of layers for
height ratios up to eight. -/
theorem sort_service {a : Wire} [LinearOrder (Val a)] (hf : Fast F a) {w j m : ℕ} {C : ℝ} (hw : 64 ≤ w) (hj : w ≤ j) (hj' : j ≤ 2 * w)
    (hb : 1 ≤ wd a) (hb' : wd a ≤ 4 * w) (hC : 1 ≤ C)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hc : (m : ℝ) ≤ C * (2 : ℝ) ^ w * w) :
    Service F w C (tree j a) (tree j a) (sorter F a j).2.2 (10 ^ 12 * 2 ^ j * w) := by
  have hp (k : ℕ) (hk : k ≤ j) : 2 ^ (j - k) * 2 ^ k = (2 ^ j : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  constructor
  · have ht := sort_trivalent F a hf w (j - w) m 2 (by omega) hb' tag (by omega)
    rw [Nat.add_sub_of_le hj] at ht
    obtain ⟨v, hv, hv'⟩ := ht
    refine ⟨v, hv', ?_⟩
    have hp' : (2 : ℝ) ^ (j - w) * 2 ^ w = 2 ^ j := by exact_mod_cast hp w hj
    have hs : (w + 10000 * (wd a + 1) + 1 : ℕ) ≤ C * (50000 * (w : ℝ)) := by
      have : w + 10000 * (wd a + 1) + 1 ≤ 50000 * w := by omega
      exact (show (w + 10000 * (wd a + 1) + 1 : ℕ) ≤ 50000 * (w : ℝ) by exact_mod_cast this).trans
        (le_mul_of_one_le_left (by positivity) hC)
    calc
      _ ≤ (4 : ℝ) ^ 2 * (2 ^ (j - w) * (4 * m + 10000 * 2 ^ w * (w + 10000 * (wd a + 1) + 1 : ℕ))) := by exact_mod_cast hv
      _ ≤ 4 ^ 2 * (2 ^ (j - w) * (4 * (C * 2 ^ w * w) + 10000 * 2 ^ w * (C * (50000 * w)))) := by gcongr
      _ = C * (8000000064 * 2 ^ j * w) := by rw [← hp']; ring
      _ ≤ _ := by push_cast; gcongr; norm_num
  · have hle : w / 4 ≤ j := by omega
    have ht := sort_wide F a hf (w / 4) (j - w / 4) (2 ^ (w / 2)) 6 hb (by omega)
      (cheap_arity hw hb') (by omega)
    rw [Nat.add_sub_of_le hle] at ht
    obtain ⟨v, hv, hv'⟩ := ht
    refine ⟨v, hv.trans ?_, hv'⟩
    have hs : 1 + 2 * 2 ^ (w / 4) * wd a ≤ 9 * 2 ^ (w / 4) * w := by
      have : 0 < 2 ^ (w / 4) := by positivity
      nlinarith
    calc
      _ ≤ 4 ^ 6 * (2 ^ (j - w / 4) * (9 * 2 ^ (w / 4) * w)) := by gcongr
      _ = (4 ^ 6 * 9) * 2 ^ j * w := by rw [← hp _ hle]; ring
      _ ≤ _ := by gcongr; norm_num

theorem frequent_tags (bad : ¬ Tagged.Hard F) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ w : ℕ in atTop, ∃ m, Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m ∧
      (m : ℝ) ≤ (w : ℝ) ^ ε * (2 : ℝ) ^ w * w := by
  by_contra! h
  refine bad ⟨ε, hε, ?_⟩
  filter_upwards [h] with w hw m hm
  simpa only [mul_comm, mul_left_comm, mul_assoc] using (hw m hm).le

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-! # Substituting short or high-arity sorts on the same graph -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Finset

variable {F : Type} [Field F] {a b : Wire} {w : ℕ} {C : ℝ}

theorem Service.mono {k : Val a → Val b → F} {m n : ℕ}
    (h : Service F w C a b k m) (hmn : m ≤ n) (hc : 0 ≤ C) : Service F w C a b k n := by
  obtain ⟨⟨v, hv, hcost⟩, s, hs, hw⟩ := h
  exact ⟨⟨v, hv, hcost.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hc)⟩, s, hs.trans hmn, hw⟩

def SortTables (F : Type) [Field F] (w : ℕ) : Set (Table F) :=
  {T | ∃ (j : ℕ) (a : Wire) (_ : LinearOrder (Val a)), Fast F a ∧
    w ≤ j ∧ j ≤ 2 * w ∧ w ≤ wd a ∧ wd a ≤ 4 * w ∧ T = sorter F a j}

/-- Short tables have a pointwise trivalent simulation. Long sorts
use a tag verifier at an exceptional height. -/
def Allowed (F : Type) [Field F] (w : ℕ) : Set (Table F) :=
  SortTables F w ∪ {T | T ∈ Processor.Cheap F 50000 2 ∧
    Processor.arity T ≤ 2 ^ ((Nat.clog 2 w) ^ 3) ∧ Processor.arity T ≤ 2 ^ (w / 2)}

theorem sort_allowed : SortTables F w ⊆ Allowed F w := fun _ h => Or.inl h

theorem service_of_diagram (G : Diagram F a b) (cost : G.V → ℕ)
    (h : ∀ v, Service F w C (G.table v).1 (G.table v).2.1 (G.table v).2.2 (cost v)) :
    Service F w C a b G.eval (∑ v, cost v) := by
  classical
  constructor
  · choose v hv hcost using fun i => (h i).1
    refine ⟨∑ i, v i, Diagram.realize (Net F) Net.empty Net.par Net.pre Net.post Net.trace G v hv, ?_⟩
    simp only [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun i _ => hcost i
  · choose s hs hw using fun i => (h i).2
    exact ⟨∑ i, s i, sum_le_sum (fun i _ => hs i),
      Diagram.realize _ Wide.empty Wide.par Wide.pre Wide.post Wide.trace G s hw⟩

/-- The one-time length overhead is avoided by padding full sorting
vertices to at least `2^w` records of at least `w` bits. -/
theorem expand {u v m : ℕ} {k : Val a → Val b → F} (hw : 64 ≤ w) (hC : 1 ≤ C)
    (tag : Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) m)
    (hc : (m : ℝ) ≤ C * (2 : ℝ) ^ w * w)
    (hl : ((2 + (Nat.clog 2 w) ^ 3) ^ 2 : ℕ) ≤ C)
    (h : Wide F u (Allowed F w) a b k v) : Service F w C a b k (10 ^ 12 * v) := by
  have table (T : Table F) (ht : Processor.arity T ≤ 3 ∨ T ∈ Allowed F w) :
      Service F w C T.1 T.2.1 T.2.2 (10 ^ 12 * (1 + Processor.arity T)) := by
    rcases ht with ht | ⟨j, b, _, hf, hj, hj', hb, hb', rfl⟩ | ⟨hcheap, hsmall, hD⟩
    · have hk := Net.table (F := F) T.1 T.2.1 T.2.2 ht
      have hu : 3 ≤ 2 ^ (w / 2) := by
        have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ w / 2 by omega)
        omega
      obtain ⟨s, hs, h⟩ := hk.includeWide (L := Processor.Cheap F 50000 2) hu
      have h' : Service F w C T.1 T.2.1 T.2.2 4 := ⟨⟨1, hk, by norm_num; linarith⟩, s, hs, h⟩
      exact h'.mono (by omega) (by linarith)
    · refine (sort_service hf hw hj hj' (by omega) hb' hC tag hc).mono ?_ (by linarith)
      rw [arity_sorter, mul_assoc (10 ^ 12)]
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul_left (2 ^ j) hb
      rw [mul_assoc 2]
      omega
    · let n := Processor.arity T
      have hlog : Nat.clog 2 (1 + n) ≤ (Nat.clog 2 w) ^ 3 + 1 := by
        apply (Nat.clog_le_iff_le_pow (by decide)).mpr
        rw [pow_succ]
        have := Nat.two_pow_pos ((Nat.clog 2 w) ^ 3)
        omega
      obtain ⟨v, hv, hnet⟩ := show T ∈ Processor.Cheap F 50000 2 from hcheap
      refine ⟨⟨v, hnet, ?_⟩, 1 + n, by omega, Wide.table _ _ _ hD (.inr hcheap)⟩
      have hv' : v ≤ 10 ^ 12 * (1 + n) * ((2 + (Nat.clog 2 w) ^ 3) ^ 2) := calc
        _ ≤ (1 + n) * 50000 * (1 + Nat.clog 2 (1 + n)) ^ 2 := hv
        _ ≤ _ := by
          rw [mul_comm (1 + n) 50000]
          apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_right _ (by norm_num)
          · exact Nat.pow_le_pow_left (by omega) 2
      rw [mul_comm C]
      exact (Nat.cast_le.mpr hv').trans (by rw [Nat.cast_mul]; gcongr)
  obtain ⟨G, he, had, hs⟩ := h.diagram
  have hv := service_of_diagram G (fun i => 10 ^ 12 * (1 + G.arity i)) (fun i => table _ (had i).2)
  rw [he, ← mul_sum] at hv
  rw [← hs]
  exact hv

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section
/-!
# Fixed-length simultaneous dictionary lookup

A length cap on the address permits all table values, even zero. The
only additional gate is one sorting relation in the permitted range.
-/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Lookup

variable {F : Type} [Field F] {w u : ℕ}

theorem lookup (a : Wire) (f : Val a → F) (hbig : w ≤ wd a)
    (hsmall : wd a + 1 ≤ 2 * w)
    (harity : 2 * 2 ^ (wd a + 1) * (2 * wd a + 2) ≤ u) (hu : 3 ≤ u) :
    ∃ s ≤ 10000 * 2 ^ (wd a) * (1 + wd a),
      Wide F u (SortTables F w) (tree (wd a) a) .unit
        (fun x _ => ((flatten (wd a) x).map f).prod) s := by
  let t := wd a
  let L := SortTables F w
  let _ := keyOrder a
  let _ := rowOrder a
  obtain ⟨z, hn, hall, he⟩ := sort_dict a (row_query a) (row_key a)
  have hr : wd (row a) = 2 * t + 2 := by simp [wd, t]; omega
  have cmp : Fast F (row a) := (row_compare F a).mono (by rw [hr]; omega)
  have hd : Processor.arity (sorter F (row a) (t + 1)) = 2 * 2 ^ (t + 1) * (2 * t + 2) := by
    rw [arity_sorter, hr]
  have ok : sorter F (row a) (t + 1) ∈ L :=
    ⟨t + 1, row a, inferInstance, cmp, by omega, hsmall, by omega, by omega, rfl⟩
  have hs : DWide F u L (tree (t + 1) (row a)) (tree (t + 1) (row a))
      (sortTree (t + 1)) (1 + 2 * 2 ^ (t + 1) * (2 * t + 2)) := by
    rw [← hd]
    exact ⟨_, le_rfl, Wide.table _ _ _ (hd.trans_le harity) (.inr ok)⟩
  have prep := (queries_net F a t).par (dict_net F a t z)
  have accept := ((DWide.of_dnet hu prep).comp hs).comp (DWide.of_dnet hu (scan_net F a (t + 1)))
  obtain ⟨v, hv, check⟩ := accept
  have pin := Wide.table (K := F) (labels := L) .bit .unit (fun b _ => if b then 1 else 0)
    (show wd .bit + wd .unit ≤ u by simp only [wd]; omega) (.inl (by decide))
  have valid : Wide F u L (.pair (tree t a) (tree t (count a))) .unit
      (fun y _ => if expected a (flatten t y.1) t z = y.2 then 1 else 0) (v + 2) := by
    convert check.comp pin using 1 <;> try rfl
    funext y _
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have eqn : scan a (t + 1) (sortTree (t + 1) (queries a t y.1, dict a t z y.2)) =
        decide (expected a (flatten t y.1) t z = y.2) := by
      unfold scan
      rw [he, fold_dict a (flatten t y.1) t z y.2 true, Bool.true_and]
    simp only [eqn, decide_eq_true_eq]
  obtain ⟨r, hc, weights⟩ := (weights_net F a f t z).includeWide (L := L) hu
  have out := ((valid.par weights).pre (.unit' _)).trace
  refine ⟨v + 2 + r, ?_, ?_⟩
  · have h2 : 0 < 2 ^ t := pow_pos (by decide) _
    simp only [hr, pow_succ] at hv
    change v + 2 + r ≤ 10000 * 2 ^ t * (1 + wd a)
    dsimp only [t] at *
    nlinarith only [h2, hv, hc]
  · simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      t, weight_lookup a f _ z hn hall] using out

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# A common lookup table for partial batches

Reserve one bit of the address as an enable bit. Inactive rows
contribute one and require no inverse, even when table entries vanish.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Classical Finset Install Transcript

variable {F X I R : Type} [Field F] [Fintype X] [Fintype I] [Fintype R]

omit [Fintype X] in
theorem tap_depends {Y : Type} (read : Y → X ⊕ Bool) :
    Depends (fun x => Sum.elim x id ∘ read) 1 := by
  intro i
  cases h : read i with
  | inl t => exact ⟨{t}, by simp, fun x y he => by simp [h, he t (by simp)]⟩
  | inr v => exact ⟨∅, by simp, fun x y _ => by simp [h]⟩

/-- A batch of at most `2^j` independent, partially hardwired calls. -/
theorem dictionary {w j u : ℕ} (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (hI : Fintype.card I < j) (hR : Fintype.card R ≤ 2 ^ j)
    (k : (I → Bool) → F) (r : R → I → X ⊕ Bool) :
    WideWeight F u (SortTables F w)
      (fun x => ∏ p, k (Sum.elim x id ∘ r p))
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let b := word j
  let names : Option I ↪ slots (word j) :=
    (Function.Embedding.nonempty_of_card_le (by simpa using hI)).some
  let row : R ↪ Fin (2 ^ j) := (Function.Embedding.nonempty_of_card_le (by simpa using hR)).some
  let data (p : R) (i : Option I) : X ⊕ Bool := i.elim (.inr true) (r p)
  let taps := Function.extend row
    (fun p => Function.extend names (data p) (fun _ => .inr false)) (fun _ _ => .inr false)
  let f (x : Val (word j)) := if bits b x (names none) then k (fun i => bits b x (names (some i))) else 1
  have all (x : X → Bool) :
      (∏ i : Fin (2 ^ j), f ((bits b).symm (Sum.elim x id ∘ taps i))) =
        ∏ p, k (Sum.elim x id ∘ r p) := by
    rw [← prod_subset (subset_univ (univ.image row))]
    · rw [prod_image row.injective.injOn]
      refine prod_congr rfl fun p _ => ?_
      simp only [f, taps, Equiv.apply_symm_apply, Function.comp_apply,
        row.injective.extend_apply, names.injective.extend_apply, data, Option.elim_none,
        Option.elim_some, Sum.elim_inr, id_eq, ite_true]
      rfl
    · intro i _ hi
      have hn : ¬∃ p, row p = i := by simpa only [mem_image, mem_univ, true_and] using hi
      simp [taps, Function.extend_apply' _ _ _ hn, f]
  have hlookup := lookup (word j) f (w := w) (u := u)
    (by simpa using hj) (by simpa using hj') (by simpa using ha) hu
  rw [wd_word] at hlookup
  obtain ⟨m, hm, hnet⟩ := hlookup
  obtain ⟨L, hL⟩ := Layout.exists_tree (word j) j
  let read : Fin (2 ^ j) × slots (word j) → X ⊕ Bool := Function.uncurry taps
  intro a ix
  have g := (tap_depends read).bnet F a (tree j (word j)) ix L.positions
  obtain ⟨n, hn, net⟩ := DWide.of_dnet (L := SortTables F w) hu g
  refine ⟨n + m, ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, MatrixExponent.card_slots, wd_word, localCost] at hn
    change n ≤ 4 * (Fintype.card X + 34 * (2 ^ j * j)) at hn
    nlinarith only [hn, hm, Nat.zero_le (2 ^ j * j), Nat.zero_le (2 ^ j)]
  · have comp := net.comp hnet
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true] at comp
    convert comp using 1
    funext x _
    rw [← hL, List.map_ofFn, List.prod_ofFn]
    refine (all _).symm.trans ?_
    refine prod_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Layout.read, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Applying any number of beats to the trivalent input

The number of selectors is charged in the smallest bundle units,
independently of how many *bits* each unit carries. Tether names
remain separately recoverable through the preserved fringe.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Packing

variable {F : Type} [Field F] {x y : Wire} {u h : ℕ}

def ordinal (h u : ℕ) : Cell h × Fin u ≃ Fin (2 ^ h * u) :=
  Fintype.equivOfCardEq (by simp [Cell])

abbrev start (G : Diagram F x y) (h u : ℕ) := groups G (ordinal h u)

theorem start_seats (G : Diagram F x y) :
    (start G h u).seats = 2 * Fintype.card G.V * 2 ^ h := by
  change Fintype.card (G.V × Bool) * 2 ^ h = _
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm (Fintype.card G.V)]

theorem start_width (G : Diagram F x y) :
    (start G h u).X = 2 ^ h * u * Fintype.card G.E := by
  change Fintype.card (G.E × Cell h) * u = _
  rw [Fintype.card_prod, card_cell]
  ring

theorem start_exact (G : Diagram F x y) :
    (start G h u).diagram.eval = power G.eval (2 ^ h * u) :=
  (eval_gathered G _).trans (G.eval_replicate _)

theorem reduce {b n e K : ℕ} {ρ C : ℝ} (R : Reduction F 8 3 b n e K ρ C) (hρ : ρ ≤ 1)
    (G : Diagram F x y) (hg : G.Trivalent) (M r a z : ℕ)
    (hsize : Fintype.card G.V + wd x + wd y ≤ M) (hz : 0 < z) (hu : u = b * z)
    (hh : a + n * r ≤ h) (hsl : 12 * K ≤ ρ * (2 : ℝ) ^ r) :
    let d := 2 ^ h * u
    (start G h u).Expands (K * (5 * 2 ^ h * M * b)) (fun Q : HostNet F _ a z =>
      Q.seats ≤ K * (2 * M * 2 ^ h) ∧ Q.Bounded 3 (8 ^ e) (K * (6 * (u : ℝ))) ∧
      Q.X ≤ (d : ℝ) * ((3 + C) * ρ * M + C * (wd x + wd y : ℕ)) ∧
      Q.seats ≤ K * (start G h u).seats ∧ Q.mass ≤ 10 * K * d * M ∧
      (∀ p, Q.past p ≤ 6 * u * K * 2 ^ r) ∧ (start G h u).Tracks Q K) := by
  let d := 2 ^ h * u
  let cap := 10 * K * d * M
  let H := (start G h u).reserve cap (r + 1)
  let L := { (fringe (copies x d) (copies y d)) with cap, discount := r + 1 }
  let σ := ρ * d * M / 2
  have hp := R.factor
  have hc := R.loss
  have hσ : 0 ≤ σ := by unfold σ; positivity
  have hV : Fintype.card G.V ≤ M := by omega
  have hE : Fintype.card G.E ≤ 3 * M := by have := G.volume_trivalent hg; omega
  have hS : H.seats ≤ 2 * M * 2 ^ h := by
    change (start G h u).seats ≤ _
    rw [start_seats]
    gcongr
  have hX : (H.X : ℝ) ≤ d * (3 * M : ℕ) := by
    change ((start G h u).X : ℝ) ≤ _
    rw [start_width, Nat.cast_mul]
    gcongr
  -- Active and frozen charges occupy disjoint sites. Half the slack
  -- suffices for the active part, leaving half for eliminated incidences.
  have reserve : L.reserve ≤ σ := by
    change (cap : ℝ) / (2 : ℝ) ^ (r + 1) ≤ ρ * d * M / 2
    rw [div_le_iff₀ (by positivity), pow_succ]
    have he : 10 * (K : ℝ) ≤ ρ * (2 : ℝ) ^ r := by linarith [Nat.cast_nonneg (α := ℝ) K]
    unfold cap
    push_cast
    linarith only [mul_le_mul_of_nonneg_right he (show (0 : ℝ) ≤ d * M by positivity)]
  have hZ : L.Z + σ ≤ d * (wd x + wd y : ℕ) + ρ * d * M := by
    have he : L.Z = (fringe (copies x d) (copies y d)).Z + L.reserve := by
      unfold Fringe.Z
      rw [show (fringe (copies x d) (copies y d)).reserve = 0 by simp [Fringe.reserve, fringe],
        add_zero]
    rw [he, fringe_total, wd_copies, wd_copies]
    push_cast
    unfold σ at reserve ⊢
    linarith only [reserve]
  have hk : K ≤ 2 ^ r := by
    have : (K : ℝ) ≤ (2 : ℝ) ^ r := calc
      _ ≤ (12 : ℝ) * K := by linarith [Nat.cast_nonneg (α := ℝ) K]
      _ ≤ _ := hsl.trans (mul_le_of_le_one_left (by positivity) hρ)
    exact_mod_cast this
  have hslack : (K : ℝ) * (3 * u) * H.seats ≤ σ * (2 : ℝ) ^ r := calc
    _ ≤ (K : ℝ) * (3 * u) * (2 * M * 2 ^ h : ℕ) := by gcongr
    _ = (12 * K) * (d : ℝ) * M / 2 := by unfold d; push_cast; ring
    _ ≤ (ρ * (2 : ℝ) ^ r) * (d : ℝ) * M / 2 := by gcongr
    _ = _ := by unfold σ; ring
  have enough : H.X + (L.Z + σ) ≤ 5 * (d : ℝ) * M := calc
    _ ≤ (d : ℝ) * (3 * M : ℕ) + (d * (wd x + wd y : ℕ) + ρ * d * M) := add_le_add hX hZ
    _ ≤ (d : ℝ) * (3 * M : ℕ) + (d * (M : ℝ) + 1 * d * M) := by
      have hxy : wd x + wd y ≤ M := by omega
      gcongr
    _ = _ := by push_cast; ring
  have budget : H.X + (L.Z + σ) ≤ ((5 * 2 ^ h * M * b : ℕ) : ℝ) * z :=
    enough.trans_eq (by unfold d; rw [hu]; push_cast; ring)
  have empty : (start G h u).mass = 0 := by
    change ∑ _ : (start G h u).V × Cell h, (0 : ℕ) = 0
    simp
  have hb : H.Bounded 8 8 (3 * u) :=
    (bounded G (ordinal h u) hg).start_budget _ empty cap (r + 1)
  obtain ⟨I, _, Q, num, ev, ok⟩ := R.run H z r a 8 (5 * 2 ^ h * M * b) (3 * u) σ hz hu
    (by linarith [Nat.cast_nonneg (α := ℝ) u]) le_rfl hb hσ hh hk hslack budget
  -- Dropping the reserve preserves every weight and address in each diagram.
  refine ⟨I, inferInstance, fun i => (Q i).reserve 0 0, num, ev, fun i => ?_⟩
  obtain ⟨same, hs, hb, hx, hm, tk⟩ := ok i
  have hcap : (Q i).mass ≤ cap := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (H.mass : ℝ) + 2 * (K : ℝ) * (H.X + (L.Z + σ)) := hm
      _ ≤ 0 + 2 * (K : ℝ) * (5 * (d : ℝ) * M) := by
        rw [show H.mass = 0 from empty, Nat.cast_zero]
        gcongr
      _ = (cap : ℝ) := by unfold cap; push_cast; ring
  have hpast (p : (Q i).V × Cell a) : (Q i).past p ≤ 6 * u * K * 2 ^ r := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ ((K : ℝ) * (3 * u)) * (2 : ℝ) ^ (r + 1) := hb.past _ hcap p
      _ = _ := by push_cast; ring
  refine ⟨same, hs.trans (Nat.mul_le_mul_left K hS),
    (hb.drop_budget _ 0).mono le_rfl le_rfl (by gcongr; norm_num), hx.trans ?_, hs, hcap, hpast, tk⟩
  calc
    _ ≤ ρ * ((d : ℝ) * (3 * M : ℕ)) + C * (d * (wd x + wd y : ℕ) + ρ * d * M) :=
      add_le_add (mul_le_mul_of_nonneg_left hX hp) (mul_le_mul_of_nonneg_left hZ hc)
    _ = _ := by unfold d; push_cast; ring

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

/-!
# Addressing the exterior stacks after contraction

All bits of a stack stay together. The block coordinate is common
and linear. Slot numbers may change with the summand, but they are
relative to the *original* exterior station.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

theorem Preserves.code {F T : Type} {x y : Wire} {L : Fringe x y T} {h a u z K : ℕ}
    {G : HostNet F L h u} {Q : HostNet F L a z}
    (p : G.Preserves Q) (size : Q.seats ≤ K * G.seats) :
    ∃ f : Q.V ↪ G.V × Fin (K * 2 ^ (h - a)), ∀ t, (f (Q.park t).1).1 = (G.park t).1 := by
  obtain ⟨_, _, _, ⟨m, hm, _⟩, B, _, e, he⟩ := p
  by_cases hn : Nonempty G.V
  swap
  · let f : Q.V ↪ G.V × Fin (K * 2 ^ (h - a)) :=
      ⟨fun v => (hn ⟨(e v).1⟩).elim, fun v _ _ => (hn ⟨(e v).1⟩).elim⟩
    exact ⟨f, fun t => (hn ⟨(G.park t).1⟩).elim⟩
  have ha : a ≤ h := by
    have ht := Fintype.card_le_of_surjective m hm
    simpa only [card_cell, Nat.pow_le_pow_iff_right (by decide : 1 < 2)] using ht
  have lim : Fintype.card B ≤ K * 2 ^ (h - a) := by
    unfold seats at size
    rw [Fintype.card_congr e, Fintype.card_prod, show (2 : ℕ) ^ h = 2 ^ (h - a) * 2 ^ a by
      rw [← pow_add, Nat.sub_add_cancel ha]] at size
    have hv : 0 < Fintype.card G.V * 2 ^ a := by
      exact Nat.mul_pos (Fintype.card_pos_iff.mpr hn) (by positivity)
    apply Nat.le_of_mul_le_mul_left _ hv
    simpa only [mul_assoc, mul_left_comm, mul_comm] using size
  obtain ⟨g⟩ : Nonempty (B ↪ Fin (K * 2 ^ (h - a))) := Function.Embedding.nonempty_of_card_le (by simpa)
  exact ⟨e.toEmbedding.trans ((Function.Embedding.refl _).prodMap g), he⟩

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Packing Finset
open scoped Classical

def bit (h u : ℕ) (x y : Wire) :
    ((Cell h × Fin u) × Outer x y) ≃ Outer (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) :=
  ((ordinal h u).prodCongr (.refl _)).trans <|
    (Equiv.prodSumDistrib _ _ _).trans ((Diagonal.port x _).symm.sumCongr (Diagonal.port y _).symm)

variable {F : Type} [Field F] {x y : Wire} {h u a z K : ℕ} (G : Diagram F x y)

private theorem start_locate (side : Bool) (i : Outer x y) (s : Cell h) (t : Fin u) :
    locate G (ordinal h u) side (portEnd (start G h u).diagram (bit h u x y ((s, t), i))) = ((portEnd G i, side), s) := by
  cases i with
  | inl i =>
    let q := (Diagonal.port x (2 ^ h * u)) ((Diagonal.port x (2 ^ h * u)).symm ((ordinal h u) (s, t), i))
    change (((G.src.symm (.inl q.2)).1, side), ((ordinal h u).symm q.1).1) = _
    simp [q, portEnd]
  | inr i =>
    let q := (Diagonal.port y (2 ^ h * u)) ((Diagonal.port y (2 ^ h * u)).symm ((ordinal h u) (s, t), i))
    change (((G.dst.symm (.inl q.2)).1, side), ((ordinal h u).symm q.1).1) = _
    simp [q, portEnd]

theorem start_far (i : Outer x y) (s : Cell h) (t : Fin u) :
    (start G h u).units.place (portEnd (start G h u).diagram (bit h u x y ((s, t), i))) =
      ((portEnd G i, false), s) :=
  start_locate G false i s t

theorem start_park (i : Outer x y) (s : Cell h) (t : Fin u) :
    (start G h u).park (bit h u x y ((s, t), i)) = ((portEnd G i, true), s) :=
  start_locate G true i s t

variable (Q : HostNet F (fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u))) a z)

structure Holders (K : ℕ) where
  block : Cell h →ₗ[ZMod 2] Cell a
  onto : Function.Surjective block
  host : Outer x y → Cell h → Q.V
  core : Outer x y → Cell h → Q.V
  code : Q.V ↪ (G.V × Bool) × Fin (K * 2 ^ (h - a))
  park : ∀ i s t, Q.park (bit h u x y ((s, t), i)) = (host i s, block s)
  tip : ∀ i s t, Q.units.place (portEnd Q.diagram (bit h u x y ((s, t), i))) = (core i s, block s)
  original : ∀ i s, (code (host i s)).1 = (portEnd G i, true)

theorem holders (hu : 0 < u) (same : (start G h u).Preserves Q)
    (size : Q.seats ≤ K * (start G h u).seats) : Nonempty (Holders G Q K) := by
  obtain ⟨code, hcode⟩ := same.code size
  obtain ⟨o, ho, ht, ⟨b, hb, he⟩, _⟩ := same
  let core i s := (o ((portEnd G i, false), s)).1
  let host i s := (o ((portEnd G i, true), s)).1
  have park i s t : Q.park (bit h u x y ((s, t), i)) = (host i s, b s) := by
    rw [ho, Function.comp_apply, start_park]
    exact Prod.ext rfl (he _)
  have tip i s t : Q.units.place (portEnd Q.diagram (bit h u x y ((s, t), i))) = (core i s, b s) := by
    rw [ht, show (start G h u).units.place _ = _ from start_locate G false i s t]
    exact Prod.ext rfl (he _)
  refine ⟨⟨b, hb, host, core, code, park, tip, fun i s => ?_⟩⟩
  have eq := hcode (bit h u x y ((s, ⟨0, hu⟩), i))
  rw [park, start_park] at eq
  exact eq

omit [Field F] in
private theorem original_names (w : G.V) :
    (univ.filter fun i : Outer x y => portEnd G i = w).card ≤ G.arity w := by
  have ha := site_arity G id w
  rw [port_load] at ha
  simp only [Function.id_comp, push, sum_boole, id_eq, sum_ite_eq', mem_univ, ite_true] at ha
  exact_mod_cast le_trans (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)) ha.ge

omit [Field F] in
theorem Holders.names (p : Holders G Q K) (ht : G.Trivalent) (v : Q.V) :
    (univ.filter fun i : Outer x y => ∃ s, p.host i s = v).card ≤ 3 := by
  let w := (p.code v).1.1
  have sub : (univ.filter fun i : Outer x y => ∃ s, p.host i s = v) ⊆
      univ.filter (fun i => portEnd G i = w) := by
    intro i hi
    obtain ⟨s, h⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst ((p.original i s).symm.trans
      (congrArg (fun v => (p.code v).1) h))⟩
  refine (card_le_card sub).trans (le_trans ?_ (ht w))
  exact original_names G w

variable {G Q} {k : ℕ} (p : Holders G Q K)

private theorem Holders.pair (i : Outer x y) (s : Cell h) (t : Fin u) :
    let e := bit h u x y ((s, t), i)
    (start G h u).tip e = (portEnd G i, false) ∧ Q.tip e = p.core i s :=
  ⟨congrArg Prod.fst (start_locate G false i s t), congrArg Prod.fst (p.tip i s t)⟩

/-- All copies of one original input have a short menu of core sites. -/
theorem Holders.reach (hu : 0 < u) (tk : (start G h u).Tracks Q k) (i : Outer x y) :
    (univ.image (p.core i)).card ≤ k * 2 ^ (h - a) := by
  refine (card_le_card ?_).trans (tk.2 (portEnd G i, false))
  intro v hv
  obtain ⟨s, _, rfl⟩ := mem_image.mp hv
  exact (HostNet.mem_reach _ _).mpr ⟨_, p.pair i s ⟨0, hu⟩⟩

/-- At most three original exterior names can originate at each old site. -/
theorem Holders.origins (hg : G.Trivalent) (hu : 0 < u) (tk : (start G h u).Tracks Q k)
    (v : Q.V) :
    (univ.filter fun i : Outer x y => ∃ s, p.core i s = v).card ≤ 3 * k := by
  let names (w : (start G h u).V) := univ.filter fun i : Outer x y => portEnd G i = w.1
  have bound w : (names w).card ≤ 3 := (original_names G w.1).trans (hg _)
  have sub : (univ.filter fun i : Outer x y => ∃ s, p.core i s = v) ⊆
      (Q.reach (start G h u) v).biUnion names := by
    intro i hi
    obtain ⟨s, hs⟩ := (mem_filter.mp hi).2
    have he := p.pair i s ⟨0, hu⟩
    have hit : (portEnd G i, false) ∈ Q.reach (start G h u) v :=
      (HostNet.mem_reach _ _).mpr ⟨_, he.2.trans hs, he.1⟩
    exact mem_biUnion.mpr ⟨_, hit, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum (fun q _ => bound q)).trans ?_))
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (tk.1 v)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact -/
section
/-! # Uniform polynomial bounds with a variable base -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase

structure Poly {I : Type*} (s f : I → ℕ) : Prop where
  two : ∀ i, 2 ≤ s i
  bound : ∃ k : ℕ, ∀ i, f i ≤ s i ^ k

namespace Poly
variable {I : Type*} {s t f g : I → ℕ}

theorem const (h : ∀ i, 2 ≤ s i) (n : ℕ) : Poly s (fun _ => n) :=
  ⟨h, n, fun i => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (h i) n)⟩

theorem of_le (h : ∀ i, 2 ≤ s i) (hf : ∀ i, f i ≤ s i) : Poly s f :=
  ⟨h, 1, by simpa using hf⟩

theorem mono (h : Poly s f) (hg : ∀ i, g i ≤ f i) : Poly s g :=
  let ⟨k, hk⟩ := h.bound
  ⟨h.two, k, fun i => (hg i).trans (hk i)⟩

theorem grow (h : Poly s f) (ht : ∀ i, s i ≤ t i) : Poly t f :=
  let ⟨k, hk⟩ := h.bound
  ⟨fun i => (h.two i).trans (ht i), k, fun i => (hk i).trans (Nat.pow_le_pow_left (ht i) k)⟩

theorem pow_sum {n : ℕ} (h : 2 ≤ n) (i j : ℕ) : n ^ i + n ^ j ≤ n ^ (max i j + 1) := by
  have hi := Nat.pow_le_pow_right (show 0 < n by omega) (le_max_left i j)
  have hj := Nat.pow_le_pow_right (show 0 < n by omega) (le_max_right i j)
  rw [pow_succ]
  exact (Nat.add_le_add hi hj).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ h)

theorem add (h : Poly s f) (h' : Poly s g) : Poly s (fun i => f i + g i) :=
  let ⟨j, hj⟩ := h.bound
  let ⟨k, hk⟩ := h'.bound
  ⟨h.two, max j k + 1, fun i => (Nat.add_le_add (hj i) (hk i)).trans (pow_sum (h.two i) ..)⟩

theorem mul (h : Poly s f) (h' : Poly s g) : Poly s (fun i => f i * g i) :=
  let ⟨j, hj⟩ := h.bound
  let ⟨k, hk⟩ := h'.bound
  ⟨h.two, j + k, fun i => (Nat.mul_le_mul (hj i) (hk i)).trans_eq (pow_add ..).symm⟩

theorem pow (h : Poly s f) (n : ℕ) : Poly s (fun i => f i ^ n) :=
  let ⟨j, hj⟩ := h.bound
  ⟨h.two, j * n, fun i => (Nat.pow_le_pow_left (hj i) n).trans_eq (pow_mul ..).symm⟩

theorem of_exp (h : Poly s (fun i => 2 ^ f i)) : Poly s f :=
  h.mono (fun _ => Nat.lt_two_pow_self.le)

theorem exp_add (h : Poly s (fun i => 2 ^ f i)) (h' : Poly s (fun i => 2 ^ g i)) :
    Poly s (fun i => 2 ^ (f i + g i)) := by
  simpa only [pow_add] using h.mul h'

theorem clog (h : Poly s f) : Poly s (fun i => Nat.clog 2 (f i)) :=
  h.mono (fun _ => (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le)

theorem exp_clog (h : Poly s f) : Poly s (fun i => 2 ^ Nat.clog 2 (f i)) := by
  refine ((h.add (const h.two 1)).mul (const h.two 2)).mono fun i => ?_
  cases he : Nat.clog 2 (f i) with
  | zero => rw [pow_zero]; omega
  | succ k =>
    have ht : ¬ f i ≤ 2 ^ k := fun hn => by
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hn
      omega
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (by omega)

end Poly
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Phase
end

/-! # Circuits for counting marked candidates -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact

open Finset Install Classical
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] {a b M : ℕ}

private theorem countTest (p : ℕ → Prop) (hM : 2 ≤ M) (hJ : Fintype.card J ≤ M ^ 2) :
    BNet F (fun (x : J → Bool) (_ : Unit) => decide (p (univ.filter (fun j => x j = true)).card))
      (M ^ 25) := by
  let w := Nat.log 2 (M ^ 2) + 1
  have hp : M ^ 2 < 2 ^ w := Nat.lt_pow_succ_log_self (by decide) _
  have ht : 2 ^ w ≤ 2 * M ^ 2 := by
    unfold w
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by positivity))
  have hw := (Nat.lt_two_pow_self (n := w)).trans_le ht
  clear_value w
  let f (x : slots (word w) → Bool) (_ : Unit) := decide (p (Control.decode w x).val)
  have hdep : Depends f w := by
    intro i
    exact ⟨univ, by simp, fun x y h => congrArg (fun t => f t i) (funext fun j => h j (mem_univ _))⟩
  have h := BNet.comp (Processor.Register.weighted F w (fun _ : J => 1)) (hdep.bnet F)
  have hs : 20000 * (1 + Fintype.card J) * (1 + w) + (w + localCost w) ≤ M ^ 25 := by
    have hl : localCost w ≤ 40 * M ^ 2 := by unfold localCost; rw [pow_succ]; omega
    have hz : 1 ≤ M ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc
      _ ≤ 20000 * (2 * M ^ 2) * (2 * M ^ 2) + 42 * M ^ 2 := by gcongr <;> omega
      _ ≤ 80042 * M ^ 4 := by nlinarith only [hz]
      _ ≤ _ := by
        rw [show M ^ 25 = M ^ 21 * M ^ 4 from pow_add M 21 4]
        exact Nat.mul_le_mul_right _ ((by decide : 80042 ≤ 2 ^ 21).trans (Nat.pow_le_pow_left hM _))
  simp only [card_slots, wd_word, Fintype.card_unit, mul_one] at h
  convert h.mono hs using 1
  funext x t
  have hc : (univ.filter (fun j => x j = true)).card < 2 ^ w :=
    ((card_filter_le _ _).trans hJ).trans_lt hp
  simp only [f, Function.comp_apply, Processor.digits, Equiv.apply_symm_apply,
    Fin.val_ofNat, sum_boole, Nat.cast_id, Nat.mod_eq_of_lt hc]

def bound (M k : ℕ) := M ^ (25 + 6 * k)

def Gate (F : Type) [Field F] (M k : ℕ) (p : (I → Bool) → Prop) :=
  BNet F (fun x (_ : Unit) => decide (p x)) (bound M k)

namespace Gate

variable {p q : (I → Bool) → Prop} (hM : 2 ≤ M) (hI : Fintype.card I ≤ M ^ 2)

omit [Fintype I] in
theorem congr (h : Gate F M a p) (he : ∀ x, p x ↔ q x) : Gate F M a q := by
  simpa only [Gate, he] using h

include hM in
omit [Fintype I] in
theorem mono (h : Gate F M a p) (hab : a ≤ b) : Gate F M b p :=
  BNet.mono h (Nat.pow_le_pow_right (by omega) (by omega))

include hM in
private theorem slack (k : ℕ) {t u : ℕ} (ht : t ≤ M ^ 2) (hu : u ≤ M ^ 2) :
    t + u * (2 * t + bound M k) + bound M 0 ≤ bound M (k + 1) := by
  let v := bound M k
  have ht' : t ≤ v := ht.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : bound M 0 ≤ v := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ v + M ^ 2 * (2 * v + v) + v := by gcongr
    _ = (2 + 3 * M ^ 2) * v := by ring
    _ ≤ M ^ 6 * v := by
      apply Nat.mul_le_mul_right
      have h4 : 16 ≤ M ^ 4 := Nat.pow_le_pow_left hM 4
      have h2 : 4 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
      nlinarith only [h4, h2]
    _ = _ := by unfold v bound; rw [← pow_add]; congr 1; omega

include hM hI in
theorem atom (p : Bool → Bool → Prop) (i j : I) :
    Gate F M 0 (fun x => p (x i) (x j)) := by
  have hp : Depends (fun (x : I → Bool) (_ : Unit) => decide (p (x i) (x j))) 2 :=
    fun _ => ⟨{i, j}, card_le_two, fun x y h => by dsimp only; rw [h i (by simp), h j (by simp)]⟩
  apply (hp.bnet F).mono
  rw [Fintype.card_unit, mul_one]
  have he : M ^ 2 + localCost 2 ≤ M ^ 23 * M ^ 2 := by
    have h₁ : 100 ≤ M ^ 23 := (by decide : 100 ≤ 2 ^ 23).trans (Nat.pow_le_pow_left hM _)
    have h₂ : 4 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
    change M ^ 2 + 68 ≤ _
    nlinarith only [h₁, h₂]
  exact (Nat.add_le_add_right hI _).trans (he.trans_eq (pow_add M 23 2).symm)

include hM hI in
theorem collect (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) :
    BNet F (fun x j => decide (P j x)) (bound M (a + 1)) := by
  have ht := (BNet.collect _ h).rename (.refl I) (Equiv.prodUnique _ Unit)
  exact ht.mono ((Nat.le_add_right ..).trans (slack hM a hI hJ))

include hM hI in
theorem count (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) (f : ℕ → Prop) :
    Gate F M (a + 1) (fun x => f (univ.filter (fun j => P j x)).card) := by
  have ht := (BNet.collect _ h).rename (.refl I) (Equiv.prodUnique _ Unit)
  have k := (ht.comp (countTest f hM hJ)).mono (slack hM a hI hJ)
  change BNet F (fun x (_ : Unit) => decide (f (univ.filter (fun j => decide (P j x) = true)).card)) _ at k
  simpa only [Gate, decide_eq_true_eq] using k

include hM hI in
theorem every (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ∀ j, P j x) := by
  apply (count hM hI hJ P h (· = Fintype.card J)).congr
  intro x
  rw [← card_univ, card_filter_eq_iff]
  simp

include hM hI in
theorem any (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ∃ j, P j x) := by
  apply (count hM hI hJ P h (0 < ·)).congr
  intro x
  simp [card_pos, filter_nonempty_iff]

include hM hI in
theorem absent (hJ : Fintype.card J ≤ M ^ 2) (P : J → (I → Bool) → Prop)
    (h : ∀ j, Gate F M a (P j)) : Gate F M (a + 1) (fun x => ¬∃ j, P j x) := by
  apply (count hM hI hJ P h (· = 0)).congr
  intro x
  simp [card_eq_zero, filter_eq_empty_iff]

include hM hI in
theorem both (h : Gate F M a p) (k : Gate F M a q) :
    Gate F M (a + 1) (fun x => p x ∧ q x) := by
  let P (b : Bool) := if b then q else p
  have t : ∀ b, Gate F M a (P b) := by rintro (_|_); exact h; exact k
  exact (every hM hI (by simpa using hM.trans (Nat.le_pow (by decide : 0 < 2))) P t).congr
    (fun _ => by simp [P])

end Gate
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact
end

/-!
# Compacting marked names

The first marked occurrence of each name is its representative.
Its channel number is the count of earlier representatives.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact

open Finset Classical
abbrev Input (K : Type) (e : ℕ) := K × Option (Fin e)
abbrev Output (K : Type) (d e : ℕ) := (Fin d × Fin e) ⊕ (K × Fin d)

variable {K : Type} [Fintype K] {d e : ℕ}

def name (x : Input K e → Bool) (k : K) (j : Fin e) := x (k, some j)

def names (x : Input K e → Bool) :=
  (univ.filter (fun k => x (k, none) = true)).image (name x)

private def pos (k : K) := (Fintype.equivFin K k).val

private def lead (x : Input K e → Bool) (k : K) : Prop :=
  x (k, none) = true ∧ ¬∃ j, (pos j < pos k ∧ x (j, none) = true) ∧ name x j = name x k

private def before (x : Input K e → Bool) (k : K) :=
  univ.filter (fun j => pos j < pos k ∧ lead x j)

private def atRank (x : Input K e → Bool) (k : K) (i : Fin d) : Prop :=
  lead x k ∧ (before x k).card = i.val

def run (d : ℕ) (x : Input K e → Bool) : Output K d e → Bool
  | .inl (i, j) => decide (∃ k, atRank x k i ∧ name x k j = true)
  | .inr (k, i) => decide (∃ t, atRank x t i ∧ name x t = name x k)

variable (x : Input K e → Bool)

private theorem pos_injective : Function.Injective (pos (K := K)) :=
  Fin.val_injective.comp (Fintype.equivFin K).injective

private theorem lead_exists (k : K) (hk : x (k, none) = true) :
    ∃ j, lead x j ∧ name x j = name x k := by
  let s := univ.filter (fun j => x (j, none) = true ∧ name x j = name x k)
  obtain ⟨j, hj, hle⟩ := exists_min_image s pos ⟨k, by simp [s, hk]⟩
  obtain ⟨hu, he⟩ := (mem_filter.mp hj).2
  refine ⟨j, ⟨hu, ?_⟩, he⟩
  rintro ⟨t, ⟨ht, hv⟩, h⟩
  exact ht.not_ge (hle t (mem_filter.mpr ⟨mem_univ _, hv, h.trans he⟩))

private theorem lead_unique {k j : K} (hk : lead x k) (hj : lead x j)
    (he : name x k = name x j) : k = j := by
  apply pos_injective
  exact le_antisymm (le_of_not_gt (fun h => hk.2 ⟨j, ⟨h, hj.1⟩, he.symm⟩))
    (le_of_not_gt (fun h => hj.2 ⟨k, ⟨h, hk.1⟩, he⟩))

private theorem rank_lt {k : K} (s : Finset K)
    (hm : k ∈ s) (hu : before x k ⊆ s) : (before x k).card < s.card :=
  card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu, by
    intro he
    rw [← he] at hm
    exact (mem_filter.mp hm).2.1.false⟩)

private theorem rank_bound {k : K} (hk : lead x k) : (before x k).card < (names x).card := by
  let s := univ.filter (lead x)
  have h := rank_lt x (k := k) s (by simp [s, hk]) (fun _ hj => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hj).2.2⟩)
  apply h.trans_le
  apply card_le_card_of_injOn (name x)
  · exact fun j hj => mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1⟩, rfl⟩
  · exact fun _ hj _ ht => lead_unique x (mem_filter.mp hj).2 (mem_filter.mp ht).2

private theorem rank_unique {k j : K} {i : Fin d} (hk : atRank x k i) (hj : atRank x j i) :
    k = j := by
  have lt {u v : K} (hu : lead x u) (hv : pos u < pos v) :
      (before x u).card < (before x v).card := by
    refine rank_lt x (k := u) _ (mem_filter.mpr ⟨mem_univ _, hv, hu⟩) ?_
    intro t ht
    obtain ⟨h, h'⟩ := (mem_filter.mp ht).2
    exact mem_filter.mpr ⟨mem_univ _, h.trans hv, h'⟩
  rcases lt_trichotomy (pos k) (pos j) with h | h | h
  · exact ((lt hk.1 h).ne (hk.2.trans hj.2.symm)).elim
  · exact pos_injective h
  · exact ((lt hj.1 h).ne (hj.2.trans hk.2.symm)).elim

/-- Under the distinct-name bound the long names and the one-hot fields
use the same channel assignment at every active occurrence. -/
theorem correct (hd : 0 < d) (x : Input K e → Bool) (hx : (names x).card ≤ d) :
    ∃ f : (Fin e → Bool) → Fin d, ∀ k, x (k, none) = true →
      (∀ j, run d x (.inl (f (name x k), j)) = name x k j) ∧
      (∀ i, run d x (.inr (k, i)) = decide (i = f (name x k))) := by
  have pick (v : Fin e → Bool) : ∃ i : Fin d, ∀ k, lead x k → name x k = v → atRank x k i := by
    by_cases h : ∃ k, lead x k ∧ name x k = v
    · obtain ⟨k, hk, he⟩ := h
      refine ⟨⟨_, (rank_bound x hk).trans_le hx⟩, fun j hj hj' => ?_⟩
      rw [lead_unique x hj hk (hj'.trans he.symm)]
      exact ⟨hk, rfl⟩
    · exact ⟨⟨0, hd⟩, fun k hk he => (h ⟨k, hk, he⟩).elim⟩
  choose f hf using pick
  refine ⟨f, fun k hk => ?_⟩
  obtain ⟨t, ht, he⟩ := lead_exists x k hk
  have h := hf _ t ht he
  constructor
  · intro j
    apply Bool.eq_iff_iff.mpr
    simp only [run, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, hj⟩
      rwa [rank_unique x hq h, he] at hj
    · exact fun hj => ⟨t, h, he.symm ▸ hj⟩
  · intro i
    simp only [run, decide_eq_decide]
    exact ⟨fun ⟨q, hq, hq'⟩ => Fin.ext (hq.2.symm.trans (hf _ q hq.1 hq').2), fun e => ⟨t, e ▸ h, he⟩⟩

/-- The network is defined even on inputs with more names than channels. -/
theorem net (F K : Type) [Field F] [Fintype K] (d e : ℕ) :
    Install.BNet F (run (K := K) (e := e) d) ((Fintype.card K + d + e + 2) ^ 100) := by
  let M := Fintype.card K + d + e + 2
  let I := Input K e
  have hm : 2 ≤ M := by omega
  have hi : Fintype.card I ≤ M ^ 2 := by
    simp only [I, Input, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hk : Fintype.card K ≤ M ^ 2 :=
    (by omega : Fintype.card K ≤ M).trans (Nat.le_pow (by decide))
  have he : Fintype.card (Fin e) ≤ M ^ 2 := by
    rw [Fintype.card_fin]
    exact (by omega : e ≤ M).trans (Nat.le_pow (by decide))
  have hatom := Gate.atom (F := F) hm hi
  have used (k : K) : Gate F M 0 (fun x : I → Bool => x (k, none) = true) :=
    hatom (fun t _ => t = true) (k, none) (k, none)
  have same (j k : K) : Gate F M 1 (fun x : I → Bool => name x j = name x k) := by
    apply (Gate.every hm hi he _ (fun t => hatom Eq (j, some t) (k, some t))).congr
    exact fun x => funext_iff.symm
  have leads (k : K) : Gate F M 4 (fun x : I → Bool => lead x k) := by
    have prev (j : K) := hatom (fun t _ => pos j < pos k ∧ t = true) (j, none) (j, none)
    have both (j : K) := Gate.both hm hi ((prev j).mono hm (by decide : 0 ≤ 1)) (same j k)
    exact Gate.both hm hi ((used k).mono hm (by decide : 0 ≤ 3)) (Gate.absent hm hi hk _ both)
  have rank (k : K) (i : Fin d) : Gate F M 7 (fun x : I → Bool => atRank x k i) := by
    have prev (j : K) := hatom (fun _ _ => pos j < pos k) (j, none) (j, none)
    have both (j : K) := Gate.both hm hi ((prev j).mono hm (by decide : 0 ≤ 4)) (leads j)
    have hcnt := Gate.count hm hi hk _ both (· = i.val)
    apply Gate.both hm hi ((leads k).mono hm (by decide : 4 ≤ 6))
    apply hcnt.congr
    intro x
    simp only [before]
    congr! 4
  have output (j : Output K d e) : Gate F M 9 (fun x : I → Bool => run d x j = true) := by
    rcases j with ⟨i, t⟩ | ⟨k, i⟩
    · have bit (k : K) := hatom (fun a _ => a = true) (k, some t) (k, some t)
      have both (k : K) := Gate.both hm hi (rank k i) ((bit k).mono hm (by decide : 0 ≤ 7))
      exact (Gate.any hm hi hk _ both).congr (fun _ => by simp only [run, decide_eq_true_eq]; rfl)
    · have both (t : K) := Gate.both hm hi (rank t i) ((same t k).mono hm (by decide : 1 ≤ 7))
      exact (Gate.any hm hi hk _ both).congr (fun _ => by simp only [run, decide_eq_true_eq])
  have ho : Fintype.card (Output K d e) ≤ M ^ 2 := by
    simp only [Output, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_comm d, ← Nat.add_mul, pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have H := Gate.collect hm hi ho _ output
  have heq : (fun x j => @decide (run d x j = true) (propDecidable _)) =
      run (K := K) (e := e) d := by funext x j; simp
  rw [heq] at H
  exact H.mono (Nat.pow_le_pow_right (by omega) (by decide))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail.Compact
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Transform -/
section
/-! # Budget for packing calls with a common table label -/

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label

open Finset

/-- Allow one enable bit per call. The rest of the address can encode
the shared label and the dictionary's enable bit. -/
def cap (w a : ℕ) := (w / 2) / (1 + a)

def blocks (w a n : ℕ) := min n (n / cap w a + 1)

theorem cap_bound (w a : ℕ) : cap w a * (1 + a) ≤ w / 2 := Nat.div_mul_le_self _ _

theorem block_space {w a : ℕ} (hw : 64 ≤ w) (ha : a ≤ w / 4) (n : ℕ) :
    n ≤ blocks w a n * cap w a := by
  have hc : 0 < cap w a := Nat.div_pos (by omega) (by omega)
  unfold blocks
  rcases min_choice n (n / cap w a + 1) with h|h <;> rw [h]
  · exact Nat.le_mul_of_pos_right _ hc
  · rw [mul_comm]; exact (Nat.lt_mul_div_succ n hc).le

private theorem block_cost {w a : ℕ} (hw : 64 ≤ w) (ha : a ≤ w / 4) (n : ℕ) :
    w * blocks w a n ≤ 8 * ((1 + a) * n) + w := by
  have h : w / 2 < (1 + a) * (cap w a + 1) := Nat.lt_mul_div_succ _ (by omega)
  have h' : w ≤ 8 * ((1 + a) * cap w a) := by rw [mul_add, mul_one] at h; omega
  calc
    _ ≤ w * (n / cap w a + 1) := Nat.mul_le_mul_left _ (min_le_right _ _)
    _ ≤ 8 * ((1 + a) * cap w a) * (n / cap w a) + w := by
      rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h') _
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc]
      gcongr
      exact Nat.mul_div_le _ _

theorem choose_rows {I : Type} [Fintype I] {w s : ℕ} (hw : 64 ≤ w)
    (hI : Fintype.card I ≤ 2 ^ (w / 4)) (a n : I → ℕ) (ha : ∀ i, a i ≤ w / 4)
    (hs : ∑ i, (1 + a i) * n i ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1)) :
    ∃ j : ℕ, w ≤ j ∧ j + 1 ≤ 2 * w ∧ (∑ i, blocks w (a i) (n i)) ≤ 2 ^ j ∧
      2 ^ j * (1 + j) ≤ 40 * (s + w * 2 ^ w) := by
  let R := ∑ i, blocks w (a i) (n i)
  have ht : R ≤ s := le_trans (sum_le_sum fun i _ =>
    (min_le_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))) hs
  have hc : w * R ≤ 8 * s + w * 2 ^ w := by
    have h := sum_le_sum (s := univ) fun i _ => block_cost hw (ha i) (n i)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
    have hcard := hI.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show w / 4 ≤ w by omega))
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left 8 hs) (by rw [mul_comm _ w]; gcongr))
  by_cases hR : R ≤ 2 ^ w
  · refine ⟨w, le_rfl, by omega, hR, ?_⟩
    nlinarith [Nat.mul_le_mul_left (2 ^ w) (show 1 ≤ w by omega)]
  let j := Nat.clog 2 R
  have hlo : w < j := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (lt_of_not_ge hR)
  have hhi : j ≤ 2 * w - 1 := (Nat.clog_le_iff_le_pow (by decide)).mpr (ht.trans hs')
  refine ⟨j, hlo.le, by omega, Nat.le_pow_clog (by decide) _, ?_⟩
  have hp : 2 ^ j ≤ 2 * R := by
    have he : 2 ^ (j - 1) < R := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
    conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    omega
  calc
    _ ≤ (2 * R) * (2 * w) := Nat.mul_le_mul hp (by omega)
    _ ≤ _ := by nlinarith only [hc, Nat.zero_le s, Nat.zero_le (w * 2 ^ w)]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
end

/-!
# One dictionary for heterogeneous calls

A row contains one table label and several argument tuples for that
same table. Unused positions contribute the scalar one.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
open Finset Classical Transcript

variable {F X I R : Type} [Field F] [Fintype I]

private theorem group [Fintype R] {w : ℕ} (hw : 64 ≤ w) (hI : Fintype.card I ≤ w / 4)
    (k : (I → Bool) → F) (r : R → I → X) :
    ∃ (f : (Fin (w / 2) → Bool) → F)
      (q : Fin (blocks w (Fintype.card I) (Fintype.card R)) → Fin (w / 2) → X ⊕ Bool),
      ∀ x : X → Bool, ∏ i, f (Sum.elim x id ∘ q i) = ∏ j, k (x ∘ r j) := by
  let C := Fin (cap w (Fintype.card I))
  let B := Fin (blocks w (Fintype.card I) (Fintype.card R))
  let col : C × Option I ↪ Fin (w / 2) := (Function.Embedding.nonempty_of_card_le
    (by simpa [C, add_comm] using cap_bound w (Fintype.card I))).some
  let idx : R ↪ B × C := (Function.Embedding.nonempty_of_card_le
    (by simpa [B, C] using block_space hw hI (Fintype.card R))).some
  let taps (j : R) (i : Option I) : X ⊕ Bool := i.elim (.inr true) (fun t => .inl (r j t))
  let p := Function.extend idx taps (fun _ _ => .inr false)
  let q (b : B) := Function.extend col (fun i => p (b, i.1) i.2) (fun _ => .inr false)
  let f (y : Fin (w / 2) → Bool) :=
    ∏ c : C, if y (col (c, none)) then k (fun i => y (col (c, some i))) else 1
  refine ⟨f, q, fun x => ?_⟩
  let g (i : B × C) := if Sum.elim x id (p i none)
    then k (fun j => Sum.elim x id (p i (some j))) else 1
  have he (b : B) : f (Sum.elim x id ∘ q b) = ∏ c, g (b, c) := by
    simp only [f, q, Function.comp_apply, col.injective.extend_apply, g]
  simp only [he]
  rw [← Fintype.prod_prod_type g, ← prod_subset (subset_univ (univ.image idx))]
  · rw [prod_image idx.injective.injOn]
    simp [g, p, idx.injective.extend_apply, taps, Function.comp_def]
  · intro i _ hi
    have hn : ¬∃ j, idx j = i := by simpa using hi
    simp [g, p, Function.extend_apply' _ _ _ hn]

variable [Fintype X] {A B : I → Type} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

/-- The arity bound for the output can be chosen independently of the
labels. It suffices to admit all required sorting tables. -/
theorem packed_calls {w u s : ℕ} (hw : 64 ≤ w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hI : Fintype.card I ≤ 2 ^ (w / 4)) (hA : ∀ i, Fintype.card (A i) ≤ w / 4)
    (hs : ∑ i, (1 + Fintype.card (A i)) * Fintype.card (B i) ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1))
    (k : (i : I) → (A i → Bool) → F) (r : (i : I) → B i → A i → X) :
    WideWeight F u (SortTables F w) (fun x => ∏ i, ∏ j, k i (x ∘ r i j))
      (4 * Fintype.card X + 440000 * (s + w * 2 ^ w)) := by
  obtain ⟨j, hj, hj', hrows, hcost⟩ := choose_rows hw hI _ _ hA hs hs'
  choose f t ht using fun i => group hw (hA i) (k i) (r i)
  let R := Σ i, Fin (blocks w (Fintype.card (A i)) (Fintype.card (B i)))
  let Y := Fin (w / 4) ⊕ Fin (w / 2)
  let name : I ↪ (Fin (w / 4) → Bool) := (Function.Embedding.nonempty_of_card_le (by simpa using hI)).some
  let F₀ (y : Y → Bool) := Function.extend name f (fun _ _ => 1) (y ∘ Sum.inl) (y ∘ Sum.inr)
  let read (a : R) : Y → X ⊕ Bool := Sum.elim (Sum.inr ∘ name a.1) (t a.1 a.2)
  have he (x : X → Bool) (a : R) : F₀ (Sum.elim x id ∘ read a) =
      f a.1 (Sum.elim x id ∘ t a.1 a.2) := by
    change Function.extend name f _ (name a.1) _ = _
    rw [name.injective.extend_apply]
    rfl
  have hu' : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u := by
    refine le_trans ?_ ha
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj')) (by omega)
  have h := dictionary hj hj' hu hu' (by simp [Y]; omega) (by simpa [R] using hrows) F₀ read
  intro a e
  obtain ⟨n, hn, h⟩ := h a e
  refine ⟨n, by rw [mul_assoc] at hn; omega, ?_⟩
  have eq (x : X → Bool) : (∏ i : R, F₀ (Sum.elim x id ∘ read i)) = ∏ i, ∏ j, k i (x ∘ r i j) := by
    simp only [he, R, Fintype.prod_sigma, ht]
  simpa only [eq] using h

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
end

/-! # Reading labeled gates on a common tape -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
open Classical Finset Transcript Install Processor

variable {F V X : Type} [Field F] [Fintype V] [Fintype X]

abbrev args (T : Table F) := Wire.pair T.1 T.2.1

def applyTable (T : Table F) (x : Val (args T)) : F := T.2.2 x.1 x.2

def tableBits (T : Table F) (x : slots (args T) → Bool) : F :=
  applyTable T ((bits (args T)).symm x)

theorem bend {u : ℕ} {M : Set (Table F)} (hu : 3 ≤ u) (T : Table F)
    (ht : arity T ≤ u) (hk : arity T ≤ 3 ∨ T ∈ M) :
    ∃ s ≤ 9 * (1 + arity T), Wide F u M (args T) .unit (fun x _ => applyTable T x) s := by
  obtain ⟨a, b, k⟩ := T
  let v := Wide.table a b k ht hk
  obtain ⟨m, hm, l⟩ := DNet.id F b
  obtain ⟨n, hn, l⟩ := l.includeWide (L := M) hu
  obtain ⟨p, hp, r⟩ := (Tagged.cap (F := F) b).includeWide (L := M) hu
  have h := (v.par l).comp r
  refine ⟨1 + (wd a + wd b) + n + p, by unfold arity; dsimp; omega, ?_⟩
  convert h using 1
  funext x _
  change k x.1 x.2 = ∑ y : Val b × Val b,
    (k x.1 y.1 * if x.2 = y.2 then 1 else 0) * if y.1 = y.2 then 1 else 0
  simp [Fintype.sum_prod_type, mul_ite]

variable (T : V → Table F) (L : Finset (Table F))

private def regroup : (Σ t : ↥L, {v // T v = t.val}) ≃ {v // T v ∈ L} where
  toFun x := ⟨x.2.val, x.2.property.symm ▸ x.1.property⟩
  invFun x := ⟨⟨T x.val, x.property⟩, ⟨x.val, rfl⟩⟩
  left_inv := by rintro ⟨⟨t, ht⟩, ⟨v, h⟩⟩; change T v = t at h; subst t; rfl
  right_inv _ := rfl

/-- Replace just the labeled factors by one dictionary. -/
theorem tape {w u s : ℕ} (hw : 64 ≤ w) (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hL : L.card ≤ 2 ^ (w / 4)) (ht : ∀ t ∈ L, arity t ≤ w / 4)
    (hs : ∑ v, (1 + arity (T v)) ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1))
    (r : ∀ v, slots (args (T v)) → X) :
    WideWeight F u (SortTables F w) (fun x => ∏ v : {v // T v ∈ L}, tableBits (T v) (x ∘ r v))
      (4 * Fintype.card X + 440000 * (s + w * 2 ^ w)) := by
  let A (t : ↥L) := slots (args t.val)
  let B (t : ↥L) := {v // T v = t.val}
  let read (t : ↥L) (v : B t) : A t → X := cast (congrArg (fun t => slots (args t) → X) v.property) (r v.val)
  have card (t : ↥L) : Fintype.card (A t) = arity t.val := card_slots _
  have cost : ∑ t, (1 + Fintype.card (A t)) * Fintype.card (B t) ≤ s := by
    have h := Fintype.sum_subtype_add_sum_subtype (fun v => T v ∈ L) (fun v => 1 + arity (T v))
    have h' : (∑ v : {v // T v ∈ L}, (1 + arity (T v))) ≤ s := (Nat.le_add_right _ _).trans (h.le.trans hs)
    rw [← (regroup T L).sum_comp, Fintype.sum_sigma] at h'
    refine le_trans ?_ h'
    apply sum_le_sum
    intro t _
    have he (v : B t) : T ((regroup T L ⟨t, v⟩).val) = t.val := v.property
    simp [he, card, B, mul_comm]
  have H := packed_calls hw hu ha (by simpa using hL) (fun t => by rw [card]; exact ht _ t.property)
    cost hs' (fun t => tableBits t.val) read
  convert H using 1
  funext x
  rw [← (regroup T L).prod_comp, Fintype.prod_sigma]
  apply prod_congr rfl
  intro t _
  apply prod_congr rfl
  intro v _
  obtain ⟨t, ht⟩ := t
  obtain ⟨v, hv⟩ := v
  change T v = t at hv
  subst t
  rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Label
end

/-!
# Applying small dictionaries with many output bits

Guess the output bits and check each complete answer with one scalar
dictionary call. The tape then has a unique extension, so the output
can feed a second weighted computation without a multiplicity factor.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Transcript Install Classical

variable {F I J X Y R : Type} [Field F] [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [Fintype R] {w j u m n : ℕ}

variable (f : (I → Bool) → J → Bool) (input : R → I → X ⊕ Bool) (output : R × J ≃ Y)

def applyRows (x : X → Bool) (y : Y) : Bool :=
  let z := output.symm y
  f (Sum.elim x id ∘ input z.1) z.2

theorem transform (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (hI : Fintype.card I + Fintype.card J < j) (hR : Fintype.card R ≤ 2 ^ j) :
    WideWeight F u (SortTables F w)
      (fun x : X ⊕ Y → Bool => if applyRows f input output (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0)
      (4 * Fintype.card (X ⊕ Y) + 11000 * 2 ^ j * (1 + j)) := by
  let k (v : I ⊕ J → Bool) : F := if f (v ∘ Sum.inl) = v ∘ Sum.inr then 1 else 0
  let r (p : R) : I ⊕ J → (X ⊕ Y) ⊕ Bool :=
    Sum.elim (fun i => Sum.map Sum.inl id (input p i)) (fun t => .inl (.inr (output (p, t))))
  have H := dictionary hj hj' hu ha (by simpa using hI) hR k r
  convert H using 1
  funext x
  have hk (p) : k (Sum.elim x id ∘ r p) =
      if ∀ t, applyRows f input output (x ∘ Sum.inl) (output (p, t)) = x (.inr (output (p, t)))
      then 1 else 0 := by
    have e : (Sum.elim x id ∘ r p) ∘ Sum.inl = Sum.elim (x ∘ Sum.inl) id ∘ input p := by
      funext t
      simp only [Function.comp_apply, r, Sum.elim_inl]
      cases input p t <;> rfl
    simp only [k, e, funext_iff, applyRows, Equiv.symm_apply_apply]
    rfl
  simp_rw [hk]
  by_cases he : applyRows f input output (x ∘ Sum.inl) = x ∘ Sum.inr
  · simp [he]
  · rw [if_neg he, eq_comm]
    obtain ⟨y, hy⟩ := Function.ne_iff.mp he
    obtain ⟨⟨p, t⟩, rfl⟩ := output.surjective y
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg (fun h => hy (h t)))

/-- Existentially hide the unique output tape after weighting it. -/
theorem bind {L : Set (Table F)} {f : (X → Bool) → Y → Bool} {k : (X ⊕ Y → Bool) → F}
    (hu : 3 ≤ u)
    (hf : WideWeight F u L (fun x => if f (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0) m)
    (hk : WideWeight F u L k n) :
    WideWeight F u L (fun x => k (Sum.elim x (f x)))
      (8 * (Fintype.card X + Fintype.card Y) + 9 * (m + n)) := by
  let test (x : X ⊕ Y → Bool) : F := if f (x ∘ Sum.inl) = x ∘ Sum.inr then 1 else 0
  let jobs (b : Bool) := if b then test else k
  let costs (b : Bool) := if b then m else n
  have ready (b : Bool) : WideWeight F u L (jobs b) (costs b) := by
    cases b
    · exact hk
    · exact hf
  have H := wide_sum jobs (fun _ => id) costs hu ready
  convert H using 1
  · funext x
    simp [weightedSum, jobs, test, Function.comp_def]
    change k (Sum.elim x (f x)) = ∑ y, (if f x = y then 1 else 0) * k (Sum.elim x y)
    simp [ite_mul]
  · simp [costs]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Packet matching with two permitted long sorts

Compare the sorted list before and after reversing active directions.
No distinctness test is needed for the inactive records.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Transcript Messages Install
open scoped Classical

variable (F : Type) [Field F] {X : Type} [Fintype X] {w j u H z : ℕ}

def packetRows (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) (x : X → Bool) :=
  List.ofFn (fun i => (bits (Messages.row H z)).symm (Sum.elim x id ∘ tap i))

def paired (l : List (Val (Messages.row H z))) : Prop := (l.map (reverse H z)).Perm l

theorem sorted_iff {a : Wire} [LinearOrder (Val a)] (x y : Val (tree j a)) :
    sortTree j x = sortTree j y ↔ (flatten j y).Perm (flatten j x) := by
  constructor
  · intro h; exact (sortTree_perm j y).symm.trans (h ▸ sortTree_perm j x)
  · intro h
    exact Tagged.unique_sort j y (sortTree j x) ((sortTree_perm ..).trans h.symm) (sortTree_sorted ..)

theorem packet_with {G : Set (Table F)}
    (admitSort : ∀ (_ : LinearOrder (Val (Messages.row H z))),
      Fast F (Messages.row H z) → sorter F (Messages.row H z) j ∈ G)
    (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hh : H + z + 2 ≤ 4 * w)
    (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) :
    WideWeight F u G (fun x => if paired (packetRows tap x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  let a := Messages.row H z
  let b := tree j a
  have hw : wd a = H + z + 2 := wd_word _
  obtain ⟨o, ho⟩ := Tagged.exists_comparator F a
  let _ := o
  have hf : Fast F a := ho.mono (by omega)
  have hsort : DWide F u G b b (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    rw [← arity_sorter F a j]
    exact ⟨_, le_rfl, Wide.table _ _ _ (by change Processor.arity (sorter F a j) ≤ u; rw [arity_sorter, hw]; exact ha)
      (.inr (admitSort o hf))⟩
  obtain ⟨L, hL⟩ := Layout.exists_tree a j
  let f := Function.uncurry tap
  intro c e
  have read := (tap_depends f).bnet F c b e L.positions
  have prep := (DNet.id F b).pair (Tagged.mapRows_net (reverse_net F H z) j)
  obtain ⟨m, hm, h⟩ := (DWide.of_dnet hu (read.comp prep)).comp (hsort.par hsort)
  obtain ⟨n, hn, cap⟩ := (Tagged.cap (F := F) b).includeWide (L := G) hu
  refine ⟨m + n, ?_, ?_⟩
  · simp only [b, wd_tree, hw, Fintype.card_prod, Fintype.card_fin, localCost] at hm hn
    rw [MatrixExponent.card_slots, wd_word] at hm
    have hk := Nat.mul_le_mul_left (2 ^ j) hh
    have := Nat.two_pow_pos j
    ring_nf at hm hn hk ⊢
    omega
  · have hc := h.comp cap
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hc
    convert hc using 1
    funext x _
    let y := (bits b).symm (Sum.elim (bits c x ∘ e) id ∘ f ∘ L.positions.symm)
    have hy : flatten j y = packetRows tap (bits c x ∘ e) := by
      rw [← hL]
      unfold packetRows
      congr 1
      funext i
      simp only [Layout.read, y, b, Equiv.apply_symm_apply, Function.comp_apply, Equiv.symm_apply_apply]
      rfl
    change (if paired _ then (1 : F) else 0) =
      if sortTree j y = sortTree j (Tagged.mapRows (reverse H z) j y) then 1 else 0
    simp only [sorted_iff, Tagged.flatten_mapRows, hy, paired]
    first | rfl | split <;> simp_all

theorem packet (hj : w ≤ j) (hj' : j ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hl : w ≤ H + z + 2) (hh : H + z + 2 ≤ 4 * w)
    (tap : Fin (2 ^ j) → slots (Messages.row H z) → X ⊕ Bool) :
    WideWeight F u (SortTables F w) (fun x => if paired (packetRows tap x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  apply packet_with F _ hu ha hh tap
  intro o hf
  have hw : wd (Messages.row H z) = H + z + 2 := wd_word _
  exact ⟨j, Messages.row H z, o, hf, hj, hj', hw.ge.trans' hl, hw.le.trans hh, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # A packet plan may have repeated inactive headers -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Transcript.Messages
open scoped Classical

structure PacketPlan (I : Type) (H : ℕ) where
  head : I → Val (word (H + 2))
  peer : Equiv.Perm I
  inactive : ∀ i, (head i).1 = false → peer i = i
  pairs : ∀ i, head (peer i) = opposite (head i)
  unique : ∀ i k, (head i).1 = true → head i = head k → i = k

namespace PacketPlan
variable {I : Type} {H z j : ℕ} (p : PacketPlan I H) (e : I ↪ Fin (2 ^ j))
    (v : I → Val (word z))

def packed : Fin (2 ^ j) → Val (row H z) :=
  Function.extend e (fun i => assemble (p.head i) (v i)) (fun _ => Lookup.zero _)

@[simp] theorem packed_apply (i : I) : p.packed e v (e i) = assemble (p.head i) (v i) :=
  e.injective.extend_apply _ _ _

theorem packed_other (i : Fin (2 ^ j)) (hi : i ∉ Set.range e) :
    p.packed e v i = Lookup.zero _ :=
  Function.extend_apply' _ _ _ hi

/-- The long-sort test now checks exactly one equality of payloads per
active pair. Padded positions and inactive records require no pairing. -/
theorem matching : paired (List.ofFn (p.packed e v)) ↔
    ∀ i, (p.head i).1 = true → v (p.peer i) = v i := by
  unfold paired
  constructor
  · intro hs i hi
    have hh : reverse H z (p.packed e v (e i)) ∈ List.ofFn (p.packed e v) :=
      hs.subset (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨_, rfl⟩))
    obtain ⟨k, hk⟩ := List.mem_ofFn.mp hh
    rw [packed_apply, reverse_assemble, ← p.pairs] at hk
    have hp : (p.head (p.peer i)).1 = true := by rw [p.pairs]; exact hi
    by_cases he : k ∈ Set.range e
    · obtain ⟨l, rfl⟩ := he
      rw [packed_apply] at hk
      have he := congrArg (header H z) hk
      simp only [header_assemble] at he
      have := p.unique _ _ hp he.symm
      subst l
      exact assemble_injective _ hk
    · rw [packed_other _ _ _ _ he] at hk
      have h := congrArg Prod.fst hk
      change false = (p.head (p.peer i)).1 at h
      rw [hp] at h
      contradiction
  · intro h
    rw [List.map_ofFn]
    have he : reverse H z ∘ p.packed e v = p.packed e v ∘ p.peer.viaEmbedding e := by
      funext k
      simp only [Function.comp_apply]
      by_cases hk : k ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hk
        rw [Equiv.Perm.viaEmbedding_apply, packed_apply, packed_apply, reverse_assemble, ← p.pairs]
        cases hi : (p.head i).1
        · rw [p.inactive i hi]
        · rw [h i hi]
      · rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ hk, packed_other _ _ _ _ hk]
        rfl
    rw [he]
    exact Equiv.Perm.ofFn_comp_perm _ _

end PacketPlan
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Hardwired packet layouts for a partial batch -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Transcript Transcript.Messages
open scoped Classical

variable {X I : Type} {H z : ℕ}

private def appendTap (H : ℕ) : (z : ℕ) →
    (slots (word z) → X) → (slots (word H) → X) → slots (word (H + z)) → X
  | 0, _, a => a
  | z + 1, b, a => Sum.elim (b ∘ Sum.inl) (appendTap H z (b ∘ Sum.inr) a)

private theorem decode_append (x : X → Bool) (a : slots (word H) → X)
    (b : slots (word z) → X) :
    (bits (word (H + z))).symm (x ∘ appendTap H z b a) =
      appendWord H z ((bits (word z)).symm (x ∘ b)) ((bits (word H)).symm (x ∘ a)) := by
  induction z with
  | zero => rfl
  | succ z ih => exact Prod.ext rfl (ih _)

def joinTap (a : slots (word (H + 2)) → X) (b : slots (word z) → X) :
    slots (row H z) → X :=
  Sum.elim (a ∘ Sum.inl) (Sum.elim (a ∘ Sum.inr ∘ Sum.inl)
    (appendTap H z b (a ∘ Sum.inr ∘ Sum.inr)))

theorem decode_join (x : X → Bool) (a : slots (word (H + 2)) → X)
    (b : slots (word z) → X) :
    (bits (row H z)).symm (x ∘ joinTap a b) =
      assemble ((bits (word (H + 2))).symm (x ∘ a)) ((bits (word z)).symm (x ∘ b)) :=
  Prod.ext rfl (Prod.ext rfl (decode_append x _ b))

/-- The tensor is fixed before the headers are known. The semantic
description only requires well-formedness on inputs where it is used. -/
theorem packet_plan_with (F : Type) [Field F] [Fintype X] [Fintype I] {w j u : ℕ}
    {G : Set (Table F)}
    (admitSort : ∀ (_ : LinearOrder (Val (row H z))), Fast F (row H z) → sorter F (row H z) j ∈ G)
    (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hh : H + z + 2 ≤ 4 * w)
    (hi : Fintype.card I ≤ 2 ^ j)
    (head : I → slots (word (H + 2)) → X ⊕ Bool) (body : I → slots (word z) → X ⊕ Bool) :
    ∃ f : (X → Bool) → F, WideWeight F u G f
        (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (p : PacketPlan I H),
        (∀ i, bits (word (H + 2)) (p.head i) = Sum.elim x id ∘ head i) →
        f x = if ∀ i, (p.head i).1 = true →
          Sum.elim x id ∘ body (p.peer i) = Sum.elim x id ∘ body i then 1 else 0 := by
  let e : I ↪ Fin (2 ^ j) := (Function.Embedding.nonempty_of_card_le (by simpa using hi)).some
  let tap := Function.extend e (fun i => joinTap (head i) (body i))
    (fun _ => Sum.inr ∘ bits (row H z) (Lookup.zero _))
  refine ⟨_, packet_with F admitSort hu ha hh tap, ?_⟩
  intro x p hp
  let v := fun i => (bits (word z)).symm (Sum.elim x id ∘ body i)
  have eq : packetRows tap x = List.ofFn (p.packed e v) := by
    unfold packetRows
    congr 1
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hi
      simp only [tap, e.injective.extend_apply, PacketPlan.packed_apply]
      rw [decode_join, ← hp, Equiv.symm_apply_apply]
    · rw [p.packed_other _ _ _ hi]
      unfold tap
      rw [Function.extend_apply' _ _ _ hi]
      exact (bits (row H z)).symm_apply_apply _
  simp only [eq, p.matching, v, Equiv.symm_apply_eq, Equiv.apply_symm_apply]

theorem packet_plan (F : Type) [Field F] [Fintype X] [Fintype I] {w j u : ℕ}
    (hj : w ≤ j) (hj' : j ≤ 2 * w) (hu : 3 ≤ u)
    (ha : 2 * 2 ^ j * (H + z + 2) ≤ u) (hl : w ≤ H + z + 2) (hh : H + z + 2 ≤ 4 * w)
    (hi : Fintype.card I ≤ 2 ^ j)
    (head : I → slots (word (H + 2)) → X ⊕ Bool) (body : I → slots (word z) → X ⊕ Bool) :
    ∃ f : (X → Bool) → F, WideWeight F u (SortTables F w) f
        (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (p : PacketPlan I H),
        (∀ i, bits (word (H + 2)) (p.head i) = Sum.elim x id ∘ head i) →
        f x = if ∀ i, (p.head i).1 = true →
          Sum.elim x id ∘ body (p.peer i) = Sum.elim x id ∘ body i then 1 else 0 := by
  apply packet_plan_with F _ hu ha hh hi head body
  intro o hf
  have hw : wd (Messages.row H z) = H + z + 2 := wd_word _
  exact ⟨j, row H z, o, hf, hj, hj', hw.ge.trans' hl, hw.le.trans hh, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! # Pairing and padding bit positions on a shared row tape -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Classical

variable {I : Type} {H : ℕ}

theorem PacketPlan.square (a : PacketPlan I H) (i : I) : a.peer (a.peer i) = i := by
  by_cases h : (a.head i).1 = true
  · symm
    apply a.unique _ _ h
    rw [a.pairs, a.pairs]
    simp [Transcript.Messages.opposite, h]
    exact Prod.ext h rfl
  · rw [a.inactive _ (Bool.eq_false_iff.mpr h), a.inactive _ (Bool.eq_false_iff.mpr h)]

namespace Links

def pad {A B : Type} (f : A ↪ B) (x : B → Bool) : Prop :=
  ∀ i, i ∉ Set.range f → x i = false

def put {A B : Type} (f : A ↪ B) (x : A → Bool) : B → Bool :=
  Function.extend f x (fun _ => false)

theorem read_put {A B : Type} (f : A ↪ B) (x : A → Bool) : put f x ∘ f = x :=
  funext fun i => f.injective.extend_apply x (fun _ => false) i

theorem padded {A B : Type} (f : A ↪ B) (x : A → Bool) : pad f (put f x) :=
  fun _ h => Function.extend_apply' _ _ _ h

theorem put_read {A B : Type} (f : A ↪ B) {x : B → Bool} (hx : pad f x) :
    put f (x ∘ f) = x := by
  funext i
  by_cases h : i ∈ Set.range f
  · obtain ⟨k, rfl⟩ := h
    exact congrFun (read_put f _) k
  · exact ((padded f _) _ h).trans (hx _ h).symm

end Links
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-!
# Naming whole rows by signed identifiers

Several pins can share one header. It suffices that equality of signed
identifiers coincide with equality of rows. Every live row then has a
unique opposite row, even if the unused headers are all identical.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Links
open Classical

variable {A B K : Type} {H : ℕ}

def flipped (x : Bool × K) := (!x.1, x.2)

private theorem flip_twice (x : Bool × K) : flipped (flipped x) = x := by simp [flipped]

variable (place : A → B) (key : A → Bool × K) (code : K ↪ Val (word H))

def header (i : B) : Val (word (H + 2)) :=
  if h : ∃ x, place x = i then (true, (key h.choose).1, code (key h.choose).2)
    else (false, false, Lookup.zero H)

theorem header_at (he : ∀ i j, key i = key j ↔ place i = place j) (p : A) :
    header place key code (place p) = (true, (key p).1, code (key p).2) := by
  have hp : ∃ x, place x = place p := ⟨p, rfl⟩
  rw [header, dif_pos hp, (he _ _).mpr hp.choose_spec]

theorem header_other (i : B) (h : i ∉ Set.range place) :
    header place key code i = (false, false, Lookup.zero H) := dif_neg h

theorem build_packet (he : ∀ i j, key i = key j ↔ place i = place j)
    (hp : ∀ x, ∃ y, key y = flipped (key x)) :
    ∃ p : PacketPlan B H, p.head = header place key code ∧
      ∀ x y, key y = flipped (key x) → p.peer (place x) = place y := by
  choose mate hm using hp
  let f (i : B) := if h : ∃ x, place x = i then place (mate h.choose) else i
  have route (x y : A) (h : key y = flipped (key x)) : f (place x) = place y := by
    have hh : ∃ a, place a = place x := ⟨x, rfl⟩
    unfold f
    rw [dif_pos hh, ← he, hm, (he _ _).mpr hh.choose_spec, h]
  have off (i : B) (hi : i ∉ Set.range place) : f i = i := dif_neg hi
  have inv : Function.Involutive f := by
    intro i
    by_cases hi : i ∈ Set.range place
    · obtain ⟨x, rfl⟩ := hi
      rw [route x (mate x) (hm x)]
      exact route _ x (by rw [hm, flip_twice])
    · rw [off i hi, off i hi]
  refine ⟨⟨header place key code, inv.toPerm, ?_, ?_, ?_⟩, rfl, route⟩
  · intro i hi
    apply off
    rintro ⟨x, rfl⟩
    rw [header_at _ _ _ he] at hi
    cases hi
  · intro i
    change header _ _ _ (f i) = _
    by_cases hi : i ∈ Set.range place
    · obtain ⟨x, rfl⟩ := hi
      rw [route x (mate x) (hm x), header_at _ _ _ he, header_at _ _ _ he, hm]
      rfl
    · rw [off i hi, header_other _ _ _ _ hi]
      rfl
  · intro i j hi hj
    have live (i : B) (hi : (header place key code i).1 = true) : i ∈ Set.range place := by
      by_contra hn
      rw [header_other _ _ _ _ hn] at hi
      cases hi
    obtain ⟨x, rfl⟩ := live i hi
    obtain ⟨y, rfl⟩ := live j (hj ▸ hi)
    rw [header_at _ _ _ he, header_at _ _ _ he] at hj
    obtain ⟨hd, heq⟩ := Prod.mk.inj (Prod.mk.inj hj).2
    exact (he x y).mp (Prod.ext hd (code.injective heq))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Links
end

/-!
# Routing arbitrarily wide records by short sorts

Repeat the same permutation test with successive slices of the payload.
Each test compares two sorted arrays of pairs. Source addresses are
constants, and all the tests share a single array of target addresses.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Coloring Install Transcript
open scoped Classical

variable (F : Type) [Field F] {w j u m : ℕ}

private abbrev RowFromExchange (j m : ℕ) := Wire.pair (word j) (word m)

private def taps : (B j × slots (RowFromExchange j m)) ⊕ (B j × slots (RowFromExchange j m)) → PermBus j m ⊕ Bool
  | .inl (i, .inl p) => .inr ((Control.decode j).symm i p)
  | .inl (i, .inr p) => .inl (.inl (i, p))
  | .inr p => .inl (.inr p)

private theorem taps_perm (L : Layout (RowFromExchange j m) (tree j (RowFromExchange j m)) (B j))
    (hL : ∀ x, List.ofFn (L.read x) = flatten j x) (z : PermBus j m → Bool) :
    let e := L.positions.sumCongr L.positions
    let b := tree j (RowFromExchange j m)
    let x := (bits (.pair b b)).symm (Sum.elim z id ∘ taps ∘ e.symm)
    (flatten j x.2).Perm (flatten j x.1) ↔ PermBus.valid z := by
  intro e b x
  let n := (Control.index j).symm
  let s i := (bits (word m)).symm (fun p => z (.inl (i, p)))
  let t i := (bits (word m)).symm (fun p => z (.inr (i, .inr p)))
  let a := n ∘ PermBus.address z
  have he (i : B j) (r : slots (RowFromExchange j m)) :
      bits (RowFromExchange j m) (L.read x.1 i) r = Sum.elim z id (taps (.inl (i, r))) ∧
      bits (RowFromExchange j m) (L.read x.2 i) r = Sum.elim z id (taps (.inr (i, r))) := by
    simp only [Layout.read, Equiv.apply_symm_apply]
    change bits (.pair b b) x (e (.inl (i, r))) = _ ∧ bits (.pair b b) x (e (.inr (i, r))) = _
    simp [x]
  have h₁ : L.read x.1 = fun i => (n i, s i) := by
    funext i
    apply (bits (RowFromExchange j m)).injective
    funext r
    rw [(he i r).1]
    cases r with
    | inl p => rfl
    | inr p => exact (congrFun ((bits (word m)).apply_symm_apply (fun r => z (.inl (i, r)))) p).symm
  have h₂ : L.read x.2 = fun i => (a i, t i) := by
    funext i
    apply (bits (RowFromExchange j m)).injective
    funext r
    rw [(he i r).2]
    cases r with
    | inl p => exact (congrFun ((Control.decode j).symm_apply_apply (fun r => z (.inr (i, .inl r)))) p).symm
    | inr p => exact (congrFun ((bits (word m)).apply_symm_apply (fun r => z (.inr (i, .inr r)))) p).symm
  have ha : Function.Bijective a ↔ Function.Bijective (PermBus.address z) := by
    constructor
    · intro h
      simpa only [a, Function.comp_def, Equiv.symm_apply_apply] using n.symm.bijective.comp h
    · exact n.bijective.comp
  rw [← hL, ← hL, h₁, h₂, labeled_perm, ha]
  simp only [a, s, t, Function.comp_apply, Equiv.symm_apply_apply,
    (bits (word m)).symm.injective.eq_iff, funext_iff, PermBus.valid]

private theorem slice_weight (hu : 3 ≤ u) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (ha : 2 * 2 ^ j * (4 * w) ≤ u) (hm : m ≤ w) :
    WideWeight F u (SortTables F w)
      (fun z : PermBus j m → Bool => if PermBus.valid z then 1 else 0)
      (2000 * 2 ^ j * (w + 1)) := by
  let a := RowFromExchange j m
  let b := tree j a
  have hw : wd a = j + m := by simp [a, wd]
  obtain ⟨o, ho⟩ := Tagged.exists_comparator F a
  let _ := o
  have hf : Fast F a := ho.mono (by omega)
  have ok : sorter F a j ∈ SortTables F w := ⟨j, a, o, hf, hl, hr, by omega, by omega, rfl⟩
  have small : Processor.arity (sorter F a j) ≤ u := by
    rw [arity_sorter]
    exact (Nat.mul_le_mul_left _ (show wd a ≤ 4 * w by omega)).trans ha
  have hsort : DWide F u (SortTables F w) b b (sortTree j) (1 + 2 * 2 ^ j * wd a) := by
    rw [← arity_sorter F a j]
    exact ⟨_, le_rfl, Wide.table _ _ _ small (.inr ok)⟩
  obtain ⟨L, hL⟩ := Layout.exists_tree a j
  intro c e
  let p := L.positions.sumCongr L.positions
  have read := (tap_depends (taps (j := j) (m := m))).bnet F c (.pair b b) e p
  obtain ⟨k, hk, net⟩ := (DWide.of_dnet hu read).comp (hsort.par hsort)
  obtain ⟨l, hl', cap⟩ := (Tagged.cap (F := F) b).includeWide (L := SortTables F w) hu
  refine ⟨k + l, ?_, ?_⟩
  · simp only [b, wd_tree, hw, PermBus, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      MatrixExponent.card_slots, wd_word, localCost] at hk hl'
    have h₁ := Nat.mul_le_mul_left (2 ^ j) hr
    have h₂ := Nat.mul_le_mul_left (2 ^ j) hm
    have := Nat.two_pow_pos j
    ring_nf at hk hl' h₁ h₂ ⊢
    omega
  · have h := net.comp cap
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    convert h using 1
    funext x _
    let y := (bits (.pair b b)).symm (Sum.elim (bits c x ∘ e) id ∘ taps ∘ p.symm)
    change (if PermBus.valid _ then (1 : F) else 0) = if sortTree j y.1 = sortTree j y.2 then 1 else 0
    have he : (flatten j y.2).Perm (flatten j y.1) ↔ PermBus.valid (bits c x ∘ e) := taps_perm L hL _
    simp only [sorted_iff, he]

private theorem cover (A : Format) (v w : ℕ) (hw : 0 < w) (hv : A.width ≤ v) :
    ∃ m ≤ w, ∃ f : Fin (v / w + 1) × slots (word m) → A.pins, Function.Surjective f := by
  cases isEmpty_or_nonempty A.pins with
  | inl h =>
    let _ := h
    exact ⟨0, Nat.zero_le _, fun p => Empty.elim p.2, fun i => isEmptyElim i⟩
  | inr h =>
    let _ := h
    have h' : v ≤ (v / w + 1) * w := by
      have := Nat.mod_lt v hw
      have := Nat.mod_add_div v w
      rw [add_mul, one_mul, mul_comm (v / w) w]
      omega
    obtain ⟨g⟩ : Nonempty (A.pins ↪ Fin (v / w + 1) × slots (word w)) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Format.width] using hv.trans h')
    exact ⟨w, le_rfl, Function.invFun g, fun i => ⟨g i, Function.leftInverse_invFun g.injective i⟩⟩

private abbrev Shuttle (A : Format) (j : ℕ) := (exchangeIn A j).pins ⊕ (exchangeOut A j).pins

private def slice {A : Format} (p : slots (word m) → A.pins) : PermBus j m → Shuttle A j
  | .inl (i, t) => .inl (.inr (i, p t))
  | .inr (i, .inl t) => .inl (.inl (i, t))
  | .inr (i, .inr t) => .inr (i, p t)

private theorem slices (A : Format) {c : ℕ} (f : Fin (c + 1) × slots (word m) → A.pins)
    (hf : Function.Surjective f) (z : Shuttle A j → Bool) :
    (∏ i, if PermBus.valid (z ∘ slice (fun t => f (i, t))) then (1 : F) else 0) =
      exchangeCheck A F z := by
  let x := (exchangeIn A j).code.symm (z ∘ Sum.inl)
  let y := (exchangeOut A j).code.symm (z ∘ Sum.inr)
  let pass := fun i => PermBus.valid (z ∘ slice (fun t => f (i, t)))
  have he (i) : pass i ↔ Function.Bijective x.1 ∧
      ∀ l t, z (.inr (l, f (i, t))) = z (.inl (.inr (x.1 l, f (i, t)))) := Iff.rfl
  have hb (l) : y l = x.2 (x.1 l) ↔
      ∀ p, z (.inr (l, p)) = z (.inl (.inr (x.1 l, p))) := by
    change A.code.symm _ = A.code.symm _ ↔ _
    rw [A.code.symm.injective.eq_iff, funext_iff]
    rfl
  have ok : (∀ i, pass i) ↔ Function.Bijective x.1 ∧ y = x.2 ∘ x.1 := by
    constructor
    · intro h
      refine ⟨((he 0).mp (h 0)).1, funext fun l => (hb l).mpr ?_⟩
      intro p
      obtain ⟨⟨i, t⟩, rfl⟩ := hf p
      exact ((he i).mp (h i)).2 l t
    · rintro ⟨ha, hy⟩ i
      exact (he i).mpr ⟨ha, fun l t => (hb l).mp (congrFun hy l) _⟩
  change (∏ i, if pass i then (1 : F) else 0) =
    if Function.Bijective x.1 ∧ y = x.2 ∘ x.1 then 1 else 0
  simp only [← ok]
  by_cases h : ∀ i, pass i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem exchange_weight (A : Format) (v : ℕ) (hw : 0 < w) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ j * (4 * w) ≤ u) (hv : A.width ≤ v) :
    WideWeight F u (SortTables F w) (exchangeCheck (j := j) A F) (100000 * 2 ^ j * (j + v + 1)) := by
  obtain ⟨m, hm, f, hf⟩ := cover A v w hw hv
  let test (_ : Fin (v / w + 1)) (z : PermBus j m → Bool) := if PermBus.valid z then (1 : F) else 0
  let read i : PermBus j m → Shuttle A j ⊕ Empty := Sum.inl ∘ slice (fun t => f (i, t))
  have g := wide_sum test read (fun _ => 2000 * 2 ^ j * (w + 1)) hu (fun _ => slice_weight F hu hl hr ha hm)
  have he : weightedSum test read = exchangeCheck A F := by
    funext z
    simpa [weightedSum, test, read, Function.comp_def] using slices F A f hf z
  rw [he] at g
  intro a e
  obtain ⟨l, hk, h⟩ := g a e
  refine ⟨l, hk.trans ?_, h⟩
  have hp : Fintype.card (Shuttle A j) = 2 ^ j * j + 2 ^ j * A.width + 2 ^ j * A.width := by
    rw [Fintype.card_sum]
    change (exchangeIn A j).width + (exchangeOut A j).width = _
    simp [exchangeIn, exchangeOut, Perm]
  have hs : (v / w + 1) * (w + 1) ≤ 2 * v + j + 1 := by
    have := Nat.div_mul_le_self v w
    have := Nat.div_le_self v w
    rw [add_mul, mul_add, mul_one, one_mul]
    omega
  have ht := Nat.mul_le_mul_left (2 ^ j) hs
  have hz := Nat.mul_le_mul_left (2 ^ j) hv
  simp only [hp, Fintype.card_empty, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]
  ring_nf at ht hz ⊢
  omega

theorem exchange (v : ℕ) (hw : 0 < w) (hl : w ≤ j) (hr : j ≤ 2 * w)
    (ha : 2 * 2 ^ j * (4 * w) ≤ u) :
    Access F u (SortTables F w) j v (1000000 * 2 ^ j * (j + v + 1)) := by
  have hu : 3 ≤ u := by
    have := Nat.le_mul_of_pos_left (4 * w) (show 0 < 2 * 2 ^ j by positivity)
    omega
  intro A hv
  have h := Kernel.of_weight hu (exchange_weight F A v hw hl hr hu ha hv)
  have hh : 100000 * 2 ^ j * (j + v + 1) + 4 * (exchangeOut A j).width ≤
      4 * (1000000 * 2 ^ j * (j + v + 1)) + 1000 * 2 ^ j * (j + v + 1) := by
    rw [Format.width_vec]
    have := Nat.mul_le_mul_left (2 ^ j) hv
    ring_nf at this ⊢
    omega
  simpa [exchangeCheck, Function.comp_def] using h.mono hh

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Supply -/
/-!
# Matching active rows with multiplicity

An inactive row contributes no condition. Active rows can have
repeated identifiers, so compare the complete records as multisets.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset Transcript
open scoped Classical

variable {A I J : Type} [Fintype I] [Fintype J]

def count (x : I → Option A) (a : A) : ℕ := ∑ i, if x i = some a then 1 else 0

def Match (x : I → Option A) (y : J → Option A) : Prop := ∀ a, count x a = count y a

theorem count_ofFn [DecidableEq A] [BEq A] [LawfulBEq A] {n : ℕ} (x : Fin n → A) (a : A) :
    (List.ofFn x).count a = ∑ i, if x i = a then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih]
    simp [add_comm]

private theorem count_pad {k : ℕ} (e : I ↪ Fin k) (f : Fin k → ℕ)
    (zero : ∀ i, i ∉ Set.range e → f i = 0) :
    ∑ i, f i = ∑ i, f (e i) := by
  rw [← sum_subset (subset_univ (univ.image e)), sum_image e.injective.injOn]
  exact fun i _ h => zero i (by simpa using h)

private theorem paired_iff {h n : ℕ} (rec : Fin n → Val (Messages.row h 0)) :
    paired (List.ofFn rec) ↔
      ∀ z : Val (word h), (∑ i, if rec i = (true, false, z) then 1 else 0) =
        ∑ i, if rec i = (true, true, z) then 1 else 0 := by
  have eq (x y : Val (Messages.row h 0)) :
      Messages.reverse h 0 x = y ↔ x = Messages.reverse h 0 y :=
    (Messages.reverse_involutive h 0).eq_iff
  simp only [paired, List.map_ofFn, List.perm_iff_count, count_ofFn, Function.comp_apply, eq]
  constructor
  · intro H z
    exact H (true, true, z)
  · rintro H ⟨_|_, _|_, z⟩
    · rfl
    · rfl
    · exact (H z).symm
    · exact H z

def flag {A : Type} (v : Bool) (a : A) := if v then some a else none

private theorem pair_iff {h n : ℕ} (rec : Fin n → Val (Messages.row h 0))
    (e : I ⊕ J ↪ Fin n) (a : I → Bool) (b : J → Bool) (f : I → Val (word h))
    (g : J → Val (word h)) (hl : ∀ i, rec (e (.inl i)) = (a i, false, f i))
    (hr : ∀ i, rec (e (.inr i)) = (b i, true, g i))
    (off : ∀ i, i ∉ Set.range e → (rec i).1 = false) :
    paired (List.ofFn rec) ↔ Match (fun i => flag (a i) (f i)) (fun j => flag (b j) (g j)) := by
  rw [paired_iff]
  have sub (t : Bool) (z : Val (word h)) :
      (∑ i, if rec i = (true, t, z) then 1 else 0) =
        ∑ i, if rec (e i) = (true, t, z) then 1 else 0 := by
    refine count_pad e _ fun i hi => if_neg ?_
    intro he
    exact Bool.false_ne_true ((off i hi).symm.trans (congrArg Prod.fst he))
  unfold Match count
  simp only [sub, Fintype.sum_sum_type, hl, hr]
  have hf (v : Bool) (x y : Val (word h)) : flag v x = some y ↔ v = true ∧ x = y := by
    cases v <;> simp [flag]
  simp only [Prod.mk.injEq, true_and, and_false, false_and, Bool.true_eq_false,
    Bool.false_eq_true, ite_false, sum_const_zero, zero_add, add_zero, hf]

variable {X : Type} [Fintype X]

/-- Each row has one activity bit followed by an arbitrary set of
named data bits. Taps may specify constants. -/
abbrev RowTap (X B : Type) := Option B → X ⊕ Bool

def RowTap.read {B : Type} (a : RowTap X B) (x : X → Bool) : Option (B → Bool) :=
  flag (Sum.elim x id (a none)) (fun b => Sum.elim x id (a (some b)))

/-- Two sorts check equality of multisets without any promise that the
active addresses provide a permutation. -/
theorem match_rows {F B : Type} [Field F] [Fintype B] {w j u : ℕ} {L : Set (Table F)}
    (ok : ∀ (_ : LinearOrder (Val (Messages.row (Fintype.card B) 0))),
      Fast F (Messages.row (Fintype.card B) 0) → sorter F (Messages.row (Fintype.card B) 0) j ∈ L)
    (hu : 3 ≤ u) (room : 2 * 2 ^ j * (Fintype.card B + 2) ≤ u) (width : Fintype.card B + 2 ≤ 4 * w)
    (n : Fintype.card I + Fintype.card J ≤ 2 ^ j)
    (f : I → RowTap X B) (g : J → RowTap X B) :
    WideWeight F u L (fun x => if Match (fun i => (f i).read x) (fun i => (g i).read x) then 1 else 0)
      (4 * Fintype.card X + 1000 * 2 ^ j * (1 + w)) := by
  let h := Fintype.card B
  let e : I ⊕ J ↪ Fin (2 ^ j) := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using n))
  let p : slots (word h) ≃ B := Fintype.equivOfCardEq (by simp [h])
  let code : (B → Bool) ≃ Val (word h) := (p.symm.arrowCongr (.refl _)).trans (bits (word h)).symm
  let row (t : Bool) (r : RowTap X B) : slots (Messages.row h 0) → X ⊕ Bool :=
    Sum.elim (fun _ => r none) (Sum.elim (fun _ => .inr t) (fun j => r (some (p j))))
  let tap := Function.extend e (Sum.elim (row false ∘ f) (row true ∘ g)) (fun _ _ => .inr false)
  have H := packet_with F (H := h) (z := 0) ok hu room width tap
  convert H using 1
  funext x
  let recd (i : Fin (2 ^ j)) := (bits (Messages.row h 0)).symm (Sum.elim x id ∘ tap i)
  let a (t : RowTap X B) := Sum.elim x id (t none)
  let b (t : RowTap X B) := code (fun i => Sum.elim x id (t (some i)))
  have hl (i : I) : recd (e (.inl i)) = (a (f i), false, b (f i)) := by
    unfold recd tap
    rw [e.injective.extend_apply]
    rfl
  have hr (i : J) : recd (e (.inr i)) = (a (g i), true, b (g i)) := by
    unfold recd tap
    rw [e.injective.extend_apply]
    rfl
  have off i (hi : i ∉ Set.range e) : (recd i).1 = false := by
    unfold recd tap
    rw [Function.extend_apply' _ _ _ hi]
    rfl
  have he := pair_iff recd e _ _ _ _ hl hr off
  have hv (t : RowTap X B) (z : B → Bool) :
      flag (a t) (b t) = some (code z) ↔ t.read x = some z := by
    unfold RowTap.read flag a b
    split_ifs <;> simp
  have eq : paired (packetRows tap x) ↔ Match (fun i => (f i).read x) (fun i => (g i).read x) := by
    change paired (List.ofFn recd) ↔ _
    rw [he]
    unfold Match count
    constructor
    · intro hm z
      have hx := hm (code z)
      simp only [hv] at hx
      convert! hx using 1 <;> congr! 2
    · intro hm z
      obtain ⟨z, rfl⟩ := code.surjective z
      simp only [hv]
      convert! hm z using 1 <;> congr! 2
  simp only [eq]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-!
# Canonical allocation to bands

A band has a fixed number of rows for one exterior name. Sort the
active data together with empty rows. The multiset fixes the entire
sorted band, so guessing it adds no multiplicity.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

variable {I J A B : Type} [Fintype I] [Fintype J]

theorem match_map (f : I → Option A) (g : J → Option A) (e : A ↪ B) :
    Match (fun i => (f i).map e) (fun j => (g j).map e) ↔ Match f g := by
  have same (x : Option A) (a : A) : x.map e = some (e a) ↔ x = some a := by
    cases x <;> simp
  unfold Match count
  constructor
  · intro h a
    simpa only [same] using h (e a)
  · intro h b
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      simpa only [same] using h a
    · have hn (x : Option A) : x.map e ≠ some b := by
        cases x with
        | none => simp
        | some a => exact fun h => hb ⟨a, Option.some.inj h⟩
      simp [hn]

theorem count_pos (f : I → Option A) (a : A) : 0 < count f a ↔ ∃ i, f i = some a := by
  simp only [count, sum_boole, Nat.cast_id, card_pos, filter_nonempty_iff, mem_univ, true_and]

/-- Match transfers any condition on the active records. -/
theorem Match.all {f : I → Option A} {g : J → Option A} (h : Match f g) (P : A → Prop) :
    (∀ i a, f i = some a → P a) ↔ (∀ j a, g j = some a → P a) := by
  have hh a : (∃ i, f i = some a) ↔ ∃ j, g j = some a := by rw [← count_pos, ← count_pos, h a]
  constructor
  · intro h j a he
    obtain ⟨i, hi⟩ := (hh a).mpr ⟨j, he⟩
    exact h i a hi
  · intro h i a he
    obtain ⟨j, hj⟩ := (hh a).mp ⟨i, he⟩
    exact h j a hj

private theorem zeros [Fintype A] (x : I → Option A) :
    (∑ i, if x i = none then 1 else 0) + (∑ a, count x a) = Fintype.card I := by
  unfold count
  rw [sum_comm, ← sum_add_distrib]
  trans ∑ _i : I, 1
  · apply sum_congr rfl
    intro i _
    cases x i <;> simp
  · simp

private theorem monotone_unique [Fintype A] [LinearOrder (Option A)] {n : ℕ}
    (x y : Fin n → Option A) (hx : Monotone x) (hy : Monotone y) (h : Match x y) : x = y := by
  apply List.ofFn_injective
  apply List.Perm.eq_of_pairwise' hx.sortedLE_ofFn.pairwise hy.sortedLE_ofFn.pairwise
  apply List.perm_iff_count.mpr
  intro a
  rw [count_ofFn, count_ofFn]
  cases a with
  | some a => exact h a
  | none =>
    have h₁ := zeros x
    have h₂ := zeros y
    have hs : count x = count y := funext h
    rw [hs] at h₁
    omega

theorem band [Fintype A] [LinearOrder (Option A)] (x : I → Option A) (n : ℕ)
    (cap : (univ.filter fun i => x i ≠ none).card ≤ n) :
    ∃! y : Fin n → Option A, Monotone y ∧ Match x y := by
  let live := univ.filter fun i => x i ≠ none
  obtain ⟨e⟩ : Nonempty (↥live ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using cap)
  let z := Function.extend e (fun i => x i.val) (fun _ => none)
  have he : Match x z := by
    intro a
    unfold count
    rw [← sum_subset (subset_univ live), ← sum_subset (subset_univ (univ.image e))]
    · rw [sum_image e.injective.injOn, ← sum_coe_sort live]
      exact sum_congr rfl fun i _ => by rw [show z (e i) = x i.val from e.injective.extend_apply _ _ _]
    · intro i _ hi
      rw [show z i = none from Function.extend_apply' _ _ _ (by simpa using hi)]
      rfl
    · intro i _ hi
      have : x i = none := by simpa [live] using hi
      simp [this]
  let y := z ∘ Tuple.sort z
  have hy : Match x y := fun a => (he a).trans
    (Equiv.sum_comp (Tuple.sort z) (fun i => if z i = some a then 1 else 0)).symm
  exact ⟨y, ⟨Tuple.monotone_sort z, hy⟩, fun w hw =>
    monotone_unique _ _ hw.1 (Tuple.monotone_sort z) (fun a => (hw.2 a).symm.trans (hy a))⟩

def label (f : I → Option J) (x : I → A) (i : I) := (f i).map (fun j => (j, x i))
def names {n : ℕ} (y : J → Fin n → Option A) (p : J × Fin n) := (y p.1 p.2).map (Prod.mk p.1)

theorem by_name {n : ℕ} (f : I → Option J) (x : I → A) (y : J → Fin n → Option A) :
    Match (label f x) (names y) ↔
      ∀ j, Match (fun i => if f i = some j then some (x i) else none) (y j) := by
  have first (j : J) (a : A) : count (label f x) (j, a) =
      count (fun i => if f i = some j then some (x i) else none) a := by
    unfold count label
    refine sum_congr rfl fun i _ => ?_
    cases he : f i with
    | none => simp [he]
    | some k => by_cases hk : k = j <;> simp [he, hk]
  have second (j : J) (a : A) : count (names y) (j, a) = count (y j) a := by
    unfold count names
    rw [Fintype.sum_prod_type, sum_eq_single j]
    · exact sum_congr rfl fun t _ => by cases y j t <;> simp
    · intro k _ hk
      exact sum_eq_zero fun t _ => by cases y k t <;> simp [hk]
    · simp
  unfold Match
  simp only [Prod.forall, first, second]

/-- Padding and monotonicity remove any selector multiplicity. -/
theorem bands [Fintype A] [LinearOrder (Option A)] (f : I → Option J) (x : I → A) (n : ℕ)
    (cap : ∀ j, count f j ≤ n) :
    ∃! y : J → Fin n → Option A, (∀ j, Monotone (y j)) ∧ Match (label f x) (names y) := by
  have each (j : J) := band (fun i => if f i = some j then some (x i) else none) n
    (by simpa [count, sum_boole] using cap j)
  choose y hy uniq using each
  exact ⟨y, ⟨fun j => (hy j).1, (by_name f x y).mpr fun j => (hy j).2⟩,
    fun t ht => funext fun j => uniq j _ ⟨ht.1 j, (by_name _ _ _).mp ht.2 j⟩⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-! # Canonical Boolean encoding of a band and the adjacent-row check -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset Transcript
open scoped Classical

variable {F X Y B I J : Type} [Field F]

def encode (s : Option (B → Bool)) : Option B → Bool
  | none => s.isSome
  | some i => (s.getD (fun _ => false)) i

def decode (f : Option B → Bool) : Option (B → Bool) :=
  if f none then some (fun i => f (some i)) else none

@[simp] theorem decode_encode (s : Option (B → Bool)) : decode (encode s) = s := by
  cases s <;> rfl

abbrev Store (J : Type) (n : ℕ) (B : Type) := J × Fin n × Option B

def line {n : ℕ} (z : Store J n B → Bool) (j : J) (i : Fin n) (p : Option B) := z (j, i, p)

def data {n : ℕ} (z : Store J n B → Bool) (j : J) (i : Fin n) := decode (line z j i)

def Canonical [LinearOrder (Option (B → Bool))] {n : ℕ} (z : Store J n B → Bool) : Prop :=
  (∀ j i, line z j i = encode (data z j i)) ∧ ∀ j, Monotone (data z j)

theorem unique_store [Fintype B] [LinearOrder (Option (B → Bool))] [Fintype I] [Fintype J]
    (f : I → Option J) (x : I → B → Bool) (n : ℕ) (cap : ∀ j, count f j ≤ n) :
    ∃! z : Store J n B → Bool, Canonical z ∧ Match (label f x) (names (data z)) := by
  obtain ⟨y, ⟨hm, hp⟩, uniq⟩ := bands f x n cap
  let z (u : Store J n B) := encode (y u.1 u.2.1) u.2.2
  have eq : data z = y := funext fun j => funext fun i => decode_encode _
  refine ⟨z, ?_, ?_⟩
  · change Canonical z ∧ Match _ (names (data z))
    unfold Canonical
    rw [eq]
    exact ⟨⟨fun _ _ => rfl, hm⟩, hp⟩
  · intro t ht
    have he := uniq _ ⟨ht.1.2, ht.2⟩
    funext ⟨j, i, p⟩
    have := ht.1.1 j i
    rw [he] at this
    exact congrFun this p

private def next {n : ℕ} (k : Fin n) : Fin n :=
  if h : k.val + 1 < n then ⟨k.val + 1, h⟩ else k

private theorem monotone {A : Type} [Preorder A] {n : ℕ} (f : Fin n → A) :
    Monotone f ↔ ∀ i, f i ≤ f (next i) := by
  refine ⟨fun h i => h ?_, fun h => ?_⟩
  · unfold next
    split <;> simp [Fin.le_def]
  cases n with
  | zero => exact fun i => i.elim0
  | succ n =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have he : next i.castSucc = i.succ := by ext; simp [next]
    rw [← he]
    exact h _

theorem all_flags [Fintype I] (p : I → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : F) else 0) = if ∀ i, p i then 1 else 0 := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

variable [Fintype X] [Fintype B] [LinearOrder (Option (B → Bool))] [Fintype J]

/-- Verify canonical order and inactive padding by overlapping pairs of
rows. The dictionary needs no name bits. -/
theorem check_store {w j u n : ℕ} (tap : Store J n B → X) (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (small : 2 * (Fintype.card B + 1) < j) (rows : Fintype.card J * n ≤ 2 ^ j) :
    WideWeight F u (Allowed F w) (fun x => if Canonical (x ∘ tap) then 1 else 0)
      (4 * Fintype.card X + 11000 * 2 ^ j * (1 + j)) := by
  let : LE (Option (B → Bool)) := (inferInstance : LinearOrder (Option (B → Bool))).toLE
  let test (a b : Option B → Bool) := a = encode (decode a) ∧ decode a ≤ decode b
  let f (x : Option B ⊕ Option B → Bool) : F :=
    if test (x ∘ Sum.inl) (x ∘ Sum.inr) then 1 else 0
  let read (i : J × Fin n) : Option B ⊕ Option B → X ⊕ Bool :=
    Sum.elim (fun k => .inl (tap (i.1, i.2, k))) (fun k => .inl (tap (i.1, next i.2, k)))
  have h := dictionary hj hj' hu ha (by simpa [two_mul] using small)
    (by simpa using rows) f read
  have eq (x : X → Bool) : (∏ i, f (Sum.elim x id ∘ read i)) =
      if Canonical (x ∘ tap) then 1 else 0 := by
    let z := x ∘ tap
    have eq (i : J × Fin n) : f (Sum.elim x id ∘ read i) =
        if test (line z i.1 i.2) (line z i.1 (next i.2)) then 1 else 0 := rfl
    simp_rw [eq]
    rw [all_flags]
    simp only [Prod.forall, test, forall_and, Canonical, monotone, data, z]
  simp_rw [eq] at h
  intro a i
  obtain ⟨v, hv, hnet⟩ := h a i
  exact ⟨v, hv, hnet.mono le_rfl sort_allowed⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-! # Soundness of checking an exterior band against its original stacks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Finset
open scoped Classical

variable {I J S Q A B : Type} [Fintype I] [Fintype J]

private theorem sum_active [Fintype A] (x : I → Option A) (f : Option A → ℕ) (hf : f none = 0) :
    (∑ i, f (x i)) = ∑ a, count x a * f (some a) := by
  simp only [count, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  cases x i <;> simp [hf, ite_mul]

/-- Expand active records into their active slots. -/
def flatten (f : A → Q → Option B) (x : I → Option A) (i : I × Q) :=
  (x i.1).bind fun a => f a i.2

theorem Match.flatten [Fintype Q] [Fintype A] {x : I → Option A} {y : J → Option A}
    (h : Match x y) (f : A → Q → Option B) :
    Match (flatten f x) (flatten f y) := by
  intro b
  let wt (a : Option A) := ∑ q, if a.bind (fun v => f v q) = some b then 1 else 0
  have zero : wt none = 0 := by simp [wt]
  simp only [count, Fintype.sum_prod_type]
  change ∑ i, wt (x i) = ∑ j, wt (y j)
  rw [sum_active x wt zero, sum_active y wt zero]
  exact sum_congr rfl fun a _ => congrArg (· * wt (some a)) (h a)

theorem originals [Fintype S] (src : S → A) (keys : I → Option S) (payload : I → A)
    (unique : ∀ s, ∃! i, keys i = some s) :
    Match (fun s => some (s, src s)) (label keys payload) ↔
      ∀ i s, keys i = some s → payload i = src s := by
  constructor
  · intro h i s hi
    have ht := (h.all (fun k => k.2 = src k.1)).mp (by intro j _ he; cases he; rfl)
    exact ht i (s, payload i) (by simp [label, hi])
  · intro h
    rintro ⟨s, a⟩
    obtain ⟨i, hi, hu⟩ := unique s
    unfold count
    rw [sum_eq_single s, sum_eq_single i]
    · simp [label, hi, h i s hi]
    · intro j _ hn
      apply if_neg
      intro he
      have hj : keys j = some s := by
        simpa [label, Function.comp_def] using congrArg (Option.map Prod.fst) he
      exact hn (hu j hj)
    · simp
    · intro t _ ht; simp [ht]
    · simp

abbrev Body (Q K P : Type) := Q × (Option K ⊕ P)

def stackRead {K P : Type} (x : Body Q K P → Bool) (q : Q) : Option (K ⊕ P → Bool) :=
  if x (q, .inl none) then some (Sum.elim (fun i => x (q, .inl (some i))) (fun i => x (q, .inr i)))
    else none

def concat {K P : Type} (code : A ↪ (K → Bool)) : A × (P → Bool) ↪ (K ⊕ P → Bool) where
  toFun x := Sum.elim (code x.1) x.2
  inj' _ _ h := Prod.ext (code.injective (congrArg (· ∘ Sum.inl) h)) (congrArg (· ∘ Sum.inr) h)

variable {K P : Type} [Fintype S] [Fintype Q] [Fintype K] [Fintype P] {n : ℕ}

/-- Input locations are known only through the descriptors on the
active internal rows. No addresses of padding stacks are required. -/
theorem compare (f : I → Option J) (g : I → Q → Option S)
    (cover : ∀ j s, ∃! i : I × Q, f i.1 = some j ∧ g i.1 i.2 = some s)
    (code : S ↪ (K → Bool)) (src : J → S → P → Bool)
    (x : I → Body Q K P → Bool)
    (ok : ∀ i j, f i = some j → ∀ q, stackRead (x i) q =
      (g i q).map (fun s => concat code (s, fun p => x i (q, .inr p))))
    (y : J → Fin n → Option (Body Q K P → Bool)) (copied : Match (label f x) (names y)) :
    (∀ j, Match (fun s => some (concat code (s, src j s))) (flatten stackRead (y j))) ↔
      ∀ i j q s, f i = some j → g i q = some s → (fun p => x i (q, .inr p)) = src j s := by
  have each (j : J) : Match (fun s => some (concat code (s, src j s))) (flatten stackRead (y j)) ↔
      ∀ i q s, f i = some j → g i q = some s → (fun p => x i (q, .inr p)) = src j s := by
    let key (t : I × Q) := if f t.1 = some j then g t.1 t.2 else none
    let pay (t : I × Q) (p : P) := x t.1 (t.2, .inr p)
    have hit (a : I × Q) (s : S) : key a = some s ↔ f a.1 = some j ∧ g a.1 a.2 = some s := by
      unfold key; split_ifs <;> simp_all
    have uniq (s : S) : ∃! a, key a = some s := by simpa only [hit] using cover j s
    have eq : flatten stackRead (fun i => if f i = some j then some (x i) else none) =
        fun i => (label key pay i).map (concat code) := by
      funext ⟨i, q⟩
      by_cases hi : f i = some j
      · simp only [flatten, label, key, if_pos hi, Option.bind_some, ok _ _ hi, Option.map_map]
        rfl
      · simp [flatten, label, key, hi]
    have he := ((by_name f x y).mp copied j).flatten stackRead
    rw [eq] at he
    change Match (fun s => (some (s, src j s)).map (concat code)) _ ↔ _
    have transfer (p : S → Option (K ⊕ P → Bool)) :
        Match p (flatten stackRead (y j)) ↔ Match p (fun i => (label key pay i).map (concat code)) :=
      ⟨fun h a => (h a).trans (he a).symm, fun h a => (h a).trans (he a)⟩
    rw [transfer, match_map, originals _ _ _ uniq]
    simp only [hit, Prod.forall, and_imp, pay]
  exact ⟨fun h i j => (each j).mp (h j) i, fun h j => (each j).mpr (fun i => h i j)⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-!
# Supplying exterior addresses from ordinary port headers

Only an active exterior row needs its original name. Its stack
addresses live inside its short descriptor, in the same order as
the payloads. A long sort puts all such descriptors in fixed bands.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
open Transcript
open scoped Classical

structure Input (X I J S Q N K P : Type) where
  names : J ↪ (N → Bool)
  keys : S ↪ (K → Bool)
  header : I → RowTap X N
  body : I → Body Q K P → X ⊕ Bool
  source : J → S → P → X

namespace Input
variable {X I J S Q N K P : Type} (A : Input X I J S Q N K P)


def payload (x : X → Bool) (i : I) := Sum.elim x id ∘ A.body i

variable [Fintype I] {n : ℕ}

structure Valid (n : ℕ) (x : X → Bool) (f : I → Option J) (id : I → Q → Option S) : Prop where
  names : ∀ i, (A.header i).read x = (f i).map A.names
  stack : ∀ i j, f i = some j → ∀ q, stackRead (A.payload x i) q =
    (id i q).map (fun s => concat A.keys (s, fun p => A.payload x i (q, .inr p)))
  cover : ∀ j s, ∃! a : I × Q, f a.1 = some j ∧ id a.1 a.2 = some s
  cap : ∀ j, count f j ≤ n

def Supplied (x : X → Bool) (f : I → Option J) (id : I → Q → Option S) : Prop :=
  ∀ i j q s, f i = some j → id i q = some s →
    (fun p => A.payload x i (q, .inr p)) = x ∘ A.source j s

variable [Fintype J] [Fintype Q] [Fintype N] [Fintype K] [Fintype P] [Fintype X]
  {F : Type} [Field F] {j w u : ℕ}

local notation "Z" => Store J n (Body Q K P)
local notation "B" => N ⊕ Body Q K P

theorem long_sort (hu : 3 ≤ u) (hj : w ≤ j) (hj' : j ≤ 2 * w)
    (room : 2 * 2 ^ j * (Fintype.card B + 2) ≤ u)
    (hb : w ≤ Fintype.card B + 2) (hw : Fintype.card B + 2 ≤ 4 * w)
    (hn : Fintype.card I + Fintype.card J * n ≤ 2 ^ j) :
    ∃ f : (X ⊕ Z → Bool) → F,
      WideWeight F u (Allowed F w) f (4 * Fintype.card (X ⊕ Z) + 1000 * 2 ^ j * (1 + w)) ∧
      ∀ (x : X → Bool) (own : I → Option J),
        (∀ i, (A.header i).read x = (own i).map A.names) → ∀ z : Z → Bool,
        f (Sum.elim x z) = if Match (label own (A.payload x)) (Exterior.names (data z)) then 1 else 0 := by
  let left (i : I) : RowTap (X ⊕ Z) B
    | none => Sum.map Sum.inl id (A.header i none)
    | some (.inl k) => Sum.map Sum.inl id (A.header i (some k))
    | some (.inr k) => Sum.map Sum.inl id (A.body i k)
  let right (q : J × Fin n) : RowTap (X ⊕ Z) B
    | none => .inl (.inr (q.1, q.2, none))
    | some (.inl k) => .inr (A.names q.1 k)
    | some (.inr k) => .inl (.inr (q.1, q.2, some k))
  let a := Messages.row (Fintype.card B) 0
  have ha : wd a = Fintype.card B + 2 := wd_word _
  have ok (o : LinearOrder (Val a)) (hf : Fast F a) : sorter F a j ∈ Allowed F w :=
    .inl ⟨j, a, o, hf, hj, hj', hb.trans_eq ha.symm, ha.le.trans hw, rfl⟩
  have h := match_rows ok hu room hw (by simpa using hn) left right
  refine ⟨_, h, fun x own ho z => ?_⟩
  have eval (k : X ⊕ Bool) : Sum.elim (Sum.elim x z) id (Sum.map Sum.inl id k) = Sum.elim x id k := by
    cases k <;> rfl
  have hl (i : I) : (left i).read (Sum.elim x z) =
      (label own (A.payload x) i).map (concat A.names) := by
    let head := (A.header i).read x
    have key : (left i).read (Sum.elim x z) = head.map (fun f => Sum.elim f (A.payload x i)) := by
      change (if _ then some _ else none) = Option.map _ (if _ then some _ else none)
      simp only [left, eval]
      split_ifs
      · apply congrArg some
        funext k; cases k <;> exact eval _
      · rfl
    rw [key, show head = _ from ho i]
    cases he : own i <;> simp only [label, he, Option.map_none, Option.map_some]
    rfl
  have hr (i : J × Fin n) : (right i).read (Sum.elim x z) =
      (Exterior.names (data z) i).map (concat A.names) := by
    change (if z (i.1, i.2, none) then some _ else none) =
      Option.map _ (Option.map _ (if z (i.1, i.2, none) then some _ else none))
    split_ifs
    · apply congrArg some
      funext k; cases k <;> rfl
    · rfl
  simp only [hl, hr, match_map]

end Input
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior
end

/-! # Checking the contents of each exterior band by short sorts -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Input
open Transcript
open scoped Classical

variable {X I J S Q N K P : Type} [Fintype X] [Fintype J] [Fintype S]
  [Fintype Q] [Fintype K] [Fintype P] (A : Input X I J S Q N K P)
  {F : Type} [Field F] {w h u n : ℕ}

local notation "Z" => Store J n (Body Q K P)
local notation "B" => Body Q K P

def Short (x : X → Bool) (z : Z → Bool) : Prop :=
  ∀ j, Match (fun s => some (concat A.keys (s, x ∘ A.source j s))) (flatten stackRead (data z j))

/-- Each short sort uses only a stack identifier and one stack. It
does not carry a host address or the name of the exterior bit. -/
theorem short_sort [LinearOrder (Option (B → Bool))] (hu : 3 ≤ u)
    (size : Fintype.card S + n * Fintype.card Q ≤ 2 ^ h)
    (small : 2 * 2 ^ h * (Fintype.card K + Fintype.card P + 2) ≤ min u (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))) :
    ∃ f : (X ⊕ Z → Bool) → F,
      WideWeight F u (Allowed F w) f
        (8 * Fintype.card (X ⊕ Z) + 10000 * Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3)) ∧
      ∀ x z, Canonical z → f (Sum.elim x z) = if A.Short x z then 1 else 0 := by
  let L := Fintype.card (K ⊕ P)
  let T := (S × P) ⊕ (Fin n × B)
  let left (s : S) : RowTap T (K ⊕ P)
    | none => .inr true
    | some (.inl i) => .inr (A.keys s i)
    | some (.inr i) => .inl (.inl (s, i))
  let right (c : Fin n × Q) : RowTap T (K ⊕ P)
    | none => .inl (.inr (c.1, c.2, .inl none))
    | some (.inl i) => .inl (.inr (c.1, c.2, .inl (some i)))
    | some (.inr i) => .inl (.inr (c.1, c.2, .inr i))
  let b := Messages.row L 0
  have hb : wd b = L + 2 := wd_word _
  have hl : L = Fintype.card K + Fintype.card P := Fintype.card_sum
  have ok (o : LinearOrder (Val b)) (hf : Fast F b) : sorter F b h ∈ Allowed F w := by
    refine Or.inr ⟨sort_cheap _ _ hf _ (by omega), ?_⟩
    rw [arity_sorter, hb, hl]
    exact le_min_iff.mp (le_min_iff.mp small).2
  let f (x : T → Bool) : F := if Match (fun i => (left i).read x) (fun c => (right c).read x) then 1 else 0
  let cost := 4 * Fintype.card T + 1000 * 2 ^ h * (1 + (L + 2))
  have key : WideWeight F u (Allowed F w) f cost :=
    match_rows (w := L + 2) ok hu (by simpa using (le_min_iff.mp small).1)
      (by unfold L; omega) (by simpa using size) left right
  let loc (j : J) : T → X ⊕ Z
    | .inl (s, t) => .inl (A.source j s t)
    | .inr (i, k) => .inr (j, i, some k)
  have net := wide_sum (fun _ : J => f) (fun i t => (Sum.inl (loc i t) : (X ⊕ Z) ⊕ Empty))
    (fun _ => cost) hu (fun _ => key)
  let g (x : X ⊕ Z → Bool) := ∏ j, f (x ∘ loc j)
  have hg : WideWeight F u (Allowed F w) g (8 * Fintype.card (X ⊕ Z) + 9 * (Fintype.card J * cost)) := by
    convert net using 1
    · funext x; simp [g, weightedSum, Function.comp_def]
    · simp
  refine ⟨g, ?_, fun x z hp => ?_⟩
  · have hT : Fintype.card T ≤ 2 ^ h * (L + 1) := by
      simp only [T, Body, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, hl]
      have := Nat.mul_le_mul_right (Fintype.card K + Fintype.card P + 1) size
      nlinarith only [this, Nat.zero_le (Fintype.card S * Fintype.card K), Nat.zero_le (Fintype.card S)]
    have hc : 9 * cost ≤ 10000 * 2 ^ h * (L + 3) := by
      unfold cost
      nlinarith only [hT, Nat.zero_le (2 ^ h), Nat.zero_le (2 ^ h * L)]
    intro a ix
    obtain ⟨v, hv, hn⟩ := hg a ix
    refine ⟨v, hv.trans (Nat.add_le_add_left ?_ _), hn⟩
    rw [← hl]
    nlinarith only [Nat.mul_le_mul_left (Fintype.card J) hc]
  · have hleft j s : (left s).read (Sum.elim x z ∘ loc j) =
        some (concat A.keys (s, x ∘ A.source j s)) := by
      apply congrArg some
      funext i; cases i <;> rfl
    have hright (j : J) (a : Fin n × Q) :
        (right a).read (Sum.elim x z ∘ loc j) = flatten stackRead (data z j) a := by
      let y := line z j a.1
      have he : (right a).read (Sum.elim x z ∘ loc j) = stackRead (y ∘ some) a.2 := by
        change (if y _ then some _ else none) = (if y _ then some _ else none)
        split_ifs
        · apply congrArg some
          funext i; cases i <;> rfl
        · rfl
      have hc : y = encode (data z j a.1) := hp.1 _ _
      rw [he, hc]
      unfold flatten
      cases data z j a.1 <;> rfl
    change (∏ j, f (Sum.elim x z ∘ loc j)) = _
    simp only [f, hleft, hright]
    rw [all_flags]
    unfold Short
    congr! 1

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Input
end

/-!
# Exterior supply without a prescribed permutation of the blocks

Use one long sort to identify the assigned bands, a dictionary to
make their ordering and padding unique, and one short sort per
exterior name to compare each complete stack.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Input
open Transcript Finset
open scoped Classical

variable {X Z F : Type} [Field F] [Fintype X] [Fintype Z] {w u : ℕ}

private theorem combine {a b c : (X ⊕ Z → Bool) → F} {p q r : ℕ} (hu : 3 ≤ u)
    (ha : WideWeight F u (Allowed F w) a p)
    (hb : WideWeight F u (Allowed F w) b q)
    (hc : WideWeight F u (Allowed F w) c r) :
    WideWeight F u (Allowed F w)
      (fun x => ∑ z, a (Sum.elim x z) * b (Sum.elim x z) * c (Sum.elim x z))
      (8 * Fintype.card (X ⊕ Z) + 9 * (p + q + r)) := by
  let f : Fin 3 → (X ⊕ Z → Bool) → F := ![a, b, c]
  let t : Fin 3 → ℕ := ![p, q, r]
  have h : ∀ i, WideWeight F u (Allowed F w) (f i) (t i) := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  convert wide_sum f (fun _ => id) t hu h using 1
  · funext x
    simp [weightedSum, Fin.prod_univ_three, f]
  · simp [Fin.sum_univ_three, t]

variable {I J S Q N K P : Type} [Fintype I] [Fintype J] [Fintype S]
  [Fintype Q] [Fintype N] [Fintype K] [Fintype P]
  (A : Input X I J S Q N K P) {h j n : ℕ}

local notation "B" => Body Q K P
local notation "Tape" => Store J n B

/-- On any valid assignment of row names and local stack addresses,
the test compares exactly the required exterior bits. It receives no
inverse permutation or addresses for empty slots. -/
theorem supply (hu : 3 ≤ u) (hj : w ≤ j) (hj' : j + 1 ≤ 2 * w)
    (ha : 2 * 2 ^ (j + 1) * (2 * j + 2) ≤ u)
    (low : w ≤ Fintype.card N + Fintype.card B + 2)
    (high : Fintype.card N + Fintype.card B + 2 ≤ 4 * w)
    (small : 2 * (Fintype.card B + 1) < j)
    (rows : Fintype.card I + Fintype.card J * n ≤ 2 ^ j)
    (size : Fintype.card S + n * Fintype.card Q ≤ 2 ^ h)
    (arity : 2 * 2 ^ h * (Fintype.card K + Fintype.card P + 2) ≤ min u (min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))) :
    ∃ f : (X → Bool) → F,
      WideWeight F u (Allowed F w) f
        (1000000 * (Fintype.card X + 2 ^ j * (1 + w) + Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3))) ∧
      ∀ x owner idx, A.Valid n x owner idx → f x = if A.Supplied x owner idx then 1 else 0 := by
  let order := Fintype.equivFin (Option (B → Bool))
  let : LinearOrder (Option (B → Bool)) := LinearOrder.lift' order order.injective
  have room : 2 * 2 ^ j * (Fintype.card (N ⊕ B) + 2) ≤ u := by
    rw [Fintype.card_sum]
    calc
      _ ≤ 2 * 2 ^ j * (4 * w) := Nat.mul_le_mul_left _ high
      _ ≤ 2 * 2 ^ (j + 1) * (2 * j + 2) := by rw [pow_succ]; nlinarith only [Nat.mul_le_mul_left (2 ^ j) hj, Nat.zero_le (2 ^ j)]
      _ ≤ _ := ha
  obtain ⟨f, hf, ef⟩ := A.long_sort (F := F) hu hj (by omega) room
    (by rwa [Fintype.card_sum]) (by rwa [Fintype.card_sum]) rows
  have ht := check_store (F := F) (Sum.inr : Tape → X ⊕ Tape) hj hj' hu ha small (by omega)
  obtain ⟨g, hg, eg⟩ := A.short_sort (F := F) hu size arity
  let check (x : X → Bool) (z : Tape → Bool) :=
    f (Sum.elim x z) * (if Canonical z then 1 else 0) * g (Sum.elim x z)
  refine ⟨fun x => ∑ z, check x z, ?_, ?_⟩
  · have net := combine hu hf ht hg
    intro a ix
    obtain ⟨v, hv, hn⟩ := net a ix
    refine ⟨v, hv.trans ?_, hn⟩
    have hstore : Fintype.card Tape ≤ 2 ^ j * w := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, ← mul_assoc]
      exact Nat.mul_le_mul (by omega) (by omega)
    rw [Fintype.card_sum]
    have hh := Nat.mul_le_mul_left (2 ^ j) hj'
    have hshort := Nat.zero_le (Fintype.card J * 2 ^ h * (Fintype.card K + Fintype.card P + 3))
    nlinarith only [hh, hstore, Nat.zero_le (2 ^ j), Nat.zero_le (2 ^ j * w),
      Nat.zero_le (Fintype.card X), hshort]
  · intro x owner idx hvalid
    obtain ⟨z, ⟨hz, hcopy⟩, uniq⟩ := unique_store owner (A.payload x) n hvalid.cap
    change (∑ z, check x z) = _
    rw [sum_eq_single z]
    · unfold check
      rw [ef x owner hvalid.names, if_pos hcopy, if_pos hz, one_mul, one_mul, eg x z hz]
      have hs : A.Short x z ↔ A.Supplied x owner idx :=
        compare owner idx hvalid.cover A.keys (fun j s => x ∘ A.source j s)
          (A.payload x) hvalid.stack (data z) hcopy
      simp only [hs]
    · intro t _ hn
      unfold check
      by_cases hp : Canonical t
      · have hc : ¬Match (label owner (A.payload x)) (Exterior.names (data t)) :=
          fun hh => hn (uniq _ ⟨hp, hh⟩)
        rw [ef x owner hvalid.names, if_neg hc, zero_mul, zero_mul]
      · rw [if_neg hp, mul_zero, zero_mul]
    · simp

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Exterior.Input
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Processor.Guard -/
/-! # Padding finite tables and private bit assignments -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Finset
variable {F A B : Type} [Field F] (e : A ↪ B)

/-- An unused position must contain zero. -/
def unused (j : B) (x : Bool) : F :=
  if x = false ∨ ∃ i, e i = j then 1 else 0

variable [Fintype A] [Fintype B]

theorem prod_padded (g : B → F) (hone : ∀ j, (¬∃ i, e i = j) → g j = 1) :
    (∏ j, g j) = ∏ i, g (e i) := by
  rw [← prod_map univ e g]
  symm
  exact prod_subset (subset_univ _) (fun j _ hj => hone j (by simpa using hj))

/-- Each assignment on the active bits has exactly one extension with
nonzero padding weight, even in characteristic two. -/
theorem sum_padded [DecidableEq A] [DecidableEq B] (f : (A → Bool) → F) :
    (∑ y : B → Bool, f (y ∘ e) * ∏ j, unused e j (y j)) = ∑ x, f x := by
  let pad (x : A → Bool) := Function.extend e x (fun _ => false)
  have hp (x) : pad x ∘ e = x := funext fun i => e.injective.extend_apply x (fun _ => false) i
  have hi : Function.Injective pad := fun x y h => by rw [← hp x, h, hp]
  let S := univ.image pad
  have hz (y : B → Bool) (hy : y ∉ S) : (∏ j, unused e j (y j)) = (0 : F) := by
    have hne : pad (y ∘ e) ≠ y := fun h => hy (mem_image.mpr ⟨_, mem_univ _, h⟩)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    apply prod_eq_zero (mem_univ j)
    have hn : ¬ ∃ i, e i = j := by
      rintro ⟨i, rfl⟩
      exact hj (congrFun (hp (y ∘ e)) i)
    have : y j ≠ false := fun h => hj ((Function.extend_apply' _ _ _ hn).trans h.symm)
    exact if_neg (not_or.mpr ⟨this, hn⟩)
  calc
    _ = ∑ y ∈ S, f (y ∘ e) * ∏ j, unused e j (y j) :=
      (sum_subset (subset_univ _) (fun y _ hy => by rw [hz y hy, mul_zero])).symm
    _ = _ := by
      unfold S
      rw [sum_image hi.injOn]
      apply sum_congr rfl
      intro x _
      have h (j : B) : unused e j (pad x j) = (1 : F) := by
        by_cases hj : ∃ i, e i = j
        · exact if_pos (.inr hj)
        · exact if_pos (.inl (Function.extend_apply' _ _ _ hj))
      simp only [hp, h, prod_const_one, mul_one]

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-! # Summing private bits in a scalar network -/

namespace OAI.LinearAlgebra.MatrixExponent.Install.Weight

variable {F I J : Type} [Field F]

private theorem free (b : Wire) : Net F .unit b (fun _ _ => 1) (wd b) := by
  induction b with
  | unit => exact .empty
  | bit => exact .table .unit .bit _ (by decide)
  | pair a b ha hb => simpa only [one_mul, wd] using (ha.par hb).pre (.unit' .unit)

private theorem sum_layout [Fintype J] [DecidableEq J] (a b : Wire)
    (i : I ≃ slots a) (j : J ≃ slots b) (f : (I ⊕ J → Bool) → F) (x : Val a) :
    (∑ y, f (Sum.elim (bits a x ∘ i) y)) =
      ∑ z : Val b, f (bits (.pair a b) (x, z) ∘ i.sumCongr j) * 1 := by
  let e := (bits b).trans (j.symm.arrowCongr (Equiv.refl Bool))
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_one]
  congr 1
  funext t
  cases t <;> rfl

/-- Trace the named private bits against unary tables of weight one.
Every assignment contributes once, with no division by the alphabet size. -/
theorem sum_right [Fintype J] [DecidableEq J] {m : ℕ} {f : (I ⊕ J → Bool) → F}
    (h : Weight F f m) :
    Weight F (fun x => ∑ y : J → Bool, f (Sum.elim x y)) (m + Fintype.card J) := by
  intro a i
  let b := word (Fintype.card J)
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, h⟩ := h (.pair a b) (i.sumCongr j)
  have k := ((h.par (free b)).pre (.unit' _)).trace
  refine ⟨v + wd b, by simpa [b] using Nat.add_le_add_right hv (Fintype.card J), ?_⟩
  convert k using 1
  funext x y
  exact sum_layout a b i j f x

end OAI.LinearAlgebra.MatrixExponent.Install.Weight
end

section
/-! # Class counts as linear combinations of broadcast bits -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Finset
variable {w : ℕ}

def number (x : Fin w → Bool) := ∑ i, if x i then 2 ^ i.val else 0

theorem number_succ (x : Fin (w + 1) → Bool) :
    number x = (if x 0 then 1 else 0) + number (x ∘ Fin.succ) * 2 := by
  rw [number, Fin.sum_univ_succ]
  simp only [number, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, sum_mul,
    Function.comp_apply, ite_mul, zero_mul]

theorem number_test (x : ℕ) (hx : x < 2 ^ w) :
    number (fun i : Fin w => x.testBit i.val) = x := by
  induction w generalizing x with
  | zero => simp [number]; omega
  | succ w ih =>
    have h : x / 2 < 2 ^ w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at hx)
    rw [number_succ]
    simp only [Function.comp_def, Fin.val_succ, Nat.testBit_add_one, Fin.val_zero,
      Nat.testBit_zero, decide_eq_true_eq, ih _ h]
    split_ifs <;> omega

private theorem exists_number (x : Fin w → Bool) :
    ∃ k : Fin (2 ^ w), (fun i : Fin w => k.val.testBit i.val) = x := by
  let f (k : Fin (2 ^ w)) (i : Fin w) := k.val.testBit i.val
  have hi : Function.Injective f := fun a b he => Fin.ext <|
    (number_test a.val a.isLt).symm.trans ((congrArg number he).trans (number_test b.val b.isLt))
  exact ((Fintype.bijective_iff_injective_and_card f).2 ⟨hi, by simp⟩).2 x

theorem number_lt (x : Fin w → Bool) : number x < 2 ^ w := by
  obtain ⟨k, rfl⟩ := exists_number x
  rw [number_test k.val k.isLt]
  exact k.isLt

theorem test_number (x : Fin w → Bool) (i : Fin w) : (number x).testBit i.val = x i := by
  obtain ⟨k, rfl⟩ := exists_number x
  rw [number_test k.val k.isLt]

variable {I : Type} [Fintype I]

def linear (a : I → ℕ) (x : I × Fin w → Bool) := ∑ j, number (fun i => x (j, i)) * a j

theorem linear_register (F : Type) [Field F] (a : I → ℕ) (v w : ℕ) :
    Register F v (linear (w := w) a) (20000 * (1 + Fintype.card I * w) * (1 + v)) := by
  have h := Register.weighted F v (fun j : I × Fin w => 2 ^ j.2.val * a j.1)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  convert h using 1
  funext x
  rw [Fintype.sum_prod_type]
  simp only [linear, number, sum_mul, ite_mul, zero_mul]

theorem linear_le {a : I → ℕ} {M : ℕ} (ha : ∀ i, a i ≤ M) (x : I × Fin w → Bool) :
    linear a x ≤ Fintype.card I * (2 ^ w * M) := by
  unfold linear
  calc
    _ ≤ ∑ _ : I, 2 ^ w * M := sum_le_sum (fun i _ => Nat.mul_le_mul (number_lt _).le (ha i))
    _ = _ := by simp

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-! # Scalar checks of bounded linear inequalities -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Install Coloring
variable {F I J : Type} [Field F] [Fintype I] {m v w : ℕ}

theorem Register.offset {f : (I → Bool) → ℕ} (h : Register F v f m) (n : ℕ) :
    Register F v (fun x => f x + n) (m + 10100 * (1 + v)) := by
  have hp := (h.add_disjoint (Register.const (I := Empty) n)).rename (Equiv.sumEmpty I Empty)
  exact hp.mono (by simp; omega)

structure Form (I : Type) where
  factors : I → ℕ
  offset : ℕ

def Form.value (f : Form I) (x : I × Fin w → Bool) := linear f.factors x + f.offset

theorem Form.net (F : Type) [Field F] (f : Form I) (v w : ℕ) :
    Register F v (f.value (w := w)) (40000 * (1 + Fintype.card I * w) * (1 + v)) := by
  apply ((linear_register F f.factors v w).offset f.offset).mono
  ring_nf
  omega

theorem Form.compare (F : Type) [Field F] (f g : Form I) (v w : ℕ)
    (hf : ∀ x : I × Fin w → Bool, f.value x < 2 ^ v)
    (hg : ∀ x : I × Fin w → Bool, g.value x < 2 ^ v) :
    BNet F (fun x : I × Fin w → Bool => fun _ : Unit => decide (f.value x < g.value x))
      (90000 * (1 + Fintype.card I * w) * (1 + v)) := by
  apply ((f.net F v w).less (g.net F v w) hf hg).mono
  rw [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

/-- Each input count field has `w` bits. The register width `v` is
chosen to rule out overflow even on malformed inputs. -/
theorem checks_net (F : Type) [Field F] [Fintype J] (f g : J → Form I) (v w : ℕ)
    (hf : ∀ j (x : I × Fin w → Bool), (f j).value x < 2 ^ v)
    (hg : ∀ j (x : I × Fin w → Bool), (g j).value x < 2 ^ v) :
    Weight F (fun x : I × Fin w → Bool => if ∀ j, (f j).value x < (g j).value x then 1 else 0)
      (100000 * (1 + Fintype.card J) * (1 + Fintype.card I * w) * (1 + v)) := by
  classical
  let p (j : J) (x : I × Fin w → Bool) : F := if (f j).value x < (g j).value x then 1 else 0
  have hp (j : J) : Weight F (p j) (90000 * (1 + Fintype.card I * w) * (1 + v) + 16) := by
    have act := Weight.dense F Unit (fun x => if x () then 1 else 0)
    have h := ((f j).compare F (g j) v w (hf j) (hg j)).weight act
    simpa only [Function.comp_def, decide_eq_true_eq, Fintype.card_unit, pow_one, p] using h
  have k := Weight.finite_product p hp
  simp only [p, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, forall_const] at k
  apply k.mono
  rw [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-! # Masked sums of bounded registers -/

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Register

open Coloring Install Finset
variable {F I J : Type} [Field F] [Fintype I] {m n w : ℕ}
  {f g : (I → Bool) → ℕ}

theorem add (h : Register F w f m) (k : Register F w g n) :
    Register F w (fun x => f x + g x) (5 * Fintype.card I + m + n + 10000 * (1 + w)) := by
  have t := (BNet.pull (h.add_disjoint k) (Sum.elim id id))
  exact t.mono (by rw [Fintype.card_sum]; omega)

theorem sum [Fintype J] (f : J → (I → Bool) → ℕ) (h : ∀ j, Register F w (f j) m) :
    Register F w (fun x => ∑ j, f j x)
      ((1 + Fintype.card J) * (m + 10000 * (Fintype.card I + w + 1))) := by
  classical
  let M := m + 10000 * (Fintype.card I + w + 1)
  suffices ∀ S : Finset J, Register F w (fun x => ∑ j ∈ S, f j x) ((1 + S.card) * M) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (const (F := F) (I := I) (w := w) 0).mono (n := M) (by unfold M; omega)
  | insert a S ha ih =>
    simp only [sum_insert ha, card_insert_of_notMem ha, ← add_assoc, add_mul, one_mul]
    refine ((h a).add ih).mono ?_
    rw [add_mul, one_mul]
    omega

theorem mask {p : (I → Bool) → Bool} (hp : BNet F (fun x (_ : Unit) => p x) n)
    (h : Register F w f m) :
    Register F w (fun x => if p x then f x else 0)
      (5 * Fintype.card I + n + m + 100 * (w + 1)) := by
  let a (x : Unit ⊕ slots (word w) → Bool) (i : slots (word w)) :=
    if x (.inl ()) then x (.inr i) else digits w 0 i
  have ha : Depends a 2 := by
    intro i
    refine ⟨{.inl (), .inr i}, by simp, fun x y he => ?_⟩
    simp only [a, he (.inl ()) (by simp), he (.inr i) (by simp)]
  have t := (hp.pair h).comp (ha.bnet F)
  have he : (a ∘ (fun x => Sum.elim (fun _ : Unit => p x) (digits w (f x)))) =
      (fun x => digits w (if p x then f x else 0)) := by
    funext x i
    cases hc : p x <;> simp [a, hc]
  rw [he] at t
  apply t.mono
  simp only [Fintype.card_sum, Fintype.card_unit, card_slots, wd_word, localCost]
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor.Register
end

/-!
# Programming a vertex by a constant-size truth table

The fourth address is spare for trivalent vertices. Reading four
addresses per instruction makes the parallel reader a binary tree.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

structure Rule (F I : Type) where
  args : Fin 4 → I
  weight : (Fin 4 → Bool) → F

namespace Rule
open Classical

variable {F I J : Type}

def eval (p : Rule F I) (x : I → Bool) : F := p.weight (x ∘ p.args)

def reindex (p : Rule F I) (a : I → J) : Rule F J := ⟨a ∘ p.args, p.weight⟩

theorem of_local [Fintype J] [Nonempty I] (a : J → I) (h : Fintype.card J ≤ 4)
    (k : (J → Bool) → F) :
    ∃ p : Rule F I, ∀ x, p.eval x = k (x ∘ a) := by
  obtain ⟨e⟩ : Nonempty (J ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  let spare := fun _ : Fin 4 => Classical.choice (inferInstance : Nonempty I)
  refine ⟨⟨Function.extend e a spare, fun y => k (y ∘ e)⟩, fun x => ?_⟩
  unfold eval
  apply congrArg k
  funext t
  exact congrArg x (e.injective.extend_apply a spare t)

end Rule

open Classical
variable {F I : Type} {a b : Wire} (G : Diagram F a b)

/-- The addresses of a gate may coincide, even across its two sides. -/
theorem vertex_rule [Nonempty I] (h : G.Trivalent)
    (input : slots a → I) (output : slots b → I) (edge : G.E → I) (v : G.V) :
    ∃ p : Rule F I, ∀ x, p.eval x =
      G.vertex ((bits a).symm (x ∘ input)) ((bits b).symm (x ∘ output)) (x ∘ edge) v := by
  let f : G.Port v → I :=
    Sum.elim (fun i => Sum.elim input edge (G.src ⟨v, i⟩))
      (fun i => Sum.elim output edge (G.dst ⟨v, i⟩))
  let k (x : G.Port v → Bool) := (G.table v).2.2
    ((bits (G.table v).1).symm (x ∘ Sum.inl)) ((bits (G.table v).2.1).symm (x ∘ Sum.inr))
  have hc : Fintype.card (G.Port v) ≤ 4 := by
    rw [Fintype.card_sum, card_slots, card_slots]
    exact (h v).trans (by decide)
  obtain ⟨p, hp⟩ := Rule.of_local f hc k
  refine ⟨p, fun x => ?_⟩
  rw [hp, Diagram.vertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold k f
  apply congrArg₂ (G.table v).2.2
  · apply congrArg (bits (G.table v).1).symm
    funext i
    simp only [Function.comp_apply, Sum.elim_inl]
    cases G.src ⟨v, i⟩ <;> rfl
  · apply congrArg (bits (G.table v).2.1).symm
    funext i
    simp only [Function.comp_apply, Sum.elim_inr]
    cases G.dst ⟨v, i⟩ <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-! # Trivalent diagrams as lists of local instructions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Finset
variable {F J A B : Type} [Field F] [Fintype A] [Fintype B]

private theorem extra_rules [Nonempty J] (p : A → Rule F J) (h : Fintype.card A ≤ Fintype.card B) :
    ∃ q : B → Rule F J, ∀ x, ∏ i, (q i).eval x = ∏ i, (p i).eval x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let one : Rule F J := ⟨fun _ => choice inferInstance, fun _ => 1⟩
  let q := Function.extend e p (fun _ => one)
  refine ⟨q, fun x => ?_⟩
  rw [prod_padded e _ (fun j hj => by rw [show q j = one from Function.extend_apply' _ _ _ hj]; rfl)]
  simp only [q, e.injective.extend_apply]

/-- One half of the instructions represents vertices. The other half
pins private bits beyond the last internal edge. Both sets of external
slots may refer to any visible data positions. -/
theorem compile {a b : Wire} (G : Diagram F a b) (h : G.Trivalent)
    [DecidableEq B] [Nonempty B] (src : slots a → B) (dst : slots b → B)
    (hv : Fintype.card G.V ≤ Fintype.card B) (he : Fintype.card G.E ≤ Fintype.card B) :
    ∃ p : B ⊕ B → Rule F (B ⊕ B), ∀ x : B → Bool,
      (∑ y : B → Bool, ∏ i, (p i).eval (Sum.elim x y)) =
        G.eval ((bits a).symm (x ∘ src)) ((bits b).symm (x ∘ dst)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  choose p hp using vertex_rule (I := B ⊕ B) G h (Sum.inl ∘ src) (Sum.inl ∘ dst) (Sum.inr ∘ e)
  obtain ⟨q, hq⟩ := extra_rules p hv
  let pin (j : B) : Rule F (B ⊕ B) := ⟨fun _ => .inr j, fun v => unused e j (v 0)⟩
  refine ⟨Sum.elim q pin, fun x => ?_⟩
  have ht (y : B → Bool) :
      (∏ i, ((Sum.elim q pin) i).eval (Sum.elim x y)) =
        (∏ i, G.vertex ((bits a).symm (x ∘ src)) ((bits b).symm (x ∘ dst)) (y ∘ e) i) *
          ∏ j, unused e j (y j) := by
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hq, hp]
    rfl
  simp_rw [ht]
  exact sum_padded e (fun z => ∏ i, G.vertex ((bits a).symm (x ∘ src)) ((bits b).symm (x ∘ dst)) z i)

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-!
# Feasibility of reported selector counts

A class can realize prescribed multiplicities exactly when their sum
equals the size of the class. Combining the classes and checking the
choice of cut then characterizes the reports of actual assignments.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
open Classical

private theorem prescribe {P I : Type} [Fintype P] [Fintype I] [DecidableEq I] (m : I → ℕ) :
    (∑ i, m i) = Fintype.card P ↔ ∃ s : P → I, ∀ i, multiplicity s i = m i := by
  constructor
  · intro h
    let e : P ≃ (Σ i, Fin (m i)) := Fintype.equivOfCardEq (by simp [h])
    refine ⟨fun p => (e p).1, fun i => ?_⟩
    let f : {v : (Σ i, Fin (m i)) // v.1 = i} ≃ Fin (m i) :=
      { toFun := fun v => v.property ▸ v.val.2
        invFun := fun j => ⟨⟨i, j⟩, rfl⟩
        left_inv := by rintro ⟨⟨j, x⟩, rfl⟩; rfl
        right_inv := fun _ => rfl }
    let e' : {p // (e p).1 = i} ≃ Fin (m i) :=
      (e.subtypeEquiv (fun _ => Iff.rfl)).trans f
    exact (Fintype.card_congr e').trans (Fintype.card_fin _)
  · rintro ⟨s, hs⟩
    simp only [← hs, multiplicity, ← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv s)

variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (R : A.Report r d)

def feasible : Prop :=
  ∀ c, ∑ i, (R.2 (c, i)).val = Fintype.card (A.Members hn R c)

theorem feasible_selectors :
    A.feasible hn R ↔ ∀ c, Nonempty (A.Selectors hn R c) := by
  unfold feasible
  apply forall_congr'
  intro c
  rw [prescribe]
  exact ⟨fun ⟨s, hs⟩ => ⟨⟨s, hs⟩⟩, fun ⟨s⟩ => ⟨s.val, s.property⟩⟩

theorem feasible_valid : A.feasible hn R ∧ A.valid hn R ↔ ∃ s, R = A.report hn s := by
  rw [A.feasible_selectors]
  constructor
  · rintro ⟨hf, hv⟩
    let t := fun c => (hf c).some
    let e := ((Equiv.sigmaFiberEquiv (packetClass (d := d) (r := r) hn R.1)).symm.arrowCongr
      (Equiv.refl A.I)).trans (Equiv.piCurry (fun _ _ => A.I))
    obtain ⟨s, hs⟩ := e.surjective (fun c => (t c).val)
    refine ⟨s, (A.checks_iff hn R s).mp ⟨hv, (A.counts_match hn R s).mp ?_⟩⟩
    intro c z
    change multiplicity (e s c) z = _
    rw [hs]
    exact (t c).property z
  · rintro ⟨s, hs⟩
    obtain ⟨hv, hc⟩ := (A.checks_iff hn R s).mpr hs
    exact ⟨fun c => ⟨⟨fun p => s p.1, (A.counts_match hn R s).mpr hc c⟩⟩, hv⟩

theorem feasible_symbols (N : ℕ) {T : Type} :
    A.feasible hn R ↔ Nonempty ((e : T ⊕ Edge n r d h) → A.ExtraSymbol hn N R e) := by
  rw [A.feasible_selectors]
  constructor
  · intro hs
    refine ⟨?_⟩
    rintro (p|p|c)
    · exact false
    · exact false
    · exact ⟨(hs c).some, fun _ _ => false⟩
  · rintro ⟨x⟩ c
    exact ⟨(x (.inr (.inr c))).1⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

/-!
# Checking a public report from its binary counts

Check the class sizes and the minimizing coordinate. These checks force
the counts into range and identify an actual report, so the budget
follows from the bound for genuine assignments.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Finset
variable {F : Type} [Field F] {n h r d : ℕ} (A : Expansion F n h) (hn : 2 ≤ n)

def cnt (x : A.CountBit r d → Bool) (z : Class r × A.I) :=
  Processor.number (fun j => x (z, j))

def guard (i : Fin n) (x : A.CountBit r d → Bool) : Prop :=
  (∀ c, ∑ z, A.cnt x (c, z) = Fintype.card {p : Packet n r d // packetClass hn i p = c}) ∧
    i = first hn (fun j => ∑ z, A.cnt x z * A.cross z.2 j)

@[simp] theorem cnt_countBits (R : A.Report r d) (z : Class r × A.I) :
    A.cnt (A.countBits R) z = (R.2 z).val :=
  Processor.number_test _ ((R.2 z).isLt.trans_le (Nat.le_pow_clog (by decide) _))

private theorem guard_report (R : A.Report r d) :
    A.guard hn R.1 (A.countBits R) ↔ A.feasible hn R ∧ A.valid hn R := by
  simp only [guard, cnt_countBits, feasible, valid, total, Members]

theorem guard_iff (N : ℕ)
    (hbudget : ∀ s : Packet n r d → A.I, A.budget hn N (A.report hn s))
    (i : Fin n) (x : A.CountBit r d → Bool) :
    A.guard hn i x ↔ ∃ R : A.Accepted (r := r) (d := d) hn (A.budget hn N),
      A.feasible hn R.val ∧ R.val.1 = i ∧ A.countBits R.val = x := by
  constructor
  · intro hx
    have small (z : Class r × A.I) : A.cnt x z < Fintype.card (Packet n r d) + 1 := by
      apply Nat.lt_succ_of_le
      calc
        A.cnt x z ≤ ∑ j, A.cnt x (z.1, j) :=
          single_le_sum (f := fun j => A.cnt x (z.1, j)) (fun _ _ => Nat.zero_le _) (mem_univ z.2)
        _ = _ := hx.1 z.1
        _ ≤ _ := Fintype.card_subtype_le _
    let R : A.Report r d := (i, fun z => ⟨A.cnt x z, small z⟩)
    have he : A.countBits R = x := by
      funext ⟨z, j⟩
      exact Processor.test_number (fun k => x (z, k)) j
    have hh := (A.guard_report hn R).mp (he.symm ▸ hx)
    obtain ⟨s, hs⟩ := (A.feasible_valid hn R).mp hh
    exact ⟨⟨R, hh.2, hs.symm ▸ hbudget s⟩, hh.1, rfl, he⟩
  · rintro ⟨R, hf, rfl, rfl⟩
    exact (A.guard_report hn R.val).mpr ⟨hf, R.property.1⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

section
/-!
# A programmable product of local weights

A common array stores the data bits. Each row supplies a descriptor and
four addresses in the array. Four batches of indirect reads deliver
the arguments to independent copies of the local table.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install
variable {F C : Type} [Field F]

abbrev Ports (C : Type) (w : ℕ) :=
  Fin (2 ^ w) ⊕ (Fin 4 × Fin (2 ^ w) × slots (word w)) ⊕ (Fin (2 ^ w) × C)

def evaluate (g : (C → Bool) → (Fin 4 → Bool) → F) (w : ℕ) (x : Ports C w → Bool) : F :=
  ∏ i : Fin (2 ^ w), g (fun c => x (.inr (.inr (i, c))))
    (fun k => x (.inl (Control.decode w (fun j => x (.inr (.inl (k, i, j)))))))

def cost (C : Type) [Fintype C] := 50000 + 4 * Fintype.card C + 8 * 2 ^ (4 + Fintype.card C)

theorem evaluate_net [Fintype C] (g : (C → Bool) → (Fin 4 → Bool) → F) (w : ℕ) :
    Weight F (evaluate g w) (cost C * 2 ^ w * (w + 1) ^ 3) := by
  let I := Fin (2 ^ w)
  have reads := BNet.family 2 (fun _ => Control.read w) (fun _ => Control.read_net F w)
  let dup : (Fin 4 × (I ⊕ I × slots (word w))) ⊕ (I × C) → Ports C w
    | .inl (_, .inl i) => .inl i
    | .inl (k, .inr p) => .inr (.inl (k, p))
    | .inr p => .inr (.inr p)
  have gather := (reads.parallel (BNet.id F (I × C))).pull dup
  have table := Weight.dense F (Fin 4 ⊕ C) (fun x => g (x ∘ Sum.inr) (x ∘ Sum.inl))
  let e := (Equiv.prodSumDistrib I (Fin 4) C).trans
    ((Equiv.prodComm I (Fin 4)).sumCongr (.refl _))
  apply (gather.weight ((table.prod w).rename e)).mono
  simp only [I, Ports, cost, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_slots, wd_word]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-!
# A binary program for a finite-field table network

For each of the sixteen possible argument strings a descriptor has one
bit per field element. A valid program sets just the bit corresponding
to the desired weight. Even arbitrary descriptor bits have a well-defined
interpretation, the sum of the selected field elements.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

abbrev Descriptor (F : Type) := (Fin 4 → Bool) × F

abbrev Script (F : Type) (w : ℕ) :=
  (Fin 4 × Fin (2 ^ w) × slots (word w)) ⊕ (Fin (2 ^ w) × Descriptor F)

theorem card_script (F : Type) [Fintype F] (w : ℕ) :
    Fintype.card (Script F w) = 2 ^ w * (4 * w + 16 * Fintype.card F) := by
  simp [Script, Descriptor]
  ring

def program (F : Type) [DecidableEq F] (w : ℕ) (P : Fin (2 ^ w) → Rule F (Fin (2 ^ w))) :
    Script F w → Bool
  | .inl (k, i, j) => (Control.decode w).symm ((P i).args k) j
  | .inr (i, t, z) => decide ((P i).weight t = z)

def run (F : Type) [Field F] [Fintype F] (w : ℕ) : (Fin (2 ^ w) ⊕ Script F w → Bool) → F :=
  evaluate (fun (d : Descriptor F → Bool) t => ∑ z, if d (t, z) then z else 0) w

theorem run_program {F : Type} [Field F] [Fintype F] [DecidableEq F] {w : ℕ}
    (P : Fin (2 ^ w) → Rule F (Fin (2 ^ w))) (x : Fin (2 ^ w) → Bool) :
    run F w (Sum.elim x (program F w P)) = ∏ j, (P j).eval x := by
  simp only [run, evaluate, Sum.elim_inl, Sum.elim_inr, program, Equiv.apply_symm_apply,
    decide_eq_true_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Rule.eval, Function.comp_def]

theorem run_net (F : Type) [Field F] [Fintype F] (w : ℕ) :
    Install.Weight F (run F w) (cost (Descriptor F) * 2 ^ w * (w + 1) ^ 3) :=
  evaluate_net _ w

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section
/-!
# Repeated programmable contractions

The two halves of a data array hold exterior and private bits. Each
copy sums its private bits independently. The script is shared.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install

def dataSlots (w : ℕ) : Fin (2 ^ w) ⊕ Fin (2 ^ w) ≃ Fin (2 ^ (w + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

def data (w : ℕ) (x y : Fin (2 ^ w) → Bool) : Fin (2 ^ (w + 1)) → Bool :=
  Sum.elim x y ∘ (dataSlots w).symm

variable (F : Type) [Field F] [Fintype F]

def template (w : ℕ) (s : Fin (2 ^ w) ⊕ Script F (w + 1) → Bool) : F :=
  ∑ t : Fin (2 ^ w) → Bool, run F (w + 1) (Sum.elim (data w (s ∘ Sum.inl) t) (s ∘ Sum.inr))

private def reorder (X Y : Type) : (X ⊕ X) ⊕ Y ≃ (X ⊕ Y) ⊕ X :=
  (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl X).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)

theorem template_net (w : ℕ) :
    Weight F (template F w) (cost (Descriptor F) * 2 ^ (w + 1) * (w + 2) ^ 3 + 2 ^ w) := by
  let e := ((dataSlots w).symm.sumCongr (.refl (Script F (w + 1)))).trans (reorder _ _)
  have h := ((run_net F (w + 1)).rename e).sum_right
  rw [Fintype.card_fin] at h
  convert h using 1
  funext s
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg
  funext k
  rcases k with i | i
  · change Sum.elim (s ∘ Sum.inl) t ((dataSlots w).symm i) =
      Sum.elim s t (reorder _ _ (.inl ((dataSlots w).symm i)))
    cases (dataSlots w).symm i <;> rfl
  · rfl

def repeated (w j : ℕ) (x : (Fin (2 ^ j) × Fin (2 ^ w)) ⊕ Script F (w + 1) → Bool) : F :=
  ∏ i, template F w (Sum.elim (fun k => x (.inl (i, k))) (x ∘ Sum.inr))

def templateCost := 2 * cost (Descriptor F) + 128 * (1 + Fintype.card F)

theorem repeated_net (w j : ℕ) :
    Weight F (repeated F w j) (templateCost F * 2 ^ j * 2 ^ w * (w + 2) ^ 3) := by
  let A := Fin (2 ^ j)
  let X := Fin (2 ^ w)
  let Y := Script F (w + 1)
  let addr : A × (X ⊕ Y) → (A × X) ⊕ Y
    | (i, .inl k) => .inl (i, k)
    | (_, .inr k) => .inr k
  have h := ((template_net F w).prod j).pull addr
  have he (x : (A × X) ⊕ Y → Bool) (i : A) :
      (fun k => (x ∘ addr) (i, k)) = Sum.elim (fun k => x (.inl (i, k))) (x ∘ Sum.inr) := by
    funext k
    cases k <;> rfl
  rw [show repeated F w j = (fun x => ∏ i, template F w (fun k => (x ∘ addr) (i, k))) from
    funext fun x => Finset.prod_congr rfl (fun i _ => congrArg _ (he x i).symm)]
  apply h.mono
  dsimp only [A, X, Y]
  rw [Fintype.card_sum, Fintype.card_prod, card_script, Fintype.card_prod, Fintype.card_sum,
    card_script, Fintype.card_fin, Fintype.card_fin]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
  let S := 2 ^ (w + 1) * (4 * (w + 1) + 16 * Fintype.card F)
  calc
    _ ≤ 3 * 2 ^ j * (2 ^ w + S) + 2 ^ j * (cost (Descriptor F) * 2 ^ (w + 1) * (w + 2) ^ 3 + 2 ^ w) := by
      have hs := Nat.le_mul_of_pos_left S hp
      unfold S at hs ⊢
      nlinarith only [hs]
    _ = (2 ^ j * 2 ^ w) * (4 + 24 * (w + 1) + 96 * Fintype.card F + 2 * cost (Descriptor F) * (w + 2) ^ 3) := by
      unfold S
      rw [pow_succ]
      ring
    _ ≤ (2 ^ j * 2 ^ w) * (templateCost F * (w + 2) ^ 3) := by
      apply Nat.mul_le_mul_left
      unfold templateCost
      have hw : w + 2 ≤ (w + 2) ^ 3 := Nat.le_pow (by decide)
      have hf := Nat.mul_le_mul_left (Fintype.card F) (by omega : 1 ≤ (w + 2) ^ 3)
      nlinarith only [hw, hf]
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Processor
end

/-!
# Programming a network template

One script records the wiring and coefficients of a trivalent network.
The script is independent of the values at all visible positions.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Finset
variable {F : Type} [Field F] [Fintype F] {a b : Wire} {w m : ℕ}

theorem template_program {k : Val a → Val b → F} (h : Net F a b k m)
    (hm : 2 * m ≤ 2 ^ w) (src : slots a → Fin (2 ^ w)) (dst : slots b → Fin (2 ^ w)) :
    ∃ code, ∀ x : Fin (2 ^ w) → Bool,
      template F w (Sum.elim x code) = k ((bits a).symm (x ∘ src)) ((bits b).symm (x ∘ dst)) := by
  obtain ⟨G, rfl, ht, hcard⟩ := h.diagram
  have hc := G.cost_trivalent ht
  rw [Diagram.cost_eq, hcard] at hc
  obtain ⟨p, hp⟩ := compile G ht src dst (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega)
  let e := dataSlots w
  let q i := (p (e.symm i)).reindex e
  refine ⟨program F (w + 1) q, fun x => ?_⟩
  rw [← hp]
  unfold template
  apply sum_congr rfl
  intro y _
  change run F (w + 1) (Sum.elim (data w x y) (program F (w + 1) q)) = _
  rw [run_program, ← e.prod_comp]
  apply prod_congr rfl
  intro i _
  simp only [q, Rule.reindex, Rule.eval, data, e, Function.comp_def, Equiv.symm_apply_apply]

/-- In particular any bounded weighted circuit on named input bits can
be evaluated repeatedly without duplicating its program input. -/
theorem weight_program {I : Type} [Fintype I] {f : (I → Bool) → F}
    (hf : Install.Weight F f m) (hm : 2 * m ≤ 2 ^ w) (src : I → Fin (2 ^ w)) :
    ∃ code, ∀ x : Fin (2 ^ w) → Bool, template F w (Sum.elim x code) = f (x ∘ src) := by
  let e : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, net⟩ := hf _ e
  obtain ⟨code, hcode⟩ := template_program net ((Nat.mul_le_mul_left 2 hv).trans hm)
    (src ∘ e.symm) Empty.elim
  refine ⟨code, fun x => ?_⟩
  simpa only [Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hcode x

end OAI.LinearAlgebra.MatrixExponent.Processor
end


