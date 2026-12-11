-- Prove2me | Definitions.hex_c7.hex_c8.Def_SQChunk013
-- name    : SQChunk013
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T20:16:06.663989+00:00
-- url     : https://prove2.me/theorems/c7c801fc-7be4-5223-9cc3-221eb131d3e7
-- title:
--   Square exponentiation chunk 13
-- statement:
--   Chunk 13 of the modular Lean proof of the square-exponentiation spectral problem, in topo order after SQChunk012.
-- source:
--   Local v4.33.1 port; see handoffs/squareexp/chunk_13.metadata.json.

import Definitions.hex_fc.hex_07.Def_SQChunk000
import Definitions.hex_ec.hex_b3.Def_SQChunk001
import Definitions.hex_62.hex_98.Def_SQChunk002
import Definitions.hex_f8.hex_fa.Def_SQChunk004
import Definitions.hex_89.hex_ed.Def_SQChunk011
import Definitions.hex_97.hex_2a.Def_SQChunk012
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.Radix.Protocol -/
/-! # Cost of installing the smaller tagged-permutation calls -/

namespace OAI.LinearAlgebra.MatrixExponent.Radix

/-- One layer of the routing protocol, restricted to payloads of length
`h^A`. The inductive cost is that of `L` copies of a shorter verifier.
The constant on the total payload stays bounded as the height ratio shrinks. -/
def Protocol (F : Type) [Field F] : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ τ : ℝ, 0 < τ → ∃ Y : ℝ, 0 < Y ∧ ∃ J : ℕ,
    ∀ A : ℕ, J ≤ A → ∀ ζ : ℝ, 0 < ζ → ∀ᶠ h : ℕ in Filter.atTop,
      ∃ l v M L : ℕ, 1 ≤ l ∧ (l : ℝ) ≤ τ * h ∧ Y * (h : ℝ) ^ A ≤ v ∧
        (L : ℝ) * (2 : ℝ) ^ l * v ≤ C * (2 : ℝ) ^ h * (h : ℝ) ^ A ∧
        (M : ℝ) ≤ (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ ∧
        ∀ s, Tag F l v s → ∃ m ≤ M + L * s, Tag F h (h ^ A) m

end OAI.LinearAlgebra.MatrixExponent.Radix

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.Routing.SortSpec -/
/-! # The tagged-permutation and stable-sort tensors of Theorem 3.1 -/

namespace OAI.LinearAlgebra.MatrixExponent.Routing

/-- Select any ordered subsequence of distinct bit positions, in order
from most to least significant. -/
def key {w k : ℕ} (e : slots (word k) ↪ slots (word w)) (x : Val (word w)) : Val (word k) :=
  (bits (word k)).symm (fun i => bits (word w) x (e i))

open Classical in
noncomputable def stableTensor (F : Type) [Field F] (h w k : ℕ)
    (e : slots (word k) ↪ slots (word w))
    (x y : Val (tree h (word w))) : F :=
  if Radix.Stable (key e) (flatten h x) (flatten h y) then 1 else 0

/-- In the tag predicate the untagged rows are the proposed outputs,
and the tagged rows are inputs bearing their destination addresses.
Both bounds count vertices plus all exterior positions. -/
def SortingBound (F : Type) [Field F] (h w : ℕ) (M : ℝ) : Prop :=
  (∃ v, Net F (Tagged.inputs h (word w)) .unit (Tagged.tag F h (word w)) v ∧
    (v + 2 ^ h * (h + 2 * w) : ℕ) ≤ M) ∧
  ∀ k (e : slots (word k) ↪ slots (word w)),
    ∃ v, Net F (tree h (word w)) (tree h (word w)) (stableTensor F h w k e) v ∧
      (v + 2 ^ h * (2 * w) : ℕ) ≤ M

end OAI.LinearAlgebra.MatrixExponent.Routing

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Tagged.Array -/
section
/-!
# Checking sorted order with linear overhead

Each subtree reports its first and last rows and a bit saying whether
it is sorted. A join compares just the two adjacent endpoints.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a : Wire} [LinearOrder (Val a)]

private abbrev Frame (a : Wire) := Wire.pair (.pair a a) .bit

private def join (x : Val (.pair (Frame a) (Frame a))) : Val (Frame a) :=
  ((x.1.1.1, x.2.1.2), (x.1.2 && x.2.2) && !decide (x.2.1.1 < x.1.1.2))

private def frame : (w : ℕ) → Val (tree w a) → Val (Frame a)
  | 0, x => ((x, x), true)
  | w + 1, x => join (frame w x.1, frame w x.2)

private theorem frame_correct (w : ℕ) (x : Val (tree w a)) :
    let q := frame w x
    let L := flatten w x
    q.1.1 ∈ L ∧ q.1.2 ∈ L ∧ (q.2 = true ↔ L.Pairwise (· ≤ ·)) ∧
      (q.2 = true → ∀ z ∈ L, q.1.1 ≤ z ∧ z ≤ q.1.2) := by
  induction w with
  | zero => simp [frame, flatten]
  | succ w ih =>
    obtain ⟨h₁, h₂, hl, bl⟩ := ih x.1
    obtain ⟨h₃, h₄, hr, br⟩ := ih x.2
    simp only [frame, join, flatten, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt, List.pairwise_append]
    refine ⟨List.mem_append_left _ h₁, List.mem_append_right _ h₄, ?_, ?_⟩
    · constructor
      · rintro ⟨⟨l, r⟩, q⟩
        exact ⟨hl.mp l, hr.mp r, fun y hy z hz => ((bl l y hy).2.trans q).trans (br r z hz).1⟩
      · rintro ⟨l, r, q⟩
        exact ⟨⟨hl.mpr l, hr.mpr r⟩, q _ h₂ _ h₃⟩
    · rintro ⟨⟨l, r⟩, q⟩ z hz
      rcases List.mem_append.mp hz with h | h
      · exact ⟨(bl l z h).1, ((bl l z h).2.trans q).trans (br r _ h₃).2⟩
      · exact ⟨((bl l _ h₂).1.trans q).trans (br r z h).1, (br r z h).2⟩

variable {k : ℕ} (p : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k)

include p in
private theorem join_net : DNet F (.pair (Frame a) (Frame a)) (Frame a) join (2 * wd a + k + 2) := by
  let e := Wire.pair a a
  let b := Wire.pair .bit .bit
  have ends := (((Rewire.id e).par (.swap a a)).comp (.middle a a a a)).comp
    ((Rewire.id e).par (.swap a a))
  have r := ((Rewire.middle e .bit e .bit).comp (ends.par (.id b))).comp (.assoc e e b)
  have both := DNet.table F b .bit (fun x => x.1 && x.2) (by decide)
  have ok := DNet.table F b .bit (fun x => x.2 && !x.1) (by decide)
  exact (((DNet.id F e).par ((p.par both).comp ok)).pre r).mono (by simp [e, wd]; omega)

include p in
private theorem frame_net (w : ℕ) :
    ∃ m, DNet F (tree w a) (Frame a) (frame w) m ∧
      m + (2 * wd a + k + 2) ≤ 2 ^ w * (3 * wd a + k + 3) := by
  induction w with
  | zero =>
    have yes := DNet.table F .unit .bit (fun _ => true) (by decide)
    exact ⟨_, ((DNet.dup F a).par yes).pre (.unit' a), by simp; omega⟩
  | succ w ih =>
    obtain ⟨m, h, hm⟩ := ih
    refine ⟨_, (h.par h).comp (join_net p), ?_⟩
    rw [pow_succ, mul_two, add_mul]
    omega

include p in
theorem check_order (w : ℕ) :
    DNet F (tree w a) .bit (fun x => decide ((flatten w x).Pairwise (· ≤ ·)))
      (2 ^ w * (3 * wd a + k + 3)) := by
  obtain ⟨m, h, hm⟩ := frame_net p w
  have net := h.comp (DNet.snd F (.pair a a) .bit)
  have eq (x : Val (tree w a)) : (frame w x).2 = decide ((flatten w x).Pairwise (· ≤ ·)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact (frame_correct w x).2.2.1
  simpa only [eq] using net.mono (n := 2 ^ w * (3 * wd a + k + 3)) (by simp only [wd]; omega)

include p in
/-- Two comparisons of the first component and one of the second suffice. -/
theorem lex_compare {b : Wire} [LinearOrder (Val b)] {l : ℕ}
    (q : DNet F (.pair b b) .bit (fun x => decide (x.1 < x.2)) l) :
    DNet F (.pair (.pair a b) (.pair a b)) .bit (fun x => decide (toLex x.1 < toLex x.2))
      (2 * wd a + 2 * k + l + 3) := by
  have cmp := ((p.pair (p.pre (.swap a a))).par q).pre (.middle a b a b)
  have h := DNet.table F (.pair .bit .bit) .bit (fun x => !x.1 && x.2) (by decide)
  have g := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 || x.2) (by decide)
  have net := (cmp.post (.assoc .bit .bit .bit)).comp (((DNet.id F .bit).par h).comp g)
  convert net.mono (n := 2 * wd a + 2 * k + l + 3) (by simp only [wd]; omega) using 1
  funext ⟨x, y⟩
  clear cmp h g net p q
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Prod.Lex.toLex_lt_toLex]
  grind

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-!
# Array layouts on bundles of bits

A layout partitions the exterior positions into disjoint copies of a
record. Any permutation of records induces a free bit permutation.
-/

namespace OAI.LinearAlgebra.MatrixExponent

structure Layout (a b : Wire) (I : Type) where
  positions : I × slots a ≃ slots b

namespace Layout

variable {a b c : Wire} {I J : Type} {m n : ℕ}

def read (L : Layout a b I) (x : Val b) (i : I) : Val a :=
  (bits a).symm (fun k => bits b x (L.positions (i, k)))

theorem injective (L : Layout a b I) : Function.Injective L.read := by
  intro x y h
  apply (bits b).injective
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := L.positions.surjective j
  exact congrFun ((bits a).symm.injective (congrFun h i)) k

theorem rewire (L : Layout a b I) (M : Layout a c J) (e : J ≃ I) :
    ∃ f, Rewire b c f ∧ ∀ x, M.read (f x) = L.read x ∘ e := by
  let p := M.positions.symm.trans ((e.prodCongr (.refl _)).trans L.positions)
  refine ⟨reindex p, rewire_reindex p, fun x => ?_⟩
  funext i
  simp [read, p]

def nest (L : Layout b c I) (M : Layout a b J) : Layout a c (I × J) :=
  ⟨(Equiv.prodAssoc _ _ _).trans (((Equiv.refl I).prodCongr M.positions).trans L.positions)⟩

theorem read_nest (L : Layout b c I) (M : Layout a b J) (x : Val c) (i : I) (j : J) :
    (L.nest M).read x (i, j) = M.read (L.read x i) j := by
  simp [read, nest]

private def one (a : Wire) : Layout a a (Fin 1) := ⟨Equiv.uniqueProd _ _⟩

private theorem read_one (x : Val a) (i : Fin 1) : (one a).read x i = x :=
  (bits a).symm_apply_apply x

private def pair (L : Layout a b (Fin m)) (M : Layout a c (Fin n)) :
    Layout a (.pair b c) (Fin (m + n)) :=
  ⟨(finSumFinEquiv.symm.prodCongr (.refl _)).trans
    ((Equiv.sumProdDistrib _ _ _).trans (L.positions.sumCongr M.positions))⟩

private theorem read_pair_left (L : Layout a b (Fin m)) (M : Layout a c (Fin n))
    (x : Val (.pair b c)) (i : Fin m) :
    (L.pair M).read x (i.castAdd n) = L.read x.1 i := by
  unfold read
  apply congrArg
  funext k
  change bits (.pair b c) x ((L.pair M).positions (finSumFinEquiv (.inl i), k)) = _
  simp only [pair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  rfl

private theorem read_pair_right (L : Layout a b (Fin m)) (M : Layout a c (Fin n))
    (x : Val (.pair b c)) (i : Fin n) :
    (L.pair M).read x (i.natAdd m) = M.read x.2 i := by
  unfold read
  apply congrArg
  funext k
  change bits (.pair b c) x ((L.pair M).positions (finSumFinEquiv (.inr i), k)) = _
  simp only [pair, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  rfl

theorem exists_tree (a : Wire) (w : ℕ) :
    ∃ L : Layout a (tree w a) (Fin (2 ^ w)), ∀ x, List.ofFn (L.read x) = flatten w x := by
  induction w with
  | zero =>
    refine ⟨one a, fun x => ?_⟩
    change List.ofFn ((one a).read x) = [x]
    simp [read_one]
  | succ w ih =>
    obtain ⟨L, hL⟩ := ih
    rw [pow_succ, mul_two]
    refine ⟨L.pair L, fun x => ?_⟩
    rw [List.ofFn_add]
    change List.ofFn (fun i => (L.pair L).read x (Fin.castAdd _ i)) ++
      List.ofFn (fun i => (L.pair L).read x (Fin.natAdd _ i)) = _
    simp only [read_pair_left, read_pair_right, hL, flatten]

theorem read_sort [LinearOrder (Val a)] {w : ℕ} (L : Layout a (tree w a) (Fin n))
    (hL : ∀ x, List.ofFn (L.read x) = flatten w x) (x : Val (tree w a)) :
    L.read (sortTree w x) = L.read x ∘ Tuple.sort (L.read x) := by
  apply List.ofFn_injective
  rw [hL]
  apply List.Perm.eq_of_pairwise' (sortTree_sorted ..)
    (Tuple.monotone_sort _).sortedLE_ofFn.pairwise
  exact (sortTree_perm ..).trans (by rw [← hL]; exact (Equiv.Perm.ofFn_comp_perm ..).symm)

theorem exists_copies (a : Wire) (n : ℕ) :
    ∃ L : Layout a (copies a n) (Fin n),
      ∀ (f : Val a → Val a) x, L.read (mapCopies f n x) = f ∘ L.read x := by
  induction n with
  | zero => exact ⟨⟨Equiv.equivEmpty _⟩, fun _ _ => funext fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨L, hL⟩ := ih
    have h : ∃ K : Layout a (copies a (n + 1)) (Fin (1 + n)),
        ∀ (f : Val a → Val a) x, K.read (mapCopies f (n + 1) x) = f ∘ K.read x := by
      refine ⟨(one a).pair L, fun f x => ?_⟩
      funext i
      induction i using Fin.addCases with
      | left i => simp only [Function.comp_apply, mapCopies, read_pair_left, read_one]
      | right i => simp only [Function.comp_apply, mapCopies, read_pair_right, hL]
    rwa [Nat.add_comm 1 n] at h

end Layout
end OAI.LinearAlgebra.MatrixExponent
end

section
/-! # Substituting a batch of independent queries -/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b c d : Wire}

/-- Batch size counts vertices only. Powers have disjoint exterior bits. -/
def Batch (k : Val a → Val b → F) (t m : ℕ) : Prop :=
  ∃ v ≤ m, Net F (copies a t) (copies b t) (power k t) v

namespace Batch

variable {k : Val a → Val b → F} {m n t : ℕ}

theorem mono (h : Batch k t m) (hm : m ≤ n) : Batch k t n := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv.trans hm, h⟩

theorem of_net (h : Net F a b k m) (t : ℕ) : Batch k t (t * m) :=
  ⟨_, le_rfl, h.power t⟩

theorem comp {l : Val b → Val c → F} (h : Batch k t m) (g : Batch l t n) :
    Batch (fun x z => ∑ y, k x y * l y z) t (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, g⟩ := g
  exact ⟨v + u, Nat.add_le_add hv hu, by simpa only [← power_comp] using h.comp g⟩

theorem par {l : Val c → Val d → F} (h : Batch k t m) (g : Batch l t n) :
    Batch (a := .pair a c) (b := .pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) t (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, g⟩ := g
  exact ⟨v + u, Nat.add_le_add hv hu,
    (h.par g).rewire (.zipCopies _ _ _) (.zipCopies _ _ _) (power_zip k l t)⟩

theorem pullback {f : Val c → Val a} (h : Batch k t m) (g : DNet F c a f n) :
    Batch (fun x y => k (f x) y) t (t * n + m) := by
  obtain ⟨u, hu, g⟩ := g
  have h' := ((of_net g t).mono (Nat.mul_le_mul_left t hu)).comp h
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using h'

theorem par_pred {k : Val a → Val .unit → F} {l : Val b → Val .unit → F}
    (h : Batch k t m) (g : Batch l t n) :
    Batch (a := .pair a b) (b := .unit) (fun x y => k x.1 y * l x.2 y) t (m + n) := by
  obtain ⟨v, hv, h⟩ := h.par g
  exact ⟨v, hv, h.rewire ((Rewire.id _).mapCopies t) ((Rewire.unit .unit).mapCopies t)
    (power_map (fun _ _ => rfl) t)⟩

end Batch
end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-!
# Preparing distinctness queries

The input and proposed output each occupy half a list. A real record has
flag zero. When excluded from the signed subset, a record changes only
its flag. Its position tag still distinguishes it from every other dummy.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b c : Wire} {m : ℕ}

theorem literal_net (F : Type) [Field F] (a : Wire) (x : Val a) :
    DNet F .unit a (fun _ => x) (wd a) := by
  induction a with
  | bit => exact .table F .unit .bit _ (by decide)
  | unit => exact DNet.id F .unit
  | pair a b ha hb => exact ((ha x.1).par (hb x.2)).pre (.unit' _)

theorem mapRows_net {f : Val a → Val b} (h : DNet F a b f m) (w : ℕ) :
    DNet F (tree w a) (tree w b) (mapRows f w) (2 ^ w * m) := by
  induction w with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ w ih =>
    rw [pow_succ, mul_two, add_mul]
    exact ih.par ih

theorem zipRows_net {f : Val a → Val b → Val c} (h : DNet F (.pair a b) c (Function.uncurry f) m)
    (w : ℕ) : DNet F (.pair (tree w a) (tree w b)) (tree w c)
      (fun x => zipRows f w x.1 x.2) (2 ^ w * m) := by
  induction w with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ w ih =>
    rw [pow_succ, mul_two, add_mul]
    exact (ih.par ih).pre (.middle _ _ _ _)

theorem label_net (F : Type) [Field F] (w : ℕ) (a : Wire) :
    DNet F (tree w a) (tree w (row w a)) (label w) (2 ^ w * (2 * (w + wd a))) := by
  have h := ((DNet.id F (tree w a)).par (literal_net F _ (indices w))).pre (.unit' _)
  have k := (DNet.id F (.pair a (word w))).post (.swap _ _)
  refine (h.comp (zipRows_net (c := row w a) (f := fun y i => (i, y)) k w)).mono ?_
  simp only [wd_tree, wd_word, wd]
  exact le_of_eq (by ring)

theorem sign_net (F : Type) [Field F] (w : ℕ) :
    Net F .unit (tree w .bit) (fun _ z => sign F w z) (2 ^ w) := by
  induction w with
  | zero => exact .table _ _ _ (by decide)
  | succ w ih =>
    rw [pow_succ, mul_two]
    exact (ih.par ih).pre (.unit' _)

variable {w : ℕ} (E : Val .bit → Val (row w a) → Val b)

private theorem test_net (h : Rewire (.pair .bit (row w a)) b (Function.uncurry E)) :
    DNet F (.pair (tree w .bit) (inputs w a)) (tree (w + 1) b)
      (fun y => tested E w (label w y.2.1) y.2.2 y.1)
      (2 ^ w * (4 * (w + wd a) + 3)) := by
  have mark := (DNet.id F _).post h
  have zero := (literal_net F .bit false).par (DNet.id F (row w a))
  have real := (zero.pre ((Rewire.unit' _).comp (.swap _ _))).post h
  have left := mapRows_net real w
  have right := ((DNet.id F (tree w .bit)).par (label_net F w a)).comp (zipRows_net mark w)
  refine ((left.par right).pre ((Rewire.assoc' _ _ _).comp (.swap _ _))).mono ?_
  simp only [wd_tree, wd, wd_word]
  exact le_of_eq (by ring)

/-- A linear map inserting the signed choice of flags. -/
def prepare (F : Type) [Field F] (x : Val (inputs w a)) (y : Val (tree (w + 1) b)) : F :=
  ∑ z : Val (tree w .bit), sign F w z * if tested E w (label w x.1) x.2 z = y then 1 else 0

theorem prepare_net (h : Rewire (.pair .bit (row w a)) b (Function.uncurry E)) :
    ∃ v ≤ 2 ^ w * (5 * w + 6 * wd a + 4), Net F (inputs w a) (tree (w + 1) b) (prepare E F) v := by
  obtain ⟨m, hm, ht⟩ := test_net (F := F) E h
  obtain ⟨v, hv, hid⟩ := DNet.id F (inputs w a)
  have k := ((sign_net F w).par hid).pre ((Rewire.unit' _).comp (.swap _ _))
  refine ⟨2 ^ w + v + m, ?_, ?_⟩
  · refine (Nat.add_le_add (Nat.add_le_add_left hv (2 ^ w)) hm).trans ?_
    simp only [wd, wd_tree, row, wd_word]
    exact le_of_eq (by ring)
  · convert k.comp ht using 1
    funext x y
    rw [Fintype.sum_prod_type]
    unfold prepare
    apply Finset.sum_congr rfl
    intro z _
    rw [Fintype.sum_eq_single x]
    · simp
    · intro x2 hne; simp [hne.symm]

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-!
# Sorting with a permutation verifier

Sum over proposed tagged outputs, retaining their payloads. Checking
order by payload and then by tag leaves exactly one witness, even when
some payloads coincide.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {F : Type} [Field F] {a b : Wire} {t m w k : ℕ}

private theorem cup (b : Wire) :
    Net F .unit (.pair b b) (fun _ y => if y.1 = y.2 then 1 else 0) (wd b) := by
  induction b with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact Net.empty.post (.unit _)
  | pair b c ih ij =>
    have h := ((ih.par ij).pre (.unit' _)).post (.middle b c b c)
    simpa only [wd, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using h

/-- Move the second block of exterior inputs to the output side. -/
theorem Batch.openInput {l : Val (.pair a b) → Val .unit → F} (h : Batch l t m) :
    Batch (a := a) (b := b) (fun x y => l (x, y) ()) t (m + t * wd b) := by
  obtain ⟨v, hv, h⟩ := h
  have e (d : ℕ) (x : Val (copies a d)) (y : Val (copies b d)) :
      power l d (zipCopies a b d (x, y)) (unitCopies d) =
        power (a := a) (b := b) (fun u z => l (u, z) ()) d x y := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [power, zipCopies, unitCopies, ih]
  have h₁ := (h.pre (.zipCopies a b t)).post (.unitCopies t)
  have h₂ := (h₁.par (cup (F := F) (copies b t))).pre (.unit' _)
  have h₃ := (h₂.post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + wd (copies b t), by rw [wd_copies]; omega, ?_⟩
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, e] using h₃

private theorem Batch.graph {f : Val a → Val b}
    (h : Batch (fun x y => if f x = y then (1 : F) else 0) t m) :
    DNet F (copies a t) (copies b t) (mapCopies f t) m := by
  obtain ⟨v, hv, h⟩ := h
  have e (d : ℕ) (x : Val (copies a d)) (y : Val (copies b d)) :
      power (fun s u => if f s = u then (1 : F) else 0) d x y =
        if mapCopies f d x = y then 1 else 0 := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [power, mapCopies, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul, ih]
  exact ⟨v, hv, by convert h using 1; funext x y; exact (e ..).symm⟩

theorem flatten_inj (w : ℕ) : Function.Injective (flatten (a := a) w) := by
  induction w with
  | zero => intro x y h; simpa [flatten] using h
  | succ w ih =>
    intro x y h
    obtain ⟨hl, hr⟩ := List.append_inj h (by rw [length_flatten, length_flatten])
    exact Prod.ext (ih hl) (ih hr)

variable [LinearOrder (Val a)]

theorem unique_sort (w : ℕ) (x y : Val (tree w a))
    (h : (flatten w y).Perm (flatten w x)) (hs : (flatten w y).Pairwise (· ≤ ·)) :
    y = sortTree w x :=
  flatten_inj w (List.Perm.eq_of_pairwise' hs (sortTree_sorted ..) (h.trans (sortTree_perm ..).symm))

private local instance rowOrder (w : ℕ) : LinearOrder (Val (row w a)) :=
  LinearOrder.lift' (fun z => toLex (z.2, z.1)) Prod.swap_injective

private local instance rowLT (w : ℕ) : LT (Val (row w a)) := (rowOrder w).toLT
private local instance rowLE (w : ℕ) : LE (Val (row w a)) := (rowOrder w).toLE

private theorem payload_le (x y : Val (row w a)) (h : x ≤ y) : x.2 ≤ y.2 := by
  rcases (Prod.Lex.toLex_le_toLex (x := x.swap) (y := y.swap)).mp h with h | h
  · exact h.le
  · exact h.1.le

private theorem row_compare (p : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k)
    (w : ℕ) : DNet F (.pair (row w a) (row w a)) .bit (fun x => decide (x.1 < x.2))
      (2 * wd a + 2 * k + 100 * (w + 1) + 3) := by
  exact (lex_compare p (compare_lt F w)).pre ((Rewire.swap _ _).par (.swap _ _))

def payloads (w : ℕ) : Val (tree w (row w a)) → Val (tree w a) :=
  mapRows (a := row w a) Prod.snd w

omit [LinearOrder (Val a)] in
theorem label_payloads (w : ℕ) (x : Val (tree w a)) : payloads w (label w x) = x := by
  have aux (n : ℕ) (y : Val (tree n a)) (i : Val (tree n (word w))) :
      mapRows (a := row w a) (b := a) Prod.snd n
        (zipRows (c := row w a) (fun u v => (v, u)) n y i) = y := by
    induction n with
    | zero => rfl
    | succ n ih => exact Prod.ext (ih _ _) (ih _ _)
  exact aux w x (indices w)

private theorem sorted_payloads (w : ℕ) (x : Val (tree w a)) :
    payloads w (sortTree w (label w x)) = sortTree w x := by
  apply unique_sort
  · have h := (sortTree_perm w (label w x)).map Prod.snd
    simp only [payloads, flatten_mapRows]
    have he := congrArg (flatten w) (label_payloads w x)
    simp only [payloads, flatten_mapRows] at he
    rwa [he] at h
  · simp only [payloads, flatten_mapRows]
    exact (sortTree_sorted w (label w x)).map Prod.snd payload_le

private def keep (F : Type) [Field F] (w : ℕ) (a : Wire) [LinearOrder (Val a)]
    (x : Val (tree w (row w a))) (y : Val (tree w a)) : F :=
  if (flatten w x).Pairwise (· ≤ ·) ∧ payloads w x = y then 1 else 0

private theorem sort_sum (x y : Val (tree w a)) :
    (∑ z, tag F w a (x, z) () * keep F w a z y) = if sortTree w x = y then 1 else 0 := by
  rw [Fintype.sum_eq_single (sortTree w (label w x))]
  · simp only [tag, permuted, sortTree_perm w (label w x), ite_true, one_mul, keep,
      sortTree_sorted w (label w x), true_and,
      sorted_payloads]
  · intro z hz
    by_cases hp : (flatten w z).Perm (flatten w (label w x))
    · have hs : ¬ (flatten w z).Pairwise (· ≤ ·) :=
        fun hs => hz (unique_sort w _ z hp hs)
      simp [keep, hs]
    · simp [tag, permuted, hp]

private theorem keep_net (p : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k)
    (w : ℕ) :
    ∃ v ≤ 500 * 2 ^ w * (wd a + w + k + 1), Net F (tree w (row w a)) (tree w a) (keep F w a) v := by
  have test := check_order (row_compare p w) w
  have proj := mapRows_net (DNet.snd F (word w) a) w
  obtain ⟨v, hv, h⟩ := proj.pair test
  have pin := Net.table (F := F) .bit .unit (fun x _ => if x = true then 1 else 0) (by decide)
  obtain ⟨u, hu, hid⟩ := DNet.id F (tree w a)
  have net := h.comp ((hid.par pin).post (.unit' _))
  refine ⟨v + (u + 1), ?_, ?_⟩
  · simp only [wd_tree, wd, wd_word] at hv hu
    have hp := Nat.one_le_pow w 2 (by decide)
    nlinarith
  · convert net using 1
    funext x y
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [decide_eq_true_eq, keep, payloads, ← ite_and, and_comm]
    rfl

/-- A batch of tagged permutation verifiers supplies the same number
of independent sorts with linear overhead in the cost of a comparison. -/
theorem sort_of_tag (h : Batch (tag F w a) t m)
    (p : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k) :
    DNet F (copies (tree w a) t) (copies (tree w a) t) (mapCopies (sortTree w) t)
      (m + 1000 * t * 2 ^ w * (wd a + w + k + 1)) := by
  obtain ⟨v, hv, hkeep⟩ := keep_net p w
  have hh := h.openInput.comp (Batch.of_net hkeep t)
  simp only [sort_sum] at hh
  apply hh.graph.mono
  simp only [wd_tree, wd, wd_word]
  calc
    _ = m + t * (2 ^ w * (w + wd a) + v) := by ring
    _ ≤ m + t * (2 ^ w * (w + wd a) + 500 * 2 ^ w * (wd a + w + k + 1)) := by gcongr
    _ = m + t * 2 ^ w * ((w + wd a) + 500 * (wd a + w + k + 1)) := by ring
    _ ≤ m + t * 2 ^ w * (1000 * (wd a + w + k + 1)) := by gcongr; omega
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

section
/-!
# Verifying a permutation in payload slices

The positional tags are distinct, so two checks that agree on the tag
necessarily refer to the same input row.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Tagged

variable {a b : Wire}

/-- Apply a function to both sets of payloads, preserving all tags. -/
def project (w : ℕ) (f : Val a → Val b) (x : Val (inputs w a)) : Val (inputs w b) :=
  (mapRows f w x.1,
   mapRows (a := row w a) (b := row w b) (Prod.map id f) w x.2)

private theorem flatten_label_map (w : ℕ) (f : Val a → Val b) (x : Val (tree w a)) :
    flatten w (label w (mapRows f w x)) =
      (flatten w (label w x)).map (Prod.map id f) := by
  have aux (n : ℕ) (y : Val (tree n a)) (i : Val (tree n (word w))) :
      flatten n (zipRows (c := row w b) (fun u v => (v, u)) n (mapRows f n y) i) =
        (flatten n (zipRows (c := row w a) (fun u v => (v, u)) n y i)).map (Prod.map id f) := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [flatten, zipRows, mapRows, List.map_append, ih]
  exact aux w x (indices w)

theorem label_tags (w : ℕ) (x : Val (tree w a)) :
    (flatten w (label w x)).map Prod.fst = flatten w (indices w) := by
  have aux (n : ℕ) (y : Val (tree n a)) (i : Val (tree n (word w))) :
      (flatten n (zipRows (c := row w a) (fun u v => (v, u)) n y i)).map Prod.fst =
        flatten n i := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [flatten, zipRows, List.map_append, ih]
  exact aux w x (indices w)

private theorem perm_slices {ι α β : Type} (A B : List (ι × α × β))
    (hA : (A.map Prod.fst).Nodup) :
    B.Perm A ↔
      (B.map (Prod.map id Prod.fst)).Perm (A.map (Prod.map id Prod.fst)) ∧
      (B.map (Prod.map id Prod.snd)).Perm (A.map (Prod.map id Prod.snd)) := by
  constructor
  · exact fun h => ⟨h.map _, h.map _⟩
  rintro ⟨hl, hr⟩
  have hp : (B.map Prod.fst).Perm (A.map Prod.fst) := by
    simpa [List.map_map, Function.comp_def] using hl.map Prod.fst
  have hb := List.Nodup.of_map Prod.fst (hp.symm.nodup hA)
  have hi := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hA)).mp hA
  have sub : B ⊆ A := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (hl.subset (List.mem_map_of_mem hx))
    obtain ⟨z, hz, hxz⟩ := List.mem_map.mp (hr.subset (List.mem_map_of_mem hx))
    simp only [Prod.map, id_eq, Prod.mk.injEq] at hxy hxz
    have h : y = z := hi y hy z hz (hxy.1.trans hxz.1.symm)
    subst z
    have h : y = x := Prod.ext hxy.1 (Prod.ext hxy.2 hxz.2)
    exact h ▸ hy
  exact (hb.subperm sub).perm_of_length_le (by simpa using hl.length_eq.ge)

variable (F : Type) [Field F] (w : ℕ)

theorem tag_project (f : Val a → Val b) (hf : Function.Injective f)
    (x : Val (inputs w a)) (u : Val .unit) :
    tag F w b (project w f x) u = tag F w a x u := by
  have h : Function.Injective (Prod.map (id : Val (word w) → _) f) := by
    intro p q he
    simp only [Prod.map, id_eq, Prod.mk.injEq] at he
    exact Prod.ext he.1 (hf he.2)
  simp only [tag, permuted, project, flatten_mapRows, flatten_label_map, List.map_perm_map_iff h]

theorem tag_pair (a b : Wire) (x : Val (inputs w (.pair a b))) (u : Val .unit) :
    tag F w (.pair a b) x u =
      tag F w a (project (a := .pair a b) w Prod.fst x) u *
      tag F w b (project (a := .pair a b) w Prod.snd x) u := by
  have h := perm_slices (flatten w (label w x.1)) (flatten w x.2)
    (by rw [label_tags w x.1]; exact indices_nodup w)
  simp only [tag, permuted, project, flatten_mapRows, flatten_label_map, h, ite_and,
    ite_mul, one_mul, zero_mul]

end OAI.LinearAlgebra.MatrixExponent.Tagged
end

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.Packing.Reservations -/
section
/-!
# Summing the charges for propagated splits

The propagation weight doubles every eight levels. Splits at depth `j`
below a base are paid for at rate `min (2^-k) (2^-j)`, where the minimum
base length is `F = 2^k`. The sum is at most `24 * 2^⌈k/8⌉ / 2^k`.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset

def resetWeight (j : ℕ) := (2 : ℝ) ^ ((j + 7) / 8)

private theorem weight_nonneg (j : ℕ) : 0 ≤ resetWeight j := by
  unfold resetWeight
  positivity

private theorem weight_mono : Monotone resetWeight := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem weight_add (j : ℕ) : resetWeight (j + 8) = 2 * resetWeight j := by
  unfold resetWeight
  rw [show (j + 8 + 7) / 8 = (j + 7) / 8 + 1 by omega, pow_succ']

private theorem prefix_bound (k : ℕ) :
    ∑ j ∈ range k, resetWeight j ≤ 16 * resetWeight k := by
  have h : 2 * ∑ j ∈ range k, resetWeight j ≤ ∑ j ∈ range (k + 8), resetWeight j := by
    rw [Nat.add_comm k 8, sum_range_add]
    simp only [Nat.add_comm 8, weight_add, ← mul_sum]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => weight_nonneg j)
  have ht : ∑ j ∈ range 8, resetWeight (k + j) ≤ 16 * resetWeight k := by
    calc
      _ ≤ ∑ _j ∈ range 8, resetWeight (k + 8) := sum_le_sum fun j hj =>
        weight_mono (Nat.add_le_add_left (mem_range.mp hj).le k)
      _ = _ := by simp [weight_add]; ring
  rw [sum_range_add] at h
  linarith

private theorem tail_bound (k n : ℕ) :
    ∑ j ∈ range n, resetWeight (k + j) / (2 : ℝ) ^ (k + j) ≤
      (4 * resetWeight k + 2 * resetWeight (k + 1)) / (2 : ℝ) ^ k := by
  induction n generalizing k with
  | zero =>
    have := weight_nonneg k
    have := weight_nonneg (k + 1)
    simp only [range_zero, sum_empty]
    positivity
  | succ n ih =>
    rw [sum_range_succ']
    have he : (∑ j ∈ range n, resetWeight (k + (j + 1)) / (2 : ℝ) ^ (k + (j + 1))) =
        ∑ j ∈ range n, resetWeight (k + 1 + j) / (2 : ℝ) ^ (k + 1 + j) :=
      sum_congr rfl (fun j _ => by rw [show k + (j + 1) = k + 1 + j by omega])
    rw [he, Nat.add_zero]
    apply (add_le_add_left (ih (k + 1)) (resetWeight k / (2 : ℝ) ^ k)).trans
    have hu := weight_mono (show k + 1 + 1 ≤ k + 8 by omega)
    rw [weight_add] at hu
    rw [pow_succ]
    field_simp
    linarith [weight_nonneg k]

theorem resetWeight_bound (k n : ℕ) :
    ∑ j ∈ range n, resetWeight j / (2 : ℝ) ^ (max k j) ≤
      24 * resetWeight k / (2 : ℝ) ^ k := by
  calc
    _ ≤ ∑ j ∈ range (k + n), resetWeight j / (2 : ℝ) ^ (max k j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun j _ _ => div_nonneg (weight_nonneg j) (by positivity))
    _ = (∑ j ∈ range k, resetWeight j) / (2 : ℝ) ^ k +
          ∑ j ∈ range n, resetWeight (k + j) / (2 : ℝ) ^ (k + j) := by
      rw [sum_range_add, sum_div]
      congr 1
      · apply sum_congr rfl
        intro j hj
        rw [max_eq_left (mem_range.mp hj).le]
      · simp only [max_eq_right (Nat.le_add_right k _)]
    _ ≤ 16 * resetWeight k / (2 : ℝ) ^ k +
        (4 * resetWeight k + 2 * resetWeight (k + 1)) / (2 : ℝ) ^ k :=
      add_le_add (div_le_div_of_nonneg_right (prefix_bound k) (by positivity)) (tail_bound k n)
    _ ≤ _ := by
      have hu := weight_mono (show k + 1 ≤ k + 8 by omega)
      rw [weight_add] at hu
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The required minimum base length depends only on the safety margin
and error tolerance, even with arbitrarily many tether neighbors. -/
theorem small_resetWeight (g ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    ∃ k ≥ j, 144 * resetWeight k / (2 : ℝ) ^ k + 4 * g ^ 2 / (2 : ℝ) ^ k ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((144 + 4 * g ^ 2) / ε)
  let r := max n j
  have hN : (n : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast (le_max_left n j).trans (Nat.lt_two_pow_self (n := r)).le
  have h : 144 + 4 * g ^ 2 ≤ (2 : ℝ) ^ r * ε := (div_le_iff₀ hε).mp (hn.le.trans hN)
  refine ⟨8 * r, by dsimp [r]; omega, ?_⟩
  rw [resetWeight, show (8 * r + 7) / 8 = r by omega, ← add_div, div_le_iff₀ (by positivity)]
  have hr : 1 ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (144 + 4 * g ^ 2) * (2 : ℝ) ^ r := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right (by positivity) hr) _
    _ ≤ ((2 : ℝ) ^ r * ε) * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ε * (2 : ℝ) ^ (r + r) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hε.le

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Excess loads in the degree reset

Normalize by the capacity `FB`. Loads at most `1/F` with base mean
at most one obey two complementary bounds. The variance pays for near
overloads and the off-diagonal term for distant ones.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset

variable {h : ℕ} (l : Cell h → ℝ) (π : Equiv.Perm (Cell h)) (i : ℕ)

def excess := ∑ z : Cell i, if 2 < load l π i z then load l π i z else 0

theorem overload_count :
    2 * (∑ z, if 2 < load l π i z then (1 : ℝ) else 0) ≤ excess l π i := by
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs <;> linarith

theorem excess_variance (hm : mean l i ≤ 1) :
    excess l π i ≤ 2 * variance l π i := by
  unfold variance
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs with hz
  · have := sq_nonneg (load l π i z - mean l i - 1)
    nlinarith
  · positivity

theorem excess_cross (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1) :
    excess l π i ≤ 2 * ∑ z, cross l π i z := by
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs with hz
  · unfold cross
    nlinarith [diagonal_le l π i z hl]
  · exact mul_nonneg (by norm_num) (cross_nonneg l π i (fun x => (hl x).1) z)

variable {M : Type} [Fintype M] {p : M → Equiv.Perm (Cell h)} {k b : ℕ}

private theorem small_variance (hp : Mixes p) (hi : i ≤ h)
    (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k) :
    (∑ m, variance l (p m) i) ≤ (Fintype.card M : ℝ) * (∑ x, l x) / (2 : ℝ) ^ k := by
  apply (variance_bound l i hp (fun x => (hl x).1) hi).trans
  rw [mul_div_assoc, sum_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  simpa [pow_two, div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hl x).2 (hl x).1

/-- Only quadratic moments in this estimator depend on the permutation. -/
def estimate (k b j : ℕ) : ℝ :=
  if b + j ≤ h then
    if j ≤ k then 2 * variance l π (b + j) else 2 * ∑ z, cross l π (b + j) z
  else 0

theorem excess_le_estimate (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k)
    (hb : ∑ x, l x ≤ (2 : ℝ) ^ b) (j : ℕ) : excess l π (b + j) ≤ estimate l π k b j := by
  unfold estimate
  split_ifs with hd hj
  · apply excess_variance
    apply (div_le_one (by positivity : 0 < (2 : ℝ) ^ (b + j))).mpr
    exact hb.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  · apply excess_cross
    exact fun x =>
      ⟨(hl x).1, (hl x).2.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))⟩
  · simp [excess, load, hd]

theorem estimate_bound (hp : Mixes p)
    (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k) (hb : ∑ x, l x ≤ (2 : ℝ) ^ b) (j : ℕ) :
    (∑ m, estimate l (p m) k b j) ≤
      2 * (Fintype.card M : ℝ) * (∑ x, l x) / (2 : ℝ) ^ (max k j) := by
  have hl₀ x := (hl x).1
  have hs : 0 ≤ ∑ x, l x := sum_nonneg fun x _ => hl₀ x
  by_cases hd : b + j ≤ h
  swap
  · simp only [estimate, if_neg hd, sum_const_zero]
    positivity
  by_cases hj : j ≤ k
  · simp only [estimate, if_pos hd, if_pos hj]
    rw [← mul_sum, max_eq_left hj, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (small_variance l _ hp hd hl) (by norm_num)
  · simp only [estimate, if_pos hd, if_neg hj]
    calc
      _ ≤ 2 * ((Fintype.card M : ℝ) * ((∑ x, l x) ^ 2 / (2 : ℝ) ^ (b + j))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (cross_bound l _ hp hl₀ hd) (by norm_num)
      _ ≤ _ := by
        rw [max_eq_right (le_of_not_ge hj), pow_add]
        field_simp
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card M)) hs)
          (sub_nonneg.mpr hb)]

/-- A bound for a single position, to be summed over positions and contacts. -/
theorem weighted_estimate (hp : Mixes p)
    (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k) (hb : ∑ x, l x ≤ (2 : ℝ) ^ b) (n : ℕ) :
    (∑ m, ∑ j ∈ range n, resetWeight j * estimate l (p m) k b j) ≤
      (Fintype.card M : ℝ) * (48 * resetWeight k / (2 : ℝ) ^ k) * ∑ x, l x := by
  have hs : 0 ≤ ∑ x, l x := sum_nonneg fun x _ => (hl x).1
  calc
    _ ≤ ∑ j ∈ range n, 2 * (Fintype.card M : ℝ) * (∑ x, l x) *
        (resetWeight j / (2 : ℝ) ^ (max k j)) := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      have he := mul_le_mul_of_nonneg_left (estimate_bound l hp hl hb j)
        (show 0 ≤ resetWeight j by unfold resetWeight; positivity)
      exact he.trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have he := mul_le_mul_of_nonneg_left (resetWeight_bound k n)
        (show 0 ≤ 2 * (Fintype.card M : ℝ) * (∑ x, l x) by positivity)
      exact he.trans_eq (by ring)

/-- A contact reserves its mean plus a fixed safety margin. -/
def spills (g : ℝ) := ∑ z : Cell i, if mean l i + 1 / g < load l π i z then (1 : ℝ) else 0

theorem spills_variance {g : ℝ} (hg : 0 < g) : spills l π i g ≤ g ^ 2 * variance l π i := by
  unfold variance
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs with hz
  · have hv : 1 ≤ g * (load l π i z - mean l i) := by
      rw [mul_comm]
      exact (div_le_iff₀ hg).mp (by linarith)
    rw [← mul_pow]
    exact one_le_pow₀ hv
  · positivity

theorem spill_estimate (hp : Mixes p) (hi : i ≤ h)
    (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k) (g : ℝ) :
    (∑ m, g ^ 2 * variance l (p m) i) ≤
      (Fintype.card M : ℝ) * (g ^ 2 / (2 : ℝ) ^ k) * ∑ x, l x := by
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (small_variance l i hp hi hl) (sq_nonneg g)).trans_eq
    (by ring)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section
/-!
# Reservations between pairs of bases

Two dyadic cells that intersect are nested. Thus each contact is indexed
by a cell at the finer of the two depths, with endpoints obtained by
taking prefixes. Its capacity is the mean over all such cells plus a
safety margin independent of the mixer.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {V A : Type} (base : V → ℕ) (ends : A → Bool → V)

def contactDepth (c : A) := max (base (ends c false)) (base (ends c true))

theorem le_contactDepth (c : A) (t : Bool) : base (ends c t) ≤ contactDepth base ends c := by
  cases t <;> simp [contactDepth]

def contactEnd (w : Σ c, Cell (contactDepth base ends c)) (t : Bool) : Σ v, Cell (base v) :=
  ⟨ends w.1 t, ancestor (le_contactDepth base ends w.1 t) w.2⟩

private theorem endpoint_sum (c : A) (t : Bool) (v : V) (z : Cell (base v)) (x : ℝ) :
    (∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then x else 0) =
    if ends c t = v then (2 : ℝ) ^ (contactDepth base ends c - base v) * x else 0 := by
  by_cases he : ends c t = v
  · subst v
    simp only [contactEnd, Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_prefix (le_contactDepth base ends c t) z]
    norm_cast
  · have hn (w : Cell (contactDepth base ends c)) :
        contactEnd base ends ⟨c, w⟩ t ≠ ⟨v, z⟩ := fun eq => he (congrArg Sigma.fst eq)
    simp only [hn, he, ite_false, sum_const_zero]

theorem reservation_count [Fintype A] (v : V) (z : Cell (base v)) (s : ℕ) (D : ℝ)
    (gap : ∀ c t, ends c t = v → contactDepth base ends c ≤ base v + s)
    (degree : (∑ c, ∑ t : Bool, if ends c t = v then (1 : ℝ) else 0) ≤ D) :
    (∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then (1 : ℝ) else 0) ≤
      D * (2 : ℝ) ^ s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right degree (by positivity))
  simp only [sum_mul, endpoint_sum, mul_one]
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro t _
  split_ifs with he
  · rw [one_mul]
    have := gap c t he
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · simp

/-- The reserved capacities at a base cost at most two normalized units. -/
theorem reservation_bound [Fintype A] (y : A → ℝ) (v : V) (z : Cell (base v))
    (s : ℕ) (D : ℝ) (hD : 0 < D)
    (gap : ∀ c t, ends c t = v → contactDepth base ends c ≤ base v + s)
    (degree : (∑ c, ∑ t : Bool, if ends c t = v then (1 : ℝ) else 0) ≤ D)
    (mass : (∑ c, ∑ t : Bool, if ends c t = v then y c else 0) ≤ (2 : ℝ) ^ (base v)) :
    (∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then
        y c / (2 : ℝ) ^ (contactDepth base ends c) + 1 / (D * (2 : ℝ) ^ s) else 0) ≤ 2 := by
  calc
    _ ≤ ∑ c, ∑ t : Bool, ((if ends c t = v then y c else 0) / (2 : ℝ) ^ (base v) +
          (if ends c t = v then (1 : ℝ) else 0) / D) := by
      apply sum_le_sum
      intro c _
      apply sum_le_sum
      intro t _
      rw [endpoint_sum]
      by_cases hv : ends c t = v
      swap
      · simp [hv]
      have lo : base v ≤ contactDepth base ends c := hv ▸ le_contactDepth base ends c t
      have hi := gap c t hv
      have hr : (2 : ℝ) ^ (contactDepth base ends c - base v) ≤ (2 : ℝ) ^ s :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simp only [hv, ite_true, mul_add]
      have he : (2 : ℝ) ^ (contactDepth base ends c) =
          (2 : ℝ) ^ (contactDepth base ends c - base v) * (2 : ℝ) ^ (base v) := by
        rw [← pow_add, Nat.sub_add_cancel lo]
      rw [he]
      apply add_le_add
      · field_simp
        exact le_rfl
      · field_simp
        exact hr
    _ ≤ _ := by
      simp only [sum_add_distrib, ← sum_div]
      have := (div_le_one (by positivity : 0 < (2 : ℝ) ^ (base v))).mpr mass
      have := (div_le_one hD).mpr degree
      linarith

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section
/-!
# Mixing block indices by a field multiplier

Identify binary block indices with a field of order `2 ^ h`. As the
multiplier ranges over units, the difference of any two distinct indices
visits each nonzero vector once. At most `2 ^ (h-i) - 1` of these vectors
have zero prefix of length `i`.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing

/-- A single family of linear permutations works simultaneously at all depths. -/
theorem mixer (h : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (π : M → Equiv.Perm (Cell h)),
      Fintype.card M ≤ 2 ^ h ∧ (∀ m, ∃ f : Cell h ≃ₗ[ZMod 2] Cell h, f.toEquiv = π m) ∧
      Mixes π := by
  classical
  by_cases hh : h = 0
  · subst h
    refine ⟨Unit, inferInstance, inferInstance, fun _ => Equiv.refl _, by simp,
      fun _ => ⟨LinearEquiv.refl _ _, rfl⟩, ?_⟩
    exact fun _ _ x y hxy => (hxy (Subsingleton.elim x y)).elim
  let E := GaloisField 2 h
  let : Fintype E := Fintype.ofFinite _
  let e : Cell h ≃ₗ[ZMod 2] E :=
    LinearEquiv.ofFinrankEq _ _ (by simp [E, GaloisField.finrank 2 hh])
  let f (m : Eˣ) : Cell h ≃ₗ[ZMod 2] Cell h :=
    e.trans (((LinearEquiv.smulOfUnit m : E ≃ₗ[E] E).restrictScalars (ZMod 2)).trans e.symm)
  have hc : Fintype.card Eˣ + 1 = 2 ^ h := by
    rw [Fintype.card_units, Nat.sub_add_cancel Fintype.card_pos, ← Fintype.card_congr e.toEquiv,
      card_cell]
  refine ⟨Eˣ, inferInstance, inferInstance, fun m => (f m).toEquiv, by omega,
    fun m => ⟨f m, rfl⟩, fun i hi x y hxy => ?_⟩
  let B := {m : Eˣ // ancestor hi (f m x) = ancestor hi (f m y)}
  let K := {x : Cell h // ancestor hi x = 0}
  let g (m : B) : K := ⟨f m.1 (x - y), by
    rw [map_sub]
    change ancestor hi (f m.1 x) - ancestor hi (f m.1 y) = 0
    exact sub_eq_zero.mpr m.2⟩
  have inj : Function.Injective g := by
    intro m n eq
    have he : e.symm (m.1.val * e (x - y)) = e.symm (n.1.val * e (x - y)) :=
      congrArg Subtype.val eq
    have hne : e (x - y) ≠ 0 := e.map_eq_zero_iff.not.mpr (sub_ne_zero.mpr hxy)
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hne (e.symm.injective he)))
  have miss : (⟨0, rfl⟩ : K) ∉ Set.range g := by
    rintro ⟨m, hm⟩
    have he : f m.1 (x - y) = 0 := congrArg Subtype.val hm
    exact hxy (sub_eq_zero.mp ((f m.1).map_eq_zero_iff.mp he))
  have hsmall := (Fintype.card_lt_of_injective_of_notMem g inj miss).trans_eq (card_prefix hi 0)
  have bound : Fintype.card B * 2 ^ i ≤ Fintype.card Eˣ := by
    have := Nat.mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 2 ^ i)
    rw [← pow_add, Nat.sub_add_cancel hi] at this
    omega
  rw [Finset.sum_boole, ← Fintype.card_subtype, le_div_iff₀ (by positivity)]
  exact_mod_cast bound

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section
/-! # Common reservations and term-specific layers for the core reset -/

namespace OAI.LinearAlgebra.MatrixExponent.Packing

variable {P U X W : Type}
  (leaf : P → X) (point : U → Bool → P) (good : U → Prop)
  (edge : U → W) (outLeaf : W → Bool → X) (cap : W → ℝ) (Y w : ℕ)

/-- A reserved link has one slot at each end with the same index. -/
abbrev Port (x : X) :=
  Σ q : {q : W × Bool // outLeaf q.1 q.2 = x}, Fin ⌈cap q.val.1 * Y / 8⌉₊

abbrev GoodEnd (x : X) :=
  {q : {i // good i} × Bool // leaf (point q.1.val q.2) = x}

def portOf (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    {x : X} (q : GoodEnd leaf point good x) : Port outLeaf cap Y x :=
  ⟨⟨(edge q.val.1.val, q.val.2), (agree _ q.val.1.property _).symm.trans q.property⟩, slot q.val.1⟩

variable [Fintype P]

/-- Attach whole input occurrences to terminals. At both ends of each good
unit, select a distinct port on a layer connecting to the reserved link. -/
structure Delivery (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ) (u : ℝ) where
  agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t
  slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊
  terminal : P → Fin Y
  layers : X → ℕ
  config : ∀ x, Fin (layers x) → Equiv.Perm (Fin Y)
  lane : ∀ x, GoodEnd leaf point good x → Fin (layers x) × Fin w
  load : ∀ x i, push (fun p => (leaf p, terminal p)) l (x, i) * Y ≤ 3
  cost : ∀ x, (layers x : ℝ) * Y * w * u ≤ 10
  empty : ∀ x, IsEmpty (GoodEnd leaf point good x) → layers x = 0
  routes : ∀ x q, config x (lane x q).1 (terminal (point q.val.1.val q.val.2)) =
    out x (portOf leaf point good edge outLeaf cap Y agree slot q)
  input : ∀ x, Function.Injective (fun q : GoodEnd leaf point good x =>
    (terminal (point q.val.1.val q.val.2), lane x q))
  output : ∀ x, Function.Injective (fun q : GoodEnd leaf point good x =>
    (out x (portOf leaf point good edge outLeaf cap Y agree slot q), lane x q))

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Programming a tagged verifier by fixing the output tags -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Tagged
open scoped Classical

variable {a b : Wire} {k w : ℕ} {I : Type}

private def write (L : Layout a b I) (x : I → Val a) : Val b :=
  (bits b).symm fun j => bits a (x (L.positions.symm j).1) (L.positions.symm j).2

private theorem bits_write (L : Layout a b I) (x : I → Val a) (i : I) (j : slots a) :
    bits b (write L x) (L.positions (i, j)) = bits a (x i) j := by simp [write]

private theorem read_write (L : Layout a b I) (x : I → Val a) :
    L.read (write L x) = x := by
  funext i
  simp [Layout.read, bits_write]

private theorem label_read (P : Layout a (tree k a) (Fin (2 ^ k)))
    (hp : ∀ x, List.ofFn (P.read x) = flatten k x)
    (R : Layout (row k a) (tree k (row k a)) (Fin (2 ^ k)))
    (hr : ∀ x, List.ofFn (R.read x) = flatten k x) :
    ∃ addr : Fin (2 ^ k) → Val (word k), Function.Injective addr ∧
      ∀ x i, R.read (label k x) i = (addr i, P.read x i) := by
  obtain ⟨L, hL⟩ := Layout.exists_tree (word k) k
  refine ⟨L.read (indices k), List.nodup_ofFn.mp ?_, fun x i => Prod.ext ?_ ?_⟩
  · rw [hL]; exact indices_nodup k
  · have ht := label_tags k x
    rw [← hr, ← hL, List.map_ofFn] at ht
    exact congrFun (List.ofFn_injective ht) i
  · have ht := congrArg (flatten k) (label_payloads k x)
    rw [payloads, flatten_mapRows, ← hr, ← hp, List.map_ofFn] at ht
    exact congrFun (List.ofFn_injective ht) i

private theorem perm_tagged {n : ℕ} {X Y : Type} (t : Fin n → X) (ht : Function.Injective t)
    (x y : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (fun i => (t (σ.symm i), y (σ.symm i)))).Perm
      (List.ofFn (fun i => (t i, x i))) ↔ x = y := by
  constructor
  · intro hp
    funext i
    have hi : (t i, y i) ∈ List.ofFn (fun j => (t (σ.symm j), y (σ.symm j))) :=
      List.mem_ofFn.mpr ⟨σ i, by simp⟩
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hp.subset hi)
    obtain ⟨e, he⟩ := Prod.mk.inj hj
    simpa only [ht e] using he
  · rintro rfl
    exact Equiv.Perm.ofFn_comp_perm σ.symm (fun i => (t i, x i))

/-- Designate fixed, distinct input and output positions for the rotor.
Only the positional tags are programmed by the permutation. -/
theorem tag_program (F : Type) [Field F] (k w : ℕ) :
    ∃ port : Bool × (Fin (2 ^ k) × Fin w) ↪ slots (inputs k (word w)),
      ∀ σ : Equiv.Perm (Fin (2 ^ k)),
      ∃ cfg : (Fin (2 ^ k) × Fin w → Bool) → (Fin (2 ^ k) × Fin w → Bool) → Val (inputs k (word w)),
        (∀ (x y x' y' : Fin (2 ^ k) × Fin w → Bool) i,
          (∀ j : Fin (2 ^ k) × Fin w, port (false, j) = i → x j = x' j) →
          (∀ j : Fin (2 ^ k) × Fin w, port (true, σ j.1, j.2) = i → y j = y' j) →
          bits (inputs k (word w)) (cfg x y) i = bits (inputs k (word w)) (cfg x' y') i) ∧
        ∀ x y, tag F k (word w) (cfg x y) () = if x = y then 1 else 0 := by
  obtain ⟨P, hp⟩ := Layout.exists_tree (word w) k
  obtain ⟨R, hr⟩ := Layout.exists_tree (row k (word w)) k
  obtain ⟨addr, ha, hl⟩ := label_read P hp R hr
  let e : Fin w ≃ slots (word w) := Fintype.equivOfCardEq (by simp [wd_word])
  let g : Bool × (Fin (2 ^ k) × Fin w) → slots (inputs k (word w))
    | (false, i, j) => .inl (P.positions (i, e j))
    | (true, i, j) => .inr (R.positions (i, .inr (e j)))
  have hg : Function.Injective g := by
    rintro ⟨b, i, j⟩ ⟨b', i', j'⟩ he
    cases b <;> cases b' <;> simp [g] at he ⊢ <;> exact he
  refine ⟨⟨g, hg⟩, fun σ => ?_⟩
  let payload (x : Fin (2 ^ k) × Fin w → Bool) (i : Fin (2 ^ k)) :=
    (bits (word w)).symm fun j => x (i, e.symm j)
  have hinj : Function.Injective payload := by
    intro x y eq
    funext ⟨i, j⟩
    simpa [payload] using congrFun (congrArg (bits (word w)) (congrFun eq i)) (e j)
  let cfg (x y : Fin (2 ^ k) × Fin w → Bool) : Val (inputs k (word w)) :=
    (write P (payload x), write R (fun i => (addr (σ.symm i), payload y (σ.symm i))))
  refine ⟨cfg, ?_, ?_⟩
  · rintro x y x' y' (i | i) hx hy
    · obtain ⟨⟨r, j⟩, rfl⟩ := P.positions.surjective i
      change bits (tree k (word w)) (write P _) _ = bits (tree k (word w)) (write P _) _
      simp only [bits_write, payload, Equiv.apply_symm_apply]
      exact hx (r, e.symm j) (by simp [g])
    · obtain ⟨⟨r, j⟩, rfl⟩ := R.positions.surjective i
      change bits (tree k (row k (word w))) (write R _) _ = bits (tree k (row k (word w))) (write R _) _
      rw [bits_write, bits_write]
      cases j with
      | inl j => rfl
      | inr j =>
        change bits (word w) (payload y _) _ = bits (word w) (payload y' _) _
        simp only [payload, Equiv.apply_symm_apply]
        exact hy (σ.symm r, e.symm j) (by simp [g])
  · intro x y
    have he : R.read (label k (write P (payload x))) = fun i => (addr i, payload x i) := by
      funext i
      rw [hl, read_write]
    simp only [cfg, tag, permuted, ← hr, he, read_write, perm_tagged addr ha, hinj.eq_iff]

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Packing.Suffix -/
section
/-! # Matching whole items to bins of given capacity -/

namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {I D : Type}

theorem into_bins [Fintype I] [Fintype D] (size : I → ℕ) (cap : D → ℕ) (B : ℕ) (hsize : ∀ i, size i ≤ B) :
    ∃ p : I → Option D, (∀ i, (p i).isSome → 0 < size i) ∧
      (∀ d, (∑ i, if p i = some d then size i else 0) ≤ cap d) ∧
      min (∑ i, size i) (∑ d, cap d) ≤ (∑ i, if (p i).isSome then size i else 0) +
        B * (univ.filter fun d => 0 < cap d).card := by
  let used (p : I → Option D) d := ∑ i, if p i = some d then size i else 0
  let total (p : I → Option D) := ∑ i, if (p i).isSome then size i else 0
  let valid := univ.filter fun p : I → Option D =>
    (∀ i, (p i).isSome → 0 < size i) ∧ ∀ d, used p d ≤ cap d
  obtain ⟨p, hp, hm⟩ := valid.exists_max_image total ⟨fun _ => none, by simp [valid, used]⟩
  obtain ⟨hpos, hcap⟩ := (mem_filter.mp hp).2
  refine ⟨p, hpos, hcap, ?_⟩
  by_cases hall : ∀ i, p i = none → size i = 0
  · apply le_trans (min_le_left _ _)
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro i _
    cases he : p i with
    | none => simp [hall i he]
    | some d => simp
  push Not at hall
  obtain ⟨i, hi, hs⟩ := hall
  have small (d : D) : cap d ≤ used p d + B := by
    by_contra! big
    let q := Function.update p i (some d)
    have add (f : I → Option D → ℕ) (hz : f i none = 0) :
        (∑ j, f j (q j)) = (∑ j, f j (p j)) + f i (some d) := by
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => f j (p j)) (mem_univ i)]
      simp only [q, Function.update_self, hi, hz, add_zero]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have hq : q ∈ valid := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro j hj
        by_cases he : j = i
        · simpa [he] using Nat.pos_of_ne_zero hs
        · exact hpos j (by simpa [q, he] using hj)
      · intro b
        have he : used q b = used p b + if d = b then size i else 0 := by
          simpa only [Option.some.injEq] using
            add (fun j r => if r = some b then size j else 0) (by simp)
        rw [he]
        split_ifs with eq
        · subst b
          exact (Nat.add_le_add_left (hsize i) _).trans big.le
        · simpa using hcap b
    have ht : total q = total p + size i :=
      add (fun j r => if r.isSome then size j else 0) rfl
    have := hm q hq
    omega
  have he : (∑ d, used p d) = total p := by
    unfold used total
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    cases p j <;> simp
  calc
    _ ≤ ∑ d, cap d := min_le_right _ _
    _ ≤ ∑ d, (used p d + if 0 < cap d then B else 0) := by
      apply sum_le_sum
      intro d _
      split_ifs <;> first | exact small d | omega
    _ = _ := by rw [sum_add_distrib, he, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_comm]

/-- Match each selected unit to a distinct unit of the specified bin. -/
theorem match_units {E : Type} [Fintype E] (src : E → I) (plan : E → Option D)
    (stock : I → D → Finset E)
    (unique : ∀ i j d c e, e ∈ stock i d → e ∈ stock j c → i = j ∧ d = c)
    (enough : ∀ i d, (univ.filter fun e => src e = i ∧ plan e = some d).card ≤
      (stock i d).card) :
    ∃ mate : {e // (plan e).isSome} ↪ E, ∀ e, ∃ d,
      plan e.val = some d ∧ mate e ∈ stock (src e.val) d := by
  let items i d := univ.filter fun e => src e = i ∧ plan e = some d
  have ex (i d) : ∃ f : E → E, (∀ e ∈ items i d, f e ∈ stock i d) ∧
      Set.InjOn f (items i d) := by
    obtain ⟨g⟩ : Nonempty (items i d ↪ stock i d) := Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_coe] using enough i d)
    let f e := if he : e ∈ items i d then (g ⟨e, he⟩).val else e
    refine ⟨f, ?_, ?_⟩
    · intro e he; simp [f, he]
    · intro a ha b hb he
      simp only [mem_coe] at ha hb
      simp only [f, dif_pos ha, dif_pos hb] at he
      exact congrArg Subtype.val (g.injective (Subtype.ext he))
  choose f hm hi using ex
  let D' := {e // (plan e).isSome}
  let bin (e : D') := (plan e.val).get e.property
  have hb (e : D') : plan e.val = some (bin e) := (Option.some_get _).symm
  have he (e : D') : e.val ∈ items (src e.val) (bin e) :=
    mem_filter.mpr ⟨mem_univ _, rfl, hb e⟩
  let g (e : D') := f (src e.val) (bin e) e.val
  have hg (e : D') : g e ∈ stock (src e.val) (bin e) := hm _ _ _ (he e)
  have inj : Function.Injective g := by
    intro x y h
    obtain ⟨h₁, h₂⟩ := unique _ _ _ _ _ (hg x) (h.symm ▸ hg y)
    have hx := he x
    dsimp only [g] at h
    rw [h₁, h₂] at h hx
    exact Subtype.ext (hi _ _ hx (he y) h)
  exact ⟨⟨g, inj⟩, fun e => ⟨bin e, hb e, hg e⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section
/-!
# Affine colorings of binary cells

For two distinct cells, translating the color by an affine form that
vanishes at just one of them cancels their cross term in the second moment.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing

open scoped Classical

abbrev Color (h : ℕ) := Cell h × ZMod 2

def thick {h} (c : Color h) (x : Cell h) : Prop :=
  (∑ i, c.1 i * x i) + c.2 = 0

private theorem thick_add {h} (c d : Color h) (x : Cell h) :
    thick (c + d) x ↔ (thick c x ↔ thick d x) := by
  have parity : ∀ u v : ZMod 2, u + v = 0 ↔ (u = 0 ↔ v = 0) := by decide
  unfold thick
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [add_add_add_comm, parity]

private noncomputable def signed {h} (w : Cell h → ℝ) (c : Color h) (x : Cell h) : ℝ :=
  if thick c x then w x else -w x

private theorem cross_term {h} (w : Cell h → ℝ) {x y : Cell h} (hxy : y ≠ x) :
    ∑ c : Color h, signed w c x * signed w c y = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  let d : Color h := (fun j => if j = i then 1 else 0, -x i)
  have hd (z : Cell h) : thick d z ↔ z i = x i := by
    simp only [thick, d, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq', ← sub_eq_add_neg, sub_eq_zero]
  have flip (c : Color h) :
      signed w (c + d) x * signed w (c + d) y = -(signed w c x * signed w c y) := by
    simp only [signed, thick_add, hd, hi, iff_true, iff_false]
    by_cases hy : thick c y <;> simp [hy]
  have he := Equiv.sum_comp (Equiv.addRight d) (fun c => signed w c x * signed w c y)
  change (∑ c, signed w (c + d) x * signed w (c + d) y) = _ at he
  simp_rw [flip, Finset.sum_neg_distrib] at he
  exact eq_zero_of_neg_eq he

private theorem second_moment {h} (w : Cell h → ℝ) :
    (∑ c : Color h, (∑ x, signed w c x) ^ 2) = ∑ _c : Color h, ∑ x, (w x) ^ 2 := by
  simp_rw [pow_two, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, Fintype.sum_eq_single x (fun y hy => cross_term w hy)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hx : thick c x <;> simp [signed, hx]

theorem coloring {P : Type} [Fintype P] {h : ℕ} (w : P → Cell h → ℝ) (B : ℝ)
    (hw : ∀ p x, 0 ≤ w p x ∧ w p x ≤ B) :
    ∃ c : Color h, (∑ p, |∑ x, if thick c x then w p x else -w p x|) ^ 2 ≤
      B * Fintype.card P * (∑ p, ∑ x, w p x) := by
  have he : (∑ c : Color h, ∑ p, (∑ x, signed (w p) c x) ^ 2) =
      ∑ _c : Color h, ∑ p, ∑ x, (w p x) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [second_moment]
    rw [Finset.sum_comm]
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he.le
  have hb : (∑ p, ∑ x, (w p x) ^ 2) ≤ B * ∑ p, ∑ x, w p x := by
    simp_rw [Finset.mul_sum, pow_two]
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hw p x).2 (hw p x).1
  refine ⟨c, ?_⟩
  calc
    _ ≤ (Fintype.card P : ℝ) * ∑ p, |∑ x, signed (w p) c x|^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card P : ℝ) * (B * ∑ p, ∑ x, w p x) := by
      simp_rw [sq_abs]
      exact mul_le_mul_of_nonneg_left (hc.trans hb) (Nat.cast_nonneg _)
    _ = _ := by ac_rfl

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Matching core wire units within one dyadic group

Treat a thin occurrence as one indivisible item. After the matching,
thin occurrences with the same destination can be gathered into one
pack. This gives at most one thin pack per bin plus an unmatched pack,
with total load bounded by the load of the colony.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {E P : Type} {h : ℕ}

/-- All outgoing units of an occurrence are either unmatched or paired
with distinct thick units from one source colony to one destination. -/
structure Matching (src dst : E → P) (ix : E → Cell h) where
  color : Color h
  plan : P → Cell h → Option P
  thin : ∀ p x, (plan p x).isSome → ¬thick color x
  used : ∀ p x, (plan p x).isSome → ∃ e, src e = p ∧ ix e = x
  mate : {e // (plan (src e) (ix e)).isSome} ↪ E
  spec : ∀ e, thick color (ix (mate e)) ∧ src (mate e) = src e.val ∧
    plan (src e.val) (ix e.val) = some (dst (mate e))

def Matching.count [Fintype E] {src dst : E → P} {ix : E → Cell h} (m : Matching src dst ix) :=
  (univ.filter fun e => (m.plan (src e) (ix e)).isSome).card

private theorem count_if {I : Type} [Fintype I] [DecidableEq I] (s : Finset E) (f : E → I) (p : I → Prop) [DecidablePred p] :
    (∑ i, if p i then (s.filter fun e => f e = i).card else 0) =
      (s.filter fun e => p (f e)).card := by
  rw [← sum_filter, sum_card_fiberwise_eq_card_filter s _ f]
  simp

private theorem count_all {I : Type} [Fintype I] [DecidableEq I] (s : Finset E) (f : E → I) :
    ∑ i, (s.filter fun e => f e = i).card = s.card := by
  simpa using count_if s f (fun _ => True)

variable [Fintype E] [Fintype P] (src dst : E → P) (ix : E → Cell h)

private def out (p : P) := univ.filter fun e => src e = p
private def units (p : P) (x : Cell h) := ((out src p).filter fun e => ix e = x).card

private theorem match_color (b K : ℕ) (c : Color h)
    (hs : ∀ p x, units src ix p x ≤ b)
    (hd : ∀ p, ((out src p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix, (∑ p,
      min (∑ x, if thick c x then 0 else units src ix p x)
          (∑ x, if thick c x then units src ix p x else 0)) ≤
      m.count + b * K * Fintype.card P := by
  let size p x := if thick c x then 0 else units src ix p x
  let thickOut p := (out src p).filter fun e => thick c (ix e)
  let stock p d := (thickOut p).filter fun e => dst e = d
  let cap p d := (stock p d).card
  have hsize p x : size p x ≤ b := by unfold size; split_ifs <;> simp [hs]
  choose plan hpos hcap htotal using fun p => into_bins (size p) (cap p) b (hsize p)
  have thin p x (hx : (plan p x).isSome) : ¬thick c x := by
    intro h
    simpa [size, h] using hpos p x hx
  have used p x (hx : (plan p x).isSome) : ∃ e, src e = p ∧ ix e = x := by
    have hn := hpos p x hx
    simp only [size, if_neg (thin p x hx), units, card_pos] at hn
    obtain ⟨e, he⟩ := hn
    exact ⟨e, by simpa [out] using he⟩
  let sel e := plan (src e) (ix e)
  have count p (r : Option P → Prop) [DecidablePred r] (hr : ¬ r none) :
      (∑ x, if r (plan p x) then size p x else 0) =
        (univ.filter fun e => src e = p ∧ r (sel e)).card := by
    trans ∑ x, if r (plan p x) then units src ix p x else 0
    · apply sum_congr rfl
      intro x _
      cases ht : plan p x with
      | none => simp [hr]
      | some d => rw [show size p x = units src ix p x by simp [size, thin p x (by simp [ht])]]
    · rw [show units src ix p = fun x => ((out src p).filter fun e => ix e = x).card from rfl,
        count_if (out src p) ix (fun x => r (plan p x))]
      congr 1
      ext e
      simp only [out, sel, mem_filter, mem_univ, true_and]
      by_cases hp : src e = p <;> simp [hp]
  have mem p d e : e ∈ stock p d ↔ src e = p ∧ thick c (ix e) ∧ dst e = d := by
    simp [stock, thickOut, out, and_assoc]
  obtain ⟨mate, hm⟩ := match_units src sel stock
    (fun i j d t e h h' => by
      rw [mem] at h h'
      exact ⟨h.1.symm.trans h'.1, h.2.2.symm.trans h'.2.2⟩)
    (fun p d => by rw [← count p (· = some d) (by simp)]; exact hcap p d)
  let m : Matching src dst ix := ⟨c, plan, thin, used, mate, fun e => by
    obtain ⟨d, he, hf⟩ := hm e
    rw [mem] at hf
    exact ⟨hf.2.1, hf.1, hf.2.2.symm ▸ he⟩⟩
  refine ⟨m, ?_⟩
  let selected := univ.filter fun e => (sel e).isSome
  have each (p : P) :
      min (∑ x, size p x) (∑ x, if thick c x then units src ix p x else 0) ≤
        (selected.filter fun e => src e = p).card + b * K := by
    have thickSum : (∑ x, if thick c x then units src ix p x else 0) = ∑ d, cap p d :=
      (count_if (out src p) ix (thick c)).trans (count_all (thickOut p) dst).symm
    have bins : (univ.filter fun d => 0 < cap p d).card ≤ K := by
      apply le_trans _ (hd p)
      apply card_le_card
      intro d hx
      obtain ⟨e, he⟩ := card_pos.mp (mem_filter.mp hx).2
      exact mem_image.mpr ⟨e, (mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩
    rw [thickSum]
    apply (htotal p).trans
    rw [count p (fun r => r.isSome) (by simp)]
    simpa only [selected, filter_filter, and_comm] using
      Nat.add_le_add_left (Nat.mul_le_mul_left b bins) (selected.filter fun e => src e = p).card
  have all := sum_le_sum (s := univ) (fun p _ => each p)
  rw [sum_add_distrib, count_all selected src, sum_const, card_univ, Nat.nsmul_eq_mul,
    mul_comm (Fintype.card P)] at all
  exact all

omit [Fintype P] in
private theorem color_counts (p : P) (c : Color h) :
    min (∑ x, if thick c x then 0 else units src ix p x)
      (∑ x, if thick c x then units src ix p x else 0) =
    min (univ.filter fun e => src e = p ∧ ¬thick c (ix e)).card
      (univ.filter fun e => src e = p ∧ thick c (ix e)).card := by
  apply congrArg₂ min
  · simpa only [ite_not, units, out, filter_filter] using
      count_if (out src p) ix (fun x => ¬thick c x)
  · simpa only [units, out, filter_filter] using count_if (out src p) ix (thick c)

/-- The width estimate preserves any property supplied by the matching construction. -/
theorem subround_of_matching (u B : ℝ) (K : ℕ) (hu : 0 < u) (hB : 0 ≤ B)
    (hs : ∀ p x, u * (univ.filter fun e => src e = p ∧ ix e = x).card ≤ B)
    (good : Matching src dst ix → Prop)
    (make : ∀ (c : Color h) (b : ℕ),
      (∀ p x, (univ.filter fun e => src e = p ∧ ix e = x).card ≤ b) →
      ∃ m : Matching src dst ix, good m ∧
        (∑ p, min (univ.filter fun e => src e = p ∧ ¬thick c (ix e)).card
          (univ.filter fun e => src e = p ∧ thick c (ix e)).card) ≤
          m.count + b * K * Fintype.card P) :
    ∃ m : Matching src dst ix, good m ∧
      u * Fintype.card E * (3 / 8) ≤ u * m.count + B * (K + 1) * Fintype.card P := by
  let b := ⌊B / u⌋₊
  let w p x := u * (units src ix p x : ℝ)
  have hw p x : 0 ≤ w p x ∧ w p x ≤ B :=
    ⟨mul_nonneg hu.le (Nat.cast_nonneg _), by simpa [w, units, out, filter_filter] using hs p x⟩
  have hb : u * b ≤ B := by
    rw [mul_comm, ← le_div_iff₀ hu]
    exact Nat.floor_le (div_nonneg hB hu.le)
  have hb' p x : units src ix p x ≤ b :=
    Nat.le_floor ((le_div_iff₀ hu).mpr (by simpa only [mul_comm, w] using (hw p x).2))
  have htotal : (∑ p, ∑ x, w p x) = u * Fintype.card E := by
    have h p : ∑ x, units src ix p x = (out src p).card := count_all _ _
    simp only [w, ← mul_sum, ← Nat.cast_sum, h, out]
    exact congrArg (fun n : ℕ => u * (n : ℝ)) (count_all univ src)
  obtain ⟨c, hc⟩ := coloring w B hw
  obtain ⟨m, hg, hm⟩ := make c b (by simpa only [units, out, filter_filter] using hb')
  simp_rw [← color_counts] at hm
  let err p := ∑ x, if thick c x then w p x else -w p x
  let left p := ∑ x, if thick c x then 0 else units src ix p x
  let right p := ∑ x, if thick c x then units src ix p x else 0
  have he p : ∑ x, w p x ≤ 2 * u * (min (left p) (right p) : ℕ) + |err p| := by
    have hh p : (∑ x, w p x) + err p = 2 * u * right p := by
      simp only [err, right, Nat.cast_sum, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases h : thick c x <;> simp [w, h]
      ring
    have hl p : (∑ x, w p x) - err p = 2 * u * left p := by
      simp only [err, left, Nat.cast_sum, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases h : thick c x <;> simp [w, h]
      ring
    rcases le_total (left p) (right p) with h | h
    · rw [min_eq_left h, ← hl]
      linarith only [le_abs_self (err p)]
    · rw [min_eq_right h, ← hh]
      linarith only [neg_le_abs (err p)]
  have he' := sum_le_sum (s := univ) fun p _ => he p
  rw [htotal, sum_add_distrib, ← mul_sum, ← Nat.cast_sum] at he'
  have hm' : ((∑ p, min (left p) (right p) : ℕ) : ℝ) ≤
      m.count + (b : ℝ) * K * Fintype.card P := by exact_mod_cast hm
  have h' : (∑ p, |err p|) ≤ u * Fintype.card E / 4 + B * Fintype.card P := by
    rw [htotal] at hc
    change (∑ p, |err p|) ^ 2 ≤ _ at hc
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hc, sq_nonneg (u * Fintype.card E / 4 - B * Fintype.card P)]
  refine ⟨m, hg, ?_⟩
  linarith only [he', h', mul_le_mul_of_nonneg_left hm' hu.le,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (K : ℝ) * Fintype.card P by positivity),
    show 0 ≤ B * Fintype.card P by positivity]

/-- Width bound with the imbalance absorbed by Young's inequality.
Here `E` indexes bundles of common positive width `u`. -/
theorem subround (u B : ℝ) (K : ℕ) (hu : 0 < u) (hB : 0 ≤ B)
    (hs : ∀ p x, u * (univ.filter fun e => src e = p ∧ ix e = x).card ≤ B)
    (hd : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix,
      u * Fintype.card E * (3 / 8) ≤ u * m.count + B * (K + 1) * Fintype.card P := by
  obtain ⟨m, _, hm⟩ := subround_of_matching src dst ix u B K hu hB hs (fun _ => True) (by
    intro c b hb
    obtain ⟨m, hm⟩ := match_color src dst ix b K c (by simpa only [units, out, filter_filter] using hb) hd
    simp_rw [color_counts] at hm
    exact ⟨m, trivial, hm⟩)
  exact ⟨m, hm⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Common host for dyadic groups -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

abbrev Site (V : Type) (h : ℕ) := V × (Σ d : Fin (h + 1), Cell d.val)

variable {V : Type} {h : ℕ}

namespace Site

def depth (p : Site V h) := p.2.1.val

theorem depth_le (p : Site V h) : p.depth ≤ h := Nat.lt_succ_iff.mp p.2.1.isLt

def contains (p : Site V h) (x : Cell h) : Prop := ancestor p.depth_le x = p.2.2

end Site

variable [Fintype V]

/-- Host contacts depend only on the original adjacency and depth limit,
independently of the chosen group, matching and contraction layout. -/
def near (N : V → Finset V) (D : ℕ) (p : Site V h) : Finset (Site V h) :=
  insert p (univ.filter fun q =>
    q.1 ∈ N p.1 ∧ (∃ x, p.contains x ∧ q.contains x) ∧
    p.depth ≤ q.depth + 64 * Nat.clog 2 (2 * D) ∧
    q.depth ≤ p.depth + 64 * Nat.clog 2 (2 * D))

theorem mem_near (N : V → Finset V) (D : ℕ) (p q : Site V h) :
    q ∈ near N D p ↔ q = p ∨
    q.1 ∈ N p.1 ∧ (∃ x, p.contains x ∧ q.contains x) ∧
    p.depth ≤ q.depth + 64 * Nat.clog 2 (2 * D) ∧
    q.depth ≤ p.depth + 64 * Nat.clog 2 (2 * D) := by simp [near]

@[simp] theorem near_self (N : V → Finset V) (D : ℕ) (p : Site V h) :
    p ∈ near N D p := (mem_near _ _ _ _).mpr (.inl rfl)

theorem near_symm {N : V → Finset V} (sym : ∀ v u, u ∈ N v → v ∈ N u)
    (D : ℕ) (p q : Site V h) (hq : q ∈ near N D p) : p ∈ near N D q := by
  rw [mem_near] at hq ⊢
  rcases hq with rfl | ⟨hn, ⟨x, hp, hq⟩, h₁, h₂⟩
  · exact .inl rfl
  · exact .inr ⟨sym _ _ hn, ⟨x, hq, hp⟩, h₂, h₁⟩

theorem near_mono {C N : V → Finset V} (sub : ∀ v, C v ⊆ N v)
    {Δ D : ℕ} (hle : Δ ≤ D) (p : Site V h) : near C Δ p ⊆ near N D p := by
  intro q hq
  rw [mem_near] at hq ⊢
  rcases hq with rfl | ⟨hn, hp, h₁, h₂⟩
  · exact .inl rfl
  · have hm := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hle)
    exact .inr ⟨sub _ hn, hp, by omega, by omega⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# Size and degree of the common dyadic host

An overlapping interval at depth within `s` of a fixed site is determined
by its depth and at most `s` additional prefix bits.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

theorem Site.card (V : Type) [Fintype V] (h : ℕ) :
    Fintype.card (Site V h) ≤ 2 * 2 ^ h * Fintype.card V := by
  have H (n : ℕ) : (∑ i : Fin n, 2 ^ i.val) < 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  rw [Fintype.card_prod, Fintype.card_sigma, mul_comm (Fintype.card V)]
  simp_rw [card_cell]
  apply Nat.mul_le_mul_right
  simpa only [pow_succ'] using (H (h + 1)).le

variable {V : Type} [Fintype V] {h : ℕ}

private theorem near_card_raw (N : V → Finset V) (D : ℕ) (p : Site V h) :
    let s := 64 * Nat.clog 2 (2 * D)
    (near N D p).card ≤ ((N p.1).card + 1) * ((2 * s + 1) * 2 ^ s) := by
  intro s
  have facts (q : Site V h) (hq : q ∈ near N D p) :
      q.1 ∈ insert p.1 (N p.1) ∧ p.depth ≤ q.depth + s ∧ q.depth ≤ p.depth + s ∧
      ∀ (i : Fin q.depth) (hi : i.val < p.depth), q.2.2 i = p.2.2 ⟨i.val, hi⟩ := by
    rcases (mem_near N D p q).mp hq with rfl | ⟨hn, ⟨x, hp, hq⟩, h₁, h₂⟩
    · exact ⟨mem_insert_self _ _, by omega, by omega, fun _ _ => rfl⟩
    · exact ⟨mem_insert_of_mem hn, h₁, h₂, fun i hi =>
        (congrFun hq i).symm.trans (congrFun hp ⟨i.val, hi⟩)⟩
  let extra (q : Site V h) : Cell s := fun i =>
    if hi : p.depth + i.val < q.depth then q.2.2 ⟨p.depth + i.val, hi⟩ else 0
  let code (q : near N D p) : ↥(insert p.1 (N p.1)) × Fin (2 * s + 1) × Cell s :=
    (⟨q.val.1, (facts _ q.property).1⟩, ⟨q.val.depth + s - p.depth, by
      have := (facts _ q.property).2.2.1
      omega⟩, extra q.val)
  have inj : Function.Injective code := by
    rintro ⟨⟨v, d, a⟩, ha⟩ ⟨⟨w, e, b⟩, hb⟩ he
    have hv : v = w := congrArg (fun z => z.1.val) he
    subst w
    obtain ⟨_, ha₁, ha₂, ha₃⟩ := facts _ ha
    obtain ⟨_, hb₁, _, hb₃⟩ := facts _ hb
    change p.depth ≤ d.val + s at ha₁
    change p.depth ≤ e.val + s at hb₁
    change d.val ≤ p.depth + s at ha₂
    have hval : d.val + s - p.depth = e.val + s - p.depth :=
      congrArg (fun z => z.2.1.val) he
    have heq : d = e := Fin.ext (by omega)
    subst e
    have hx : extra (v, ⟨d, a⟩) = extra (v, ⟨d, b⟩) := congrArg (fun z => z.2.2) he
    have hab : a = b := by
      funext i
      by_cases hi : i.val < p.depth
      · exact (ha₃ i hi).trans (hb₃ i hi).symm
      · have hj : p.depth + (i.val - p.depth) = i.val := by omega
        have hz := congrFun hx ⟨i.val - p.depth, by omega⟩
        unfold Site.depth at hj
        simpa [extra, Site.depth, hj, i.isLt] using hz
    subst b
    rfl
  have H := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, card_cell] at H
  exact H.trans (Nat.mul_le_mul_right _ (card_insert_le _ _))

theorem near_card (N : V → Finset V) (D : ℕ) (hD : 0 < D)
    (deg : ∀ v, (N v).card ≤ D) (p : Site V h) :
    (near N D p).card ≤ (4 * D) ^ 300 := by
  let n := Nat.clog 2 (2 * D)
  let s := 64 * n
  have hn : 1 ≤ n := Nat.clog_pos (by decide) (by omega)
  have hpred : 2 ^ (n - 1) < 2 * D := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  have hpow : 2 ^ n ≤ 4 * D := by
    rw [← Nat.sub_add_cancel hn, pow_succ]
    omega
  have hextra : 2 ^ s ≤ (4 * D) ^ 64 := by
    rw [show s = n * 64 by exact Nat.mul_comm _ _, pow_mul]
    exact Nat.pow_le_pow_left hpow _
  have hdepth : 2 * s + 1 ≤ (4 * D) ^ 128 := calc
    _ ≤ 2 ^ (2 * s) := Nat.lt_pow_self (by decide)
    _ = (2 ^ s) ^ 2 := by rw [Nat.mul_comm 2 s, pow_mul]
    _ ≤ ((4 * D) ^ 64) ^ 2 := Nat.pow_le_pow_left hextra _
    _ = _ := by rw [← pow_mul]
  have hbase : (N p.1).card + 1 ≤ 4 * D := by have := deg p.1; omega
  calc
    _ ≤ ((N p.1).card + 1) * ((2 * s + 1) * 2 ^ s) := near_card_raw N D p
    _ ≤ 4 * D * ((4 * D) ^ 128 * (4 * D) ^ 64) := Nat.mul_le_mul hbase (Nat.mul_le_mul hdepth hextra)
    _ = (4 * D) ^ 193 := by rw [← pow_add, ← pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section
/-!
# Relative addresses inside a group

Forgetting a common prefix commutes with taking the endpoint of a contact.
The relative address and either absolute endpoint recover the whole address.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Packing

variable {h : ℕ} {V A : Type}

def suffix (a : ℕ) (x : Cell h) : Cell (h - a) :=
  fun i => x ⟨a + i, by have := i.isLt; omega⟩

def Site.drop (a : ℕ) (p : Site V h) : Site V (h - a) :=
  (p.1, ⟨⟨p.depth - a, by have := p.depth_le; omega⟩, suffix a p.2.2⟩)

def relBase (a : ℕ) (base : V → ℕ) (v : V) := base v - a

theorem relHi (a : ℕ) {base : V → ℕ} (hb : ∀ v, base v ≤ h) (v : V) :
    relBase a base v ≤ h - a := Nat.sub_le_sub_right (hb v) a

theorem relDepth (a : ℕ) (base : V → ℕ) (ends : A → Bool → V) (c : A) :
    contactDepth (relBase a base) ends c = contactDepth base ends c - a := by
  unfold contactDepth relBase
  omega

variable {base : V → ℕ} {ends : A → Bool → V}

def dropContact (a : ℕ) (z : Σ c, Cell (contactDepth base ends c)) :
    Σ c, Cell (contactDepth (relBase a base) ends c) :=
  ⟨z.1, fun i => suffix a z.2 (Fin.cast (relDepth a base ends z.1) i)⟩

theorem dropContact_inj (a : ℕ) (lo : ∀ v, a ≤ base v) (t : Bool)
    {x y : Σ c, Cell (contactDepth base ends c)}
    (hr : dropContact a x = dropContact a y)
    (he : contactEnd base ends x t = contactEnd base ends y t) : x = y := by
  rcases x with ⟨b, x⟩
  rcases y with ⟨c, y⟩
  have eq : b = c := congrArg Sigma.fst hr
  subst c
  have hs := eq_of_heq (Sigma.mk.inj hr).2
  have hp := eq_of_heq (Sigma.mk.inj he).2
  congr 1
  funext i
  by_cases hi : i.val < a
  · exact congrFun hp ⟨i, hi.trans_le (lo _)⟩
  · have hd : i.val - a < contactDepth (relBase a base) ends b := by rw [relDepth]; omega
    have ht := congrFun hs ⟨i.val - a, hd⟩
    simpa [suffix, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using ht

theorem Site.drop_contains {p : Site V h} {x : Cell h} (a : ℕ) (hx : p.contains x) :
    (p.drop a).contains (suffix a x) :=
  congrArg (suffix a) hx

theorem drop_near [Fintype V] {N : V → Finset V} {D : ℕ} {p q : Site V h}
    (a : ℕ) (hp : q ∈ near N D p) : q.drop a ∈ near N D (p.drop a) := by
  rw [mem_near] at hp ⊢
  rcases hp with rfl | ⟨hn, ⟨x, hx, hy⟩, hp, hq⟩
  · exact .inl rfl
  · have hd (s : Site V h) : (s.drop a).depth = s.depth - a := rfl
    exact .inr ⟨hn, ⟨_, Site.drop_contains a hx, Site.drop_contains a hy⟩,
      by rw [hd, hd]; omega, by rw [hd, hd]; omega⟩

theorem Site.drop_injective {p q : Site V h} (a : ℕ) (hp : a ≤ p.depth) (hq : a ≤ q.depth)
    (e : ancestor hp p.2.2 = ancestor hq q.2.2) (hh : p.drop a = q.drop a) : p = q := by
  have hv : p.1 = q.1 := congrArg (fun z : Site V (h - a) => z.1) hh
  have hd : p.depth - a = q.depth - a := congrArg (fun z : Site V (h - a) => z.depth) hh
  have hd' : p.depth = q.depth := by omega
  obtain ⟨v, ⟨i, x⟩⟩ := p
  obtain ⟨w, ⟨j, y⟩⟩ := q
  have h₁ : v = w := hv
  have h₂ : i = j := Fin.ext hd'
  subst w j
  have hs : suffix a x = suffix a y := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd hh)).2
  suffices x = y by subst y; rfl
  funext k
  by_cases hk : k.val < a
  · exact congrFun e ⟨k, hk⟩
  · have ht := congrFun hs ⟨k.val - a, by have := k.isLt; omega⟩
    simpa [suffix, Nat.add_sub_of_le (Nat.le_of_not_gt hk)] using ht

end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Data and bounds for a dyadic grouping of blocks -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {h : ℕ}

/-- The bound on the number of core destinations per colony. -/
def coreBins (Δ : ℕ) := Δ * 2 ^ (64 * Nat.clog 2 (2 * Δ))

structure Grouping (N C : V → Finset V) (Δ D k : ℕ) (B : ℝ) (l : V → Cell h → ℝ) where
  π : Cell h ≃ₗ[ZMod 2] Cell h
  parts : V → Finset (Σ i, Cell i)
  label : V → Cell h → Σ i, Cell i
  total : (∑ v, ((parts v).card : ℝ)) ≤
    Fintype.card V + 16 * (∑ v, ∑ x, l v x) / ((2 : ℝ) ^ k * B)
  mem : ∀ v x, label v x ∈ parts v
  part : ∀ v c, c ∈ parts v →
    c.1 ≤ h - k ∧ (∃ hi : c.1 ≤ h, ∀ x, label v x = c ↔ ancestor hi (π x) = c.2) ∧
    2 ^ k ≤ (univ.filter fun x => label v x = c).card ∧
    (∑ x, if label v x = c then l v x else 0) ≤ (2 : ℝ) ^ k * B
  edge : ∀ v u, u ∈ N v → ∀ x, (label u x).1 ≤ (label v x).1 +
    64 * Nat.clog 2 (2 * if u ∈ C v then Δ else D)
  bins : ∀ v c, c ∈ parts v →
    (∑ u ∈ C v, ((univ.filter fun x => label v x = c).image (label u)).card) ≤ coreBins Δ

namespace Grouping
variable {N C : V → Finset V} {Δ D k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l)

abbrev Colony := Σ v, ↥(g.parts v)

def loc (v : V) (x : Cell h) : g.Colony := ⟨v, g.label v x, g.mem v x⟩

def ends {E : Type} (src : E → V) (ix : E → Cell h) (e : E) : g.Colony :=
  g.loc (src e) (ix e)

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-!
# The two subround contractions on old occurrences

Row contraction sends each occurrence to its own colony. Column contraction
moves precisely the matched thin source occurrences to the thick destination.
A whole occurrence has the same destination for all its outgoing units.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {E P V : Type} [Fintype V] {h : ℕ}

abbrev Matching.items {src dst : E → P} {ix : E → Cell h} (m : Matching src dst ix) :=
  {e // (m.plan (src e) (ix e)).isSome}

namespace Grouping

variable {N C : V → Finset V} {Δ D k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l)

def site (p : g.Colony) : Site V h :=
  (p.1, ⟨⟨p.2.val.1, by have := (g.part p.1 p.2.val p.2.property).1; omega⟩, p.2.val.2⟩)

theorem site_injective : Function.Injective g.site := by
  rintro ⟨v, p⟩ ⟨w, q⟩ he
  have : v = w := congrArg Prod.fst he
  subst w
  have : p.val = q.val := congrArg
    (fun z : Site V h => (⟨z.2.1.val, z.2.2⟩ : Σ i, Cell i)) he
  rw [Subtype.ext this]

def here (v : V) (x : Cell h) := g.site (g.loc v x)

theorem here_contains (v : V) (x : Cell h) : (g.here v x).contains (g.π x) := by
  obtain ⟨_, he⟩ := (g.part _ _ (g.mem v x)).2.1
  exact (he x).mp rfl

theorem here_core (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    {v w : V} (hw : w ∈ C v) (x : Cell h) : g.here w x ∈ near C Δ (g.here v x) := by
  have hv := cs _ _ hw
  refine (mem_near _ _ _ _).mpr (.inr ⟨hw, ⟨_, g.here_contains v x, g.here_contains w x⟩,
    ?_, ?_⟩)
  · simpa only [if_pos hv, here, site, loc, Site.depth] using g.edge w v (sub w hv) x
  · simpa only [if_pos hw, here, site, loc, Site.depth] using g.edge v w (sub v hw) x

theorem here_full (ns : ∀ v w, w ∈ N v → v ∈ N w) (le : Δ ≤ D)
    {v w : V} (hw : w ∈ N v) (x : Cell h) : g.here w x ∈ near N D (g.here v x) := by
  have edge (v w : V) (hw : w ∈ N v) :
      (g.here w x).depth ≤ (g.here v x).depth + 64 * Nat.clog 2 (2 * D) := by
    refine (g.edge v w hw x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
    apply Nat.clog_mono_right
    split_ifs <;> omega
  exact (mem_near _ _ _ _).mpr (.inr ⟨hw, ⟨_, g.here_contains v x, g.here_contains w x⟩,
    edge _ _ (ns _ _ hw), edge _ _ hw⟩)

variable {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

def route (col : Bool) (v : V) (x : Cell h) : Site V h :=
  if col then g.site ((m.plan (g.loc v x) x).getD (g.loc v x)) else g.here v x

theorem route_thick (col : Bool) (v : V) (x : Cell h) (hx : thick m.color x) :
    g.route m col v x = g.here v x := by
  cases hp : m.plan (g.loc v x) x with
  | none => simp [route, hp, here]
  | some _ => exact (m.thin (g.loc v x) x (by simp [hp]) hx).elim

theorem route_thin (col : Bool) (e : m.items) :
    g.route m col (src e.val) (ix e.val) =
      if col then g.here (dst (m.mate e)) (ix (m.mate e))
        else g.here (src (m.mate e)) (ix (m.mate e)) := by
  obtain ⟨_, hs, ht⟩ := m.spec e
  cases col
  · exact congrArg g.site hs.symm
  · change g.site ((m.plan (g.ends src ix e.val) (ix e.val)).getD _) = _
    rw [ht]
    rfl

/-- Only a source of core units can move, and it moves by at most one core hop. -/
theorem route_cases (col : Bool) (v : V) (x : Cell h) :
    g.route m col v x = g.here v x ∨
      ∃ e : m.items, src e.val = v ∧ ix e.val = x ∧
        g.here (src (m.mate e)) (ix (m.mate e)) = g.here v x ∧
        g.route m col v x = g.here (dst (m.mate e)) (ix (m.mate e)) := by
  cases col
  · exact .inl rfl
  cases hp : m.plan (g.loc v x) x with
  | none => exact .inl (by simp [route, hp, here])
  | some p =>
    have hh : (m.plan (g.loc v x) x).isSome := by simp [hp]
    obtain ⟨e, he, hi⟩ := m.used _ _ hh
    have hs : src e = v := congrArg Sigma.fst he
    let i : m.items := ⟨e, by rw [he, hi]; exact hh⟩
    exact .inr ⟨i, hs, hi, congrArg g.site ((m.spec i).2.1.trans he),
      by simpa [i, hs, hi] using g.route_thin m true i⟩

theorem route_near (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (col : Bool) (v : V) (x : Cell h) :
    g.route m col v x ∈ near C Δ (g.here v x) := by
  rcases g.route_cases m col v x with he | ⟨e, _, _, hs, ht⟩
  · rw [he]; exact near_self _ _ _
  · rw [ht, ← hs]; exact g.here_core cs sub (hedge _) _

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

/-! # Load of a site after row or column contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Grouping
open Finset
open scoped Classical

variable {E V : Type} [Fintype V] {h : ℕ}
  {N C : V → Finset V} {Δ D k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l)

theorem here_load (hB : 0 ≤ B) (z : Site V h) :
    (∑ t : V × Cell h, if g.here t.1 t.2 = z then l t.1 t.2 else 0) ≤ (2 : ℝ) ^ k * B := by
  by_cases hz : ∃ p, g.site p = z
  · obtain ⟨⟨v, c, hc⟩, rfl⟩ := hz
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single v]
    · have eq (x : Cell h) : g.here v x = g.site ⟨v, c, hc⟩ ↔ g.label v x = c := by
        simp [here, g.site_injective.eq_iff, loc]
      simp_rw [eq]
      exact (g.part v c hc).2.2.2
    · intro w hw
      apply sum_eq_zero
      intro x _
      exact if_neg (fun he => hw (congrArg Prod.fst he))
  · have hn (t : V × Cell h) : g.here t.1 t.2 ≠ z := fun he => hz ⟨g.loc _ _, he⟩
    simp_rw [if_neg (hn _), sum_const_zero]
    exact mul_nonneg (by positivity) hB

variable {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

/-- Each nearby colony contributes at most one full colony load. -/
theorem route_load (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (hl : ∀ v x, 0 ≤ l v x) (hB : 0 ≤ B)
    (col : Bool) (z : Site V h) :
    (∑ t : V × Cell h, if g.route m col t.1 t.2 = z then l t.1 t.2 else 0) ≤
      (near C Δ z).card * ((2 : ℝ) ^ k * B) := by
  calc
    _ ≤ ∑ t : V × Cell h, ∑ a ∈ near C Δ z, if g.here t.1 t.2 = a then l t.1 t.2 else 0 := by
      apply sum_le_sum
      intro t _
      rw [sum_ite_eq]
      by_cases he : g.route m col t.1 t.2 = z
      · have hn := near_symm cs Δ _ _ (g.route_near m cs sub hedge col t.1 t.2)
        rw [he] at hn
        rw [if_pos he, if_pos hn]
      · rw [if_neg he]
        split_ifs
        · exact hl _ _
        · exact le_rfl
    _ ≤ ∑ _a ∈ near C Δ z, (2 : ℝ) ^ k * B := by
      rw [sum_comm]
      exact sum_le_sum fun a _ => g.here_load hB a
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end OAI.LinearAlgebra.MatrixExponent.Packing.Grouping
end

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Tagged.ColumnNetwork -/
section
/-!
# Lifting short sorts by four parallel passes

In a grid with `c` columns of height `2*r*c`, where `c ≤ r`, four
passes of independent column sorts suffice. Between passes the wiring is
fixed. Grouping the first and last half-columns together in the final
pass avoids sentinels.
-/

namespace OAI.LinearAlgebra.MatrixExponent.Columns

variable {α : Type*} [LinearOrder α] {c n : ℕ}

/-- Column number first, position within the column second. -/
abbrev Grid (c n : ℕ) := Fin c × Fin n

def pass (x : Grid c n → α) (z : Grid c n) : α :=
  x (z.1, Tuple.sort (fun i => x (z.1, i)) z.2)

private theorem sorted (x : Grid c n → α) (a : Fin c) :
    Monotone (fun i => pass x (a, i)) :=
  Tuple.monotone_sort (fun i => x (a, i))

theorem pass_perm (x : Grid c n → α) :
    ∃ e : Equiv.Perm (Grid c n), pass x = x ∘ e :=
  ⟨Equiv.prodCongrRight (fun a => Tuple.sort (fun i => x (a, i))), rfl⟩

private theorem reaches (f : Fin n → ℕ) (hf : Function.Injective f) (i : Fin n) :
    ∃ j ≤ i, i.val ≤ f j := by
  by_contra! h
  let g (j : Fin (i.val + 1)) : Fin i.val :=
    ⟨f ⟨j, by omega⟩, h _ (by change j.val ≤ i.val; omega)⟩
  have hg : Function.Injective g := by
    intro j k e
    apply Fin.ext
    exact congrArg (fun u : Fin n => u.val) (hf (Fin.val_eq_of_eq e))
  have := Fintype.card_le_of_injective _ hg
  simp only [Fintype.card_fin] at this
  omega

/-- A large entry after sorting has a witness to its left before sorting.
Dually, a small entry has a witness to its right. -/
private theorem witnesses (x : Grid c n → α) (a : Fin c) (i : Fin n) :
    (∃ j ≤ i, pass x (a, i) ≤ x (a, j)) ∧ (∃ j ≥ i, x (a, j) ≤ pass x (a, i)) := by
  let σ := Tuple.sort (fun k => x (a, k))
  constructor
  · obtain ⟨j, hj, hj'⟩ := reaches _ (Fin.val_injective.comp σ.symm.injective) i
    refine ⟨j, hj, (sorted x a (show i ≤ σ.symm j from hj')).trans_eq ?_⟩
    exact congrArg (fun k => x (a, k)) (σ.apply_symm_apply j)
  · obtain ⟨j, hj, hj'⟩ := reaches _ (Fin.val_injective.comp σ.injective) i
    exact ⟨σ j, hj', sorted x a hj⟩

private def back (d : ℕ) (i : Fin n) : Fin n := ⟨i.val - d, by omega⟩

/-- Sorting two sequences which interlace with displacement `d` preserves
that displacement. At most `d` inputs are unmatched. -/
private theorem interlace (x : Grid c n → α) (a b : Fin c) (d : ℕ)
    (h : ∀ k : Fin n, d ≤ k.val → x (a, back d k) ≤ x (b, k))
    (i j : Fin n) (hij : i.val + d ≤ j.val) : pass x (a, i) ≤ pass x (b, j) := by
  let σ := Tuple.sort (fun k => x (a, k))
  let τ := Tuple.sort (fun k => x (b, k))
  let f (k : Fin n) := if k.val < d then k.val else (σ.symm (back d k)).val + d
  have hf : Function.Injective f := by
    intro k l e
    unfold f at e
    split at e <;> split at e
    · exact Fin.ext e
    · omega
    · omega
    · have hb := σ.symm.injective (Fin.ext (Nat.add_right_cancel e))
      simp only [back, Fin.mk.injEq] at hb
      omega
  obtain ⟨k, hkj, hk⟩ := reaches _ (hf.comp τ.injective) j
  change j.val ≤ f (τ k) at hk
  have hdk : d ≤ (τ k).val := by unfold f at hk; split at hk <;> omega
  dsimp only [f] at hk
  rw [if_neg (by omega : ¬ (τ k).val < d)] at hk
  calc
    pass x (a, i) ≤ pass x (a, σ.symm (back d (τ k))) := sorted x a (by omega)
    _ = x (a, back d (τ k)) := congrArg (fun l => x (a, l)) (σ.apply_symm_apply _)
    _ ≤ pass x (b, k) := h _ hdk
    _ ≤ pass x (b, j) := sorted x b hkj

private def pack (c d : ℕ) : Fin c × Fin d × Fin c ≃ Grid c (d * c) :=
  Equiv.prodCongr (.refl _) finProdFinEquiv

private def swapEnds (c d : ℕ) : Equiv.Perm (Fin c × Fin d × Fin c) where
  toFun z := (z.2.2, z.2.1, z.1)
  invFun z := (z.2.2, z.2.1, z.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Deal entries cyclically from each old column into the new ones.
Indices map from the new layout back into the old. -/
def deal (c d : ℕ) : Equiv.Perm (Grid c (d * c)) :=
  (pack c d).symm.trans ((swapEnds c d).trans (pack c d))

/-- Read the sorted columns in row-major order into aligned blocks. -/
def align (c d : ℕ) : Equiv.Perm (Grid c (d * c)) :=
  (pack c d).symm.trans <| (swapEnds c d).trans <|
    Equiv.prodCongr (.refl _) ((Equiv.prodComm _ _).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm c d))))

private theorem deal_at {d : ℕ} (a b : Fin c) (k : Fin d) :
    deal c d (a, finProdFinEquiv (k, b)) = (b, finProdFinEquiv (k, a)) := by
  change pack c d (swapEnds c d ((pack c d).symm (pack c d (a, k, b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem align_at {d : ℕ} (a b : Fin c) (k : Fin d) :
    align c d (a, finProdFinEquiv (k, b)) =
      (b, Fin.cast (Nat.mul_comm c d) (finProdFinEquiv (a, k))) := by
  unfold align
  simp [pack, swapEnds]

private theorem spread {d : ℕ} (x : Grid c (d * c) → α) (a b : Fin c)
    (i j : Fin (d * c)) (hij : i.val + c ≤ j.val) :
    pass (pass x ∘ deal c d) (a, i) ≤ pass (pass x ∘ deal c d) (b, j) := by
  refine interlace _ _ _ _ ?_ _ _ hij
  intro k hk
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective k
  have hu : 0 < u.val := by
    change c ≤ v.val + c * u.val at hk
    by_contra! h
    rw [show u.val = 0 by omega, Nat.mul_zero, Nat.add_zero] at hk
    omega
  have hm : c * u.val = c * (u.val - 1) + c := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hu]
  have he : back c (finProdFinEquiv (u, v)) = finProdFinEquiv (back 1 u, v) := by
    apply Fin.ext
    change v.val + c * u.val - c = v.val + c * (u.val - 1)
    omega
  simp only [Function.comp_apply, he, deal_at]
  apply sorted
  change a.val + c * (u.val - 1) ≤ b.val + c * u.val
  omega

variable {r : ℕ}

private def firstTwo (x : Grid c (2 * r * c) → α) :=
  pass (pass x ∘ deal c (2 * r)) ∘ align c (2 * r)

/-- Between distinct aligned blocks, an inversion must cross from the
second half of one block to the first half of its immediate successor. -/
private theorem crossing (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    {a b : Fin c} {i j : Fin (2 * r * c)} (hab : a < b)
    (h : firstTwo x (b, j) < firstTwo x (a, i)) :
    a.val + 1 = b.val ∧ r * c ≤ i.val ∧ j.val < r * c := by
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨y, z⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [firstTwo, Function.comp_apply, align_at] at h
  have near : y.val + 2 * r * b.val < u.val + 2 * r * a.val + c := by
    by_contra! hh
    exact h.not_ge (spread x _ _ _ _ hh)
  have reach (k : ℕ) (hk : a.val + k ≤ b.val) :
      2 * r * a.val + 2 * r * k ≤ 2 * r * b.val := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hk
  have hnext : a.val + 1 = b.val := by
    by_contra! hh
    have := reach 2 (by omega)
    omega
  have := reach 1 hnext.le
  have hu : r ≤ u.val := by omega
  have hy : y.val + 1 ≤ r := by omega
  change _ ∧ r * c ≤ v.val + c * u.val ∧ z.val + c * y.val < r * c
  have hlo := Nat.mul_le_mul_left c hu
  have hhi := Nat.mul_le_mul_left c hy
  rw [Nat.mul_add] at hhi
  rw [Nat.mul_comm r c]
  omega

private def staggerAt (z : Grid c (2 * r * c)) : Grid c (2 * r * c) :=
  if h : z.2.val < r * c then
    if z.1.val = 0 then z else
      (z.1, ⟨z.2.val + r * c, by have := Nat.mul_assoc 2 r c; omega⟩)
  else if k : z.1.val + 1 < c then
    (⟨z.1.val + 1, k⟩, back (r * c) z.2)
  else (⟨0, by have := z.1.isLt; omega⟩, z.2)

/-- Within each staggered block the two layouts give the same order. -/
private theorem stagger_le (u v : Grid c (2 * r * c))
    (h : (staggerAt u).1 = (staggerAt v).1) :
    (staggerAt u).2 ≤ (staggerAt v).2 ↔ toLex u ≤ toLex v := by
  have he : 2 * r * c = 2 * (r * c) := Nat.mul_assoc ..
  rw [Prod.Lex.toLex_le_toLex]
  simp only [staggerAt, back] at h ⊢
  split_ifs at * <;> simp only [Fin.ext_iff, Fin.le_def, Fin.lt_def] at h ⊢ <;> omega

/-- Map aligned positions to their slots in the final pass. Block zero
contains the two end halves in their original order. -/
noncomputable def stagger (c r : ℕ) : Equiv.Perm (Grid c (2 * r * c)) :=
  Equiv.ofBijective staggerAt <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro u v h
    have e := congrArg Prod.fst h
    exact toLex.injective (le_antisymm ((stagger_le _ _ e).1 (by rw [h]))
      ((stagger_le _ _ e.symm).1 (by rw [h]))), rfl⟩

/-- All remaining inversions after pass three lie in one staggered block
per inversion. Sorting that block then resolves the inversion. -/
private theorem afterThree (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    (u v : Grid c (2 * r * c)) (hle : toLex u ≤ toLex v)
    (hne : (staggerAt u).1 ≠ (staggerAt v).1) :
    pass (firstTwo x) u ≤ pass (firstTwo x) v := by
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := v
  rcases Prod.Lex.toLex_le_toLex.mp hle with hab | ⟨he, hij⟩
  · by_contra! inv
    obtain ⟨k, hk, hk'⟩ := (witnesses (firstTwo x) a i).1
    obtain ⟨l, hl, hl'⟩ := (witnesses (firstTwo x) b j).2
    obtain ⟨he, hhi, hlo⟩ := crossing hc x hab ((hl'.trans_lt inv).trans_le hk')
    change a.val + 1 = b.val at he
    apply hne
    simp only [staggerAt, dif_pos (by omega : j.val < r * c),
      dif_neg (by omega : ¬ i.val < r * c), dif_pos (by omega : a.val + 1 < c),
      if_neg (by omega : ¬ b.val = 0)]
    exact Fin.ext he
  · change a = b at he
    subst b
    exact sorted _ _ hij

private theorem cleanup (y : Grid c n → α) (g : Equiv.Perm (Grid c n))
    (hg : ∀ u v, (g u).1 = (g v).1 → ((g u).2 ≤ (g v).2 ↔ toLex u ≤ toLex v))
    (hy : ∀ u v, toLex u ≤ toLex v → (g u).1 ≠ (g v).1 → y u ≤ y v)
    (u v : Grid c n) (h : toLex u ≤ toLex v) :
    pass (y ∘ g.symm) (g u) ≤ pass (y ∘ g.symm) (g v) := by
  by_cases he : (g u).1 = (g v).1
  · have := sorted (y ∘ g.symm) (g u).1 ((hg u v he).2 h)
    change pass _ (g u) ≤ pass _ ((g u).1, (g v).2) at this
    rwa [he] at this
  · obtain ⟨i, hi, hi'⟩ := (witnesses (y ∘ g.symm) (g u).1 (g u).2).1
    obtain ⟨j, hj, hj'⟩ := (witnesses (y ∘ g.symm) (g v).1 (g v).2).2
    let a := g.symm ((g u).1, i)
    let b := g.symm ((g v).1, j)
    have ha : g a = ((g u).1, i) := g.apply_symm_apply _
    have hb : g b = ((g v).1, j) := g.apply_symm_apply _
    have ha' := (hg a u (by rw [ha])).1 (by rwa [ha])
    have hb' := (hg v b (by rw [hb])).1 (by rwa [hb])
    exact hi'.trans ((hy a b (ha'.trans (h.trans hb')) (by rwa [ha, hb])).trans hj')

/-- Each pass invokes one short sorter per column. -/
noncomputable def fourPass (x : Grid c (2 * r * c) → α) : Grid c (2 * r * c) → α :=
  pass (pass (pass (pass x ∘ deal c (2 * r)) ∘ align c (2 * r)) ∘ (stagger c r).symm) ∘
    stagger c r

theorem fourPass_sorted (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    (u v : Grid c (2 * r * c)) (h : toLex u ≤ toLex v) : fourPass x u ≤ fourPass x v :=
  cleanup _ (stagger c r) stagger_le (afterThree hc x) u v h

theorem fourPass_perm (x : Grid c (2 * r * c) → α) :
    ∃ e : Equiv.Perm (Grid c (2 * r * c)), fourPass x = x ∘ e := by
  obtain ⟨e₁, h₁⟩ := pass_perm x
  obtain ⟨e₂, h₂⟩ := pass_perm (pass x ∘ deal c (2 * r))
  obtain ⟨e₃, h₃⟩ := pass_perm (firstTwo x)
  obtain ⟨e₄, h₄⟩ := pass_perm (pass (firstTwo x) ∘ (stagger c r).symm)
  refine ⟨(stagger c r).trans (e₄.trans ((stagger c r).symm.trans
    (e₃.trans ((align c (2 * r)).trans (e₂.trans ((deal c (2 * r)).trans e₁)))))), ?_⟩
  change pass (pass (firstTwo x) ∘ (stagger c r).symm) ∘ stagger c r = _
  rw [h₄, h₃, firstTwo, h₂, h₁]
  rfl

private theorem unpack_monotone {i j : Fin (c * n)} (h : i ≤ j) :
    toLex (finProdFinEquiv.symm i) ≤ toLex (finProdFinEquiv.symm j) := by
  obtain ⟨⟨a, u⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, v⟩, rfl⟩ := finProdFinEquiv.surjective j
  change u.val + n * a.val ≤ v.val + n * b.val at h
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Prod.Lex.toLex_le_toLex]
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact .inl hab
  · exact .inr ⟨rfl, by change u ≤ v; omega⟩
  · have := Nat.mul_le_mul_left n (show b.val + 1 ≤ a.val by omega)
    rw [Nat.mul_add] at this
    omega

private theorem tuple_eq (x : Fin (c * n) → α) (y : Grid c n → α)
    (hs : ∀ u v, toLex u ≤ toLex v → y u ≤ y v)
    (he : ∃ e : Equiv.Perm (Grid c n), y = (x ∘ finProdFinEquiv) ∘ e) :
    y = (x ∘ Tuple.sort x) ∘ finProdFinEquiv := by
  let p := @finProdFinEquiv c n
  have hm : Monotone (y ∘ p.symm) :=
    fun i j h => hs _ _ (unpack_monotone h)
  obtain ⟨e, he⟩ := he
  rw [he] at hm ⊢
  change Monotone (x ∘ (p.symm.trans (e.trans p))) at hm
  have h := Tuple.unique_monotone hm (Tuple.monotone_sort x)
  funext z
  simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    using congrFun h (p z)

/-- A full tuple sort factors through four calls to the parallel short
sorter. The three permutations are fixed before the input is given. -/
theorem factor (hc : c ≤ r) (hn : n = 2 * r * c) :
    ∃ D A S : Equiv.Perm (Grid c n), ∀ x : Fin (c * n) → α,
      pass (pass (pass (pass (x ∘ finProdFinEquiv) ∘ D) ∘ A) ∘ S.symm) ∘ S =
        (x ∘ Tuple.sort x) ∘ finProdFinEquiv := by
  subst n
  refine ⟨deal c (2 * r), align c (2 * r), stagger c r, fun x => ?_⟩
  let p := @finProdFinEquiv c (2 * r * c)
  change fourPass (x ∘ p) = (x ∘ Tuple.sort x) ∘ p
  exact tuple_eq x _ (fourPass_sorted hc _) (fourPass_perm _)

end OAI.LinearAlgebra.MatrixExponent.Columns
end

section
/-! # Wiring four layers of parallel short sorting networks -/

namespace OAI.LinearAlgebra.MatrixExponent.Columns

/-- Column lifting uses only composition and reordering. The same proof
works for trivalent gates and high-arity sorting gates. -/
structure Model where
  Runs : (a b : Wire) → (Val a → Val b) → ℕ → Prop
  pre {a b c f g m} : Runs b c g m → Rewire a b f → Runs a c (fun x => g (f x)) m
  post {a b c f g m} : Runs a b f m → Rewire b c g → Runs a c (fun x => g (f x)) m
  comp {a b c f g m n} : Runs a b f m → Runs b c g n → Runs a c (fun x => g (f x)) (m + n)
  mono {a b f m n} : Runs a b f m → m ≤ n → Runs a b f n

def trivalent (F : Type) [Field F] : Model :=
  ⟨DNet F, DNet.pre, DNet.post, DNet.comp, DNet.mono⟩

namespace Model

variable (M : Model) {a b u : Wire} [LinearOrder (Val a)] {c n m t : ℕ}

private theorem assemble (B : Layout a b (Grid c n)) (U : Layout a u (Fin (c * n)))
    {f : Val b → Val b} {g : Val u → Val u} (h : M.Runs (copies b t) (copies b t) (mapCopies f t) m)
    (hf : ∀ x, B.read (f x) = pass (B.read x))
    (hg : ∀ x, U.read (g x) = U.read x ∘ Tuple.sort (U.read x))
    {r : ℕ} (hc : c ≤ r) (hn : n = 2 * r * c) :
    M.Runs (copies u t) (copies u t) (mapCopies g t) (4 * m) := by
  obtain ⟨D, A, S, he⟩ := factor (α := Val a) hc hn
  obtain ⟨pre, hpre, epre⟩ := U.rewire B finProdFinEquiv
  obtain ⟨d, hd, ed⟩ := B.rewire B D
  obtain ⟨j, hj, ej⟩ := B.rewire B A
  obtain ⟨s, hs, es⟩ := B.rewire B S.symm
  obtain ⟨post, hpost, epost⟩ := B.rewire U (finProdFinEquiv.symm.trans S)
  have eqn : (fun x => post (f (s (f (j (f (d (f (pre x))))))))) = g := by
    funext x
    apply U.injective
    rw [epost, hf, es, hf, ej, hf, ed, hf, epre, hg]
    funext i
    simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
      using congrFun (he (U.read x)) (finProdFinEquiv.symm i)
  have lifted (k : ℕ) (x : Val (copies u k)) :
      mapCopies post k (mapCopies f k (mapCopies s k (mapCopies f k
        (mapCopies j k (mapCopies f k (mapCopies d k (mapCopies f k (mapCopies pre k x)))))))) =
        mapCopies g k x := by
    induction k with
    | zero => rfl
    | succ k ih => exact Prod.ext (congrFun eqn x.1) (ih x.2)
  rw [← funext (lifted t), show 4 * m = ((m + m) + m) + m by omega]
  have h₁ := M.pre h (hpre.mapCopies t)
  have h₂ := M.comp h₁ (M.pre h (hd.mapCopies t))
  have h₃ := M.comp h₂ (M.pre h (hj.mapCopies t))
  have hr := M.post (M.comp h₃ (M.pre h (hs.mapCopies t))) (hpost.mapCopies t)
  exact hr

private theorem read_parallel {w : ℕ} (L : Layout (tree w a) (copies (tree w a) c) (Fin c))
    (T : Layout a (tree w a) (Fin n))
    (hL : ∀ (f : Val (tree w a) → Val (tree w a)) x, L.read (mapCopies f c x) = f ∘ L.read x)
    (hT : ∀ x, List.ofFn (T.read x) = flatten w x) (x : Val (copies (tree w a) c)) :
    (L.nest T).read (mapCopies (sortTree w) c x) = pass ((L.nest T).read x) := by
  funext ⟨i, j⟩
  simp only [pass, Layout.read_nest, hL, Function.comp_apply, T.read_sort hT]

private theorem map_append (f : Val b → Val b) (d n : ℕ)
    (x : Val (copies b d)) (y : Val (copies b n)) :
    mapCopies f (n + d) (appendCopies b d n (x, y)) =
      appendCopies b d n (mapCopies f d x, mapCopies f n y) := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext rfl (ih x.2)

private theorem map_join (f : Val b → Val b) (d t : ℕ) (x : Val (copies (copies b d) t)) :
    mapCopies f (d * t) (joinCopies b d t x) =
      joinCopies b d t (mapCopies (mapCopies f d) t x) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change mapCopies f (d * t + d) (appendCopies b d (d * t) _) = _
    rw [map_append, ih]
    rfl

private theorem regroup {f : Val b → Val b} {d : ℕ}
    (h : M.Runs (copies b (d * t)) (copies b (d * t)) (mapCopies f (d * t)) m) :
    M.Runs (copies (copies b d) t) (copies (copies b d) t)
      (mapCopies (mapCopies f d) t) m := by
  have j := Rewire.joinCopies b d t
  obtain ⟨s, hs, he⟩ := j.inverse
  have eqn : (fun x => s (mapCopies f (d * t) (joinCopies b d t x))) =
      mapCopies (mapCopies f d) t := by
    funext x
    exact ((he _ _).mp (map_join f d t x).symm).symm
  rw [← eqn]
  exact M.post (M.pre h j) hs

/-- Combine groups of `2^v` short sorts, preserving independence between
the `t` resulting long sorts. No factorization of the input network is needed. -/
theorem sort_lift_batch {v w : ℕ} (hw : 2 * v + 1 ≤ w)
    (h : M.Runs (copies (tree w a) (2 ^ v * t)) (copies (tree w a) (2 ^ v * t))
      (mapCopies (sortTree w) (2 ^ v * t)) m) :
    M.Runs (copies (tree (w + v) a) t) (copies (tree (w + v) a) t)
      (mapCopies (sortTree (w + v)) t) (4 * m) := by
  let r := 2 ^ (w - v - 1)
  have hc : 2 ^ v ≤ r := Nat.pow_le_pow_right (by decide) (by omega)
  have hn : 2 ^ w = 2 * r * 2 ^ v := by
    unfold r
    rw [← pow_succ', ← pow_add, show w - v - 1 + 1 + v = w by omega]
  have hU := Layout.exists_tree a (w + v)
  rw [pow_add, Nat.mul_comm (2 ^ w)] at hU
  obtain ⟨U, hU⟩ := hU
  obtain ⟨T, hT⟩ := Layout.exists_tree a w
  obtain ⟨L, hL⟩ := Layout.exists_copies (tree w a) (2 ^ v)
  exact M.assemble (L.nest T) U (M.regroup h) (read_parallel L T hL hT) (U.read_sort hU) hc hn

private theorem single {f : Val b → Val b}
    (h : M.Runs (copies b 1) (copies b 1) (mapCopies f 1) m) : M.Runs b b f m :=
  by
    have he := M.post (M.pre h (.unit' _)) (.unit _)
    exact he

theorem sort_lift {v w : ℕ} (hw : 2 * v + 1 ≤ w)
    (h : M.Runs (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    M.Runs (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (4 * m) := by
  apply M.single
  apply M.sort_lift_batch hw
  rwa [mul_one]

/-- Each full lift multiplies the address length minus two by at least 3/2.
The cost of `k` lifts is at most `4^k` times the initial batch size. -/
theorem sort_lift_iterate {v w : ℕ} (hw : 2 ≤ w) (k : ℕ)
    (hv : 2 ^ k * (w + v - 2) ≤ 3 ^ k * (w - 2))
    (h : M.Runs (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    M.Runs (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (4 ^ k * m) := by
  induction k generalizing v w m with
  | zero =>
    have : v = 0 := by simp only [pow_zero, one_mul] at hv; omega
    subst v
    simpa using M.single h
  | succ k ih =>
    by_cases small : 2 * v + 1 ≤ w
    · apply M.mono (M.sort_lift small h)
      exact Nat.mul_le_mul_right m (by rw [pow_succ]; have := Nat.one_le_pow k 4 (by decide); omega)
    let d := (w - 1) / 2
    have hi : 2 * d + 1 ≤ w := by omega
    have he : d + (v - d) = v := by omega
    have ha : w + d + (v - d) = w + v := by omega
    have hb : 3 * (w - 2) ≤ 2 * (w + d - 2) := by omega
    have hbound : 2 ^ k * (w + d + (v - d) - 2) ≤ 3 ^ k * (w + d - 2) := by
      rw [ha, ← Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
      calc
        _ = 2 ^ (k + 1) * (w + v - 2) := by rw [pow_succ', mul_assoc]
        _ ≤ 3 ^ (k + 1) * (w - 2) := hv
        _ ≤ 3 ^ k * (2 * (w + d - 2)) := by rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ hb
        _ = _ := by rw [mul_left_comm]
    have h₁ := sort_lift_batch (t := 2 ^ (v - d)) (M := M) (a := a) (m := m) hi (by
      rwa [← pow_add, he])
    have h₂ := ih (by omega : 2 ≤ w + d) hbound h₁
    rwa [ha, ← mul_assoc, ← pow_succ] at h₂

end Model

variable {F : Type} [Field F] {a : Wire} [LinearOrder (Val a)] {m t : ℕ}

theorem sort_lift_batch {v w : ℕ} (hw : 2 * v + 1 ≤ w)
    (h : DNet F (copies (tree w a) (2 ^ v * t)) (copies (tree w a) (2 ^ v * t))
      (mapCopies (sortTree w) (2 ^ v * t)) m) :
    DNet F (copies (tree (w + v) a) t) (copies (tree (w + v) a) t)
      (mapCopies (sortTree (w + v)) t) (4 * m) :=
  (trivalent F).sort_lift_batch hw h

theorem sort_lift {v w : ℕ} (hw : 2 * v + 1 ≤ w)
    (h : DNet F (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    DNet F (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (4 * m) :=
  (trivalent F).sort_lift hw h

theorem sort_lift_iterate {v w : ℕ} (hw : 2 ≤ w) (k : ℕ)
    (hv : 2 ^ k * (w + v - 2) ≤ 3 ^ k * (w - 2))
    (h : DNet F (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    DNet F (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (4 ^ k * m) :=
  (trivalent F).sort_lift_iterate hw k hv h

theorem sort_lift_three {v w : ℕ} (hw : 40 ≤ w) (hv : v ≤ 3 * w / 2)
    (h : DNet F (copies (tree w a) (2 ^ v)) (copies (tree w a) (2 ^ v))
      (mapCopies (sortTree w) (2 ^ v)) m) :
    DNet F (tree (w + v) a) (tree (w + v) a) (sortTree (w + v)) (64 * m) :=
  sort_lift_iterate (by omega) 3 (by omega) h

end OAI.LinearAlgebra.MatrixExponent.Columns
end


