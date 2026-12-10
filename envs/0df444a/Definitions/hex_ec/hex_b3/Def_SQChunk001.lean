-- Prove2me | Definitions.hex_ec.hex_b3.Def_SQChunk001
-- name    : SQChunk001
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T18:56:45.846066+00:00
-- url     : https://prove2.me/theorems/ecb353ee-c4ea-55a8-9380-c104363a30b6
-- statement:
--   Chunk 001 of the modular Lean formalization for the square-exponent matrix problem (target #3599), following the now-PUBLISHED stripped SQChunk000 (Option A frontier, job ffdbcc91). See squareexp-fix/README.md and chunk_01.metadata.json for module/import details.
-- source:
--   Gate run-16 frontier post; staged+verified handoff squareexp-fix/optionA-repost-00/chunk_01.lean (see GATE-LOG Run 16).

import Definitions.hex_fc.hex_07.Def_SQChunk000
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.MatrixExponent.FunctionNetwork -/
/-!
# Networks representing graphs of functions

Composition sums over the shared bits. For a graph tensor exactly one
assignment to those bits survives, independently of the characteristic.
-/

namespace OAI.LinearAlgebra.MatrixExponent

variable {a b c d : Wire}

theorem Rewire.middle (a b c d : Wire) :
    Rewire (.pair (.pair a b) (.pair c d)) (.pair (.pair a c) (.pair b d))
      (fun x => ((x.1.1, x.2.1), (x.1.2, x.2.2))) :=
  (Rewire.assoc a b _).comp <|
    ((Rewire.id a).par <| (Rewire.assoc' b c d).comp <|
      ((Rewire.swap b c).par (Rewire.id d)).comp (Rewire.assoc c b d)).comp <|
        Rewire.assoc' a c _

theorem Rewire.inverse {f : Val a → Val b} (h : Rewire a b f) :
    ∃ g, Rewire b a g ∧ ∀ x y, f x = y ↔ x = g y := by
  induction h with
  | id a => exact ⟨_, .id a, fun _ _ => Iff.rfl⟩
  | swap a b => exact ⟨_, .swap b a, by simp [Prod.ext_iff, and_comm]⟩
  | assoc a b c => exact ⟨_, .assoc' a b c, by simp [Prod.ext_iff, and_assoc]⟩
  | assoc' a b c => exact ⟨_, .assoc a b c, by simp [Prod.ext_iff, and_assoc]⟩
  | unit a => exact ⟨_, .unit' a, by simp [Prod.ext_iff]⟩
  | unit' a => exact ⟨_, .unit a, by simp [Prod.ext_iff]⟩
  | comp _ _ ih ik =>
    obtain ⟨_, h₁, e₁⟩ := ih
    obtain ⟨_, h₂, e₂⟩ := ik
    exact ⟨_, h₂.comp h₁, fun _ _ => (e₂ _ _).trans (e₁ _ _)⟩
  | par _ _ ih ik =>
    obtain ⟨_, h₁, e₁⟩ := ih
    obtain ⟨_, h₂, e₂⟩ := ik
    exact ⟨_, h₁.par h₂, by simp [Prod.ext_iff, e₁, e₂]⟩

/-- The graph tensor of `f` can be realized with at most `m` vertices. -/
def DNet (F : Type) [Field F] (a b : Wire) (f : Val a → Val b) (m : ℕ) : Prop :=
  ∃ v ≤ m, Net F a b (fun x y => if f x = y then 1 else 0) v

namespace DNet

variable {F : Type} [Field F] {m n : ℕ} {f : Val a → Val b}

theorem mono (h : DNet F a b f m) (hm : m ≤ n) : DNet F a b f n := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv.trans hm, h⟩

theorem table (F : Type) [Field F] (a b : Wire) (f : Val a → Val b)
    (h : wd a + wd b ≤ 3) : DNet F a b f 1 :=
  ⟨1, le_rfl, .table a b _ h⟩

theorem pre {g : Val b → Val c} (h : DNet F b c g m) (k : Rewire a b f) :
    DNet F a c (fun x => g (f x)) m := by
  obtain ⟨v, hv, h⟩ := h
  exact ⟨v, hv, h.pre k⟩

theorem post {g : Val b → Val c} (h : DNet F a b f m) (k : Rewire b c g) :
    DNet F a c (fun x => g (f x)) m := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨l, hl, he⟩ := k.inverse
  exact ⟨v, hv, by simpa only [he] using h.post hl⟩

theorem comp {g : Val b → Val c} (h : DNet F a b f m) (k : DNet F b c g n) :
    DNet F a c (fun x => g (f x)) (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, k⟩ := k
  refine ⟨_, Nat.add_le_add hv hu, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using h.comp k

theorem par {g : Val c → Val d} (h : DNet F a b f m) (k : DNet F c d g n) :
    DNet F (.pair a c) (.pair b d) (fun x => (f x.1, g x.2)) (m + n) := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨u, hu, k⟩ := k
  refine ⟨_, Nat.add_le_add hv hu, ?_⟩
  simpa only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using h.par k

private theorem empty (F : Type) [Field F] : DNet F .unit .unit (fun x => x) 0 :=
  ⟨0, le_rfl, .empty⟩

theorem id (F : Type) [Field F] (a : Wire) : DNet F a a (fun x => x) (wd a) := by
  induction a with
  | unit => exact empty F
  | bit => exact table F .bit .bit _ (by decide)
  | pair a b ha hb => exact ha.par hb

theorem dup (F : Type) [Field F] (a : Wire) :
    DNet F a (.pair a a) (fun x => (x, x)) (wd a) := by
  induction a with
  | unit => exact (empty F).post (.unit' _)
  | bit => exact table F .bit (.pair .bit .bit) _ (by decide)
  | pair a b ha hb => exact (ha.par hb).post (.middle a a b b)

theorem discard (F : Type) [Field F] (a : Wire) :
    DNet F a .unit (fun _ => ()) (wd a) := by
  induction a with
  | unit => exact empty F
  | bit => exact table F .bit .unit _ (by decide)
  | pair a b ha hb => exact (ha.par hb).post (.unit _)

theorem fst (F : Type) [Field F] (a b : Wire) :
    DNet F (.pair a b) a (fun x => x.1) (wd (.pair a b)) :=
  ((id F a).par (discard F b)).post (.unit _)

theorem snd (F : Type) [Field F] (a b : Wire) :
    DNet F (.pair a b) b (fun x => x.2) (wd (.pair a b)) :=
  ((discard F a).par (id F b)).post ((Rewire.swap _ _).comp (.unit _))

theorem pair {g : Val a → Val c} (h : DNet F a b f m) (k : DNet F a c g n) :
    DNet F a (.pair b c) (fun x => (f x, g x)) (wd a + m + n) := by
  rw [Nat.add_assoc]
  exact (dup F a).comp (h.par k)

end DNet
end OAI.LinearAlgebra.MatrixExponent

/-! unit 1: OAI.LinearAlgebra.MatrixExponent.AdjacentDuplicates -/
/-!
# Testing a sorted list for duplicates

Each internal node checks the boundary between its two sublists. Even
copying the input at every level costs only a logarithmic factor.
-/

namespace OAI.LinearAlgebra.MatrixExponent

variable {a : Wire}

theorem wd_tree (w : ℕ) (a : Wire) : wd (tree w a) = 2 ^ w * wd a := by
  induction w with
  | zero => simp [tree]
  | succ w ih =>
    change wd (tree w a) + wd (tree w a) = _
    rw [ih, pow_succ]
    ring

private def edge (right : Bool) : (w : ℕ) → Val (tree w a) → Val a
  | 0, x => x
  | w + 1, x => edge right w (if right then x.2 else x.1)

private theorem edge_net (F : Type) [Field F] (right : Bool) (w : ℕ) :
    DNet F (tree w a) a (edge right w) (2 * wd (tree w a)) := by
  induction w with
  | zero => exact (DNet.id F a).mono (by change wd a ≤ 2 * wd a; omega)
  | succ w ih =>
    have h : DNet F (tree (w + 1) a) (tree w a)
        (fun x => if right then x.2 else x.1) (wd (tree (w + 1) a)) := by
      cases right
      · exact DNet.fst F _ _
      · exact DNet.snd F _ _
    apply (h.comp ih).mono
    change _ + 2 * wd (tree w a) ≤ 2 * (wd (tree w a) + wd (tree w a))
    simp only [wd]
    omega

variable [LinearOrder (Val a)]

private theorem edges (w : ℕ) (x : Val (tree w a))
    (hs : (flatten w x).Pairwise (· ≤ ·)) :
    edge false w x ∈ flatten w x ∧ edge true w x ∈ flatten w x ∧
      ∀ z ∈ flatten w x, edge false w x ≤ z ∧ z ≤ edge true w x := by
  induction w with
  | zero => simp [edge, flatten]
  | succ w ih =>
    obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp hs
    obtain ⟨hmin, _, hb⟩ := ih x.1 hl
    obtain ⟨_, hmax, hc⟩ := ih x.2 hr
    refine ⟨List.mem_append_left _ hmin, List.mem_append_right _ hmax, ?_⟩
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact ⟨(hb z hz).1, hcross _ hz _ hmax⟩
    · exact ⟨hcross _ hmin _ hz, (hc z hz).2⟩

def adjacent : (w : ℕ) → Val (tree w a) → Bool
  | 0, _ => true
  | w + 1, x => (adjacent w x.1 && adjacent w x.2) &&
      decide (edge true w x.1 < edge false w x.2)

theorem adjacent_iff (w : ℕ) (x : Val (tree w a))
    (hs : (flatten w x).Pairwise (· ≤ ·)) :
    adjacent w x = true ↔ (flatten w x).Nodup := by
  induction w with
  | zero => simp [adjacent, flatten]
  | succ w ih =>
    obtain ⟨hl, hr, hcross⟩ := List.pairwise_append.mp hs
    obtain ⟨_, hmax, hb⟩ := edges w x.1 hl
    obtain ⟨hmin, _, hc⟩ := edges w x.2 hr
    rw [adjacent, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih _ hl, ih _ hr,
      flatten, List.nodup_append, and_assoc]
    apply and_congr_right'
    apply and_congr_right'
    constructor
    · intro h z hz y hy
      exact ne_of_lt (((hb z hz).2.trans_lt h).trans_le (hc y hy).1)
    · intro h
      exact lt_of_le_of_ne (hcross _ hmax _ hmin) (h _ hmax _ hmin)

theorem adjacent_net {F : Type} [Field F] {k : ℕ}
    (h : DNet F (.pair a a) .bit (fun x => decide (x.1 < x.2)) k) (w : ℕ) :
    DNet F (tree w a) .bit (adjacent w) (2 ^ w * (w + 1) * (8 * wd a + k + 4)) := by
  induction w with
  | zero =>
    apply ((DNet.discard F a).comp (DNet.table F .unit .bit (fun _ => true) (by decide))).mono
    simp
    omega
  | succ w ih =>
    let gate := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && x.2) (by decide)
    have children := (ih.par ih).comp gate
    have boundary := ((edge_net (a := a) F true w).par (edge_net F false w)).comp h
    apply ((children.pair boundary).comp gate).mono
    simp only [wd, wd_tree, pow_succ]
    have hp : 1 ≤ 2 ^ w := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_right k hp]

end OAI.LinearAlgebra.MatrixExponent

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.Batcher -/
/-!
# Trivalent realization of Batcher's sorting network

Splitting applies one layer of comparators to corresponding records.
Merging adds at most one such layer per level. Sorting merges at every level.
The cost includes identities on single records. Reversals and the
permutations between layers only relabel ports.
-/

namespace OAI.LinearAlgebra.MatrixExponent

private theorem rewire_reverseTree (w : ℕ) (a : Wire) :
    Rewire (tree w a) (tree w a) (reverseTree w) := by
  induction w with
  | zero => exact Rewire.id a
  | succ w ih => exact (Rewire.swap _ _).comp (ih.par ih)

variable {F : Type} [Field F] {a : Wire} [LinearOrder (Val a)] {k : ℕ}
    (h : DNet F (.pair a a) (.pair a a) (fun x => (min x.1 x.2, max x.1 x.2)) k)

include h

private theorem splitTree_net (w : ℕ) :
    DNet F (tree (w + 1) a) (tree (w + 1) a) (splitTree w) (2 ^ w * k) := by
  induction w with
  | zero => rw [pow_zero, one_mul]; exact h
  | succ w ih =>
    have hm := Rewire.middle (tree w a) (tree w a) (tree w a) (tree w a)
    rw [show 2 ^ (w + 1) * k = 2 ^ w * k + 2 ^ w * k by ring]
    exact ((ih.par ih).pre hm).post hm

private theorem mergeTree_net (w : ℕ) :
    DNet F (tree w a) (tree w a) (mergeTree w) (2 ^ w * (w * k + wd a)) := by
  induction w with
  | zero =>
    rw [pow_zero, one_mul, zero_mul, zero_add]
    exact DNet.id F a
  | succ w ih =>
    refine ((splitTree_net h w).comp (ih.par ih)).mono ?_
    ring_nf
    omega

theorem sortTree_net (w : ℕ) :
    DNet F (tree w a) (tree w a) (sortTree w) (2 ^ w * (w + 1) ^ 2 * (k + wd a)) := by
  induction w with
  | zero => exact (DNet.id F a).mono (by simp)
  | succ w ih =>
    have hp := ih.par (ih.post (rewire_reverseTree w a))
    refine (hp.comp (mergeTree_net h (w + 1))).mono ?_
    ring_nf
    omega

end OAI.LinearAlgebra.MatrixExponent

/-! unit 3: OAI.LinearAlgebra.MatrixExponent.CompareExchange -/
/-!
# A linear-size compare-and-exchange network on words

Comparison folds a single bit of state up the word. Selection copies that bit
to all positions, then multiplexes them in parallel. This avoids paying for
identity on a shrinking word at each step of a sequential selection.
-/

namespace OAI.LinearAlgebra.MatrixExponent

@[simp] theorem wd_word (n : ℕ) : wd (word n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wd, ih, Nat.add_comm]

/-- Lexicographic order with the first bit most significant. -/
instance wordOrder : (n : ℕ) → LinearOrder (Val (word n))
  | 0 => inferInstanceAs (LinearOrder Unit)
  | n + 1 => @Prod.Lex.instLinearOrder Bool (Val (word n)) _ (wordOrder n)

private theorem word_lt_succ (n : ℕ) (x y : Val (word (n + 1))) :
    @LT.lt _ (wordOrder (n + 1)).toLT x y ↔ x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  exact Prod.Lex.toLex_lt_toLex (x := x) (y := y)

variable (F : Type) [Field F]

private abbrev two := Wire.pair .bit .bit

private theorem selectBit :
    DNet F (.pair two .bit) .bit (fun x => if x.2 then x.1.1 else x.1.2) 6 := by
  have dup := ((DNet.id F two).par (DNet.dup F .bit)).post (.middle .bit .bit .bit .bit)
  have yes := DNet.table F two .bit (fun x => x.1 && x.2) (by decide)
  have no := DNet.table F two .bit (fun x => x.1 && !x.2) (by decide)
  have join := DNet.table F two .bit (fun x => x.1 || x.2) (by decide)
  convert (dup.comp (yes.par no)).comp join using 1 <;> try rfl
  funext ⟨⟨p, q⟩, b⟩
  cases b <;> simp

/-- Evaluate both two-input branches and select with the third bit. -/
private theorem ternary (f : Val (.pair two .bit) → Bool) :
    DNet F (.pair two .bit) .bit f 11 := by
  have branch (b : Bool) := DNet.table F two .bit (fun x => f (x, b)) (by decide)
  convert (((branch true).pair (branch false)).par (DNet.id F .bit)).comp (selectBit F) using 1 <;> try rfl
  funext ⟨x, b⟩
  cases b <;> rfl

/-- A strict comparator using a linear number of trivalent vertices. -/
theorem compare_lt (n : ℕ) :
    DNet F (.pair (word n) (word n)) .bit (fun x => decide (x.1 < x.2)) (100 * (n + 1)) := by
  induction n with
  | zero => exact (DNet.table F _ _ _ (by decide)).mono (by decide)
  | succ n ih =>
    have step := ternary F (fun x => decide (x.1.1 < x.1.2 ∨ x.1.1 = x.1.2 ∧ x.2 = true))
    have h := (((DNet.id F two).par ih).pre (.middle .bit (word n) .bit (word n))).comp step
    convert h.mono (n := 100 * (n + 1 + 1)) (by simp only [wd]; omega) using 1
    funext ⟨x, y⟩
    simp only [decide_eq_true_eq, decide_eq_decide]
    exact word_lt_succ n x y

private def repeatBit : (n : ℕ) → Bool → Val (word n)
  | 0, _ => ()
  | n + 1, b => (b, repeatBit n b)

private theorem broadcast (n : ℕ) : DNet F .bit (word n) (repeatBit n) (2 * n + 1) := by
  induction n with
  | zero => exact DNet.discard F .bit
  | succ n ih => exact ((DNet.id F .bit).pair ih).mono (by simp only [wd]; omega)

private def selectBits : (n : ℕ) → Val (word n) → Val (word n) → Val (word n) → Val (word n)
  | 0, _, _, _ => ()
  | n + 1, x, y, mask =>
    (if mask.1 then x.1 else y.1, selectBits n x.2 y.2 mask.2)

private theorem selectBits_repeat (n : ℕ) (x y : Val (word n)) (b : Bool) :
    selectBits n x y (repeatBit n b) = if b then x else y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectBits, repeatBit, ih]; cases b <;> rfl

private abbrev inputs (n : ℕ) := Wire.pair (word n) (word n)

private theorem selectParallel (n : ℕ) :
    DNet F (.pair (inputs n) (word n)) (word n)
      (fun x => selectBits n x.1.1 x.1.2 x.2) (6 * n + 1) := by
  induction n with
  | zero => exact DNet.table F _ _ _ (by decide)
  | succ n ih =>
    have r := ((Rewire.middle .bit (word n) .bit (word n)).par (Rewire.id (word (n + 1)))).comp
      (Rewire.middle two (inputs n) .bit (word n))
    exact (((selectBit F).par ih).pre r).mono (by omega)

theorem selectWord (n : ℕ) :
    DNet F (.pair (inputs n) .bit) (word n)
      (fun x => if x.2 then x.1.1 else x.1.2) (10 * n + 2) := by
  have h := ((DNet.id F (inputs n)).par (broadcast F n)).comp (selectParallel F n)
  simpa only [selectBits_repeat] using
    h.mono (n := 10 * n + 2) (by simp only [wd, wd_word]; omega)

/-- Order the two words while retaining both of them. -/
theorem compare_exchange (n : ℕ) :
    DNet F (.pair (word n) (word n)) (.pair (word n) (word n))
      (fun x => (min x.1 x.2, max x.1 x.2)) (200 * (n + 1)) := by
  have compare := (DNet.id F (inputs n)).pair (compare_lt F n)
  have lower := selectWord F n
  have upper := lower.pre ((Rewire.swap (word n) (word n)).par (.id .bit))
  have h := compare.comp (lower.pair upper)
  convert h.mono (n := 200 * (n + 1)) (by simp only [wd, wd_word]; omega) using 1
  funext ⟨x, y⟩
  by_cases hxy : x < y
  · simp [hxy, min_eq_left hxy.le, max_eq_right hxy.le]
  · simp [hxy, min_eq_right (le_of_not_gt hxy), max_eq_left (le_of_not_gt hxy)]

end OAI.LinearAlgebra.MatrixExponent

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.Diagram.Permute -/
/-!
# Reindexing individual wire positions

An arbitrary bijection of the exterior positions is a structural rewiring.
We pull out the requested bits one at a time, keeping track of the positions
of all remaining bits.
-/

namespace OAI.LinearAlgebra.MatrixExponent

abbrev slots : Wire → Type
  | .bit => Unit
  | .unit => Empty
  | .pair a b => slots a ⊕ slots b

instance slotsFintype : (a : Wire) → Fintype (slots a)
  | .bit => inferInstanceAs (Fintype Unit)
  | .unit => inferInstanceAs (Fintype Empty)
  | .pair a b =>
    letI := slotsFintype a
    letI := slotsFintype b
    inferInstanceAs (Fintype (slots a ⊕ slots b))

instance slotsDecidableEq : (a : Wire) → DecidableEq (slots a)
  | .bit => inferInstanceAs (DecidableEq Unit)
  | .unit => inferInstanceAs (DecidableEq Empty)
  | .pair a b =>
    letI := slotsDecidableEq a
    letI := slotsDecidableEq b
    inferInstanceAs (DecidableEq (slots a ⊕ slots b))

@[simp] theorem card_slots (a : Wire) : Fintype.card (slots a) = wd a := by
  induction a with
  | bit => rfl
  | unit => rfl
  | pair a b ha hb => simpa [slots, wd] using congrArg₂ (· + ·) ha hb

def bits : (a : Wire) → Val a ≃ (slots a → Bool)
  | .bit => ⟨fun x _ => x, fun f => f (), fun _ => rfl, fun _ => rfl⟩
  | .unit => ⟨fun _ => Empty.elim, fun _ => (), fun _ => rfl, fun _ => funext fun i => i.elim⟩
  | .pair a b => ((bits a).prodCongr (bits b)).trans
      (Equiv.sumPiEquivProdPi (fun _ : slots a ⊕ slots b => Bool)).symm

variable {a b : Wire}

def reindex (e : slots b ≃ slots a) (x : Val a) : Val b :=
  (bits b).symm (fun i => bits a x (e i))

@[simp] theorem bits_reindex (e : slots b ≃ slots a) (x : Val a) (i : slots b) :
    bits b (reindex e x) i = bits a x (e i) :=
  congrFun ((bits b).apply_symm_apply _) i

private theorem pluck (a : Wire) (i : slots a) :
    ∃ (b : Wire) (e : Unit ⊕ slots b ≃ slots a) (f : Val a → Val (.pair .bit b)),
      Rewire a (.pair .bit b) f ∧ e (.inl ()) = i ∧
        ∀ x j, bits (.pair .bit b) (f x) j = bits a x (e j) := by
  induction a with
  | bit =>
    refine ⟨.unit, Equiv.sumEmpty Unit Empty, _, .unit' _, rfl, ?_⟩
    intro x j
    cases j with
    | inl => rfl
    | inr k => exact k.elim
  | unit => exact i.elim
  | pair a b ha hb =>
    cases i with
    | inl i =>
      obtain ⟨c, e, f, hf, hi, he⟩ := ha i
      refine ⟨.pair c b, (Equiv.sumAssoc _ _ _).symm.trans (e.sumCongr (.refl _)),
        _, (hf.par (.id b)).comp (.assoc _ _ _), congrArg Sum.inl hi, ?_⟩
      rintro x (j | j | j)
      · exact he x.1 (.inl j)
      · exact he x.1 (.inr j)
      · rfl
    | inr i =>
      obtain ⟨c, e, f, hf, hi, he⟩ := hb i
      refine ⟨.pair c a, ((Equiv.sumAssoc _ _ _).symm.trans (e.sumCongr (.refl _))).trans
          (Equiv.sumComm _ _), _, (Rewire.swap a b).comp ((hf.par (.id a)).comp (.assoc _ _ _)),
        congrArg Sum.inr hi, ?_⟩
      rintro x (j | j | j)
      · exact he x.2 (.inl j)
      · exact he x.2 (.inr j)
      · rfl

private theorem matchRest {α β γ : Type} (e : Unit ⊕ α ≃ γ) (d : Unit ⊕ β ≃ γ)
    (h : d (.inl ()) = e (.inl ())) :
    ∃ q : α ≃ β, ∀ i, d (.inr (q i)) = e (.inr i) := by
  have ex (i : α) : ∃ j : β, d (.inr j) = e (.inr i) := by
    obtain ⟨_ | j, hj⟩ := d.surjective (e (.inr i))
    · cases e.injective (h.symm.trans hj)
    · exact ⟨j, hj⟩
  choose q hq using ex
  have bij : Function.Bijective q := by
    constructor
    · intro i j hij
      apply Sum.inr.inj
      apply e.injective
      rw [← hq, ← hq, hij]
    · intro j
      obtain ⟨_ | i, hi⟩ := e.surjective (d (.inr j))
      · cases d.injective (h.trans hi)
      · exact ⟨i, Sum.inr.inj (d.injective ((hq i).trans hi))⟩
  exact ⟨Equiv.ofBijective q bij, hq⟩

/-- Extract the requested bundle, retaining the remaining positions indexed by `α`. -/
private theorem extract (b : Wire) {a : Wire} {α : Type} (e : slots b ⊕ α ≃ slots a) :
    ∃ (c : Wire) (q : α ≃ slots c) (f : Val a → Val (.pair b c)),
      Rewire a (.pair b c) f ∧
      (∀ x i, bits b (f x).1 i = bits a x (e (.inl i))) ∧
      (∀ x i, bits c (f x).2 (q i) = bits a x (e (.inr i))) := by
  induction b generalizing a α with
  | unit =>
    exact ⟨a, (Equiv.emptySum Empty α).symm.trans e, _, (Rewire.unit' a).comp (.swap _ _),
      fun _ i => i.elim, fun _ _ => rfl⟩
  | bit =>
    obtain ⟨c, d, f, hf, hi, hd⟩ := pluck a (e (.inl ()))
    obtain ⟨q, hq⟩ := matchRest e d hi
    exact ⟨c, q, f, hf, fun x i => (hd x (.inl i)).trans (congrArg (bits a x) hi),
      fun x i => (hd x (.inr (q i))).trans (congrArg (bits a x) (hq i))⟩
  | pair b c hb hc =>
    obtain ⟨d, p, f, hf, hf₁, hf₂⟩ := hb ((Equiv.sumAssoc _ _ _).symm.trans e)
    obtain ⟨g, q, k, hk, hk₁, hk₂⟩ := hc p
    refine ⟨g, q, _, (hf.comp ((Rewire.id b).par hk)).comp (.assoc' _ _ _), ?_, ?_⟩
    · rintro x (i | i)
      · exact hf₁ x i
      · exact (hk₁ (f x).2 i).trans (hf₂ x (.inl i))
    · exact fun x i => (hk₂ (f x).2 i).trans (hf₂ x (.inr i))

private theorem empty_rewire (a : Wire) (h : slots a → Empty) :
    Rewire a .unit (fun _ => ()) := by
  induction a with
  | bit => exact (h ()).elim
  | unit => exact .id _
  | pair a b ha hb => exact ((ha (h ∘ Sum.inl)).par (hb (h ∘ Sum.inr))).comp (.unit _)

theorem rewire_reindex (e : slots b ≃ slots a) : Rewire a b (reindex e) := by
  obtain ⟨c, q, f, hf, hi, _⟩ := extract b ((Equiv.sumEmpty _ Empty).trans e)
  have he : reindex e = fun x => (f x).1 := by
    funext x
    apply (bits b).injective
    funext i
    rw [bits_reindex]
    exact (hi x i).symm
  rw [he]
  exact (hf.comp ((Rewire.id b).par (empty_rewire c q.symm))).comp (.unit b)

theorem Rewire.exists_of_width (h : wd a = wd b) :
    ∃ f, Rewire a b f ∧ Function.Injective f := by
  let e : slots b ≃ slots a := Fintype.equivOfCardEq (by simp [h])
  refine ⟨reindex e, rewire_reindex e, ?_⟩
  intro x y hxy
  apply (bits a).injective
  funext i
  simpa using congrArg (fun z => bits b z (e.symm i)) hxy

theorem Rewire.reindex_exists {f : Val a → Val b} (h : Rewire a b f) :
    ∃ e : slots b ≃ slots a, f = reindex e := by
  suffices ∃ e : slots b ≃ slots a, ∀ x i, bits b (f x) i = bits a x (e i) by
    obtain ⟨e, he⟩ := this
    refine ⟨e, funext fun x => (bits b).injective (funext fun i => ?_)⟩
    rw [bits_reindex, he]
  induction h with
  | id a => exact ⟨.refl _, fun _ _ => rfl⟩
  | swap a b => exact ⟨Equiv.sumComm _ _, by rintro x (i | i) <;> rfl⟩
  | assoc a b c => exact ⟨(Equiv.sumAssoc _ _ _).symm, by rintro x (i | i | i) <;> rfl⟩
  | assoc' a b c => exact ⟨Equiv.sumAssoc _ _ _, by rintro x ((i | i) | i) <;> rfl⟩
  | unit a => exact ⟨(Equiv.sumEmpty _ Empty).symm, fun _ _ => rfl⟩
  | unit' a =>
    refine ⟨Equiv.sumEmpty _ Empty, ?_⟩
    rintro x (i | i)
    · rfl
    · exact i.elim
  | comp _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨d.trans e, fun x i => (hd _ i).trans (he x (d i))⟩
  | par _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    refine ⟨e.sumCongr d, ?_⟩
    rintro x (i | i)
    · exact he x.1 i
    · exact hd x.2 i

end OAI.LinearAlgebra.MatrixExponent

/-! unit 5: OAI.LinearAlgebra.MatrixExponent.Diagram.Wide -/
section
/-!
# Tensor powers on independent bit bundles

Products, concatenation and regrouping are witnessed by structural
permutations of the exterior positions. No gates identify or discard bits.
-/

namespace OAI.LinearAlgebra.MatrixExponent

abbrev copies (a : Wire) : ℕ → Wire
  | 0 => .unit
  | d + 1 => .pair a (copies a d)

@[simp] theorem wd_copies (a : Wire) (d : ℕ) : wd (copies a d) = d * wd a := by
  induction d with
  | zero => simp [wd]
  | succ d ih => simp [wd, ih, Nat.succ_mul, Nat.add_comm]

def unitCopies : (d : ℕ) → Val (copies .unit d)
  | 0 => ()
  | d + 1 => ((), unitCopies d)

theorem Rewire.unitCopies (d : ℕ) : Rewire .unit (copies .unit d) (fun _ => MatrixExponent.unitCopies d) := by
  induction d with
  | zero => exact .id .unit
  | succ d ih => exact (Rewire.unit' .unit).comp ((Rewire.id .unit).par ih)

theorem Rewire.copiesUnit (d : ℕ) : Rewire (copies .unit d) .unit (fun _ => ()) := by
  obtain ⟨_, h, _⟩ := (unitCopies d).inverse
  exact h

theorem eq_unitCopies (d : ℕ) (x : Val (copies .unit d)) : x = unitCopies d := by
  induction d with
  | zero => rfl
  | succ d ih => exact Prod.ext rfl (ih x.2)

variable {F : Type} [Field F] {a b c d : Wire}

/-- Transport a network along permutations in the forward direction. -/
theorem Net.rewire {k : Val a → Val b → F} {l : Val c → Val d → F}
    {f : Val a → Val c} {g : Val b → Val d} {m : ℕ}
    (h : Net F a b k m) (hf : Rewire a c f) (hg : Rewire b d g)
    (he : ∀ x y, l (f x) (g y) = k x y) : Net F c d l m := by
  obtain ⟨f', hf', ef⟩ := hf.inverse
  obtain ⟨g', hg', eg⟩ := hg.inverse
  have hl : l = fun x y => k (f' x) (g' y) := by
    funext x y
    rw [← he, (ef _ x).mpr rfl, (eg _ y).mpr rfl]
  rw [hl]
  exact (h.pre hf').post hg'

def power (k : Val a → Val b → F) : (d : ℕ) → Val (copies a d) → Val (copies b d) → F
  | 0, _, _ => 1
  | d + 1, x, y => k x.1 y.1 * power k d x.2 y.2

theorem Net.power {k : Val a → Val b → F} {m : ℕ} (h : Net F a b k m) (d : ℕ) :
    Net F (copies a d) (copies b d) (MatrixExponent.power k d) (d * m) := by
  induction d with
  | zero => rw [Nat.zero_mul]; exact .empty
  | succ d ih => rw [Nat.succ_mul, Nat.add_comm (d * m) m]; exact h.par ih

def zipCopies (a b : Wire) :
    (t : ℕ) → Val (.pair (copies a t) (copies b t)) → Val (copies (.pair a b) t)
  | 0, _ => ()
  | t + 1, x => ((x.1.1, x.2.1), zipCopies a b t (x.1.2, x.2.2))

theorem Rewire.zipCopies (a b : Wire) (t : ℕ) :
    Rewire (.pair (copies a t) (copies b t)) (copies (.pair a b) t) (MatrixExponent.zipCopies a b t) := by
  induction t with
  | zero => exact .unit .unit
  | succ t ih =>
    exact (Rewire.middle a _ b _).comp ((Rewire.id (.pair a b)).par ih)

theorem power_zip (k : Val a → Val b → F) (l : Val c → Val d → F) (t : ℕ)
    (x : Val (.pair (copies a t) (copies c t))) (y : Val (.pair (copies b t) (copies d t))) :
    power (fun (s : Val (.pair a c)) (u : Val (.pair b d)) => k s.1 u.1 * l s.2 u.2) t
      (zipCopies a c t x) (zipCopies b d t y) = power k t x.1 y.1 * power l t x.2 y.2 := by
  induction t with
  | zero => simp [power]
  | succ t ih =>
    simp only [power, zipCopies, ih]
    exact mul_mul_mul_comm _ _ _ _

/-- The first block has length m. Writing the sum as n+m exposes Lean's
recursion on the first block without casts. -/
def appendCopies (a : Wire) :
    (m n : ℕ) → Val (.pair (copies a m) (copies a n)) → Val (copies a (n + m))
  | 0, _, x => x.2
  | m + 1, n, x => (x.1.1, appendCopies a m n (x.1.2, x.2))

theorem Rewire.appendCopies (a : Wire) (m n : ℕ) :
    Rewire (.pair (copies a m) (copies a n)) (copies a (n + m)) (MatrixExponent.appendCopies a m n) := by
  induction m with
  | zero => exact (Rewire.swap .unit _).comp (.unit _)
  | succ m ih => exact (Rewire.assoc a _ _).comp ((Rewire.id a).par ih)

theorem power_append (k : Val a → Val b → F) (m n : ℕ)
    (x : Val (.pair (copies a m) (copies a n))) (y : Val (.pair (copies b m) (copies b n))) :
    power k (n + m) (appendCopies a m n x) (appendCopies b m n y) =
      power k m x.1 y.1 * power k n x.2 y.2 := by
  induction m with
  | zero => simp [appendCopies, power]
  | succ m ih =>
    change k x.1.1 y.1.1 * power k (n + m) (appendCopies a m n _) (appendCopies b m n _) = _
    rw [ih]
    exact (mul_assoc _ _ _).symm

def joinCopies (a : Wire) (d : ℕ) :
    (t : ℕ) → Val (copies (copies a d) t) → Val (copies a (d * t))
  | 0, _ => ()
  | t + 1, x => appendCopies a d (d * t) (x.1, joinCopies a d t x.2)

theorem Rewire.joinCopies (a : Wire) (d t : ℕ) :
    Rewire (copies (copies a d) t) (copies a (d * t)) (MatrixExponent.joinCopies a d t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact ((Rewire.id _).par ih).comp (appendCopies a d (d * t))

theorem power_join (k : Val a → Val b → F) (d t : ℕ)
    (x : Val (copies (copies a d) t)) (y : Val (copies (copies b d) t)) :
    power k (d * t) (joinCopies a d t x) (joinCopies b d t y) = power (power k d) t x y := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change power k (d * t + d) (appendCopies a d (d * t) _) (appendCopies b d (d * t) _) = _
    rw [power_append, ih]
    rfl

def mapCopies (f : Val a → Val b) : (t : ℕ) → Val (copies a t) → Val (copies b t)
  | 0, _ => ()
  | t + 1, x => (f x.1, mapCopies f t x.2)

theorem Rewire.mapCopies {f : Val a → Val b} (h : Rewire a b f) (t : ℕ) :
    Rewire (copies a t) (copies b t) (MatrixExponent.mapCopies f t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact h.par ih

theorem power_map {f : Val a → Val c} {g : Val b → Val d}
    {k : Val a → Val b → F} {l : Val c → Val d → F}
    (he : ∀ x y, l (f x) (g y) = k x y) (t : ℕ) (x : Val (copies a t)) (y : Val (copies b t)) :
    power l t (mapCopies f t x) (mapCopies g t y) = power k t x y := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [power, mapCopies, he, ih]

def listCopies (w : ℕ) :
    (t : ℕ) → Val (lists w t) → Val (copies (tree w (word (2 * w))) t)
  | 0, _ => ()
  | t + 1, x => (x.1, listCopies w t x.2)

theorem Rewire.listCopies (w t : ℕ) :
    Rewire (lists w t) (copies (tree w (word (2 * w))) t) (MatrixExponent.listCopies w t) := by
  induction t with
  | zero => exact .id .unit
  | succ t ih => exact (Rewire.id _).par ih

theorem power_distinct (F : Type) [Field F] (w t : ℕ) (x : Val (lists w t))
    (y : Val (copies .unit t)) :
    power (fun (z : Val (tree w (word (2 * w)))) (_ : Val .unit) =>
      if (flatten w z).Nodup then (1 : F) else 0) t (listCopies w t x) y =
        distinctPower F w t x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [power, listCopies, distinctPower, ih]
    rfl

/-- Taking d copies of a batch of t lists keeps all t*d lists independent. -/
theorem Net.power_lists {w t d v : ℕ}
    (h : Net F (copies (lists w t) d) (copies .unit d)
      (MatrixExponent.power (fun x (_ : Val .unit) => distinctPower F w t x) d) v) :
    Net F (lists w (t * d)) .unit (fun x _ => distinctPower F w (t * d) x) v := by
  let a := tree w (word (2 * w))
  let k (z : Val a) (_ : Val .unit) : F := if (flatten w z).Nodup then 1 else 0
  have h₁ : Net F (copies (copies a t) d) (copies (copies .unit t) d)
      (MatrixExponent.power (MatrixExponent.power k t) d) v :=
    h.rewire ((Rewire.listCopies w t).mapCopies d) ((Rewire.unitCopies t).mapCopies d)
      (power_map (fun x _ => power_distinct F w t x (unitCopies t)) d)
  have h₂ := h₁.rewire (Rewire.joinCopies a t d) (Rewire.joinCopies .unit t d) (power_join k t d)
  have h₃ := (h₂.pre (Rewire.listCopies w (t * d))).post (Rewire.unitCopies (t * d))
  have e : (fun x (_ : Val .unit) =>
      MatrixExponent.power k (t * d) (listCopies w (t * d) x) (unitCopies (t * d))) =
      (fun x _ => distinctPower F w (t * d) x) := by
    funext x y
    exact power_distinct F w (t * d) x (unitCopies (t * d))
  rw [← e]
  exact h₃


private def castCopies (a : Wire) {m n : ℕ} (h : m = n) (x : Val (copies a m)) :
    Val (copies a n) := h ▸ x

private theorem rewire_castCopies (a : Wire) {m n : ℕ} (h : m = n) :
    Rewire (copies a m) (copies a n) (castCopies a h) := by
  subst n
  exact .id _

private theorem power_cast (k : Val a → Val .unit → F) {m n : ℕ} (h : m = n) x y :
    power k n (castCopies a h x) y = power k m x (unitCopies m) := by
  subst n
  rw [eq_unitCopies _ y]
  rfl

private theorem two_pow_add (u : ℕ) : 2 ^ u + 2 ^ u = 2 ^ (u + 1) := by rw [pow_succ, mul_two]

def treeCopies (a : Wire) : (u : ℕ) → Val (tree u a) → Val (copies a (2 ^ u))
  | 0, x => (x, ())
  | u + 1, x => castCopies a (two_pow_add u)
      (appendCopies a (2 ^ u) (2 ^ u) (treeCopies a u x.1, treeCopies a u x.2))

theorem Rewire.treeCopies (a : Wire) (u : ℕ) :
    Rewire (tree u a) (copies a (2 ^ u)) (MatrixExponent.treeCopies a u) := by
  induction u with
  | zero => exact .unit' a
  | succ u ih =>
    exact ((ih.par ih).comp (appendCopies a _ _)).comp (rewire_castCopies a (two_pow_add u))

theorem power_tree (k : Val a → Val .unit → F) (u : ℕ)
    (x : Val (tree u a)) (y : Val (copies .unit (2 ^ u))) :
    power k (2 ^ u) (treeCopies a u x) y = ((flatten u x).map (fun z => k z ())).prod := by
  induction u with
  | zero =>
    change k x () * 1 = _
    simp [flatten]
  | succ u ih =>
    let z := unitCopies (2 ^ u)
    rw [treeCopies, power_cast, ← eq_unitCopies _ (appendCopies .unit (2 ^ u) (2 ^ u) (z, z)),
      power_append, ih, ih, flatten, List.map_append, List.prod_append]

end OAI.LinearAlgebra.MatrixExponent
end

section
/-!
# Networks of arbitrary arity

The cost of a station is one plus its arity. A predicate on tables
tracks allowed labels. Joins and reordering expose no new positions.
-/

namespace OAI.LinearAlgebra.MatrixExponent

section
variable {F K : Type} [Field F] [Field K] {a b : Wire}
variable {k : Val a → Val b → F} {m : ℕ}

theorem Net.map (h : Net F a b k m) (f : F →+* K) :
    Net K a b (fun x y => f (k x y)) m := by
  induction h with
  | empty => simpa only [map_one] using (Net.empty (F := K))
  | table _ _ _ ht => exact .table _ _ _ ht
  | par _ _ ih ig => simpa only [map_mul] using ih.par ig
  | comp _ _ ih ig => simpa only [map_sum, map_mul] using ih.comp ig
  | trace _ ih => simpa only [map_sum] using ih.trace
  | pre _ hr ih => exact ih.pre hr
  | post _ hr ih => exact ih.post hr

theorem Rewire.width {f : Val a → Val b} (h : Rewire a b f) : wd a = wd b := by
  induction h <;> simp_all only [wd] <;> omega

end

abbrev Table (K : Type) := Σ a b : Wire, Val a → Val b → K

inductive Wide (K : Type) [Field K] (u : ℕ) (labels : Set (Table K)) :
    (a b : Wire) → (Val a → Val b → K) → ℕ → Prop
  | empty : Wide K u labels .unit .unit (fun _ _ => 1) 0
  | table (a b) (k : Val a → Val b → K) (arity : wd a + wd b ≤ u)
      (label : wd a + wd b ≤ 3 ∨ ⟨a, b, k⟩ ∈ labels) :
      Wide K u labels a b k (1 + (wd a + wd b))
  | par {a b c d k l m n} : Wide K u labels a b k m → Wide K u labels c d l n →
      Wide K u labels (.pair a c) (.pair b d) (fun x y => k x.1 y.1 * l x.2 y.2) (m + n)
  | comp {a b c k l m n} : Wide K u labels a b k m → Wide K u labels b c l n →
      Wide K u labels a c (fun x z => ∑ y : Val b, k x y * l y z) (m + n)
  | trace {a b c k m} : Wide K u labels (.pair a c) (.pair b c) k m →
      Wide K u labels a b (fun x y => ∑ z : Val c, k (x, z) (y, z)) m
  | pre {a b c f k m} : Wide K u labels b c k m → Rewire a b f →
      Wide K u labels a c (fun x y => k (f x) y) m
  | post {a b c f k m} : Wide K u labels a b k m → Rewire c b f →
      Wide K u labels a c (fun x y => k x (f y)) m

variable {F : Type} [Field F] {a b : Wire} {k : Val a → Val b → F} {m : ℕ}

theorem Wide.width {u : ℕ} {L : Set (Table F)} (h : Wide F u L a b k m) :
    wd a + wd b ≤ m := by
  induction h with
  | empty => simp [wd]
  | table => omega
  | par _ _ ih ig => simp only [wd]; omega
  | comp _ _ ih ig => omega
  | trace _ ih => simp only [wd] at ih; omega
  | pre _ hf ih => rwa [hf.width]
  | post _ hf ih => rwa [hf.width]

theorem Net.wide (h : Net F a b k m) : ∃ s ≤ 4 * m, Wide F 3 ∅ a b k s := by
  induction h with
  | empty => exact ⟨_, le_rfl, .empty⟩
  | table _ _ _ ht => exact ⟨_, by omega, .table _ _ _ ht (.inl ht)⟩
  | par _ _ ih ig =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, g⟩ := ig
    exact ⟨_, by omega, h.par g⟩
  | comp _ _ ih ig =>
    obtain ⟨s, hs, h⟩ := ih
    obtain ⟨t, ht, g⟩ := ig
    exact ⟨_, by omega, h.comp g⟩
  | trace _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.trace⟩
  | pre _ hr ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.pre hr⟩
  | post _ hr ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, h.post hr⟩

end OAI.LinearAlgebra.MatrixExponent
end


