-- Prove2me | Definitions.hex_53.hex_67.Def_DSubmissionAdaptiveNativeAdaptiveLabelFrames
-- name    : DSubmissionAdaptiveNativeAdaptiveLabelFrames
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:57:52.099227+00:00
-- url     : https://prove2.me/theorems/53675b43-b85c-5a9c-8bc4-06d3cd607ded
-- title:
--   D module Submission.AdaptiveNative.AdaptiveLabelFrames
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Constructive label geometry for the adaptive rectangle compiler

The alphabet symbols are zero, the all-ones symbol, and one singleton per
block coordinate, in that order in the `Option` representation. The two
outer `none` coordinates of the ambient vector give its common plane.
The frame maps factor into two binary shears, so their coordinate maps
also have closed formulas. -/

namespace AdaptiveDFT.AdaptiveLabelFrames

abbrev Bit := ZMod 2
abbrev Letter (a : ℕ) := Option (Option (Fin a))
abbrev Tail (L a : ℕ) := Option (Fin L × Fin a)
abbrev Vector (α : Type*) := Option α → Bit

variable {L a : ℕ}

/-- In ordinary alphabet order, `none` is zero, `some (some j)` is
letter `j+1` and `some none` is the final letter. -/
def letterBit : Letter a → Fin a → Bit
  | none, _ => 0
  | some none, _ => 1
  | some (some j), u => if u = j then 1 else 0

def nonzeroBit : Letter a → Bit
  | none => 0
  | some _ => 1

def blockImage (x : Fin a → Bit) (u : Fin a) : Bit := x u + ∑ v, x v

theorem blockImage_involutive (ha : Even a) (x : Fin a → Bit) (u : Fin a) :
    blockImage (blockImage x) u = x u := by
  have hc : (a : Bit) = 0 := ZMod.natCast_eq_zero_iff_even.mpr ha
  simp [blockImage, Finset.sum_add_distrib, hc, add_assoc, CharTwo.add_self_eq_zero]

/-- The dot product with the image under `I+J` is the required local
letter pairing. This includes the empty block of the binary alphabet. -/
theorem letter_pair (ha : Even a) (j k : Letter a) :
    (∑ u, blockImage (letterBit j) u * letterBit k u) =
      (if j = k then 0 else 1) + nonzeroBit j + nonzeroBit k := by
  have hc : (a : Bit) = 0 := ZMod.natCast_eq_zero_iff_even.mpr ha
  rcases j with _ | (_ | j) <;> rcases k with _ | (_ | k) <;>
    simp [blockImage, letterBit, nonzeroBit, hc, Finset.sum_add_distrib,
      mul_ite, CharTwo.add_self_eq_zero]
  all_goals split_ifs <;> simp_all [CharTwo.add_self_eq_zero]

/-- The common coordinates come first, followed by the individual blocks. -/
def label (v : Fin L → Letter a) : Vector (Tail L a)
  | none => 1
  | some none => ∑ i, nonzeroBit (v i)
  | some (some (i,u)) => letterBit (v i) u

/-- Matrix action of `[[1,1],[1,0]]` and each `I+J` block. -/
def gram (x : Vector (Tail L a)) : Vector (Tail L a)
  | none => x none + x (some none)
  | some none => x none
  | some (some (i,u)) => blockImage (fun v => x (some (some (i,v)))) u

/-- Matrix action of the inverse blocks `[[0,1],[1,1]]` and `I+J`. -/
def ungram (x : Vector (Tail L a)) : Vector (Tail L a)
  | none => x (some none)
  | some none => x none + x (some none)
  | some (some (i,u)) => blockImage (fun v => x (some (some (i,v)))) u

theorem ungram_gram (ha : Even a) (x : Vector (Tail L a)) : ungram (gram x) = x := by
  funext i
  rcases i with _ | (_ | ⟨i,u⟩)
  · rfl
  · change (x none + x (some none)) + x none = _
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · exact blockImage_involutive ha (fun v => x (some (some (i,v)))) u

theorem gram_ungram (ha : Even a) (x : Vector (Tail L a)) : gram (ungram x) = x := by
  funext i
  rcases i with _ | (_ | ⟨i,u⟩)
  · simp [ungram, gram, add_comm, add_left_comm, CharTwo.add_self_eq_zero]
  · rfl
  · exact blockImage_involutive ha (fun v => x (some (some (i,v)))) u

variable {α : Type*} [Fintype α]

def dot (x y : Vector α) : Bit := ∑ i, x i * y i

/-- Exact parity of the Hamming distance in the output of the Gram action. -/
theorem label_gram (ha : Even a) (v w : Fin L → Letter a) :
    dot (gram (label v)) (label w) = 1 + ∑ i, (if v i = w i then 0 else 1) := by
  simp only [dot, Fintype.sum_option, Fintype.sum_prod_type, label, gram, mul_one, one_mul,
    letter_pair ha, Finset.sum_add_distrib]
  have hcancel (x y z : Bit) : 1 + x + (y + (z + x + y)) = 1 + z := by
    calc
      _ = 1 + z + ((x + x) + (y + y)) := by ring
      _ = _ := by simp [CharTwo.add_self_eq_zero]
  exact hcancel _ _ _

theorem label_norm (ha : Even a) (v : Fin L → Letter a) :
    dot (gram (label v)) (label v) = 1 := by simp [label_gram ha]

theorem dimension : Fintype.card (Option (Tail L a)) = 2 + L*a := by
  simp [Tail, Fintype.card_option, Nat.add_comm, Nat.add_left_comm]

def headShear (c : α → Bit) (x : Vector α) : Vector α
  | none => x none + ∑ i, c i * x (some i)
  | some i => x (some i)

def tailShear (c : α → Bit) (x : Vector α) : Vector α
  | none => x none
  | some i => x (some i) + c i * x none

theorem head_cancel (c : α → Bit) (x : Vector α) : headShear c (headShear c x) = x := by
  funext i
  cases i <;> simp [headShear, add_assoc, CharTwo.add_self_eq_zero]

omit [Fintype α] in
theorem tail_cancel (c : α → Bit) (x : Vector α) : tailShear c (tailShear c x) = x := by
  funext i
  cases i <;> simp [tailShear, add_assoc, CharTwo.add_self_eq_zero]

theorem dot_comm (x y : Vector α) : dot x y = dot y x := by simp [dot, mul_comm]

theorem tail_adjoint (c : α → Bit) (x y : Vector α) :
    dot (tailShear c x) y = dot x (headShear c y) := by
  simp only [dot, Fintype.sum_option, headShear, tailShear, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  have hterm (i : α) : c i * x none * y (some i) = x none * (c i * y (some i)) := by ring
  simp only [hterm]
  ring

/-- Synthesize the primal vector and read its primal coordinates by reversing the two shears. -/
def primal (d c : Vector α) : Vector α ≃ Vector α where
  toFun := fun x => tailShear (d ∘ some) (headShear (c ∘ some) x)
  invFun := fun x => headShear (c ∘ some) (tailShear (d ∘ some) x)
  left_inv x := by simp only [tail_cancel, head_cancel]
  right_inv x := by simp only [head_cancel, tail_cancel]

/-- Synthesize the covector of a dual frame vector. Its inverse reads covector coordinates. -/
def dualCovector (d c : Vector α) : Vector α ≃ Vector α where
  toFun := fun y => headShear (d ∘ some) (tailShear (c ∘ some) y)
  invFun := fun y => tailShear (c ∘ some) (headShear (d ∘ some) y)
  left_inv x := by simp only [head_cancel, tail_cancel]
  right_inv x := by simp only [tail_cancel, head_cancel]

/-- The frame maps preserve the pairing of *every* pair of coefficient vectors. -/
theorem frame_pair (d c x y : Vector α) :
    dot (primal d c x) (dualCovector d c y) = dot x y := by
  change dot (tailShear _ (headShear _ x)) (headShear _ (tailShear _ y)) = _
  rw [tail_adjoint, head_cancel, dot_comm, tail_adjoint, head_cancel, dot_comm]

/-- Concrete dual frame, after converting its covectors back to label space. -/
def dual (ha : Even a) (d : Vector (Tail L a)) : Vector (Tail L a) ≃ Vector (Tail L a) :=
  (dualCovector d (gram d)).trans ⟨ungram, gram, gram_ungram ha, ungram_gram ha⟩

theorem label_frame_pair (ha : Even a) (v : Fin L → Letter a) (x y : Vector (Tail L a)) :
    dot (gram (dual ha (label v) y)) (primal (label v) (gram (label v)) x) = dot y x := by
  change dot (gram (ungram _)) _ = _
  rw [gram_ungram ha, dot_comm, frame_pair, dot_comm]

/-- A single coordinate of a coefficient vector. -/
def unit {ι : Type*} [DecidableEq ι] (i j : ι) : Bit := if j = i then 1 else 0

variable [DecidableEq α]

theorem primal_first (d c : Vector α) (hd : d none = 1) : primal d c (unit none) = d := by
  funext i
  cases i <;> simp [primal, headShear, tailShear, unit, hd]

theorem primal_column (d c : Vector α) (hd : d none = 1) (j : α) :
    primal d c (unit (some j)) = unit (some j) + c (some j) • d := by
  funext i
  cases i <;> simp [primal, headShear, tailShear, unit, hd, mul_comm]

theorem dualCovector_first (d c : Vector α) (hd : d none = 1) (hn : dot c d = 1) :
    dualCovector d c (unit none) = c := by
  simp only [dot, Fintype.sum_option, hd, mul_one] at hn
  funext i
  cases i with
  | none =>
    simp [dualCovector, headShear, tailShear, unit, mul_comm]
    rw [← hn, add_assoc]
    simp only [mul_comm (d (some _)), CharTwo.add_self_eq_zero, add_zero]
  | some i => simp [dualCovector, headShear, tailShear, unit]

theorem dualCovector_column (d c : Vector α) (j : α) :
    dualCovector d c (unit (some j)) = unit (some j) + d (some j) • unit none := by
  funext i
  cases i <;> simp [dualCovector, headShear, tailShear, unit, mul_ite]

/-- Both physical frames put the requested label in column zero. -/
theorem label_frames_first (ha : Even a) (v : Fin L → Letter a) :
    primal (label v) (gram (label v)) (unit none) = label v ∧
    dual ha (label v) (unit none) = label v := by
  refine ⟨primal_first _ _ rfl, ?_⟩
  change ungram (dualCovector _ _ _) = _
  rw [dualCovector_first _ _ rfl (label_norm ha v), ungram_gram ha]

/-- The two physical frames pair to the identity matrix entry by entry. -/
theorem frame_columns {a L : ℕ} (ha : Even a) (v : Fin L → Letter a)
    (i j : Option (Tail L a)) :
    dot (gram (dual ha (label v) (unit i))) (primal (label v) (gram (label v)) (unit j)) =
      if i = j then 1 else 0 := by
  rw [label_frame_pair]
  simp [dot, unit]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- One summand of the label encoding. -/
def contribution (i : Fin L) (z : Letter a) : Vector (Tail L a)
  | none => 0
  | some none => nonzeroBit z
  | some (some (j,u)) => if i = j then letterBit z u else 0

theorem label_sum (v : Fin L → Letter a) :
    label v = unit none + ∑ i, contribution i (v i) := by
  funext j
  rcases j with _ | (_ | ⟨k,u⟩) <;>
    simp [unit, label, contribution, Finset.sum_apply]

theorem label_update_sub (v : Fin L → Letter a) (i : Fin L) (z : Letter a) :
    label (Function.update v i z) - label v = contribution i z - contribution i (v i) := by
  rw [label_sum, label_sum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_single i (fun j hj => by rw [Function.update_of_ne hj, sub_self]),
    Function.update_self]

/-- The base direction and one-letter differences synthesize every Cartesian label. -/
theorem rectangle_expansion (base v : Fin L → Letter a) :
    label v = label base + ∑ i, (label (Function.update base i (v i)) - label base) := by
  simp only [label_update_sub]
  rw [Finset.sum_sub_distrib, label_sum, label_sum base]
  abel

/-- On a Cartesian destination set, a subspace containing the base and the allowed
one-coordinate differences contains its entire label span. -/
theorem rectangle_span (allowed : Fin L → Set (Letter a)) (base : Fin L → Letter a)
    (P : Submodule Bit (Vector (Tail L a))) (hbase : label base ∈ P)
    (hchange : ∀ i z, z ∈ allowed i → z ≠ base i →
      label (Function.update base i z) - label base ∈ P) (v : Fin L → Letter a)
    (hv : ∀ i, v i ∈ allowed i) : label v ∈ P := by
  rw [rectangle_expansion base v]
  apply P.add_mem hbase <| P.sum_mem _
  intro i _
  by_cases h : v i = base i
  · simp [h]
  · exact hchange i _ (hv i) h

theorem contribution_none (i : Fin L) : contribution i (none : Letter a) = 0 := by
  funext j
  rcases j with _ | (_ | ⟨k,u⟩) <;> simp [contribution, letterBit, nonzeroBit]

theorem common_unit (ha : Even a) (i : Fin L) :
    unit (some (none : Tail L a)) =
      (∑ j : Fin a, contribution i (some (some j))) + contribution i (some none) := by
  have hc : (a : Bit) = 0 := ZMod.natCast_eq_zero_iff_even.mpr ha
  funext j
  rcases j with _ | (_ | ⟨k,u⟩) <;>
    simp [unit, contribution, Finset.sum_apply, nonzeroBit, letterBit, hc]
  split_ifs <;> simp [CharTwo.add_self_eq_zero]

theorem block_unit (i : Fin L) (u : Fin a) :
    unit (some (some (i,u))) = contribution i (some (some u)) - unit (some none) := by
  funext j
  rcases j with _ | (_ | ⟨k,v⟩) <;>
    simp [unit, contribution, letterBit, nonzeroBit, Prod.ext_iff]
  split_ifs <;> simp_all

/-- All canonical vectors lie in the label span even when the alphabet has only two
letters. Together with `dimension` and the Gram inverse this gives the exact rank. -/
theorem labels_span (hL : 0 < L) (ha : Even a) :
    Submodule.span Bit (Set.range (label (L := L) (a := a))) = ⊤ := by
  let P := Submodule.span Bit (Set.range (label (L := L) (a := a)))
  have hv (v : Fin L → Letter a) : label v ∈ P := Submodule.subset_span ⟨v, rfl⟩
  let base : Fin L → Letter a := fun _ => none
  have hone (i : Fin L) (z : Letter a) : contribution i z ∈ P := by
    have h := P.sub_mem (hv (Function.update base i z)) (hv base)
    rw [label_update_sub, show base i = none from rfl, contribution_none, sub_zero] at h
    exact h
  have hcommon : unit (some (none : Tail L a)) ∈ P := by
    rw [common_unit ha ⟨0,hL⟩]
    exact P.add_mem (P.sum_mem fun j _ => hone _ _) (hone _ _)
  have hu (i : Option (Tail L a)) : unit i ∈ P := by
    rcases i with _ | (_ | ⟨k,u⟩)
    · simpa [label_sum, base, contribution_none] using hv base
    · exact hcommon
    · rw [block_unit]
      exact P.sub_mem (hone _ _) hcommon
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hx : (∑ i, x i • unit i) = x := by
    funext j
    simp [Finset.sum_apply, unit, mul_ite]
  rw [← hx]
  exact P.sum_mem fun i _ => P.smul_mem _ (hu i)

namespace RAM

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty

noncomputable section

abbrev Inputs := p (Ty.a w) (Ty.a w)
abbrev Col := p Inputs w
abbrev Cell := p Col w

def op {s : Ty} (f : NOp) (x y : Prog false s w) : Prog false s w :=
  .comp (.fork x y) (.atom (.int f))

def dimensionWord : Prog false Inputs w := .comp (.atom .fst) (.atom .len)
def row : Prog false Cell w := .atom .snd
def col : Prog false Cell w := .comp (.atom .fst) (.atom .snd)
def inputs : Prog false Cell Inputs := .comp (.atom .fst) (.atom .fst)
def get (table : Prog false Inputs (Ty.a w)) (idx : Prog false Cell w) : Prog false Cell w :=
  .comp (.fork (.comp inputs table) idx) (.atom .look)
def delta : Prog false Cell w :=
  .ifz (op .add (op .sub row col) (op .sub col row)) (.atom (.lit 1)) (.atom (.lit 0))
def plusMod (x y : Prog false Cell w) : Prog false Cell w :=
  op .mod (op .add x y) (.atom (.lit 2))

def frameCell : Prog false Cell (p w w) :=
  .ifz col
    (.fork (get (.atom .fst) row) (get (.atom .snd) row))
    (.fork (plusMod delta (op .mul (get (.atom .snd) col) (get (.atom .fst) row)))
      (plusMod delta (.ifz row (get (.atom .fst) col) (.atom (.lit 0)))))

def frameColumn : Prog false Col (Ty.a (p w w)) :=
  .tab (.comp (.atom .fst) dimensionWord) frameCell

/-- Uniform column-major setup for the two matrices actually applied to the
charged x and y digits. Input tapes hold the direction and its Gram covector. -/
def frames : Prog false Inputs (Ty.a (Ty.a (p w w))) := .tab dimensionWord frameColumn

def entry (d c : Tape ℕ) (j i : ℕ) : ℕ × ℕ :=
  let equal := if i = j then 1 else 0
  if j = 0 then (d.look i 0, c.look i 0) else
    ((equal + c.look j 0 * d.look i 0) % 2, (equal + (if i = 0 then d.look j 0 else 0)) % 2)

def bits (v : Tape ℕ) : Prop := ∀ i < v.len, v.look i 0 ≤ 1

set_option maxHeartbeats 1200000 in
theorem frameCell_ok (d c : Tape ℕ) (hsize : c.len = d.len) (hd : bits d) (hc : bits c)
    (j i : ℕ) (hj : j < d.len) (hi : i < d.len) :
    (run frameCell (((d,c),j),i)).OK (entry d c j i) 220 (2*d.len+4) := by
  have hr := hd i hi
  have hjd := hd j hj
  have hjc := hc j (hsize ▸ hj)
  have hp : c.look j 0 * d.look i 0 ≤ 1 := by simpa using Nat.mul_le_mul hjc hr
  have he (u v : ℕ) : (u - v = 0 ∧ v - u = 0) ↔ u = v := by omega
  by_cases hcol : j = 0 <;> by_cases hrow : i = 0 <;> by_cases hdiag : i = j <;> subst_vars <;> try contradiction
  all_goals
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp_all [run, frameCell, plusMod, delta, col, row, get, inputs, op, Code.run, Atom.run,
      NOp.run, Bill.one, Bill.word, Bill.pass, Bill.pay, Ty.blank, entry] <;> omega

/-- Quadratic setup work for both explicit frame matrices, including both nested
allocations, word arithmetic, and each addressed tape read. -/
theorem frames_ok (d c : Tape ℕ) (hsize : c.len = d.len) (hd : bits d) (hc : bits c) :
    (run frames (d,c)).OK (Tape.tab d.len fun j => Tape.tab d.len (entry d c j))
      (256 * (d.len + 1)^2) (2*d.len+4) := by
  let cap := 2*d.len+4
  have hs : (run dimensionWord (d,c)).OK d.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [run, dimensionWord, Code.run, Atom.run, Bill.pay, Bill.pass, Bill.one, Bill.word, cap]
    omega
  have hcol (j : ℕ) (hj : j < d.len) :
      (run frameColumn ((d,c),j)).OK (Tape.tab d.len (entry d c j)) (234*(d.len+1)) cap := by
    have hs' := ((Bill.one_ok (d,c) cap).pass (f := run dimensionWord) hs).pay
      (t := 1) (by omega : 0 ≤ cap)
    have ht := Bill.tab_ok (fun _ => 220) d.len cap ((0,0) : ℕ × ℕ) (by dsimp [cap]; omega)
      (frameCell_ok d c hsize hd hc j · hj)
    have hf := (hs'.pass ht).pay (t := 1) (by omega : 0 ≤ cap)
    exact hf.mono (by simp; omega) le_rfl
  have ht := Bill.tab_ok (fun _ => 234*(d.len+1)) d.len cap (Tape.empty (ℕ × ℕ))
    (by dsimp [cap]; omega) hcol
  have hf := (hs.pass ht).pay (t := 1) (by omega : 0 ≤ cap)
  exact hf.mono (by simp; nlinarith) le_rfl

/-- Flat coordinate order used by the compiler, with the two common coordinates
first and the block coordinates in row-major order. -/
def layout (L a : ℕ) : Fin (L*a+1+1) ≃ Option (Tail L a) :=
  (finSuccEquiv _).trans ((finSuccEquiv _).trans finProdFinEquiv.symm.optionCongr).optionCongr

def pack {n : ℕ} (e : Fin n ≃ Option α) (x : Vector α) : Tape ℕ :=
  ⟨n, fun i => (x (e i)).val⟩

omit [Fintype α] [DecidableEq α] in
theorem pack_read {n : ℕ} (e : Fin n ≃ Option α) (x : Vector α) (i : Fin n) :
    (pack e x).look i 0 = (x (e i)).val := by simp [pack, Tape.look, i.isLt]

omit [Fintype α] [DecidableEq α] in
theorem pack_bits {n : ℕ} (e : Fin n ≃ Option α) (x : Vector α) : bits (pack e x) := by
  intro i hi
  have h := (x (e ⟨i,hi⟩)).val_lt
  simpa [pack, Tape.look, show i < n from hi] using h

/-- Read either integer output as a binary field entry. -/
theorem entry_frame {n : ℕ} (e : Fin n ≃ Option α)
    (h0 : ∀ i : Fin n, e i = none ↔ (i : ℕ) = 0) (d c : Vector α)
    (hd : d none = 1) (hn : dot c d = 1) (j i : Fin n) :
    let v := entry (pack e d) (pack e c) j i
    ((v.1 : Bit), (v.2 : Bit)) =
      (primal d c (unit (e j)) (e i), dualCovector d c (unit (e j)) (e i)) := by
  dsimp only
  have hdiag : (i : ℕ) = (j : ℕ) ↔ e i = e j := Fin.ext_iff.symm.trans e.apply_eq_iff_eq.symm
  cases hj : e j with
  | none =>
    have hz := (h0 j).mp hj
    simp [entry, hz, pack_read, primal_first _ _ hd, dualCovector_first _ _ hd hn]
  | some u =>
    have hz : (j : ℕ) ≠ 0 := fun h => by simpa [hj] using (h0 j).mpr h
    cases hi : e i with
    | none =>
      have hi0 := (h0 i).mp hi
      have hne : (i : ℕ) ≠ (j : ℕ) := by omega
      simp [entry, hz, hne, if_pos hi0, pack_read, hi, hj, hd, primal_column _ _ hd,
        dualCovector_column, unit, ZMod.natCast_mod]
    | some v =>
      have hi0 : (i : ℕ) ≠ 0 := fun h => by simpa [hi] using (h0 i).mpr h
      rw [hi, hj] at hdiag
      by_cases he : (i : ℕ) = (j : ℕ)
      · have huv : v = u := Option.some.inj (hdiag.mp he)
        simp [entry, hz, if_pos he, hi0, pack_read, hi, hj, primal_column _ _ hd,
          dualCovector_column, unit, ZMod.natCast_mod, huv]
      · have huv : v ≠ u := fun h => he (hdiag.mpr (congrArg some h))
        simp [entry, hz, he, hi0, pack_read, hi, hj, primal_column _ _ hd,
          dualCovector_column, unit, ZMod.natCast_mod, huv]

/-- For a concrete growing label, the charged frame program materializes the
primal matrix and the Gram image of the dual matrix entry for entry. -/
theorem label_tables_ok (ha : Even a) (v : Fin L → Letter a) :
    let e := layout L a
    let d := label v
    let c := gram d
    let n := L*a+1+1
    let table : Tape (Tape (ℕ × ℕ)) := ⟨n, fun j => ⟨n, fun i =>
      ((primal d c (unit (e j)) (e i)).val, (gram (dual ha d (unit (e j))) (e i)).val)⟩⟩
    (run frames (pack e d, pack e c)).OK table (256*(n+1)^2) (2*n+4) := by
  dsimp only
  let e := layout L a
  let d := label v
  let c := gram d
  have h0 (i : Fin (L*a+1+1)) : e i = none ↔ (i : ℕ) = 0 := by
    have he : e 0 = none := by simp [e, layout]
    rw [← he, e.apply_eq_iff_eq, Fin.ext_iff]
    rfl
  have hf := frames_ok (pack e d) (pack e c) rfl (pack_bits e d) (pack_bits e c)
  convert hf using 1 <;> try rfl
  congr 1
  funext j
  congr 1
  funext i
  have h := entry_frame e h0 d c rfl (label_norm ha v) j i
  have hb (u : ℕ) (hu : u < 2) : ((u : Bit)).val = u := by simpa [ZMod.val_natCast] using Nat.mod_eq_of_lt hu
  have hv1 : (entry (pack e d) (pack e c) j i).1 < 2 ∧ (entry (pack e d) (pack e c) j i).2 < 2 := by
    by_cases hz : (j : ℕ) = 0
    · simpa [entry, hz, Nat.lt_succ_iff] using And.intro (pack_bits e d i i.isLt) (pack_bits e c i i.isLt)
    · simp only [entry, if_neg hz]
      exact ⟨Nat.mod_lt _ (by decide : 0 < 2), Nat.mod_lt _ (by decide : 0 < 2)⟩
  have hc := congrArg (fun p : Bit × Bit => (p.1.val,p.2.val)) h
  change (_, (gram (ungram _) _).val) = _
  rw [gram_ungram ha]
  simpa only [hb _ hv1.1, hb _ hv1.2, Prod.mk.eta] using hc.symm

end
end RAM

end AdaptiveDFT.AdaptiveLabelFrames

/-! ## Numeric label preparation and full frame compiler -/

namespace AdaptiveDFT.AdaptiveLabelFrames.Preparation

open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveDFT.AdaptiveLabelFrames.RAM (pack layout frames)
noncomputable section

/-- Numeric alphabet uses zero, the singleton letters, and the all-ones letter. -/
def letterWord {a : ℕ} : Letter a → ℕ
  | none => 0
  | some none => a + 1
  | some (some j) => j.val + 1

def letters {a L : ℕ} (v : Fin L → Letter a) : Tape ℕ := ⟨L, fun i => letterWord (v i)⟩

abbrev Input := p w (a w)
abbrev CountStage := p Input (p w w)
abbrev WithCount := p Input w
abbrev Lane := p WithCount w

def natop {s : Ty} (f : NOp) (x y : Prog false s w) : Prog false s w :=
  .comp (.fork x y) (.atom (.int f))
def lengthWord : Prog false Input w := .comp (.atom .snd) (.atom .len)
def countLetter : Prog false CountStage w :=
  .comp (.fork (.comp (.atom .fst) (.atom .snd)) (.comp (.atom .snd) (.atom .fst))) (.atom .look)
def prior : Prog false CountStage w := .comp (.atom .snd) (.atom .snd)
def updateCount : Prog false CountStage w :=
  .ifz countLetter prior (natop .add prior (.atom (.lit 1)))
def count : Prog false Input w := .loop lengthWord (.atom (.lit 0)) updateCount
def size : Prog false WithCount w := natop .add (.atom (.lit 2))
  (natop .mul (.comp (.atom .fst) lengthWord) (.comp (.atom .fst) (.atom .fst)))

def letterSpec (cov : Bool) (a z u : ℕ) : ℕ :=
  if z = 0 then 0 else if a < z then 1 else if u + 1 = z then (if cov then 0 else 1)
  else (if cov then 1 else 0)

abbrev LetterArgs := p w (p w w)
def z : Prog false LetterArgs w := .comp (.atom .snd) (.atom .fst)
def u1 : Prog false LetterArgs w := natop .add (.comp (.atom .snd) (.atom .snd)) (.atom (.lit 1))
def blockLane (cov : Bool) : Prog false LetterArgs w :=
  .ifz z (.atom (.lit 0)) (.ifz (natop .lt (.atom .fst) z)
    (.ifz (natop .add (natop .sub u1 z) (natop .sub z u1))
      (.atom (.lit (if cov then 0 else 1))) (.atom (.lit (if cov then 1 else 0)))) (.atom (.lit 1)))

def parameters : Prog false Lane Input := .comp (.atom .fst) (.atom .fst)
def block : Prog false Lane w := .comp parameters (.atom .fst)
def offset : Prog false Lane w := natop .sub (.atom .snd) (.atom (.lit 2))
def select : Prog false Lane LetterArgs :=
  .fork block (.fork (.comp (.fork (.comp parameters (.atom .snd)) (natop .div offset block)) (.atom .look))
    (natop .mod offset block))
def tag : Prog false Lane w := .comp (.atom .fst) (.atom .snd)
def lane (cov : Bool) : Prog false Lane w :=
  .ifz (.atom .snd)
    (if cov then natop .mod (natop .add tag (.atom (.lit 1))) (.atom (.lit 2)) else .atom (.lit 1))
    (.ifz (natop .sub (.atom .snd) (.atom (.lit 1)))
      (if cov then .atom (.lit 1) else natop .mod tag (.atom (.lit 2))) (.comp select (blockLane cov)))

/-- Produce the two bit tapes using one letter count and two coordinate tabulations. -/
def prepare : Prog false Input AdaptiveDFT.AdaptiveLabelFrames.RAM.Inputs :=
  .comp (.fork (.atom .id) count) (.fork (.tab size (lane false)) (.tab size (lane true)))

def prefixCount (v : Tape ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, if v.look i 0 = 0 then 0 else 1

theorem prefixCount_le (v : Tape ℕ) (k : ℕ) : prefixCount v k ≤ k := by
  unfold prefixCount
  calc
    _ ≤ ∑ _i ∈ range k, (1 : ℕ) := sum_le_sum fun i _ => by split <;> omega
    _ = _ := by simp

theorem count_ok (a : ℕ) (v : Tape ℕ) (cap : ℕ) (hcap : v.len + 3 ≤ cap) :
    (run count (a, v)).OK (prefixCount v v.len) (40 * (v.len + 1)) cap := by
  let body (i y : ℕ) := run updateCount ((a, v),(i, y))
  have hs (i : ℕ) (hi : i < v.len) :
      (body i (prefixCount v i)).OK (prefixCount v (i + 1)) 32 cap := by
    have hb := prefixCount_le v i
    unfold prefixCount at hb
    by_cases hz : v.look i 0 = 0 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [run, body, updateCount, countLetter, prior, natop, Code.run, Atom.run, NOp.run,
        Bill.one, Bill.pay, Bill.pass, Bill.word, Ty.blank, prefixCount, sum_range_succ, hz]
    omega
  have hl := Bill.native_steps_ok (v := prefixCount v) (f := body) (fun _ => 32) v.len cap (by omega) hs
  have hi : (run (.atom (.lit 0) : Prog false Input w) (a, v)).OK (prefixCount v 0) 1 cap := by
    simpa [prefixCount, run, Code.run, Atom.run] using (Bill.word_ok (by omega : 0 ≤ cap))
  have hn : (run lengthWord (a, v)).OK v.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, lengthWord, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay]
    omega
  let inner (k : ℕ) := (run (.atom (.lit 0) : Prog false Input w) (a, v)).pass (fun r => Bill.steps r body k)
  have hh := (hn.pass (f := inner) (hi.pass (f := fun r => Bill.steps r body v.len) hl)).pay (t := 1) (by omega : 0 ≤ cap)
  exact hh.mono (by simp; omega) le_rfl

theorem blockLane_ok (cov : Bool) (a z0 u : ℕ) :
    (run (blockLane cov) (a, z0, u)).OK (letterSpec cov a z0 u) 95 (a + z0 + u + 4) := by
  have eqv (x y : ℕ) : (x - y = 0 ∧ y - x = 0) ↔ x = y := by omega
  cases cov <;> by_cases hz : z0 = 0 <;> by_cases hlast : a < z0 <;> by_cases he : u + 1 = z0 <;>
    subst_vars <;> try omega
  all_goals refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp_all [run, blockLane, natop, u1, z, Code.run, Atom.run, NOp.run, Bill.pay, Bill.pass,
      Bill.one, Bill.word, letterSpec] <;> omega

def entry (cov : Bool) (a : ℕ) (v : Tape ℕ) (p i : ℕ) : ℕ :=
  if i = 0 then (if cov then (p + 1) % 2 else 1)
  else if i = 1 then (if cov then 1 else p % 2)
  else letterSpec cov a (v.look ((i - 2) / a) 0) ((i - 2) % a)

theorem lane_ok (cov : Bool) (a : ℕ) (v : Tape ℕ) (p i : ℕ) (hp : p ≤ v.len)
    (hi : i < 2 + v.len * a) (hv : ∀ j, v.look j 0 ≤ a + 1) :
    (run (lane cov) (((a, v), p), i)).OK (entry cov a v p i) 200 (3 * a + 2 * (2 + v.len * a) + v.len + 8) := by
  let cap := 3 * a + 2 * (2 + v.len * a) + v.len + 8
  by_cases h0 : i = 0
  · subst i
    cases cov <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [run, lane, tag, natop, Code.run, Atom.run,
      NOp.run, Bill.pay, Bill.pass, Bill.one, Bill.word, entry]
    omega
  by_cases h1 : i = 1
  · subst i
    cases cov <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [run, lane, tag, natop, Code.run, Atom.run,
      NOp.run, Bill.pay, Bill.pass, Bill.one, Bill.word, entry]
    omega
  have hpos : i - 1 ≠ 0 := by omega
  have hdiv := Nat.div_le_self (i - 2) a
  have hmod := Nat.mod_le (i - 2) a
  have hs : (run select (((a, v), p), i)).OK (a, v.look ((i - 2) / a) 0, (i - 2) % a) 70 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [run, select, block, offset, parameters, natop, cap, Code.run,
      Atom.run, NOp.run, Bill.pass, Bill.pay, Bill.one, Bill.word, Ty.blank]
    omega
  have hb := blockLane_ok cov a (v.look ((i - 2) / a) 0) ((i - 2) % a)
  have hr := (hs.pass (f := run (blockLane cov)) (hb.mono le_rfl (by dsimp [cap]; have := hv ((i - 2) / a); omega))).pay (t := 1) (by omega : 0 ≤ cap)
  unfold run lane
  rw [Code.run]
  simp only [Bill.pass]
  rw [Code.run]
  simp only [natop, Code.run, Atom.run, NOp.run, Bill.pass, Bill.one, Bill.word, Bill.pay, hpos, ite_false]
  rcases hr with ⟨hval, ht, hpeak, hvalid⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp_all [run, Bill.pay, Bill.pass, entry, cap] <;> omega

/-- Largest integer allowed during count, digit extraction, and frame setup. -/
def wordBound (a L : ℕ) := 3 * a + 2 * (2 + L * a) + L + 8

theorem prepare_ok (a : ℕ) (v : Tape ℕ) (hv : ∀ j, v.look j 0 ≤ a + 1) :
    let n := 2 + v.len * a
    let p := prefixCount v v.len
    (run prepare (a, v)).OK (Tape.tab n (entry false a v p), Tape.tab n (entry true a v p))
      (480 * (n + v.len + 1)) (wordBound a v.len) := by
  dsimp only
  let n := 2 + v.len * a
  let cap := wordBound a v.len
  let p := prefixCount v v.len
  have hl (cov : Bool) : (run (.tab size (lane cov)) ((a, v), p)).OK
      (Tape.tab n (entry cov a v p)) (220 * (n + 1)) cap := by
    have hs : (run size ((a, v), p)).OK n 18 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [run, size, natop, lengthWord, Code.run, Atom.run, NOp.run,
        Bill.pass, Bill.pay, Bill.word, Bill.one, cap, wordBound]
      omega
    have ht := Bill.tab_ok (fun _ => 200) n cap 0 (by dsimp [n, cap, wordBound]; omega)
      (fun i hi => lane_ok cov a v p i (prefixCount_le _ _) hi hv)
    exact ((hs.pass ht).pay (t := 1) (by omega : 0 ≤ cap)).mono (by simp; omega) le_rfl
  have hc := count_ok a v cap (by dsimp [cap, wordBound]; omega)
  have hi : (run (.fork (.atom .id) count) (a, v)).OK ((a, v), p) (40 * (v.len + 1) + 2) cap := by
    exact ((Bill.one_ok (a, v) cap).pass (f := fun r => (run count (a, v)).pass (fun c => Bill.one (r, c)))
      (hc.pass (Bill.one_ok _ cap))).mono (by omega) le_rfl
  have ht : (run (.fork (.tab size (lane false)) (.tab size (lane true))) ((a, v), p)).OK
      (Tape.tab n (entry false a v p), Tape.tab n (entry true a v p)) (440 * (n + 1) + 1) cap := by
    exact ((hl false).pass (f := fun r => (run (.tab size (lane true)) ((a, v), p)).pass (fun c => Bill.one (r, c)))
      ((hl true).pass (Bill.one_ok _ cap))).mono (by omega) le_rfl
  exact ((hi.pass ht).pay (t := 1) (by omega : 0 ≤ cap)).mono (by dsimp [n]; omega) le_rfl

theorem word_bound {a : ℕ} (s : Letter a) : letterWord s ≤ a + 1 := by
  rcases s with _ | (_ | s) <;> simp [letterWord]

theorem nonzeroWord {a : ℕ} (s : Letter a) :
    (if letterWord s = 0 then (0 : ℕ) else 1 : ℕ) = (nonzeroBit s).val := by
  rcases s with _ | (_ | s) <;> simp [nonzeroBit, letterWord] <;> rfl

theorem block_word {a : ℕ} (ha : Even a) (s : Letter a) (u : Fin a) (cov : Bool) :
    letterSpec cov a (letterWord s) u =
    (if cov then blockImage (letterBit s) u else letterBit s u).val := by
  have hc : (a : Bit) = 0 := ZMod.natCast_eq_zero_iff_even.mpr ha
  rcases s with _ | (_ | j) <;> cases cov <;>
    simp [letterSpec, blockImage, letterWord, letterBit, hc]
  all_goals try rfl
  all_goals have hj := j.isLt
  all_goals have hna : ¬ a ≤ (j : ℕ) := by omega
  all_goals by_cases h : u = j <;> simp_all [← Fin.ext_iff, CharTwo.add_self_eq_zero]
  all_goals rfl

theorem read_letters {a L : ℕ} (v : Fin L → Letter a) (i : Fin L) :
    (letters v).look i 0 = letterWord (v i) := by simp [letters, Tape.look, i.isLt]

theorem count_cast {a L : ℕ} (v : Fin L → Letter a) :
    ((prefixCount (letters v) L : ℕ) : Bit) = ∑ i, nonzeroBit (v i) := by
  unfold prefixCount
  rw [← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [read_letters, nonzeroWord, ZMod.natCast_zmod_val]

theorem table_packed {a L : ℕ} (ha : Even a) (v : Fin L → Letter a) (cov : Bool) :
    Tape.tab (2 + L * a) (entry cov a (letters v) (prefixCount (letters v) L)) =
    pack (layout L a) (if cov then gram (label v) else label v) := by
  let p := prefixCount (letters v) L
  have hcount : (p : Bit) = ∑ i, nonzeroBit (v i) := count_cast v
  have h0 : p % 2 = (∑ i, nonzeroBit (v i)).val := by rw [← hcount, ZMod.val_natCast]
  have h1 : (p + 1) % 2 = (1 + ∑ i, nonzeroBit (v i)).val := by
    have h := ZMod.val_natCast 2 (p + 1)
    simpa [hcount, add_comm] using h.symm
  apply Tape.ext_look (by simp [pack]; omega) 0
  intro i hi
  change i < 2 + L * a at hi
  have hlen : i < L * a + 1 + 1 := by omega
  let k : Fin (L * a + 1 + 1) := ⟨i, hlen⟩
  rw [Tape.look_tab, if_pos hi, Tape.look_of_lt _ _ hlen]
  change entry cov a (letters v) p k = ((if cov then gram (label v) else label v) (layout L a k)).val
  generalize k = j
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
  · have he0 : layout L a 0 = none := rfl
    cases cov <;> simp [entry, he0, gram, label, h1]
    rfl
  · have he1 : layout L a (0 : Fin (L * a + 1)).succ = some none := by
      simp only [layout, Equiv.trans_apply, finSuccEquiv_succ, Equiv.optionCongr_apply,
        Option.map_some, finSuccEquiv_zero, Option.map_none]
    cases cov <;> rw [he1] <;> simp [entry, gram, label, h0]
    rfl
  · let s := finProdFinEquiv.symm k
    have haddr : ((k.val + 1 + 1) - 2) = k.val := by omega
    have hr : (letters v).look (k.val / a) 0 = letterWord (v s.1) := read_letters v s.1
    cases cov <;> simp [entry, layout, Fin.val_succ, gram, label, haddr, hr]
    all_goals exact block_word ha (v s.1) s.2 _

/-- Start from the ordinary numeric letter tape. The program counts nonzero
letters, allocates both bit tapes, and produces the label and its Gram image. -/
theorem label_ok {a L : ℕ} (ha : Even a) (v : Fin L → Letter a) :
    (run prepare (a, letters v)).OK (pack (layout L a) (label v), pack (layout L a) (gram (label v)))
      (480 * (2 + L * a + L + 1)) (wordBound a L) := by
  have hb (j : ℕ) : (letters v).look j 0 ≤ a + 1 := by
    by_cases hj : j < L
    · exact (read_letters v ⟨j, hj⟩).trans_le (word_bound _)
    · simp [letters, Tape.look, hj]
  have hh := prepare_ok a (letters v) hb
  change (run prepare (a, letters v)).OK
    (Tape.tab (2 + L * a) (entry false a (letters v) (prefixCount (letters v) L)),
     Tape.tab (2 + L * a) (entry true a (letters v) (prefixCount (letters v) L))) _ _ at hh
  have hlen : (letters v).len = L := rfl
  simpa only [hlen, table_packed ha v false, table_packed ha v true, Bool.false_eq_true, ite_false,
    ite_true] using hh

/-- Numeric input to both charged frame matrices in one verifier RAM program. -/
def compile : Prog false Input (a (a (p w w))) := .comp prepare frames

theorem compile_ok {a L : ℕ} (ha : Even a) (v : Fin L → Letter a) :
    let e := layout L a
    let d := label v
    let c := gram d
    let n := L * a + 1 + 1
    let table : Tape (Tape (ℕ × ℕ)) := ⟨n, fun j => ⟨n, fun i =>
      ((primal d c (unit (e j)) (e i)).val, (gram (dual ha d (unit (e j))) (e i)).val)⟩⟩
    (run compile (a, letters v)).OK table (480 * (n + L + 1) + 256 * (n + 1)^2 + 1) (wordBound a L) := by
  dsimp only
  have hp := label_ok ha v
  have hf := AdaptiveDFT.AdaptiveLabelFrames.RAM.label_tables_ok ha v
  dsimp only at hf
  have ht := (hp.pass (f := run frames) (hf.mono le_rfl (by dsimp [wordBound]; omega))).pay
    (t := 1) (show 0 ≤ wordBound a L by omega)
  exact ht.mono (by omega) le_rfl

end
end AdaptiveDFT.AdaptiveLabelFrames.Preparation


