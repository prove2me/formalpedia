-- Prove2me | Definitions.hex_a2.hex_80.Def_NCSharing01
-- name    : NCSharing01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:12:35.68222+00:00
-- url     : https://prove2.me/theorems/a28025b1-8c88-5743-b060-d11bfd8e142b
-- title:
--   Binary sharing maps and real Pauli operators
-- statement:
--   A binary map spreads a register over shares. Its survival and orbit identities describe the behavior of Pauli labels. Signed permutations give a finite description of the conjugation action of real Clifford operators.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.SharingModel, Noncomputability.SurvivalModel, Noncomputability.Binary, Noncomputability.Survival.

import Definitions.hex_c0.hex_22.Def_NCQit01
import Definitions.hex_1c.hex_df.Def_NCGap01
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Computability.Primrec.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/- Noncomputability.SharingModel -/
section
/-!
# The binary sharing permutation

A key consists of 2L words, each containing b bits. After applying the
permutation, the omitted coordinate is separated from the others by
`Fin.insertNthEquiv`. The omitted coordinate may differ at each use.
-/

namespace Noncomputability.Sharing

abbrev Word (b : ℕ) := Fin b → ZMod 2
abbrev Key (b L : ℕ) := Fin (2 * L) → Word b
abbrev Shares (b L : ℕ) := Fin (2 * L + 1) → Word b

variable {b L : ℕ}

theorem word_add_self (x : Word b) : x + x = 0 := by
  funext i
  exact (congrArg (x i + ·) (ZMod.neg_eq_self_mod_two (x i)).symm).trans (add_neg_cancel _)

private theorem sum_copies (x : Word b) (L : ℕ) : (∑ _ : Fin (2 * L), x) = 0 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, two_mul, add_smul, word_add_self]

/-- Extend the key by a parity word, making its sum zero. -/
def pad (k : Key b L) : Shares b L := Fin.snoc (α := fun _ => Word b) k (∑ i, k i)

/-- Every coordinate is shifted by the same data word. -/
def encode (x : Word b) (k : Key b L) : Shares b L := fun i => x + pad k i

theorem parity_encode (x : Word b) (k : Key b L) : ∑ i, encode x k i = x := by
  rw [Fin.sum_univ_castSucc]
  simp only [encode, pad, Fin.snoc_castSucc, Fin.snoc_last, Finset.sum_add_distrib,
    sum_copies, zero_add]
  rw [add_left_comm, word_add_self, add_zero]

/-- The computational basis permutation on BK. Its inverse first sums the shares. -/
def encoder (b L : ℕ) : Word b × Key b L ≃ Shares b L where
  toFun p := encode p.1 p.2
  invFun y := (∑ i, y i, fun i => y i.castSucc + ∑ t, y t)
  left_inv p := by
    refine Prod.ext (parity_encode _ _) ?_
    funext i
    change encode p.1 p.2 i.castSucc + (∑ t, encode p.1 p.2 t) = p.2 i
    rw [parity_encode]
    simp only [encode, pad, Fin.snoc_castSucc]
    rw [add_right_comm, word_add_self, zero_add]
  right_inv y := by
    funext i
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp only [encode, pad, Fin.snoc_last, Finset.sum_add_distrib, sum_copies, add_zero]
      rw [Fin.sum_univ_castSucc y, add_right_comm, word_add_self, zero_add]
    · simp only [encode, pad, Fin.snoc_castSucc]
      rw [add_left_comm, word_add_self, add_zero]

/-- Read the omitted share and the others, in their original relative order. -/
def branch (b : ℕ) (j : Fin (2 * L + 1)) : Equiv.Perm (Word b × Key b L) :=
  (encoder b L).trans (Fin.insertNthEquiv (fun _ => Word b) j).symm

theorem branch_omitted (j : Fin (2 * L + 1)) (x : Word b) (k : Key b L) :
    (branch b j (x,k)).1 = x + pad k j := rfl

theorem branch_kept (j : Fin (2 * L + 1)) (x : Word b) (k : Key b L) (i : Fin (2 * L)) :
    (branch b j (x,k)).2 i = x + pad k (j.succAbove i) := rfl

theorem branch_decode (j : Fin (2 * L + 1)) (x : Word b) (k : Key b L) :
    ((branch b j).symm (x,k)).1 = x + ∑ i, k i := by
  change (∑ i, Fin.insertNth (α := fun _ => Word b) j x k i) = _
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-- Parallel application of the indicated permutations on a block. -/
def block (b : ℕ) {n : ℕ} (j : Fin n → Fin (2 * L + 1)) :
    Equiv.Perm ((Fin n → Word b) × (Fin n → Key b L)) :=
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Word b) (fun _ => Key b L)
  (e.symm.trans (Equiv.piCongrRight fun t => branch b (j t))).trans e

variable {n : ℕ} (j : Fin n → Fin (2 * L + 1))

/-- The coordinate sum of a block of keys, one word per use. -/
def sums (k : Fin n → Key b L) : Fin n → Word b := fun t => ∑ i, k t i

theorem block_decode (x : Fin n → Word b) (k : Fin n → Key b L) :
    ((block b j).symm (x,k)).1 = x + sums k := by
  funext t
  exact branch_decode (j t) (x t) (k t)

/-- Fixing any one share and the input key determines the data word. -/
theorem key_eq_of_omitted (x : Fin n → Word b) (k l : Fin n → Key b L) :
    ((block b j).symm (x,k)).2 = ((block b j).symm (x,l)).2 ↔ k = l := by
  let u := (block b j).symm (x,k)
  let v := (block b j).symm (x,l)
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have he : (block b j u).1 = (block b j v).1 := by simp [u,v]
  have hd : u.1 = v.1 := by
    funext t
    have ht : u.1 t + pad (u.2 t) (j t) = v.1 t + pad (v.2 t) (j t) := congrFun he t
    change u.2 = v.2 at h
    rw [h] at ht
    exact add_right_cancel ht
  exact congrArg Prod.snd ((block b j).symm.injective (Prod.ext hd h))

/-- The same conclusion follows from the retained shares when L is positive. -/
theorem key_eq_of_kept (hL : 0 < L) (x y : Fin n → Word b) (k : Fin n → Key b L) :
    ((block b j).symm (x,k)).2 = ((block b j).symm (y,k)).2 ↔ x = y := by
  let u := (block b j).symm (x,k)
  let v := (block b j).symm (y,k)
  refine ⟨fun h => ?_, by rintro rfl; rfl⟩
  have he : (block b j u).2 = (block b j v).2 := by simp [u,v]
  have hd : u.1 = v.1 := by
    funext t
    let i : Fin (2*L) := ⟨0, by omega⟩
    have ht : u.1 t + pad (u.2 t) ((j t).succAbove i) =
        v.1 t + pad (v.2 t) ((j t).succAbove i) := congrFun (congrFun he t) i
    change u.2 = v.2 at h
    rw [h] at ht
    exact add_right_cancel ht
  exact congrArg Prod.fst ((block b j).symm.injective (Prod.ext hd h))

end Noncomputability.Sharing
end

/- Noncomputability.SurvivalModel -/
section
/-! # Binary Pauli labels for the one-site survival calculation

A selected set of L+1 shares has one distinguished last share. Its
two labels are determined by the other L pairs and the input B label.
-/
noncomputable section
namespace Noncomputability.Survival

open Noncomputability.Sharing Finset

abbrev Rows (b m : ℕ) := Fin m → Word b
abbrev Label (b m : ℕ) := Rows b m × Rows b m
abbrev Single (b : ℕ) := Word b × Word b
abbrev Selected (b L : ℕ) := Label b L × Single b
abbrev Input (b L : ℕ) := Single b × Label b (2*L)

variable {b m L : ℕ}

/-- Binary dot product of a shift and phase string. -/
def dot (u v : Word b) : ZMod 2 := ∑ j, u j * v j

def parity (z : Label b m) : ZMod 2 := ∑ i, dot (z.1 i) (z.2 i)

def total (w : Selected b L) : Single b :=
  ((∑ i, w.1.1 i) + w.2.1, (∑ i, w.1.2 i) + w.2.2)

def signBit (w : Selected b L) : ZMod 2 := parity w.1 + dot w.2.1 w.2.2

/-- The selected Pauli labels compatible with a fixed B label and parity. -/
def compatible (L : ℕ) (a : Single b) (r : ZMod 2) : Finset (Selected b L) :=
  univ.filter fun w => total w = a ∧ signBit w = r

/-- The two possible orbits of nonidentity real Pauli labels. -/
def orbit (b m : ℕ) (r : ZMod 2) : Finset (Label b m) :=
  univ.filter fun z => z ≠ 0 ∧ parity z = r

/-- The fixed basis permutation takes Paulis supported on the L+1 shares
back to the BK labels. These identities do not involve the random Clifford. -/
structure Encoding (e : Selected b L ↪ Input b L) : Prop where
  sum : ∀ w, (e w).1 = total w
  sign : ∀ w, signBit w = dot (e w).1.1 (e w).1.2 + parity (e w).2
  identity : ∀ w, (e w).2 = 0 → (e w).1 = 0

/-- Undo the action of the random Clifford on K after the fixed pullback. -/
def pull (e : Selected b L ↪ Input b L) (g : Equiv.Perm (Label b (2*L))) :
    Selected b L ↪ Input b L where
  toFun w := ((e w).1, g.symm (e w).2)
  inj' := by
    intro x y h
    exact e.injective (Prod.ext (Prod.mk.inj h).1 (g.symm.injective (Prod.mk.inj h).2))

variable {U : Type} [Fintype U]

/-- Transition probability of an unsigned Pauli label. -/
def mass (p : U → ℝ) (act : U → Equiv.Perm (Label b m)) (v z : Label b m) : ℝ :=
  ∑ u, p u * (if act u v = z then 1 else 0)

/-- A weighted flag law need only preserve the one-label transition
probabilities of the transitive uniform action. -/
structure OrbitLaw (p : U → ℝ) (act : U → Equiv.Perm (Label b m)) : Prop where
  nonneg : ∀ u, 0 ≤ p u
  sum : ∑ u, p u = 1
  fixes : ∀ u, act u 0 = 0
  sign : ∀ u v, parity (act u v) = parity v
  flat : ∀ v x y, x ≠ 0 → y ≠ 0 → parity x = parity y → mass p act v x = mass p act v y

end Noncomputability.Survival
end
end

/- Noncomputability.Binary -/
section
/-!
# Primitive recursive arithmetic on binary words and arrays

Bits are numbered from the least significant end. Row zero occupies the
least significant b bits. All the arithmetic functions are total on natural
numbers, with correctness proved on the indicated finite ranges.
-/

namespace Noncomputability.Binary
open Sharing Survival

/-- A word is an ordered list of b binary digits. -/
def wordEquiv (b : ℕ) : Word b ≃ Fin (2 ^ b) :=
  finFunctionFinEquiv (m := 2) (n := b)

/-- An m-row register is written in radix `2^b`. -/
def rowsEquiv (b m : ℕ) : Rows b m ≃ Fin (2 ^ (b * m)) :=
  ((Equiv.piCongrRight fun _ : Fin m ↦ wordEquiv b).trans finFunctionFinEquiv).trans
    (finCongr (pow_mul 2 b m).symm)

def digit (d u i : ℕ) : ℕ := u / d ^ i % d

def bit (u j : ℕ) : ℕ := digit 2 u j

def row (b u i : ℕ) : ℕ := digit (2 ^ b) u i

def rowBit (b u i j : ℕ) : ℕ := bit (row b u i) j

/-- Evaluate an n-digit radix-d expansion. -/
def pack (d n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i : Fin n, f i.val * d ^ i.val

def wordAdd (b u v : ℕ) : ℕ :=
  pack 2 b fun j ↦ (bit u j + bit v j) % 2

def add (b m u v : ℕ) : ℕ :=
  pack (2 ^ b) m fun i ↦ wordAdd b (row b u i) (row b v i)

def overlap (b u v : ℕ) : ℕ := ∑ j : Fin b, bit u j * bit v j

def pairing (b m u v : ℕ) : ℕ :=
  (∑ i : Fin m, overlap b (row b u i) (row b v i)) % 2

section Correctness

variable {b m : ℕ}

theorem wordEquiv_val (x : Word b) :
    (wordEquiv b x).val = ∑ j : Fin b, (x j).val * 2 ^ j.val := rfl

theorem rowsEquiv_val (x : Rows b m) :
    (rowsEquiv b m x).val = ∑ i : Fin m, (wordEquiv b (x i)).val * (2 ^ b) ^ i.val := rfl

@[simp] theorem wordEquiv_zero (b : ℕ) : (wordEquiv b 0).val = 0 := by
  simp [wordEquiv_val]

@[simp] theorem rowsEquiv_zero (b m : ℕ) : (rowsEquiv b m 0).val = 0 := by
  simp [rowsEquiv_val]

theorem digit_eq {d n : ℕ} (x : Fin n → Fin d) (i : Fin n) :
    digit d (finFunctionFinEquiv x).val i = (x i).val :=
  congrArg (fun z : Fin n → Fin d ↦ (z i).val) (finFunctionFinEquiv.symm_apply_apply x)

@[simp] theorem bit_eq (x : Word b) (j : Fin b) :
    bit (wordEquiv b x).val j = (x j).val :=
  digit_eq (d := 2) x j

@[simp] theorem row_eq (x : Rows b m) (i : Fin m) :
    row b (rowsEquiv b m x).val i = (wordEquiv b (x i)).val :=
  digit_eq (fun r ↦ wordEquiv b (x r)) i

@[simp] theorem rowBit_eq (x : Rows b m) (i : Fin m) (j : Fin b) :
    rowBit b (rowsEquiv b m x).val i j = (x i j).val := by
  rw [rowBit, row_eq, bit_eq]

theorem bit_symm (u : Fin (2 ^ b)) (j : Fin b) :
    ((wordEquiv b).symm u j).val = bit u j := by
  rw [← bit_eq, Equiv.apply_symm_apply]

theorem row_symm (u : Fin (2 ^ (b * m))) (i : Fin m) :
    (wordEquiv b ((rowsEquiv b m).symm u i)).val = row b u i := by
  rw [← row_eq, Equiv.apply_symm_apply]

theorem rowBit_symm (u : Fin (2 ^ (b * m))) (i : Fin m) (j : Fin b) :
    ((rowsEquiv b m).symm u i j).val = rowBit b u i j := by
  rw [← rowBit_eq, Equiv.apply_symm_apply]

theorem pack_word (x : Word b) (f : ℕ → ℕ) (h : ∀ j : Fin b, f j = (x j).val) :
    pack 2 b f = (wordEquiv b x).val := by
  simp only [pack, wordEquiv_val, h]

theorem pack_rows (x : Rows b m) (f : ℕ → ℕ)
    (h : ∀ i : Fin m, f i = (wordEquiv b (x i)).val) :
    pack (2 ^ b) m f = (rowsEquiv b m x).val := by
  simp only [pack, rowsEquiv_val, h]

theorem wordAdd_eq (x y : Word b) :
    wordAdd b (wordEquiv b x) (wordEquiv b y) = (wordEquiv b (x + y)).val := by
  apply pack_word
  intro j
  rw [bit_eq, bit_eq, Pi.add_apply, ZMod.val_add]

theorem add_eq (x y : Rows b m) :
    add b m (rowsEquiv b m x) (rowsEquiv b m y) = (rowsEquiv b m (x + y)).val := by
  apply pack_rows
  intro i
  rw [row_eq, row_eq, wordAdd_eq]
  rfl

theorem overlap_eq (x y : Word b) :
    (overlap b (wordEquiv b x) (wordEquiv b y) : ZMod 2) = dot x y := by
  simp [overlap, dot, Nat.cast_sum]

theorem pairing_eq (x y : Rows b m) :
    pairing b m (rowsEquiv b m x) (rowsEquiv b m y) = (parity (x,y)).val := by
  unfold pairing
  rw [← ZMod.val_natCast, Nat.cast_sum]
  simp only [row_eq, overlap_eq, parity]

end Correctness

section Recursive
open Primrec

variable {α : Type} [Primcodable α]

theorem pow_rec : Primrec₂ (fun d i : ℕ ↦ d ^ i) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- Bounded sums in which both the number of terms and the summands
depend on the same external input. -/
theorem sum_rec {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a ↦ ∑ i : Fin (n a), f a i.val := by
  refine (nat_rec' (β := ℕ) (h := fun a z ↦ z.2 + f a z.1) hn (const 0)
    (nat_add.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂).of_eq ?_
  intro a
  induction n a with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    exact congrArg (· + f a k) ih

theorem pack_rec {d n : α → ℕ} {f : α → ℕ → ℕ}
    (hd : Primrec d) (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a ↦ pack (d a) (n a) (f a) :=
  sum_rec (f := fun a i ↦ f a i * d a ^ i) hn
    (nat_mul.comp (hf.comp fst snd) (pow_rec.comp (hd.comp fst) snd)).to₂

theorem digit_rec {d u i : α → ℕ} (hd : Primrec d) (hu : Primrec u) (hi : Primrec i) :
    Primrec fun a ↦ digit (d a) (u a) (i a) :=
  nat_mod.comp (nat_div.comp hu (pow_rec.comp hd hi)) hd

theorem bit_rec : Primrec₂ bit := (digit_rec (const 2) fst snd).to₂

theorem row_rec {b u i : α → ℕ} (hb : Primrec b) (hu : Primrec u) (hi : Primrec i) :
    Primrec fun a ↦ row (b a) (u a) (i a) :=
  digit_rec (pow_rec.comp (const 2) hb) hu hi

theorem rowBit_rec {b u i j : α → ℕ}
    (hb : Primrec b) (hu : Primrec u) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a ↦ rowBit (b a) (u a) (i a) (j a) :=
  bit_rec.comp (row_rec hb hu hi) hj

theorem wordAdd_rec {b u v : α → ℕ} (hb : Primrec b) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a ↦ wordAdd (b a) (u a) (v a) :=
  pack_rec (f := fun a j ↦ (bit (u a) j + bit (v a) j) % 2) (const 2) hb
    (nat_mod.comp (nat_add.comp (bit_rec.comp (hu.comp fst) snd)
      (bit_rec.comp (hv.comp fst) snd)) (const 2)).to₂

theorem add_comp {b m u v : α → ℕ}
    (hb : Primrec b) (hm : Primrec m) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a ↦ add (b a) (m a) (u a) (v a) :=
  pack_rec (f := fun a i ↦ wordAdd (b a) (row (b a) (u a) i) (row (b a) (v a) i))
    (pow_rec.comp (const 2) hb) hm
    (wordAdd_rec (hb.comp fst) (row_rec (hb.comp fst) (hu.comp fst) snd)
      (row_rec (hb.comp fst) (hv.comp fst) snd)).to₂

theorem add_rec : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ add p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  add_comp fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))

theorem overlap_rec {b u v : α → ℕ} (hb : Primrec b) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a ↦ overlap (b a) (u a) (v a) :=
  sum_rec (f := fun a j ↦ bit (u a) j * bit (v a) j) hb
    (nat_mul.comp (bit_rec.comp (hu.comp fst) snd) (bit_rec.comp (hv.comp fst) snd)).to₂

theorem pairing_comp {b m u v : α → ℕ}
    (hb : Primrec b) (hm : Primrec m) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun a ↦ pairing (b a) (m a) (u a) (v a) :=
  nat_mod.comp (sum_rec (f := fun a i ↦ overlap (b a) (row (b a) (u a) i) (row (b a) (v a) i))
    hm (overlap_rec (hb.comp fst) (row_rec (hb.comp fst) (hu.comp fst) snd)
      (row_rec (hb.comp fst) (hv.comp fst) snd)).to₂) (const 2)

theorem pairing_rec : Primrec fun p : ℕ × ℕ × ℕ × ℕ ↦ pairing p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  pairing_comp fst (fst.comp snd) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))

end Recursive
end Noncomputability.Binary
end

/- Noncomputability.Survival -/
section
/-! # Counting surviving unsigned Pauli labels at a single use

The phase bit is balanced for every nonzero shift. After fixing the B
label, only the constant shifts can be exceptional. This calculation takes
place before any tensor powers or spectral estimates.
-/
noncomputable section
namespace Noncomputability.Survival

open Noncomputability.Sharing Finset

variable {b m L : ℕ}

private theorem rows_card (b m : ℕ) :
    (Fintype.card (Rows b m) : ℝ) = (2 ^ b : ℝ) ^ m := by
  simp [Rows, Word, ZMod.card]

theorem dot_add (x y z : Word b) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_add_left (x y z : Word b) : dot (x + y) z = dot x z + dot y z := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_sum (x : Word b) (y : Rows b m) :
    dot x (∑ i, y i) = ∑ i, dot x (y i) := by
  simp only [dot, Finset.sum_apply, mul_sum]
  rw [sum_comm]

/-- Translating a phase string in a single coordinate of a nonzero shift
exchanges the two level sets of any affine parity function. -/
theorem affine_half (u : Rows b m) (hu : u ≠ 0) (c r : ZMod 2) :
    (∑ v : Rows b m, if parity (u,v) + c = r then (1 : ℝ) else 0) =
      (Fintype.card (Rows b m) : ℝ) / 2 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := not_forall.mp (fun h => hu (funext h))
  obtain ⟨j,hj⟩ : ∃ j, u i j ≠ 0 := not_forall.mp (fun h => hi (funext h))
  let e : Rows b m := fun s t => if i = s then (if j = t then 1 else 0) else 0
  have he : parity (u,e) = u i j := by
    simp [parity, dot, e]
  let f (v : Rows b m) : ℝ := if parity (u,v) + c = r then 1 else 0
  have pair (v : Rows b m) : f (v + e) + f v = 1 := by
    have add : parity (u,v+e) = parity (u,v) + parity (u,e) := by
      simp [parity, dot_add, sum_add_distrib]
    have neq : parity (u,v+e) + c ≠ parity (u,v) + c := by simpa [add, he] using hj
    have two : ∀ x y z : ZMod 2, x ≠ y → x = z ∨ y = z := by decide
    rcases two _ _ r neq with h|h
    · simp [f, h, show parity (u,v) + c ≠ r from h ▸ neq.symm]
    · simp [f, h, show parity (u,v+e) + c ≠ r from h ▸ neq]
  have h := sum_congr (s₁ := univ) rfl (fun v _ => pair v)
  have eq : ∑ v, f (v + e) = ∑ v, f v := Equiv.sum_comp (Equiv.addRight e) f
  rw [sum_add_distrib, eq, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  change (∑ v, f v) = _
  linarith

/-- Both real Clifford orbits have at least this many labels. Count only
those with nonzero shifts. -/
theorem orbit_lower (b m : ℕ) (r : ZMod 2) :
    (((2 ^ b : ℝ) ^ m - 1) * (2 ^ b : ℝ) ^ m / 2) ≤ (orbit b m r).card := by
  let d : ℝ := Fintype.card (Rows b m)
  let f (u v : Rows b m) : ℝ :=
    if (u,v) ≠ (0 : Label b m) ∧ parity (u,v) = r then 1 else 0
  rw [← rows_card b m, orbit, ← sum_boole, Fintype.sum_prod_type]
  change (d - 1) * d / 2 ≤ ∑ u, ∑ v, f u v
  calc
    _ = ∑ u : Rows b m, (d / 2 - if u = 0 then d/2 else 0) := by
      rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      simp [d]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      by_cases h : u = 0
      · rw [if_pos h, sub_self]
        exact sum_nonneg (fun i _ => by unfold f; split <;> simp)
      · simpa [f, h, d] using (affine_half u h 0 r).symm.le

/-- Given the first L pairs, complete the final pair using the prescribed
label of register B. -/
private def finish (a : Single b) (z : Label b L) : Selected b L :=
  (z, (a.1 - ∑ i, z.1 i, a.2 - ∑ i, z.2 i))

private def coeff (a : Word b) (u : Rows b L) : Rows b L :=
  fun i => u i + (a - ∑ j, u j)

private theorem sign_finish (a : Single b) (u v : Rows b L) :
    signBit (finish a (u,v)) =
      parity (coeff a.1 u, v) + dot (a.1 - ∑ i, u i) a.2 := by
  have sub (x y : Word b) : x - y = x + y := by
    rw [sub_eq_add_neg, show -y = y from neg_eq_of_add_eq_zero_right (word_add_self y)]
  simp only [signBit, parity, finish, coeff, sub a.2, dot_add, dot_sum,
    dot_add_left, sum_add_distrib]
  ac_rfl

/-- If L=2 the sum forces the common shift to equal the B shift. For
larger L even the crude count of all constant shifts suffices. -/
private theorem exception_count (a : Word b) (hL : 2 ≤ L) :
    ((univ.filter fun u : Rows b L => coeff a u = 0).card : ℝ) * (2 ^ b : ℝ) ^ 2 ≤
      (2 ^ b : ℝ) ^ L := by
  have eq (u : Rows b L) (h : coeff a u = 0) (i : Fin L) : u i = a - ∑ j, u j := by
    have hi : u i + (a - ∑ j, u j) = 0 := congrFun h i
    exact add_right_cancel (hi.trans (word_add_self _).symm)
  by_cases hl : L = 2
  · subst L
    have hc : (univ.filter fun u : Rows b 2 => coeff a u = 0).card ≤ 1 := by
      apply card_le_one.mpr
      have hx (u : Rows b 2) (h : coeff a u = 0) : u = fun _ => a := by
        have e : u 0 = u 1 := (eq u h 0).trans (eq u h 1).symm
        have s : ∑ j, u j = 0 := by rw [Fin.sum_univ_two, e, word_add_self]
        exact funext fun i => (eq u h i).trans (by rw [s, sub_zero])
      exact fun u hu v hv => (hx u (mem_filter.mp hu).2).trans (hx v (mem_filter.mp hv).2).symm
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hc)
  · have hc : (univ.filter fun u : Rows b L => coeff a u = 0).card ≤ 2^b := by
      have hw : (univ : Finset (Word b)).card = 2^b := by simp [Word, ZMod.card]
      rw [← hw]
      apply card_le_card_of_injOn (fun u : Rows b L => a - ∑ j, u j)
        (fun _ _ => mem_univ _)
      intro u hu v hv h
      exact funext fun i => (eq u (mem_filter.mp hu).2 i).trans
        (h.trans (eq v (mem_filter.mp hv).2 i).symm)
    calc
      _ ≤ (2 ^ b : ℝ) * (2 ^ b : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = (2 ^ b : ℝ) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)

/-- At most half of the completions have the required parity, up to the
exceptional constant shifts, whose fraction is at most 2^(-2b). -/
theorem compatible_upper (a : Single b) (r : ZMod 2) (hL : 2 ≤ L) :
    ((compatible L a r).card : ℝ) ≤
      ((2^b : ℝ)^(2*L) * (1 + 1 / (2^b : ℝ)^2)) / 2 := by
  let d := (2^b : ℝ)
  let M := d ^ L
  let bad := univ.filter fun u : Rows b L => coeff a.1 u = 0
  have bound : (bad.card : ℝ) ≤ M/d^2 :=
    (le_div_iff₀ (by unfold d; positivity)).mpr (exception_count a.1 hL)
  have hc : (compatible L a r).card ≤
      (univ.filter fun z : Label b L => signBit (finish a z) = r).card := by
    have h (w : Selected b L) (hw : w ∈ compatible L a r) : finish a w.1 = w := by
      have he := (mem_filter.mp hw).2.1
      rw [← he]
      simp [finish, total]
    apply card_le_card_of_injOn Prod.fst
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, (congrArg signBit (h w hw)).trans
        (mem_filter.mp hw).2.2⟩
    · intro u hu v hv eq
      exact (h u hu).symm.trans ((congrArg (finish a) eq).trans (h v hv))
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [← sum_boole, Fintype.sum_prod_type]
  have hm : (Fintype.card (Rows b L) : ℝ) = M := rows_card _ _
  calc
    _ ≤ ∑ u : Rows b L, (M/2 + (if coeff a.1 u = 0 then (1:ℝ) else 0) * (M/2)) := by
      apply sum_le_sum
      intro u _
      by_cases hu : coeff a.1 u = 0
      · rw [if_pos hu, one_mul, add_halves, ← hm]
        exact (sum_le_sum (g := fun _ => (1 : ℝ)) (fun _ _ => by split <;> simp)).trans
          (by simp)
      · simp only [sign_finish, if_neg hu, zero_mul, add_zero, ← hm]
        exact (affine_half _ hu _ _).le
    _ = M * (M/2) + bad.card * (M/2) := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hm, ← sum_mul, sum_boole]
    _ ≤ M * (M/2) + M/d^2 * (M/2) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right bound (by unfold M d; positivity))
    _ = _ := by
      rw [Nat.mul_comm 2 L, pow_mul]
      change _ = M ^ 2 * (1 + 1 / d ^ 2) / 2
      ring

section Flags
variable {U : Type} [Fintype U]

/-- Uniform sampling of a finite group with the two parity orbits gives
the required one-label transition law by left translation. -/
theorem uniform_orbit_law [Group U] (act : U → Equiv.Perm (Label b m))
    (hmul : ∀ g h v, act (g*h) v = act g (act h v))
    (h0 : ∀ g, act g 0 = 0)
    (hsign : ∀ g v, parity (act g v) = parity v)
    (htrans : ∀ x y : Label b m, x ≠ 0 → y ≠ 0 → parity x = parity y →
      ∃ g, act g x = y) :
    OrbitLaw (fun _ => (Fintype.card U : ℝ)⁻¹) act := by
  refine ⟨fun _ => by positivity, by simp [Fintype.card_ne_zero], h0, hsign, ?_⟩
  intro v x y hx hy he
  obtain ⟨g, hg⟩ := htrans x y hx hy he
  unfold mass
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft g) (fun u =>
    (Fintype.card U : ℝ)⁻¹ * (if act u v = y then 1 else 0)))
  apply sum_congr rfl
  intro u _
  simp [hmul, ← hg]

private theorem mass_nonneg {p : U → ℝ} {act : U → Equiv.Perm (Label b m)}
    (law : OrbitLaw p act) (v z : Label b m) : 0 ≤ mass p act v z :=
  sum_nonneg fun u _ => mul_nonneg (law.nonneg u) (by split <;> simp)

private theorem mass_card {p : U → ℝ} {act : U → Equiv.Perm (Label b m)}
    (law : OrbitLaw p act) (v z : Label b m) (hz : z ∈ orbit b m (parity v)) :
    ((orbit b m (parity v)).card : ℝ) * mass p act v z ≤ 1 := by
  obtain ⟨hz0,hzv⟩ := (mem_filter.mp hz).2
  calc
    _ = ∑ x ∈ orbit b m (parity v), mass p act v z := by simp
    _ = ∑ x ∈ orbit b m (parity v), mass p act v x := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx0,hxv⟩ := (mem_filter.mp hx).2
      exact law.flat v z x hz0 hx0 (hzv.trans hxv.symm)
    _ ≤ ∑ x, mass p act v x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mass_nonneg law v x)
    _ = 1 := by
      unfold mass
      rw [sum_comm]
      simpa [← mul_sum] using law.sum

/-- The one-use survival bound. The argument permits a compressed flag
law preserving unsigned one-label transitions. A nonzero B label with
trivial K cannot occur, by the last field of Encoding. -/
theorem survival_bound (hb : 1 ≤ b) (hL : 2 ≤ L)
    {e : Selected b L ↪ Input b L} (he : Encoding e)
    {p : U → ℝ} {act : U → Equiv.Perm (Label b (2*L))} (law : OrbitLaw p act)
    (v : Input b L) (hv : v ≠ 0) :
    (∑ u, p u * (if v ∈ univ.image (pull e (act u)) then 1 else 0)) ≤
      (1 + 1 / (2 ^ b : ℝ) ^ 2) / ((2 ^ b : ℝ) ^ (2*L) - 1) := by
  classical
  let d := (2^b : ℝ)
  let K := d^(2*L)
  let O := orbit b (2*L) (parity v.2)
  let t := O.filter fun z : Label b (2*L) => ((v.1,z) : Input b L) ∈ univ.image e
  let r := dot v.1.1 v.1.2 + parity v.2
  have cover : t ⊆ (compatible L v.1 r).image (fun w => (e w).2) := by
    intro z hz
    obtain ⟨ho, hw⟩ := mem_filter.mp hz
    obtain ⟨w,_,h⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, congrArg Prod.snd h⟩
    · rw [← he.sum, h]
    · rw [he.sign, h]
      exact congrArg (dot v.1.1 v.1.2 + ·) (mem_filter.mp ho).2.2
  have ht : (t.card : ℝ) ≤ K * (1 + 1 / d ^ 2) / 2 :=
    le_trans (Nat.cast_le.mpr ((card_le_card cover).trans card_image_le))
      (compatible_upper v.1 r hL)
  have mem (u : U) : v ∈ univ.image (pull e (act u)) ↔ act u v.2 ∈ t := by
    constructor
    · intro h
      obtain ⟨w,_,hw⟩ := mem_image.mp h
      have h1 := congrArg Prod.fst hw
      change (e w).1 = v.1 at h1
      have h2 := congrArg Prod.snd hw
      change (act u).symm (e w).2 = v.2 at h2
      rw [(act u).symm_apply_eq] at h2
      have hne : act u v.2 ≠ 0 := by
        intro h0
        have hB := he.identity w (h2.trans h0)
        exact hv (Prod.ext (h1.symm.trans hB) ((act u).injective (h0.trans (law.fixes u).symm)))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne, law.sign _ _⟩,
        mem_image.mpr ⟨w,mem_univ _,Prod.ext h1 h2⟩⟩
    · intro h
      obtain ⟨w,_,hw⟩ := mem_image.mp (mem_filter.mp h).2
      refine mem_image.mpr ⟨w,mem_univ _,?_⟩
      change ((e w).1, (act u).symm (e w).2) = v
      rw [hw]
      simp
  have eq : (∑ u, p u * (if v ∈ univ.image (pull e (act u)) then 1 else 0)) =
      ∑ z ∈ t, mass p act v.2 z := by
    unfold mass
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    simp only [← mul_sum, mem, sum_ite_eq]
  let s := ∑ z ∈ t, mass p act v.2 z
  have hs : 0 ≤ s := sum_nonneg (fun z _ => mass_nonneg law v.2 z)
  have hcount : (K - 1) * K / 2 * s ≤ K * (1 + 1 / d ^ 2) / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_right (orbit_lower b (2*L) (parity v.2)) hs) ?_
    refine le_trans ?_ ht
    unfold s
    rw [mul_sum]
    exact (sum_le_sum (s := t) (g := fun _ => (1 : ℝ)) fun z hz =>
      mass_card law v.2 z (mem_filter.mp hz).1).trans (by simp)
  have hd : 1 < d := one_lt_pow₀ (by norm_num) (by omega)
  have hk : 1 < K := one_lt_pow₀ hd (by omega)
  rw [eq]
  change s ≤ (1 + 1 / d ^ 2) / (K - 1)
  apply (le_div_iff₀ (sub_pos.mpr hk)).mpr
  apply le_of_mul_le_mul_left _ (show 0 < K/2 by linarith)
  linarith only [hcount]

end Flags
end Noncomputability.Survival
end
end

/- Noncomputability.SurvivalEncoder -/
section
/-! # The sharing permutation on unsigned Pauli labels

Shifts pull back by the inverse binary permutation and phases pull back by
its transpose. The order of the selected and discarded shares is arbitrary.
-/
noncomputable section
namespace Noncomputability.Survival

open Noncomputability.Sharing Finset

variable {b L : ℕ}

/-- A choice of L+1 shares, with one designated as the last. -/
abbrev Positions (L : ℕ) := Fin (2*L+1) ≃ (Fin L ⊕ Unit) ⊕ Fin L

/-- The phase label acts on each key register through its own share and
the final parity share of the basis encoder. -/
def phaseKey (v : Shares b L) : Key b L := fun i => v i.castSucc + v (Fin.last _)

private theorem phase_last (v : Shares b L) :
    (∑ i, v i) + (∑ i, phaseKey v i) = v (Fin.last _) := by
  have even (x : Word b) : (∑ _ : Fin (2*L), x) = 0 := by
    rw [sum_const, card_univ, Fintype.card_fin, two_mul, add_smul, word_add_self]
  rw [Fin.sum_univ_castSucc]
  simp only [phaseKey, sum_add_distrib, even, add_zero]
  rw [add_right_comm, word_add_self, zero_add]

private theorem phase_injective (v w : Shares b L) (hs : ∑ i, v i = ∑ i, w i)
    (hk : phaseKey v = phaseKey w) : v = w := by
  have last : v (Fin.last _) = w (Fin.last _) := by rw [← phase_last v, hs, hk, phase_last]
  funext i
  refine Fin.lastCases last (fun j => ?_) i
  have h : v j.castSucc + v (Fin.last _) = w j.castSucc + w (Fin.last _) := congrFun hk j
  rw [last] at h
  exact add_right_cancel h

private theorem dot_sum_left {m : ℕ} (u : Rows b m) (y : Word b) :
    dot (∑ i, u i) y = ∑ i, dot (u i) y := by
  simp only [dot, Finset.sum_apply, sum_mul]
  rw [sum_comm]

/-- Pairing a phase label with encoded strings identifies both components
of the transpose, including the phase of B. -/
theorem pairing (x : Word b) (k : Key b L) (v : Shares b L) :
    parity (encode x k, v) = dot x (∑ i, v i) + parity (k, phaseKey v) := by
  simp only [parity, encode, dot_add_left, sum_add_distrib, dot_sum]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [pad, Fin.snoc_castSucc, Fin.snoc_last, dot_sum_left, phaseKey, dot_add,
    sum_add_distrib]

/-- Embed the selected label into all shares, placing zero on each
discarded coordinate. -/
def extend (π : Positions L) (u : Rows b L) (x : Word b) : Shares b L :=
  fun i => Sum.elim (Sum.elim u (fun _ => x)) (fun _ => 0) (π i)

private theorem extend_injective (π : Positions L) {u u' : Rows b L} {x x' : Word b}
    (eq : extend π u x = extend π u' x') : u = u' ∧ x = x' := by
  constructor
  · funext i
    simpa [extend] using congrFun eq (π.symm (.inl (.inl i)))
  · simpa [extend] using congrFun eq (π.symm (.inl (.inr ())))

private theorem extend_sum (π : Positions L) (u : Rows b L) (x : Word b) :
    (∑ i, extend π u x i) = (∑ i, u i) + x := by
  unfold extend
  rw [Equiv.sum_comp π]
  simp [Fintype.sum_sum_type]

private theorem extend_parity (π : Positions L) (w : Selected b L) :
    parity (extend π w.1.1 w.2.1, extend π w.1.2 w.2.2) = signBit w := by
  let f : (Fin L ⊕ Unit) ⊕ Fin L → ZMod 2 :=
    Sum.elim (Sum.elim (fun i => dot (w.1.1 i) (w.1.2 i)) (fun _ => dot w.2.1 w.2.2))
      (fun _ => 0)
  refine Eq.trans ?_ ((Equiv.sum_comp π f).trans ?_)
  · apply sum_congr rfl
    intro i _
    dsimp only [extend, f]
    rcases π i with (j|j)|j
    · rfl
    · rfl
    · simp [dot]
  · simp [f, Fintype.sum_sum_type, signBit, parity]

/-- Deterministic pullback through the sharing permutation. -/
def encoded (π : Positions L) : Selected b L ↪ Input b L where
  toFun w :=
    let u := extend π w.1.1 w.2.1
    let v := extend π w.1.2 w.2.2
    let a := (encoder b L).symm u
    ((a.1, ∑ i, v i), a.2, phaseKey v)
  inj' := by
    intro w z h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    obtain ⟨hu,hv⟩ := Prod.mk.inj h1
    obtain ⟨hk,hp⟩ := Prod.mk.inj h2
    obtain ⟨h1,h2⟩ := extend_injective π ((encoder b L).symm.injective (Prod.ext hu hk))
    obtain ⟨h3,h4⟩ := extend_injective π (phase_injective _ _ hv hp)
    exact Prod.ext (Prod.ext h1 h3) (Prod.ext h2 h4)

private theorem pad_zero (i : Fin (2*L+1)) : pad (0 : Key b L) i = 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [pad]

theorem encoded_laws (π : Positions L) (hL : 0 < L) :
    Encoding (b := b) (encoded π) := by
  constructor
  · intro w
    change ((∑ i, extend π w.1.1 w.2.1 i), ∑ i, extend π w.1.2 w.2.2 i) = _
    rw [extend_sum, extend_sum]
    rfl
  · intro w
    let u := extend π w.1.1 w.2.1
    let v := extend π w.1.2 w.2.2
    let a := (encoder b L).symm u
    have eq : encode a.1 a.2 = u := (encoder b L).apply_symm_apply _
    change signBit w = dot a.1 (∑ i, v i) + parity (a.2, phaseKey v)
    rw [← pairing, eq]
    exact (extend_parity π w).symm
  · intro w hw
    let u := extend π w.1.1 w.2.1
    let v := extend π w.1.2 w.2.2
    let a := (encoder b L).symm u
    change (a.2, phaseKey v) = (0,0) at hw
    obtain ⟨hk,hp⟩ := Prod.mk.inj hw
    let i := π.symm (.inr ⟨0,hL⟩)
    have hu : u i = 0 := by simp [u, i, extend]
    have hv : v i = 0 := by simp [v, i, extend]
    change (a.1, ∑ j, v j) = (0,0)
    apply Prod.ext
    · have eq : encode a.1 a.2 = u := (encoder b L).apply_symm_apply _
      have h : a.1 + pad a.2 i = u i := congrFun eq i
      simpa [hk, pad_zero, hu] using h
    · have eq (s : Fin (2*L+1)) : v s = v (Fin.last _) := by
        refine Fin.lastCases rfl (fun j => ?_) s
        have h : v j.castSucc + v (Fin.last _) = 0 := congrFun hp j
        exact add_right_cancel (h.trans (word_add_self _).symm)
      have hs := phase_last v
      simpa [hp, ← eq i, hv] using hs

/-- The single-label hypothesis needed by the quantum purity theorem.
The only randomization assumptions are the four orbit properties and
normalization of the flag law. -/
theorem survival_encoded {U : Type} [Fintype U] (hb : 1 ≤ b) (hL : 2 ≤ L)
    (π : Positions L)
    {p : U → ℝ} {act : U → Equiv.Perm (Label b (2*L))} (law : OrbitLaw p act)
    (v : Input b L) (hv : v ≠ 0) :
    (∑ u, p u * (if v ∈ univ.image (pull (encoded π) (act u)) then 1 else 0)) ≤
      (1 + 1 / (2 ^ b : ℝ) ^ 2) / ((2 ^ b : ℝ) ^ (2*L) - 1) :=
  survival_bound hb hL (encoded_laws π (by omega)) law v hv

end Noncomputability.Survival
end
end

/- Noncomputability.LabelOrbit -/
section
/-! # Orbits of real Clifford labels

We work with the finite binary isometry group of q(u,v) = u · v.
A change of binary basis acts contragrediently on the phase label.
A controlled phase adds an alternating form to that label. These
operations and the interchange of shift and phase give an explicit
normal form for every nonzero label.
-/
noncomputable section
namespace Noncomputability.Survival

open Finset
variable {b m : ℕ}

/-- Over the binary field an additive permutation is linear. -/
def binaryIsometries (b m : ℕ) : Subgroup (Equiv.Perm (Label b m)) where
  carrier := {g | (∀ x y, g (x + y) = g x + g y) ∧ ∀ x, parity (g x) = parity x}
  one_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨fun x y => (congrArg f (hg.1 x y)).trans (hf.1 _ _),
      fun x => (hf.2 (g x)).trans (hg.2 x)⟩
  inv_mem' := by
    intro f hf
    constructor
    · intro x y
      change f.symm (x+y) = f.symm x + f.symm y
      apply f.injective
      rw [hf.1, f.apply_symm_apply, f.apply_symm_apply, f.apply_symm_apply]
    · intro x
      change parity (f.symm x) = parity x
      exact (hf.2 _).symm.trans (congrArg parity (f.apply_symm_apply x))

abbrev LabelGroup (b m : ℕ) := ↥(binaryIsometries b m)

instance labelGroupFintype (b m : ℕ) : Fintype (LabelGroup b m) :=
  Fintype.ofFinite _

theorem labelGroup_zero (g : LabelGroup b m) : g.val 0 = 0 := by
  have h := g.property.1 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem labelGroup_linear (g : LabelGroup b m) (c : ZMod 2) (x : Label b m) :
    g.val (c • x) = c • g.val x := by
  have h : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  rcases h c with rfl|rfl <;> simp [labelGroup_zero]

/-- The bilinear pairing between two strings of m words. -/
private def B (u v : Rows b m) : ZMod 2 := parity (u,v)

private theorem B_comm (x y : Rows b m) : B x y = B y x := by
  simp [B, parity, dot, mul_comm]

private theorem B_add (x y z : Rows b m) : B (x+y) z = B x z + B y z := by
  simp [B, parity, dot_add_left, sum_add_distrib]

private theorem B_add' (x y z : Rows b m) : B x (y+z) = B x y + B x z := by
  simp [B, parity, dot_add, sum_add_distrib]

private theorem B_smul (c : ZMod 2) (x y : Rows b m) : B (c • x) y = c * B x y := by
  simp [B, parity, dot, mul_sum, mul_assoc]

private theorem B_smul' (c : ZMod 2) (x y : Rows b m) : B x (c • y) = c * B x y := by
  rw [B_comm, B_smul, B_comm y x]

private theorem cancel_bit (x : ZMod 2) : x + x = 0 :=
  (congrArg (x + ·) (ZMod.neg_eq_self_mod_two x).symm).trans (add_neg_cancel _)

private theorem cancel_rows (x : Rows b m) : x + x = 0 :=
  funext fun _ => Sharing.word_add_self _

/-- The involutory binary row transformation with functional a and
direction t. Its inverse transpose interchanges a and t. -/
private def row (a t x : Rows b m) : Rows b m := x + B a x • t

private theorem row_add (a t x y : Rows b m) : row a t (x+y) = row a t x + row a t y := by
  rw [row, B_add', add_smul, row, row]
  ac_rfl

private theorem row_twice (a t : Rows b m) (h : B a t = 0) (x : Rows b m) :
    row a t (row a t x) = x := by
  simp only [row, B_add', B_smul', h, mul_zero, add_zero, add_assoc, cancel_rows]

private theorem row_pair (a t : Rows b m) (h : B a t = 0) (u v : Rows b m) :
    B (row a t u) (row t a v) = B u v := by
  rw [row, row, B_add, B_add', B_smul, B_add', B_smul', B_smul', B_comm t a, h,
    mul_zero, add_zero, B_comm u a, mul_comm (B t v), add_assoc, cancel_bit, add_zero]

private def changeBasis (a t : Rows b m) (h : B a t = 0) : LabelGroup b m := by
  let f (x : Label b m) := (row a t x.1, row t a x.2)
  have inv (x : Label b m) : f (f x) = x :=
    Prod.ext (row_twice a t h x.1) (row_twice t a ((B_comm t a).trans h) x.2)
  exact ⟨⟨f, f, inv, inv⟩, fun x y => Prod.ext (row_add a t x.1 y.1) (row_add t a x.2 y.2),
    fun x => row_pair a t h x.1 x.2⟩

/-- The alternating form of a controlled phase between the two linear
functionals a and t. -/
private def cross (a t x : Rows b m) : Rows b m := B a x • t + B t x • a

private theorem cross_add (a t x y : Rows b m) :
    cross a t (x+y) = cross a t x + cross a t y := by
  simp only [cross, B_add', add_smul]
  ac_rfl

private def phase (a t : Rows b m) : LabelGroup b m := by
  let f (x : Label b m) := (x.1, x.2 + cross a t x.1)
  have inv (x : Label b m) : f (f x) = x := by
    simp [f, add_assoc, cancel_rows]
  refine ⟨⟨f,f,inv,inv⟩, ?_, ?_⟩
  · intro x y
    change f (x+y) = f x + f y
    refine Prod.ext rfl ?_
    change x.2 + y.2 + cross a t (x.1+y.1) = (x.2 + cross a t x.1) + (y.2 + cross a t y.1)
    rw [cross_add]
    ac_rfl
  · intro x
    change B x.1 (x.2 + cross a t x.1) = B x.1 x.2
    rw [cross, B_add', B_add', B_smul', B_smul', B_comm x.1 t, B_comm x.1 a,
      mul_comm (B a x.1), cancel_bit, add_zero]

private def exchange (b m : ℕ) : LabelGroup b m :=
  ⟨Equiv.prodComm _ _, fun _ _ => rfl, fun x => B_comm x.2 x.1⟩

private def unitVector (i : Fin m) (j : Fin b) : Rows b m :=
  fun s t => if i = s then (if j = t then 1 else 0) else 0

private theorem B_unit (i : Fin m) (j : Fin b) (u : Rows b m) :
    B (unitVector i j) u = u i j := by
  simp [B, parity, dot, unitVector]

private theorem pivot (u : Rows b m) (hu : u ≠ 0) :
    ∃ i j, u i j = 1 := by
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := not_forall.mp (fun h => hu (funext h))
  obtain ⟨j,hj⟩ : ∃ j, u i j ≠ 0 := not_forall.mp (fun h => hi (funext h))
  have h : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  exact ⟨i,j,h _ hj⟩

/-- Pick a linear functional taking value one on u and on the target
unit vector. A single binary row transformation can then send u to e. -/
private theorem common_functional (e u : Rows b m) (he : B e e = 1) (hu : u ≠ 0) :
    ∃ a, B a u = 1 ∧ B a e = 1 := by
  obtain ⟨i,j,hij⟩ := pivot u hu
  let w := unitVector i j
  have hw : B w u = 1 := (B_unit i j u).trans hij
  by_cases h : B e u = 1
  · exact ⟨e,h,he⟩
  by_cases k : B w e = 1
  · exact ⟨w,hw,k⟩
  have z : ∀ c : ZMod 2, c ≠ 1 → c = 0 := by decide
  exact ⟨w+e, by rw [B_add, hw, z _ h, add_zero], by rw [B_add, z _ k, he, zero_add]⟩

private theorem normalize_shift (e : Rows b m) (he : B e e = 1)
    (u v : Rows b m) (hu : u ≠ 0) :
    ∃ g : LabelGroup b m, g.val (u,v) = (e, parity (u,v) • e) := by
  obtain ⟨a,ha,hb⟩ := common_functional e u he hu
  let t := u + e
  have h : B a t = 0 := by rw [show t = u+e from rfl, B_add', ha, hb, cancel_bit]
  let g := changeBasis a t h
  let w := row t a v
  have hg : g.val (u,v) = (e,w) := by
    change (row a t u, w) = (e,w)
    rw [row, ha, one_smul, show t = u + e from rfl, ← add_assoc, cancel_rows, zero_add]
  have hw : B e w = parity (u,v) :=
    (congrArg parity hg).symm.trans (g.property.2 _)
  refine ⟨phase e w * g, ?_⟩
  change (phase e w).val (g.val (u,v)) = _
  rw [hg]
  change (e, w + cross e w e) = _
  rw [cross, he, one_smul, ← add_assoc, cancel_rows, zero_add, B_comm w e, hw]

private theorem normalize_label (e : Rows b m) (he : B e e = 1)
    (z : Label b m) (hz : z ≠ 0) :
    ∃ g : LabelGroup b m, g.val z = (e, parity z • e) := by
  by_cases h : z.1 = 0
  · have hv : z.2 ≠ 0 := fun k => hz (Prod.ext h k)
    obtain ⟨g,hg⟩ := normalize_shift e he z.2 z.1 hv
    refine ⟨g * exchange b m, ?_⟩
    change g.val (z.2,z.1) = _
    rw [hg, show parity (z.2,z.1) = parity z from B_comm _ _]
  · exact normalize_shift e he z.1 z.2 h

/-- There is one orbit of nonzero labels at each fixed value of q.
The conclusion also holds vacuously when there are no bits. -/
theorem label_transitive (x y : Label b m) (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : parity x = parity y) : ∃ g : LabelGroup b m, g.val x = y := by
  obtain ⟨⟨i,j⟩⟩ : Nonempty (Fin m × Fin b) := by
    by_cases h : x.1 = 0
    · obtain ⟨i,j,_⟩ := pivot x.2 (fun k => hx (Prod.ext h k))
      exact ⟨(i,j)⟩
    · obtain ⟨i,j,_⟩ := pivot x.1 h
      exact ⟨(i,j)⟩
  let e := unitVector i j
  have he : B e e = 1 := by unfold e; rw [B_unit]; simp [unitVector]
  obtain ⟨f,hf⟩ := normalize_label e he x hx
  obtain ⟨g,hg⟩ := normalize_label e he y hy
  refine ⟨g⁻¹ * f, ?_⟩
  change g.val.symm (f.val x) = y
  rw [g.val.symm_apply_eq, hf, hp, hg]

/-- Uniform sampling from the finite binary isometry group has the
one-label transition law needed for the sharing estimate. -/
theorem label_orbit_law (b m : ℕ) :
    OrbitLaw (fun _ : LabelGroup b m => (Fintype.card (LabelGroup b m) : ℝ)⁻¹)
      (fun g => g.val) :=
  uniform_orbit_law (fun g : LabelGroup b m => g.val) (fun _ _ _ => rfl)
    labelGroup_zero (fun g => g.property.2) label_transitive

/-- Unconditional survival estimate for the binary label action. -/
theorem label_survival {L : ℕ} (hb : 1 ≤ b) (hL : 2 ≤ L) (π : Positions L)
    (v : Input b L) (hv : v ≠ 0) :
    (∑ g : LabelGroup b (2*L), (Fintype.card (LabelGroup b (2*L)) : ℝ)⁻¹ *
      (if v ∈ univ.image (pull (encoded π) g.val) then 1 else 0)) ≤
      (1 + 1 / (2 ^ b : ℝ) ^ 2) / ((2 ^ b : ℝ) ^ (2*L) - 1) :=
  survival_encoded hb hL π (label_orbit_law b (2*L)) v hv

end Noncomputability.Survival
end
end

/- Noncomputability.PauliForm -/
section
/-! Multiplication sign of the real Pauli matrices, with shifts first. -/
namespace Noncomputability.RealPauli
open Survival

def cross {b m : ℕ} (x y : Label b m) : ZMod 2 :=
  ∑ i, dot (x.2 i) (y.1 i)

end Noncomputability.RealPauli
end

/- Noncomputability.Signs -/
section
/-!
# Signs for lifting a binary isometry

The change in the multiplication sign of two Paulis is an alternating
bilinear form over the two-element field. A quadratic refinement gives
the individual Pauli signs needed for exact multiplication.
-/

noncomputable section
namespace Noncomputability.RealPauli
open Survival Finset

private theorem twice (x : ZMod 2) : x + x = 0 :=
  (by decide : ∀ u : ZMod 2, u + u = 0) x

/-- No choice of symplectic basis is needed. Add one basis direction at
a time, including the cross term with the old partial sum. -/
theorem refinement {V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [Module.Finite (ZMod 2) V] (D : V → V → ZMod 2)
    (left : ∀ x y z, D (x+y) z = D x z + D y z)
    (right : ∀ x y z, D x (y+z) = D x y + D x z)
    (diag : ∀ x, D x x = 0) :
    ∃ s : V → ZMod 2, s 0 = 0 ∧ ∀ x y, s (x+y) = s x + s y + D x y := by
  classical
  have symm (x y : V) : D x y = D y x := by
    have h := diag (x+y)
    rw [left,right,right,diag,diag,zero_add,add_zero] at h
    exact add_right_cancel (h.trans (twice _).symm)
  have zero (x : V) : D 0 x = 0 := by
    have h := left 0 0 x
    rw [zero_add,twice] at h
    exact h
  let e := Module.finBasis (ZMod 2) V
  let piece (i) (x : V) := e.repr x i • e i
  let part (I : Finset _) (x : V) := ∑ i ∈ I, piece i x
  have add (i) (x y : V) : piece i (x+y) = piece i x + piece i y := by
    simp [piece, add_smul]
  have partial_add (I) (x y : V) : part I (x+y) = part I x + part I y := by
    simp only [part, add, sum_add_distrib]
  have single (i) (x y : V) : D (piece i x) (piece i y) = 0 := by
    have cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    unfold piece
    rcases cases (e.repr x i) with hx|hx <;> rcases cases (e.repr y i) with hy|hy <;>
      simp [hx,hy,diag,zero,show ∀ u, D u 0 = 0 from fun u => (symm u 0).trans (zero u)]
  have partial_refinement (I : Finset _) :
      ∃ s : V → ZMod 2, ∀ x y, s (x+y) = s x + s y + D (part I x) (part I y) := by
    induction I using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun x y => by simp [part,diag]⟩
    | @insert i I hi ih =>
      obtain ⟨s,hs⟩ := ih
      refine ⟨fun x => s x + D (piece i x) (part I x), ?_⟩
      intro x y
      have split (z) : part (insert i I) z = piece i z + part I z := sum_insert hi
      dsimp only
      rw [hs, split, split, add, partial_add, left, left, right, right, right, right,
        single, symm (part I x) (piece i y)]
      abel
  obtain ⟨s,hs⟩ := partial_refinement univ
  have full (x y : V) : s (x+y) = s x + s y + D x y := by
    simpa only [part, piece, Module.Basis.sum_repr] using hs x y
  refine ⟨s, ?_, full⟩
  have h := full 0 0
  rwa [zero_add, twice, diag, zero_add] at h

variable {b m : ℕ}

theorem phase_correction (g : LabelGroup b m) :
    ∃ s : Label b m → ZMod 2, s 0 = 0 ∧ ∀ x y,
      s (x+y) + cross x y = s x + s y + cross (g.val x) (g.val y) := by
  let D := fun x y => cross (g.val x) (g.val y) + cross x y
  have left (x y z) : D (x+y) z = D x z + D y z := by
    simp only [D, g.property.1, cross, Prod.snd_add, Pi.add_apply, dot_add_left, sum_add_distrib]
    abel
  have right (x y z) : D x (y+z) = D x y + D x z := by
    simp only [D, g.property.1, cross, Prod.fst_add, Pi.add_apply, dot_add, sum_add_distrib]
    abel
  have eq (x : Label b m) : cross x x = parity x := by
    simp only [cross, parity, dot, mul_comm]
  have diag (x) : D x x = 0 := by
    unfold D
    rw [eq, eq, g.property.2, twice]
  obtain ⟨s,h0,hs⟩ := refinement D left right diag
  refine ⟨s,h0, fun x y => ?_⟩
  rw [hs]
  unfold D
  rw [add_assoc _ (cross (g.val x) (g.val y) + cross x y), add_assoc _ (cross x y), twice, add_zero]

end Noncomputability.RealPauli
end
end

/- Noncomputability.CyclicModel -/
section
/-! The array of shares, omission law and conditional receiver ensembles for Section II. -/

noncomputable section
namespace Noncomputability.Cyclic
open Finset

variable {n L : ℕ}

/-- A share is identified by the channel use and the index within that use. -/
abbrev Share (n L : ℕ) := Fin n × Fin (2 * L + 1)

/-- A string of omitted indices, with one entry per use. -/
abbrev Omission (n L : ℕ) := Fin n → Fin (2 * L + 1)

/-- The shares lost when the string of omissions is j. -/
def lost (j : Omission n L) : Finset (Share n L) :=
  univ.image fun i => (i, j i)

/-- Use the same offset at every site. This is a permutation on full strings. -/
def shift (n : ℕ) (t : Fin L) : Equiv.Perm (Omission n L) :=
  Equiv.addRight (fun _ => Fin.castLE (show L ≤ 2 * L + 1 by omega) t)

/-- The residual set after omitting all L groups simultaneously. -/
def remaining (j : Omission n L) : Finset (Share n L) :=
  (univ.biUnion fun t : Fin L => lost (shift n t j))ᶜ

/-- The exact hypothesis on a subset used in the complementary-share estimate. -/
def Balanced (T : Finset (Share n L)) : Prop :=
  ∀ i : Fin n, (univ.filter fun a => (i, a) ∈ T).card = L + 1

/-- Strong subadditivity for a real function on subsets of registers. -/
def Submodular {A : Type*} [DecidableEq A] (S : Finset A → ℝ) : Prop :=
  ∀ a b, S (a ∩ b) + S (a ∪ b) ≤ S a + S b

/-- Uniform mean of the entropy of the shares received. -/
def receiverMean (S : Finset (Share n L) → ℝ) : ℝ :=
  (∑ j : Omission n L, S (lost j)ᶜ) / Fintype.card (Omission n L)

/-- Average the entropy over a finite flag law, keeping each branch separate. -/
def flagMean {U : Type*} [Fintype U] (p : U → ℝ)
    (S : U → Finset (Share n L) → ℝ) (T : Finset (Share n L)) : ℝ :=
  ∑ u, p u * S u T

open QIT
section Quantum
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

/-- Basis strings restricted to a subset of the registers. -/
abbrev Words (D : Type) (s : Finset I) := ↥s → D

/-- Reorder the tensor factors, retaining the selected registers first. -/
def cut (D : Type) (s : Finset I) :
    (I → D) ≃ Words D s × Words D sᶜ where
  toFun f := (fun i => f i, fun i => f i)
  invFun p i := if h : i ∈ s then p.1 ⟨i, h⟩ else p.2 ⟨i, mem_compl.mpr h⟩
  left_inv f := by funext i; simp
  right_inv p := by
    apply Prod.ext <;> funext i
    · simp [i.property]
    · simp [mem_compl.mp i.property]

/-- Von Neumann entropy in bits after tracing out the complement of s. -/
def entropy (ρ : QIT.State (I → D)) (s : Finset I) : ℝ :=
  (ρ.reindex (cut D s)).marginalA.vonNeumann

end Quantum

open scoped NNReal

/-- The finite flag law p is independent of the uniform omission string. -/
def branchMean {n L : ℕ} {U : Type} [Fintype U] (p : U → ℝ)
    (g : U → Omission n L → ℝ) : ℝ :=
  (∑ j : Omission n L, ∑ u, p u * g u j) / Fintype.card (Omission n L)

variable {X Y D : Type} [Fintype X] [Fintype Y] [Fintype D] [DecidableEq D]

/-- Trace out precisely one chosen share at each use for each refinement. -/
def refinement (r : Y → ℝ≥0) (hr : ∑ y, r y = 1)
    (ρ : Y → QIT.State (Share n L → D)) (j : Omission n L) :
    QIT.Ensemble Y (Words D (lost j)ᶜ) where
  probs := r
  weights_sum := hr
  states y := ((ρ y).reindex (cut D (lost j)ᶜ)).marginalA

/-- Each message is encoded by a mixture over arbitrary joint share states.
The receiver's ensemble is conditional on the public flags. -/
def received (w : X → ℝ≥0) (hw : ∑ x, w x = 1)
    (r : X → Y → ℝ≥0) (hr : ∀ x, ∑ y, r x y = 1)
    (ρ : X → Y → QIT.State (Share n L → D)) (j : Omission n L) :
    QIT.Ensemble X (Words D (lost j)ᶜ) where
  probs := w
  weights_sum := hw
  states x := (refinement (r x) (hr x) (ρ x) j).averageState

end Noncomputability.Cyclic
end
end

/- Noncomputability.PurityModel -/
section
/-! # Pauli labels for the complementary-share estimate of Section II

The basis matrices need not be Hermitian. Signs from Clifford conjugation
drop out of the squared modulus of the coefficients.
-/
noncomputable section
namespace Noncomputability.Purity

open Noncomputability.Cyclic Nonadditivity Finset
open scoped Matrix

variable {n L : ℕ} {D I A V U W : Type}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype U] [Fintype W]

/-- The same positive trace-one matrix in the spectral purity library. -/
def density (ρ : QIT.State A) : Entropy.DensityMatrix A :=
  ⟨ρ.matrix, ρ.pos, ρ.trace_eq_one⟩

/-- The reduced joint state on the selected shares, in the order used
by the cyclic averaging theorem. -/
def reduced (ρ : QIT.State (I → D)) (T : Finset I) : QIT.State (Words D T) :=
  (ρ.reindex (cut D T)).marginalA

/-- Orthogonality and normalization of a full Pauli basis. -/
structure TraceBasis (P : V → Matrix A A ℂ) : Prop where
  card : Fintype.card V = Fintype.card A ^ 2
  gram : ∀ i j, ((P i)ᴴ * P j).trace = if i = j then (Fintype.card A : ℂ) else 0

/-- Independent public choices, possibly with different distributions. -/
def productLaw (p : Fin n → U → ℝ) (u : Fin n → U) : ℝ :=
  ∏ i, p i (u i)

/-- A selected output Pauli pulls back to one input label. The image
of this injection consists of the labels that survive the trace. -/
def survival (p : U → ℝ) (pull : U → W ↪ V) (v : V) : ℝ :=
  ∑ u, p u * (if v ∈ univ.image (pull u) then 1 else 0)

/-- The local survival bound in the manuscript with d = 2^b and 2^k = d^(2L). -/
def alpha (d : ℝ) (L : ℕ) : ℝ :=
  (1 + 1 / d ^ 2) / (d ^ (2 * L) - 1)

/-- Coefficient identity of the random encoding followed by the partial trace.
The input and the output here are both joint states over all n uses. -/
def Pullback (P : V → Matrix A A ℂ) (Q : (Fin n → W) → Matrix D D ℂ)
    (pull : Fin n → U → W ↪ V) (ρ : QIT.State (Fin n → A))
    (σ : (Fin n → U) → QIT.State D) : Prop :=
  ∀ u y, Complex.normSq ((σ u).matrix * Q y).trace =
    Complex.normSq (ρ.matrix * Moment.blockTensor (fun i => P (pull i (u i) (y i)))).trace

end Noncomputability.Purity
end
end

/- Noncomputability.RealPauli -/
section
/-!
# Real Pauli matrices on binary strings

Our convention is Xᵘ Zᵛ. The phase is evaluated on the column index
before the shift. The resulting real matrices are orthogonal, including
the skew-symmetric ones. Their Hilbert–Schmidt Gram matrix is diagonal.
-/

namespace Noncomputability.RealPauli
noncomputable section
open Survival Finset
open scoped Matrix

/-- The nontrivial complex character of the binary additive group. -/
def sign (t : ZMod 2) : ℂ := if t = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := by simp [sign]
@[simp] theorem sign_one : sign 1 = -1 := by simp [sign]

theorem sign_add (s t : ZMod 2) : sign (s+t) = sign s * sign t := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases two s with rfl|rfl <;> rcases two t with rfl|rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

@[simp] theorem sign_mul_self (t : ZMod 2) : sign t * sign t = 1 := by
  unfold sign
  split <;> simp

@[simp] theorem sign_star (t : ZMod 2) : star (sign t) = sign t := by
  unfold sign
  split <;> simp

@[simp] theorem sign_real (t : ZMod 2) : (sign t).im = 0 := by
  unfold sign
  split <;> simp

variable {b m : ℕ}

/-- Real Pauli matrix with shift z.1 and phase z.2. -/
def W (z : Label b m) : Matrix (Rows b m) (Rows b m) ℂ :=
  fun i j => if i = j + z.1 then sign (parity (z.2,j)) else 0

theorem W_apply (z : Label b m) (i j : Rows b m) :
    W z i j = if i = j + z.1 then sign (parity (z.2,j)) else 0 := rfl

theorem W_real (z : Label b m) (i j : Rows b m) : (W z i j).im = 0 := by
  unfold W
  split <;> simp

@[simp] theorem W_zero : W (0 : Label b m) = 1 := by
  ext i j
  simp [W, parity, dot, Matrix.one_apply]

private theorem pair_add (v x y : Rows b m) :
    parity (v,x+y) = parity (v,x) + parity (v,y) := by
  simp [parity, dot_add, sum_add_distrib]

private theorem pair_add_left (v w x : Rows b m) :
    parity (v+w,x) = parity (v,x) + parity (w,x) := by
  simp [parity, dot_add_left, sum_add_distrib]

private theorem rows_twice (u : Rows b m) : u + u = 0 :=
  funext fun _ => Sharing.word_add_self _

private theorem label_twice (z : Label b m) : z + z = 0 :=
  Prod.ext (rows_twice _) (rows_twice _)

/-- Moving the phase of x past the shift of y gives precisely `cross x y`. -/
theorem W_mul (x y : Label b m) : W x * W y = sign (cross x y) • W (x+y) := by
  ext i j
  rw [Matrix.mul_apply, sum_eq_single_of_mem (j + y.1) (mem_univ _)]
  · simp only [W_apply, if_true, Matrix.smul_apply, smul_eq_mul, Prod.fst_add,
      Prod.snd_add, add_assoc j, add_comm y.1 x.1, pair_add, pair_add_left, sign_add]
    change _ = sign (parity (x.2,y.1)) * _
    split <;> ring
  · intro k _ h
    rw [W_apply y, if_neg h, mul_zero]

theorem W_adjoint (z : Label b m) : (W z)ᴴ = sign (cross z z) • W z := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, W_apply, W_apply]
  by_cases h : i = j + z.1
  · subst i
    rw [add_assoc, rows_twice, add_zero, if_pos rfl, if_pos rfl,
      sign_star, pair_add, sign_add, mul_comm]
    rfl
  · have h' : j ≠ i + z.1 := by
      intro he
      exact h (by rw [he, add_assoc, rows_twice, add_zero])
    rw [if_neg h', if_neg h, star_zero, mul_zero]

theorem W_unitary (z : Label b m) : W z ∈ unitary (Matrix (Rows b m) (Rows b m) ℂ) := by
  rw [Unitary.mem_iff]
  simp only [Matrix.star_eq_conjTranspose, W_adjoint, Matrix.smul_mul, Matrix.mul_smul,
    W_mul, label_twice, W_zero, smul_smul, sign_mul_self, one_smul, and_self]

/-- A nonzero binary phase has zero sum by translation in one nonzero bit. -/
private theorem sum_character (v : Rows b m) (hv : v ≠ 0) :
    (∑ j : Rows b m, sign (parity (v,j))) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := not_forall.mp (fun h => hv (funext h))
  obtain ⟨a,ha⟩ : ∃ a, v i a ≠ 0 := not_forall.mp (fun h => hi (funext h))
  let e : Rows b m := fun s t => if i = s then (if a = t then 1 else 0) else 0
  have he : parity (v,e) = v i a := by simp [parity, dot, e]
  let f (j : Rows b m) := sign (parity (v,j))
  have pair (j : Rows b m) : f (j+e) + f j = 0 := by
    unfold f
    rw [pair_add, sign_add, he, show sign (v i a) = -1 by simp [sign, ha]]
    ring
  have hs := sum_congr (s₁ := univ) rfl (fun j _ => pair j)
  have eq : ∑ j, f (j+e) = ∑ j, f j := Equiv.sum_comp (Equiv.addRight e) f
  rw [sum_add_distrib, eq, sum_const_zero] at hs
  exact add_self_eq_zero.mp hs

theorem W_trace_zero (z : Label b m) (hz : z ≠ 0) : (W z).trace = 0 := by
  change (∑ j, W z j j) = 0
  by_cases h : z.1 = 0
  · have hv : z.2 ≠ 0 := fun k => hz (Prod.ext h k)
    simpa only [W_apply, h, add_zero, if_true] using sum_character z.2 hv
  · refine sum_eq_zero fun j _ => ?_
    have hne : j ≠ j + z.1 := fun he => h (add_left_cancel (he.symm.trans (add_zero j).symm))
    rw [W_apply, if_neg hne]

/-- Full trace basis for the coefficient and purity calculations. -/
theorem W_basis : Purity.TraceBasis (W (b := b) (m := m)) where
  card := by
    change Fintype.card (Rows b m × Rows b m) = Fintype.card (Rows b m) ^ 2
    rw [Fintype.card_prod, pow_two]
  gram x y := by
    by_cases h : x = y
    · subst y
      have hu : (W x)ᴴ * W x = 1 := (Unitary.mem_iff.mp (W_unitary x)).1
      rw [hu, Matrix.trace_one, if_pos rfl]
    · have hxy : x + y ≠ 0 := fun he => h (add_right_cancel (he.trans (label_twice y).symm))
      rw [W_adjoint, Matrix.smul_mul, W_mul, Matrix.trace_smul, Matrix.trace_smul,
        W_trace_zero _ hxy, smul_zero, smul_zero, if_neg h]

end
end Noncomputability.RealPauli
end

/- Noncomputability.SignedBasis -/
section
/-! # The signed permutation of the real Pauli basis -/

noncomputable section
namespace Noncomputability.RealPauli
open Survival Purity
open scoped Matrix

variable {b m : ℕ} (g : LabelGroup b m) (s : Label b m → ZMod 2)

def signed (x : Label b m) := sign (s x) • W (g.val x)

theorem signed_zero (h : s 0 = 0) : signed g s 0 = 1 := by
  simp [signed, h, labelGroup_zero]

theorem signed_basis : TraceBasis (signed g s) where
  card := (W_basis (b := b) (m := m)).card
  gram x y := by
    rw [signed, signed, Matrix.conjTranspose_smul, sign_star, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, W_basis.gram,
      smul_smul]
    simp only [g.val.injective.eq_iff]
    by_cases h : x = y
    · subst y
      rw [sign_mul_self, one_smul]
    · rw [if_neg h, smul_zero]

theorem signed_unitary (x : Label b m) : signed g s x ∈ unitary _ := by
  have h := Unitary.mem_iff.mp (W_unitary (g.val x))
  rw [Unitary.mem_iff]
  simp only [signed, star_smul, sign_star, smul_mul_assoc, mul_smul_comm, smul_smul,
    sign_mul_self, one_smul, h.1, h.2, and_self]

theorem signed_real (x : Label b m) (i j : Rows b m) : (signed g s x i j).im = 0 := by
  simp [signed, Complex.mul_im, W_real]

theorem signed_mul (hs : ∀ x y,
    s (x+y) + cross x y = s x + s y + cross (g.val x) (g.val y))
    (x y : Label b m) :
    signed g s x * signed g s y = sign (cross x y) • signed g s (x+y) := by
  simp only [signed, Matrix.smul_mul, Matrix.mul_smul, W_mul, g.property.1,
    smul_smul, ← sign_add]
  rw [add_comm (cross x y), hs, add_assoc, add_left_comm (s y) (s x)]

theorem sign_normSq (t : ZMod 2) : Complex.normSq (sign t) = 1 := by
  unfold sign
  split <;> simp

end Noncomputability.RealPauli
end
end

/- Noncomputability.Intertwiner -/
section
/-!
# A real unitary intertwining two trace bases

The two families have the same projective multiplication law. Averaging a
matrix unit against them cancels the phase. Orthogonality guarantees that
some average is nonzero, and completeness forces its square norm to be scalar.
-/

noncomputable section
namespace Noncomputability.Purity

open Finset
open scoped Matrix

variable {A V : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype V] [DecidableEq V]

/-- The trace Gram identity and dimension count imply completeness. -/
theorem TraceBasis.span {P : V → Matrix A A ℂ} (h : TraceBasis P) :
    Submodule.span ℂ (Set.range P) = ⊤ := by
  have hd : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hi : LinearIndependent ℂ P := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro f hf i
    have e := congrArg (fun B : Matrix A A ℂ ↦ ((P i)ᴴ * B).trace) hf
    simpa [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      h.gram, mul_ite, hd] using e
  apply hi.span_eq_top_of_card_eq_finrank'
  simp [Module.finrank_matrix, h.card, pow_two]

/-- The commutant of a full trace basis consists of scalar matrices. -/
theorem TraceBasis.commutant {P : V → Matrix A A ℂ} (h : TraceBasis P)
    (B : Matrix A A ℂ) (hb : ∀ i, P i * B = B * P i) :
    B ∈ Set.range (Matrix.scalar A) := by
  have comm (S : Matrix A A ℂ) : S * B = B * S := by
    have hs : S ∈ Submodule.span ℂ (Set.range P) := by rw [h.span]; exact Submodule.mem_top
    induction hs using Submodule.span_induction with
    | mem S hS => obtain ⟨i,rfl⟩ := hS; exact hb i
    | zero => simp
    | add U W _ _ hu hw => rw [add_mul, mul_add, hu, hw]
    | smul r U _ hu => rw [Matrix.smul_mul, Matrix.mul_smul, hu]
  exact Matrix.mem_range_scalar_iff_commute_single'.mpr fun i j ↦ comm _

variable (X Y : V → Matrix A A ℂ)

private def average (S : Matrix A A ℂ) : Matrix A A ℂ := ∑ i, Y i * S * (X i)ᴴ

/-- At each fixed row, the corresponding entries of the averages sum to
the dimension. Only the identity label has a nonzero trace. -/
private theorem average_nonzero [Zero V] (hX : TraceBasis X) (X0 : X 0 = 1) (Y0 : Y 0 = 1)
    (a : A) : ∃ b, average X Y (Matrix.single a b 1) a b ≠ 0 := by
  have tr (i : V) : (X i)ᴴ.trace = if i = 0 then (Fintype.card A : ℂ) else 0 := by
    simpa only [X0, Matrix.mul_one] using hX.gram i 0
  have entry (i : V) (b : A) :
      (Y i * Matrix.single a b (1 : ℂ) * (X i)ᴴ) a b = Y i a a * (X i)ᴴ b b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp
    · intro k _ hk
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have e : ∑ b, average X Y (Matrix.single a b 1) a b = (Fintype.card A : ℂ) := by
    simp only [average, Matrix.sum_apply, entry]
    rw [sum_comm]
    simp_rw [← Finset.mul_sum]
    change ∑ i, Y i a a * (X i)ᴴ.trace = _
    simp [tr, mul_ite, Y0]
  by_contra! hz
  have hd : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact hd (e.symm.trans (sum_eq_zero fun b _ ↦ hz b))

omit [Nonempty A] [DecidableEq V] in
private theorem average_real (Xr : ∀ i a b, (X i a b).im = 0)
    (Yr : ∀ i a b, (Y i a b).im = 0) (a b u v : A) :
    (average X Y (Matrix.single a b 1) u v).im = 0 := by
  have single (i j : A) : (Matrix.single a b (1 : ℂ) i j).im = 0 := by
    rw [Matrix.single_apply]
    split <;> simp
  simp only [average, Matrix.sum_apply, Matrix.mul_apply, Complex.im_sum, Complex.mul_im,
    Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im, Xr, Yr, single,
    neg_zero, zero_mul, mul_zero, add_zero, sum_const_zero]

omit [Nonempty A] [DecidableEq V] in
private theorem intertwines [AddCommGroup V] (Xu : ∀ i, X i ∈ unitary _)
    (c : V → V → ℂ) (hc : ∀ i j, Complex.normSq (c i j) = 1)
    (Xm : ∀ i j, X i * X j = c i j • X (i+j))
    (Ym : ∀ i j, Y i * Y j = c i j • Y (i+j))
    (S : Matrix A A ℂ) (j : V) :
    Y j * average X Y S = average X Y S * X j := by
  have e : Y j * average X Y S * (X j)ᴴ = average X Y S := by
    simp only [average, Matrix.mul_sum, Matrix.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft j) (fun i ↦ Y i * S * (X i)ᴴ))
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.coe_addLeft, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (X i)ᴴ, ← Matrix.conjTranspose_mul, Xm, Ym,
      Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.star_def, Complex.mul_conj, hc,
      Complex.ofReal_one, one_smul]
  have hj : (X j)ᴴ * X j = 1 := (Xu j).1
  calc
    _ = (Y j * average X Y S * (X j)ᴴ) * X j := by rw [Matrix.mul_assoc, hj, Matrix.mul_one]
    _ = _ := by rw [e]

private theorem scalar_norm (hY : TraceBasis Y)
    (Xu : ∀ i, X i ∈ unitary _) (Yu : ∀ i, Y i ∈ unitary _)
    (F : Matrix A A ℂ) (eqn : ∀ i, Y i * F = F * X i)
    (a b : A) (hab : F a b ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ F * Fᴴ = (r : ℂ) • (1 : Matrix A A ℂ) := by
  have comm (i : V) : Y i * (F * Fᴴ) = (F * Fᴴ) * Y i := by
    have hx : X i * (X i)ᴴ = 1 := (Xu i).2
    have hy : (Y i)ᴴ * Y i = 1 := (Yu i).1
    have adj : Fᴴ * Y i = X i * Fᴴ := by
      calc
        _ = X i * ((X i)ᴴ * Fᴴ) * Y i := by rw [← Matrix.mul_assoc, hx, Matrix.one_mul]
        _ = _ := by
          rw [← Matrix.conjTranspose_mul, ← eqn, Matrix.conjTranspose_mul,
            Matrix.mul_assoc, Matrix.mul_assoc, hy, Matrix.mul_one]
    rw [← Matrix.mul_assoc, eqn, Matrix.mul_assoc, ← adj, Matrix.mul_assoc]
  obtain ⟨μ,hμ⟩ := hY.commutant _ comm
  let r := ∑ j, Complex.normSq (F a j)
  have hr : 0 < r := sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨b,mem_univ b,Complex.normSq_pos.mpr hab⟩
  have e : μ = (r : ℂ) := by
    have he := congrArg (fun M : Matrix A A ℂ ↦ M a a) hμ
    simpa [Matrix.scalar_apply, Matrix.mul_apply, Complex.star_def, Complex.mul_conj,
      r, Complex.ofReal_sum] using he
  refine ⟨r,hr,?_⟩
  rw [← hμ, e, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- Two real unitary trace bases with the same unit-modulus multiplication
factors are conjugate by a single real unitary, with no residual signs. -/
theorem real_unitary_conjugacy [AddCommGroup V]
    (hX : TraceBasis X) (hY : TraceBasis Y) (X0 : X 0 = 1) (Y0 : Y 0 = 1)
    (Xu : ∀ i, X i ∈ unitary _) (Yu : ∀ i, Y i ∈ unitary _)
    (Xr : ∀ i a b, (X i a b).im = 0) (Yr : ∀ i a b, (Y i a b).im = 0)
    (c : V → V → ℂ) (hc : ∀ i j, Complex.normSq (c i j) = 1)
    (Xm : ∀ i j, X i * X j = c i j • X (i+j))
    (Ym : ∀ i j, Y i * Y j = c i j • Y (i+j)) :
    ∃ U : Matrix A A ℂ, U ∈ unitary _ ∧ (∀ a b, (U a b).im = 0) ∧
      ∀ i, U * X i * Uᴴ = Y i := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b,hab⟩ := average_nonzero X Y hX X0 Y0 a
  let F := average X Y (Matrix.single a b 1)
  have hF : ∀ i, Y i * F = F * X i := intertwines X Y Xu c hc Xm Ym _
  obtain ⟨r,hr,he⟩ := scalar_norm X Y hY Xu Yu F hF a b hab
  let t := (Real.sqrt r)⁻¹
  have ht : t * t * r = 1 := by
    rw [show t * t = r⁻¹ by unfold t; rw [← mul_inv, Real.mul_self_sqrt hr.le]]
    exact inv_mul_cancel₀ hr.ne'
  let U := (t : ℂ) • F
  have hu : U * Uᴴ = 1 := by
    unfold U
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, he,
      smul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ht, Complex.ofReal_one, one_smul]
  refine ⟨U, ⟨mul_eq_one_comm.mp hu, hu⟩, ?_, ?_⟩
  · intro i j
    simp [U, F, Complex.mul_im, average_real X Y Xr Yr]
  · intro i
    have e : U * X i = Y i * U := by rw [show U = (t : ℂ) • F from rfl,
      Matrix.smul_mul, Matrix.mul_smul, hF]
    rw [e, Matrix.mul_assoc, hu, Matrix.mul_one]

end Noncomputability.Purity
end
end

/- Noncomputability.ShortFlags -/
section
/-! # Rational compression of the label flags

We retain an affinely independent family of permutation matrices whose
rational convex combination is the original transition matrix. This
preserves every one-label transition, including the identity label.
-/
noncomputable section
namespace Noncomputability.Survival

open Finset

/-- Apply Carathéodory over the rationals, keeping indices in the original
sample space and numbering the selected indices by a finite interval. -/
private theorem compress {I G : Type} [Fintype I] [Fintype G] [Nonempty G] (f : G → I → ℚ) :
    ∃ (k : ℕ) (g : Fin k → G) (p : Fin k → ℚ),
      k ≤ Fintype.card I + 1 ∧ Function.Injective g ∧
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      ∀ j, (∑ i, p i * f (g i) j) = ∑ a, (Fintype.card G : ℚ)⁻¹ * f a j := by
  classical
  let avg := ∑ a, (Fintype.card G : ℚ)⁻¹ • f a
  have h : avg ∈ convexHull ℚ (Set.range f) := by
    apply (convex_convexHull ℚ (Set.range f)).sum_mem
    · exact fun _ _ => by positivity
    · simp [Fintype.card_ne_zero]
    · exact fun a _ => subset_convexHull ℚ _ (Set.mem_range_self a)
  obtain ⟨J,inst,z,w,subset,indep,pos,total,mean⟩ := eq_pos_convex_span_of_mem_convexHull h
  have hex (i : J) : ∃ a, f a = z i := subset (Set.mem_range_self i)
  choose g hg using hex
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J, g ∘ e, w ∘ e, ?_, ?_, fun i => pos (e i),
    (Equiv.sum_comp e w).trans total, ?_⟩
  · have dim := (vectorSpan ℚ (Set.range z)).finrank_le
    rw [Module.finrank_fintype_fun_eq_card] at dim
    exact indep.card_le_finrank_succ.trans (Nat.add_le_add_right dim _)
  · intro i j hij
    apply e.injective
    apply indep.injective
    rw [← hg, ← hg]
    exact congrArg f hij
  · intro j
    refine (Equiv.sum_comp e (fun i => w i * f (g i) j)).trans ?_
    simpa only [avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg] using congrFun mean j

private theorem pair_card (b m : ℕ) :
    Fintype.card (Label b m × Label b m) = 16 ^ (b*m) := by
  have rows : Fintype.card (Rows b m) = 2 ^ (b*m) := by
    simp [Rows, Sharing.Word, ZMod.card, pow_mul]
  have labels : Fintype.card (Label b m) = 4 ^ (b*m) := by
    rw [Fintype.card_prod, rows, ← mul_pow, show (2:ℕ)*2 = 4 by decide]
  rw [Fintype.card_prod, labels, ← mul_pow, show (4:ℕ)*4 = 16 by decide]

/-- The flag alphabet has at most 16^(bm)+1 elements. All weights are
strictly positive rationals and the transition probabilities agree exactly
with those under uniform sampling of the entire binary isometry group. -/
theorem exists_short_flags (b m : ℕ) :
    ∃ (k : ℕ) (g : Fin k → LabelGroup b m) (p : Fin k → ℚ),
      k ≤ 16 ^ (b*m) + 1 ∧ Function.Injective g ∧
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ v z, mass (fun i => (p i : ℝ)) (fun i => (g i).val) v z =
        mass (fun _ : LabelGroup b m => (Fintype.card (LabelGroup b m) : ℝ)⁻¹)
          (fun a => a.val) v z) ∧
      OrbitLaw (fun i => (p i : ℝ)) (fun i => (g i).val) := by
  let f (a : LabelGroup b m) (j : Label b m × Label b m) : ℚ :=
    if a.val j.1 = j.2 then 1 else 0
  obtain ⟨k,g,p,hk,inj,pos,total,eq⟩ := compress f
  rw [pair_card] at hk
  have trans (v z : Label b m) : mass (fun i => (p i : ℝ)) (fun i => (g i).val) v z =
      mass (fun _ : LabelGroup b m => (Fintype.card (LabelGroup b m) : ℝ)⁻¹)
        (fun a => a.val) v z := by
    simpa [mass, f, apply_ite (fun x : ℚ => (x : ℝ))] using congrArg (fun x : ℚ => (x : ℝ)) (eq (v,z))
  refine ⟨k, g, p, hk, inj, pos, total, trans, ?_⟩
  refine ⟨fun i => by exact_mod_cast (pos i).le, by exact_mod_cast total,
    fun i => labelGroup_zero (g i), fun i => (g i).property.2, ?_⟩
  intro v x y hx hy he
  rw [trans, trans]
  exact (label_orbit_law b m).flat v x y hx hy he

/-- A single compressed flag law works simultaneously for every selection
of L+1 shares and every nonidentity input label. -/
theorem short_flags_survival {b L : ℕ} (hb : 1 ≤ b) (hL : 2 ≤ L) :
    ∃ (k : ℕ) (g : Fin k → LabelGroup b (2*L)) (p : Fin k → ℚ),
      k ≤ 16 ^ (b*(2*L)) + 1 ∧ Function.Injective g ∧
      (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      OrbitLaw (fun i => (p i : ℝ)) (fun i => (g i).val) ∧
      ∀ (π : Positions L) (v : Input b L), v ≠ 0 →
        (∑ i, (p i : ℝ) * (if v ∈ univ.image (pull (encoded π) (g i).val) then 1 else 0)) ≤
          (1 + 1 / (2 ^ b : ℝ) ^ 2) / ((2 ^ b : ℝ) ^ (2*L) - 1) := by
  obtain ⟨k,g,p,hk,inj,pos,total,_,law⟩ := exists_short_flags b (2*L)
  exact ⟨k,g,p,hk,inj,pos,total,law,fun π => survival_encoded hb hL π law⟩

end Noncomputability.Survival
end
end

/- Noncomputability.Clifford -/
section
/-! # Lifting the compressed label law to real unitaries -/
noncomputable section
namespace Noncomputability.RealPauli
open Survival Purity Finset
open scoped Matrix

variable {b m : ℕ}

abbrev Register (b m : ℕ) := Matrix (Rows b m) (Rows b m) ℂ

/-- Every additive isometry of the binary quadratic form is realized
on the entire Pauli basis by conjugation by a single real unitary. -/
theorem real_clifford (g : LabelGroup b m) :
    ∃ (U : unitary (Register b m)) (s : Label b m → ZMod 2),
      (∀ i j, (U.val i j).im = 0) ∧
      ∀ x, U.val * W x * U.valᴴ = sign (s x) • W (g.val x) := by
  obtain ⟨s, h0, hs⟩ := phase_correction g
  obtain ⟨U, hu, hr, he⟩ := real_unitary_conjugacy W (signed g s)
    W_basis (signed_basis g s) W_zero (signed_zero g s h0)
    W_unitary (signed_unitary g s) W_real (signed_real g s)
    (fun x y => sign (cross x y)) (fun _ _ => sign_normSq _) W_mul (signed_mul g s hs)
  exact ⟨⟨U, hu⟩, s, hr, he⟩

/-- In the Heisenberg picture the inverse label permutation occurs. -/
theorem undo {U : unitary (Register b m)} {g : LabelGroup b m} {s : Label b m → ZMod 2}
    (h : ∀ x, U.val * W x * U.valᴴ = sign (s x) • W (g.val x))
    (y : Label b m) :
    U.valᴴ * W y * U.val = sign (s (g.val.symm y)) • W (g.val.symm y) := by
  have e := h (g.val.symm y)
  rw [Equiv.apply_symm_apply] at e
  have hu : U.valᴴ * U.val = 1 := U.property.1
  have he : sign (s (g.val.symm y)) • (U.valᴴ * W y * U.val) = W (g.val.symm y) := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← e, Matrix.mul_assoc,
      Matrix.mul_assoc _ U.valᴴ, hu, Matrix.mul_one, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  rw [← he, smul_smul, sign_mul_self, one_smul]

/-- A short family of real unitaries with one common orbit law for
all labels. The weights are exact rationals. -/
theorem short_cliffords (b m : ℕ) :
    ∃ (k : ℕ) (g : Fin k → LabelGroup b m) (p : Fin k → ℚ)
      (U : Fin k → unitary (Register b m)) (s : Fin k → Label b m → ZMod 2),
      k ≤ 16 ^ (b*m) + 1 ∧ Function.Injective g ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      OrbitLaw (fun i => (p i : ℝ)) (fun i => (g i).val) ∧
      (∀ i a c, ((U i).val a c).im = 0) ∧
      ∀ i x, (U i).val * W x * (U i).valᴴ = sign (s i x) • W ((g i).val x) := by
  obtain ⟨k, g, p, hk, inj, pos, total, _, law⟩ := exists_short_flags b m
  choose U s hr he using fun i => real_clifford (g i)
  exact ⟨k,g,p,U,s,hk,inj,pos,total,law,hr,he⟩

end Noncomputability.RealPauli
end
end


