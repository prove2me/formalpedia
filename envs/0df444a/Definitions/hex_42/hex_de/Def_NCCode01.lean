-- Prove2me | Definitions.hex_42.hex_de.Def_NCCode01
-- name    : NCCode01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:14:31.911474+00:00
-- url     : https://prove2.me/theorems/42def31d-71a8-5a4b-8fe7-cfa26ee49b3b
-- title:
--   Rational inputs and finite entropy evaluations
-- statement:
--   Finite matrices and probability lists are encoded by integers. Approximation and continuity of the entropy expressions permit strict inequalities about optimized channel information to be tested on a dense set of rational data.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Positivity.RationalMatrix, Positivity.Evaluate, Positivity.Density, Positivity.Entropy.

import Definitions.hex_fe.hex_b4.Def_NCSharing02
import Definitions.hex_e2.hex_6b.Def_NCModel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions

/- Positivity.RationalMatrix -/
section
/-!
# Exact matrix moments for entropy bounds

The machine takes a dimension and a finite table. Every complex rational has
independent signed real and imaginary fractions. A missing entry decodes as
zero, so the arithmetic is total on all input codes. Neither positivity nor a
normalization promise is needed to compute the moments.
-/

namespace CapacityPositivity.RationalMatrix
open Noncomputability

abbrev Gaussian := Fraction × Fraction
abbrev Table := List (List Gaussian)
abbrev Input := ℕ × Table

def zero : Gaussian := ((0,0,0), (0,0,0))
def one : Gaussian := ((1,0,0), (0,0,0))

def add (x y : Gaussian) : Gaussian := (x.1.plus y.1, x.2.plus y.2)
def neg (x : Gaussian) : Gaussian := (x.1.flip, x.2.flip)
def conj (x : Gaussian) : Gaussian := (x.1, x.2.flip)
def mul (x y : Gaussian) : Gaussian :=
  ((x.1.times y.1).plus (x.2.times y.2).flip, (x.1.times y.2).plus (x.2.times y.1))

noncomputable def eval (x : Gaussian) : ℂ := ⟨x.1.val, x.2.val⟩

theorem val_times (x y : Fraction) : (x.times y).val = x.val * y.val := by
  simp only [Fraction.val, Fraction.rat_times, Rat.cast_mul]

@[simp] theorem eval_zero : eval zero = 0 := by
  apply Complex.ext <;> simp [eval, zero, Fraction.val_eq]

@[simp] theorem eval_one : eval one = 1 := by
  apply Complex.ext <;> simp [eval, one, Fraction.val_eq]

@[simp] theorem eval_add (x y : Gaussian) : eval (add x y) = eval x + eval y := by
  apply Complex.ext <;> simp [eval, add, Fraction.val_plus]

@[simp] theorem eval_neg (x : Gaussian) : eval (neg x) = -eval x := by
  apply Complex.ext <;> simp [eval, neg, Fraction.val_flip]

@[simp] theorem eval_conj (x : Gaussian) : eval (conj x) = star (eval x) := by
  apply Complex.ext <;> simp [eval, conj, Fraction.val_flip]

@[simp] theorem eval_mul (x y : Gaussian) : eval (mul x y) = eval x * eval y := by
  apply Complex.ext <;>
    simp [eval, mul, Fraction.val_plus, Fraction.val_flip, val_times, sub_eq_add_neg]

def total (n : ℕ) (f : ℕ → Gaussian) : Gaussian :=
  Nat.rec (motive := fun _ => Gaussian) zero (fun i acc => add acc (f i)) n

theorem eval_total (n : ℕ) (f : ℕ → Gaussian) :
    eval (total n f) = ∑ i : Fin n, eval (f i) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show total (n+1) f = add (total n f) (f n) from rfl, eval_add, ih]
    rfl

def entry (t : Table) (i j : ℕ) := (t.getD i []).getD j zero

noncomputable def matrix (n : ℕ) (t : Table) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => eval (entry t i j)

def pack (n : ℕ) (f : ℕ → ℕ → Gaussian) : Table :=
  (List.range n).map fun i => (List.range n).map fun j => f i j

def product (n : ℕ) (a b : Table) : Table :=
  pack n fun i j => total n fun k => mul (entry a i k) (entry b k j)

def complement (s : Input) : Table :=
  pack s.1 fun i j => add (if i = j then one else zero) (neg (entry s.2 i j))

/-- Right multiplication by `1 - X` once per step, starting from `X`. -/
def iterate (s : Input) (k : ℕ) : Table :=
  Nat.rec (motive := fun _ => Table) s.2 (fun _ t => product s.1 t (complement s)) k

def moment (s : Input) (k : ℕ) : Gaussian :=
  total s.1 fun i => entry (iterate s (k+1)) i i

/-- The first `r` terms of the entropy series in nats. -/
def entropySum (s : Input) (r : ℕ) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) (0,0,0)
    (fun k acc => acc.plus ((moment s k).1.times (1,0,k))) r

theorem entry_pack (n : ℕ) (f : ℕ → ℕ → Gaussian) (i j : Fin n) :
    entry (pack n f) i j = f i j := by
  simp [entry, pack, List.getD_eq_getElem?_getD, i.isLt, j.isLt]

theorem matrix_product (n : ℕ) (a b : Table) :
    matrix n (product n a b) = matrix n a * matrix n b := by
  ext i j : 1
  simp only [matrix, Matrix.of_apply, product, entry_pack, eval_total, eval_mul, Matrix.mul_apply]

theorem matrix_complement (n : ℕ) (t : Table) :
    matrix n (complement (n,t)) = 1 - matrix n t := by
  ext i j : 1
  simp only [matrix, Matrix.of_apply, complement, entry_pack, eval_add, eval_neg,
    Matrix.sub_apply, Matrix.one_apply, sub_eq_add_neg]
  by_cases h : i = j
  · simp [h]
  · simp [h, Fin.val_ne_of_ne h]

theorem matrix_iterate (n : ℕ) (t : Table) (k : ℕ) :
    matrix n (iterate (n,t) k) = matrix n t * (1 - matrix n t) ^ k := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    change matrix n (product n (iterate (n,t) k) (complement (n,t))) = _
    rw [matrix_product, ih, matrix_complement, mul_assoc, pow_succ]

theorem eval_moment (n : ℕ) (t : Table) (k : ℕ) :
    eval (moment (n,t) k) = (matrix n t * (1 - matrix n t) ^ (k + 1)).trace := by
  rw [← matrix_iterate, moment, eval_total]
  rfl

theorem val_entropySum (n : ℕ) (t : Table) (r : ℕ) :
    (entropySum (n,t) r).val = ∑ k ∈ Finset.range r,
      (matrix n t * (1 - matrix n t) ^ (k+1)).trace.re / (k + 1 : ℝ) := by
  induction r with
  | zero => simp [entropySum, Fraction.val_eq]
  | succ r ih =>
    change ((entropySum (n,t) r).plus ((moment (n,t) r).1.times (1,0,r))).val = _
    have hm : (moment (n,t) r).1.val = (matrix n t * (1 - matrix n t) ^ (r+1)).trace.re :=
      congrArg Complex.re (eval_moment n t r)
    rw [Fraction.val_plus, val_times, ih, hm, Finset.sum_range_succ]
    simp [Fraction.val_eq, div_eq_mul_inv]

section
open Primrec

variable {α : Type} [Primcodable α]

theorem add_rec : Primrec₂ add :=
  (Fraction.plus_rec.comp (fst.comp fst) (fst.comp snd)).pair
    (Fraction.plus_rec.comp (snd.comp fst) (snd.comp snd))

theorem neg_rec : Primrec neg :=
  (Fraction.flip_rec.comp fst).pair (Fraction.flip_rec.comp snd)

theorem conj_rec : Primrec conj := fst.pair (Fraction.flip_rec.comp snd)

theorem mul_rec : Primrec₂ mul :=
  (Fraction.plus_rec.comp (Fraction.times_rec.comp (fst.comp fst) (fst.comp snd))
    (Fraction.flip_rec.comp (Fraction.times_rec.comp (snd.comp fst) (snd.comp snd)))).pair
    (Fraction.plus_rec.comp (Fraction.times_rec.comp (fst.comp fst) (snd.comp snd))
      (Fraction.times_rec.comp (snd.comp fst) (fst.comp snd)))

theorem total_rec {n : α → ℕ} {f : α → ℕ → Gaussian} (hn : Primrec n)
    (hf : Primrec₂ f) : Primrec fun a => total (n a) (f a) :=
  nat_rec' (β := Gaussian) (h := fun a v => add v.2 (f a v.1)) hn (const zero)
    (add_rec.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

theorem entry_rec {t : α → Table} {i j : α → ℕ} (ht : Primrec t) (hi : Primrec i)
    (hj : Primrec j) : Primrec fun a => entry (t a) (i a) (j a) :=
  (list_getD zero).comp ((list_getD []).comp ht hi) hj

theorem pack_rec {n : α → ℕ} {f : α → ℕ → ℕ → Gaussian} (hn : Primrec n)
    (hf : Primrec fun a : (α × ℕ) × ℕ => f a.1.1 a.1.2 a.2) :
    Primrec fun a => pack (n a) (f a) :=
  list_map (list_range.comp hn) (list_map (list_range.comp (hn.comp fst)) hf.to₂).to₂

theorem product_rec {n : α → ℕ} {a b : α → Table} (hn : Primrec n) (ha : Primrec a)
    (hb : Primrec b) : Primrec fun x => product (n x) (a x) (b x) := by
  unfold product
  refine pack_rec hn ?_
  refine total_rec (hn.comp (fst.comp fst)) ?_
  exact (mul_rec.comp
    (entry_rec (ha.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) snd)
    (entry_rec (hb.comp (fst.comp (fst.comp fst))) snd (snd.comp fst))).to₂

theorem complement_rec : Primrec complement := by
  unfold complement
  refine pack_rec fst ?_
  exact add_rec.comp (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd) (const one) (const zero))
    (neg_rec.comp (entry_rec (snd.comp (fst.comp fst)) (snd.comp fst) snd))

theorem iterate_rec : Primrec₂ iterate :=
  nat_rec (g := fun (s : Input) u => product s.1 u.2 (complement s)) snd
    (product_rec (fst.comp fst) (snd.comp snd) (complement_rec.comp fst)).to₂

theorem moment_rec : Primrec₂ moment := by
  change Primrec (fun p : Input × ℕ => moment p.1 p.2)
  unfold moment
  refine total_rec (fst.comp fst) ?_
  exact (entry_rec (iterate_rec.comp (fst.comp fst) (succ.comp (snd.comp fst))) snd snd).to₂

theorem entropySum_rec : Primrec₂ entropySum :=
  nat_rec (g := fun s v => Fraction.plus v.2 ((moment s v.1).1.times (1,0,v.1))) (const (0,0,0))
    (Fraction.plus_rec.comp (snd.comp snd) (Fraction.times_rec.comp
      (fst.comp (moment_rec.comp fst (fst.comp snd)))
      ((const 1).pair ((const 0).pair (fst.comp snd))))).to₂

end

/-- Every complex matrix with rational coordinates has a finite table, and conversely. -/
theorem table_iff {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (∃ t, matrix n t = X) ↔
      ∀ i j, ∃ a b : ℚ, (X i j).re = (a : ℝ) ∧ (X i j).im = (b : ℝ) := by
  constructor
  · rintro ⟨t, rfl⟩ i j
    exact ⟨(entry t i j).1.rat, (entry t i j).2.rat, rfl, rfl⟩
  · intro h
    have hex (i j : Fin n) : ∃ u : Gaussian, eval u = X i j := by
      obtain ⟨a, b, ha, hb⟩ := h i j
      obtain ⟨u, rfl⟩ := Fraction.rat_surjective a
      obtain ⟨v, rfl⟩ := Fraction.rat_surjective b
      exact ⟨(u,v), Complex.ext ha.symm hb.symm⟩
    choose f hf using hex
    refine ⟨List.ofFn fun i => List.ofFn fun j => f i j, ?_⟩
    ext i j : 1
    simp [matrix, entry, List.getD_eq_getElem?_getD, hf]

/-- One primitive recursive procedure computes the full complex trace for
every matrix dimension and exponent. -/
theorem primitive_moment :
    ∃ m : Input → ℕ → Gaussian, Primrec₂ m ∧ ∀ n t k,
      eval (m (n,t) k) = (matrix n t * (1 - matrix n t) ^ (k+1)).trace :=
  ⟨moment, moment_rec, eval_moment⟩

/-- The real part of the weighted sum also has a uniform exact fraction code. -/
theorem primitive_entropySum :
    ∃ f : Input → ℕ → Fraction, Primrec₂ f ∧ ∀ n t r,
      (f (n,t) r).val = ∑ k ∈ Finset.range r,
        (matrix n t * (1 - matrix n t) ^ (k+1)).trace.re / (k + 1 : ℝ) :=
  ⟨entropySum, entropySum_rec, val_entropySum⟩

end CapacityPositivity.RationalMatrix
end

/- Positivity.Evaluate -/
section
/-!
# Rational evaluation from the given Choi table

A nonzero amplitude table gives an input state by Gram normalization. The
receiver and joint calculations accept the state table directly, so they also
apply to the mean of an ensemble without taking a rational square root.

The joint calculation returns a product of the Choi matrix and a transposed
input factor. It need not be Hermitian. Its purpose is to compute traces of
powers in receiver-reference order.
-/

namespace CapacityPositivity.Evaluate

open Noncomputability RationalMatrix
open scoped Matrix

/-- Exact reciprocal of a signed fraction, including the conventional inverse of zero. -/
def inverse (q : Fraction) : Fraction :=
  if q.2.1 < q.1 then (q.2.2 + 1, 0, q.1 - q.2.1 - 1)
  else if q.1 < q.2.1 then (0, q.2.2 + 1, q.2.1 - q.1 - 1)
  else (0,0,0)

def real (q : Fraction) : Gaussian := (q, (0,0,0))

def adjoint (s : Input) : Table :=
  pack s.1 fun i j => conj (entry s.2 j i)

def gram (s : Input) : Table := product s.1 s.2 (adjoint s)

def mass (s : Input) : Fraction :=
  (total s.1 fun i => entry (gram s) i i).1

def normalize (s : Input) : Table :=
  pack s.1 fun i j => mul (real (inverse (mass s))) (entry (gram s) i j)

/-- The Choi action on a given input matrix, indexed by the output basis. -/
def receiver (s : MatrixCode) (t : Table) : Table :=
  pack s.2.1 fun x y => total s.1 fun i => total s.1 fun j =>
    mul (entry t i j) (real (s.entry i x j y))

/-- The trace surrogate, indexed by pairs (receiver, reference) in that order. -/
def joint (s : MatrixCode) (t : Table) : Table :=
  pack (s.2.1 * s.1) fun p q => total s.1 fun b =>
    mul (real (s.entry (p % s.1) (p / s.1) b (q / s.1))) (entry t (q % s.1) b)

theorem val_inverse (q : Fraction) : (inverse q).val = q.val⁻¹ := by
  obtain ⟨a,b,c⟩ := q
  simp only [inverse, Fraction.val_eq, inv_div]
  split
  next h =>
    have hs : (↑(a - b - 1) : ℝ) + 1 = (a : ℝ) - b := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_sub h.le]
    simp [hs]
  next h =>
    split
    next h' =>
      have hs : (↑(b - a - 1) : ℝ) + 1 = (b : ℝ) - a := by
        rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_sub h'.le]
      simp only [hs, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_sub]
      rw [neg_div, ← div_neg, neg_sub]
    next h' =>
      have : a = b := by omega
      simp [this]

theorem eval_real (q : Fraction) : eval (real q) = (q.val : ℂ) := by
  apply Complex.ext
  · rfl
  · change Fraction.val (0,0,0) = 0
    simp [Fraction.val_eq]

theorem matrix_adjoint (n : ℕ) (t : Table) :
    matrix n (adjoint (n,t)) = (matrix n t)ᴴ := by
  ext i j : 1
  simp only [adjoint, matrix, Matrix.of_apply, entry_pack, eval_conj, Matrix.conjTranspose_apply]

theorem matrix_gram (n : ℕ) (t : Table) :
    matrix n (gram (n,t)) = matrix n t * (matrix n t)ᴴ := by
  rw [gram, matrix_product, matrix_adjoint]

theorem val_mass (n : ℕ) (t : Table) :
    (mass (n,t)).val = (matrix n t * (matrix n t)ᴴ).trace.re := by
  rw [← matrix_gram]
  exact congrArg Complex.re (eval_total n (fun i => entry (gram (n,t)) i i))

theorem matrix_normalize (n : ℕ) (t : Table) :
    matrix n (normalize (n,t)) =
      ((((matrix n t * (matrix n t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (matrix n t * (matrix n t)ᴴ) := by
  rw [← val_mass, ← matrix_gram]
  ext i j : 1
  simp only [matrix, Matrix.of_apply, normalize, entry_pack, eval_mul, eval_real,
    val_inverse, Matrix.smul_apply, smul_eq_mul]

variable {s : MatrixCode} {N : Channel}

private theorem channel_expansion (N : Channel) (X : Matrix (Fin N.input) (Fin N.input) ℂ)
    (x y : Fin N.output) :
    N.kraus.map X x y = ∑ i, ∑ j, X i j * N.choi (i,x) (j,y) := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add X Y hX hY =>
    simp only [Nonadditivity.Channels.KrausChannel.map_add, Matrix.add_apply,
      hX, hY, add_mul, Finset.sum_add_distrib]
  | h_std_basis i j c =>
    have he : Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [he, N.kraus.map_smul]
    rw [Finset.sum_eq_single i]
    · simp [Matrix.single_apply, Channel.choi]
    · intro a _ ha
      simp [Ne.symm ha]
    · simp

private theorem entry_choi (h : Encodes s N) (i j : Fin N.input) (x y : Fin N.output) :
    eval (real (s.entry i x j y)) = N.choi (i,x) (j,y) := by
  rw [eval_real, Fraction.val, Complex.ofReal_ratCast]
  exact (h.entry i j x y).symm

theorem matrix_receiver (h : Encodes s N) (t : Table) :
    matrix N.output (receiver s t) = N.kraus.map (matrix N.input t) := by
  ext x y : 1
  rw [channel_expansion]
  simp only [receiver, h.dims.1, h.dims.2, matrix, Matrix.of_apply,
    entry_pack, eval_total, eval_mul, entry_choi h]

theorem matrix_joint (h : Encodes s N) (t : Table) (x y : Fin N.output) (i j : Fin N.input) :
    matrix (N.output * N.input) (joint s t) (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) =
      ∑ b : Fin N.input, N.choi (i,x) (b,y) * matrix N.input t j b := by
  simp only [joint, h.dims.1, h.dims.2, matrix, Matrix.of_apply, entry_pack, eval_total, eval_mul]
  have div (u : Fin N.output) (v : Fin N.input) :
      (finProdFinEquiv (u,v)).val / N.input = u.val :=
    congrArg (fun p => p.1.val) (finProdFinEquiv.symm_apply_apply (u,v))
  have mod (u : Fin N.output) (v : Fin N.input) :
      (finProdFinEquiv (u,v)).val % N.input = v.val :=
    congrArg (fun p => p.2.val) (finProdFinEquiv.symm_apply_apply (u,v))
  simp only [div, mod, entry_choi h]

section
open Primrec

theorem inverse_rec : Primrec inverse := by
  have a : Primrec fun x : Fraction => x.1 := fst
  have b : Primrec fun x : Fraction => x.2.1 := fst.comp snd
  have c : Primrec fun x : Fraction => x.2.2 + 1 := succ.comp (snd.comp snd)
  exact Primrec.ite (nat_lt.comp b a)
    (c.pair ((const 0).pair (nat_sub.comp (nat_sub.comp a b) (const 1))))
    (Primrec.ite (nat_lt.comp a b)
      ((const 0).pair (c.pair (nat_sub.comp (nat_sub.comp b a) (const 1))))
      (const (0,0,0)))

theorem real_rec : Primrec real := Primrec.id.pair (const (0,0,0))

theorem adjoint_rec : Primrec adjoint := by
  unfold adjoint
  refine pack_rec fst ?_
  exact conj_rec.comp (entry_rec (snd.comp (fst.comp fst)) snd (snd.comp fst))

theorem gram_rec : Primrec gram := product_rec fst snd adjoint_rec

theorem mass_rec : Primrec mass := by
  unfold mass
  refine Primrec.comp fst ?_
  refine total_rec fst ?_
  exact (entry_rec (gram_rec.comp fst) snd snd).to₂

theorem normalize_rec : Primrec normalize := by
  unfold normalize
  refine pack_rec fst ?_
  exact mul_rec.comp (real_rec.comp (inverse_rec.comp (mass_rec.comp (fst.comp fst))))
    (entry_rec (gram_rec.comp (fst.comp fst)) (snd.comp fst) snd)

theorem receiver_rec : Primrec₂ receiver := by
  change Primrec fun z : MatrixCode × Table => receiver z.1 z.2
  unfold receiver
  refine pack_rec (fst.comp (snd.comp fst)) ?_
  let B := ((MatrixCode × Table) × ℕ) × ℕ
  have hs : Primrec fun a : B => a.1.1.1 := fst.comp (fst.comp fst)
  have ht : Primrec fun a : B => a.1.1.2 := snd.comp (fst.comp fst)
  refine total_rec (fst.comp hs) ?_
  apply Primrec₂.mk
  refine total_rec (fst.comp (hs.comp fst)) ?_
  exact (mul_rec.comp (entry_rec (ht.comp (fst.comp fst)) (snd.comp fst) snd)
    (real_rec.comp (MatrixCode.entry_rec (hs.comp (fst.comp fst))
      (snd.comp fst) (snd.comp (fst.comp (fst.comp fst))) snd
      (snd.comp (fst.comp fst))))).to₂

theorem joint_rec : Primrec₂ joint := by
  change Primrec fun z : MatrixCode × Table => joint z.1 z.2
  unfold joint
  refine pack_rec (nat_mul.comp (fst.comp (snd.comp fst)) (fst.comp fst)) ?_
  let B := ((MatrixCode × Table) × ℕ) × ℕ
  have hs : Primrec fun a : B => a.1.1.1 := fst.comp (fst.comp fst)
  have ht : Primrec fun a : B => a.1.1.2 := snd.comp (fst.comp fst)
  have hp : Primrec fun a : B × ℕ => a.1.1.2 := snd.comp (fst.comp fst)
  have hq : Primrec fun a : B × ℕ => a.1.2 := snd.comp fst
  have hd : Primrec fun a : B × ℕ => a.1.1.1.1.1 := fst.comp (hs.comp fst)
  refine total_rec (fst.comp hs) ?_
  exact (mul_rec.comp (real_rec.comp (MatrixCode.entry_rec (hs.comp fst)
    (nat_mod.comp hp hd) (nat_div.comp hp hd) snd (nat_div.comp hq hd)))
    (entry_rec (ht.comp fst) (nat_mod.comp hq hd) snd)).to₂

end

/-- The squared norm and normalized input can both be computed from the amplitudes. -/
theorem primitive_normalize :
    ∃ (m : Input → Fraction) (f : Input → Table), Primrec m ∧ Primrec f ∧ ∀ n t,
      (m (n,t)).val = (matrix n t * (matrix n t)ᴴ).trace.re ∧
      matrix n (f (n,t)) =
        ((((matrix n t * (matrix n t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (matrix n t * (matrix n t)ᴴ) :=
  ⟨mass, normalize, mass_rec, normalize_rec, fun n t => ⟨val_mass n t, matrix_normalize n t⟩⟩

/-- One uniform algorithm handles every real rational Choi code. -/
theorem primitive_receiver :
    ∃ f : MatrixCode → Table → Table, Primrec₂ f ∧ ∀ (s : MatrixCode) (N : Channel),
      Encodes s N → ∀ t, matrix N.output (f s t) = N.kraus.map (matrix N.input t) :=
  ⟨receiver, receiver_rec, fun _ _ h => matrix_receiver h⟩

/-- The joint trace surrogate needs only the Choi code and the state table. -/
theorem primitive_joint :
    ∃ f : MatrixCode → Table → Table, Primrec₂ f ∧ ∀ (s : MatrixCode) (N : Channel),
      Encodes s N → ∀ t (x y : Fin N.output) (i j : Fin N.input),
        matrix (N.output * N.input) (f s t) (finProdFinEquiv (x,i)) (finProdFinEquiv (y,j)) =
          ∑ b : Fin N.input, N.choi (i,x) (b,y) * matrix N.input t j b :=
  ⟨joint, joint_rec, fun _ _ h => matrix_joint h⟩

end CapacityPositivity.Evaluate
end

/- Positivity.Density -/
section
/-!
# Rational approximants to inputs and finite ensembles

Approximate a square root of the input entrywise, form its Gram matrix,
then normalize. The trace converges to one, so a single shift removes
all zero denominators. The rational factors allow enumeration without
a test for positive semidefiniteness.
-/

noncomputable section

namespace CapacityPositivity

open Nonadditivity Entropy Matrix Filter Topology
open scoped ComplexOrder MatrixOrder

variable {ι κ : Type*}

/-- Rationality of both parts of every entry, in the given basis. -/
def RationalEntries (X : Matrix ι ι ℂ) : Prop :=
  ∀ i j, ∃ a b : ℚ, (X i j).re = (a : ℝ) ∧ (X i j).im = (b : ℝ)

private def gaussian (z : ℂ) : Prop :=
  ∃ a b : ℚ, z.re = (a : ℝ) ∧ z.im = (b : ℝ)

private theorem gaussian.mul {z w : ℂ} (hz : gaussian z) (hw : gaussian w) : gaussian (z * w) := by
  obtain ⟨a, b, ha, hb⟩ := hz
  obtain ⟨c, d, hc, hd⟩ := hw
  exact ⟨a * c - b * d, a * d + b * c, by simp [Complex.mul_re, ha, hb, hc, hd],
    by simp [Complex.mul_im, ha, hb, hc, hd]⟩

private theorem gaussian.star {z : ℂ} (hz : gaussian z) : gaussian (star z) := by
  obtain ⟨a, b, ha, hb⟩ := hz
  exact ⟨a, -b, by simp [ha], by simp [hb]⟩

private theorem gaussian.sum [Fintype κ] {z : κ → ℂ} (h : ∀ i, gaussian (z i)) :
    gaussian (∑ i, z i) := by
  unfold gaussian at h
  choose a b ha hb using h
  exact ⟨∑ i, a i, ∑ i, b i, by simp [Complex.re_sum, ha], by simp [Complex.im_sum, hb]⟩

private theorem real_approx (x : ℝ) : ∃ a : ℕ → ℚ, Tendsto (fun n => (a n : ℝ)) atTop (𝓝 x) := by
  obtain ⟨a, _, _, ha⟩ := Rat.denseRange_cast.exists_seq_strictMono_tendsto
    (fun _ _ h => Rat.cast_le.mpr h) x
  exact ⟨a, ha⟩

private theorem complex_approx (z : ℂ) :
    ∃ u : ℕ → ℂ, (∀ n, gaussian (u n)) ∧ Tendsto u atTop (𝓝 z) := by
  obtain ⟨a, ha⟩ := real_approx z.re
  obtain ⟨b, hb⟩ := real_approx z.im
  refine ⟨fun n => ((a n : ℝ) : ℂ) + ((b n : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
  · intro n
    exact ⟨a n, b n, by simp, by simp⟩
  · have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp ha).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp hb).mul_const Complex.I)
    rw [Complex.re_add_im] at h
    exact h

private theorem matrix_approx (X : Matrix ι ι ℂ) :
    ∃ A : ℕ → Matrix ι ι ℂ, (∀ n, RationalEntries (A n)) ∧ Tendsto A atTop (𝓝 X) := by
  choose u hu ht using fun i j => complex_approx (X i j)
  refine ⟨fun n => Matrix.of (fun i j => u i j n), fun n i j => hu i j n, ?_⟩
  change Tendsto (fun n i j => u i j n) atTop (𝓝 (fun i j => X i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ht i j

variable [Fintype ι]

theorem RationalEntries.gram {A : Matrix ι ι ℂ} (hA : RationalEntries A) :
    RationalEntries (A * Aᴴ) := by
  intro i j
  rw [Matrix.mul_apply]
  apply gaussian.sum
  intro k
  rw [conjTranspose_apply]
  exact gaussian.mul (hA i k) (gaussian.star (hA j k))

theorem RationalEntries.normalize {M : Matrix ι ι ℂ} (hM : RationalEntries M) :
    RationalEntries ((((M.trace.re)⁻¹ : ℝ) : ℂ) • M) := by
  have ht : gaussian M.trace := gaussian.sum (fun i => hM i i)
  obtain ⟨a, _, ha, _⟩ := ht
  have hc : gaussian ((((M.trace.re)⁻¹ : ℝ) : ℂ)) :=
    ⟨a⁻¹, 0, by simp [ha], by simp⟩
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact hc.mul (hM i j)

variable [DecidableEq ι]

/-- Normalize the Gram matrix of any factor with strictly positive trace. -/
def gramState (A : Matrix ι ι ℂ) (hA : 0 < (A * Aᴴ).trace.re) : DensityMatrix ι where
  matrix := ((((A * Aᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (A * Aᴴ)
  positive := (posSemidef_self_mul_conjTranspose A).smul
    (Complex.zero_le_real.mpr (inv_nonneg.mpr hA.le))
  normalized := by
    have him := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose A).trace_nonneg).2
    have he : (A * Aᴴ).trace = ((A * Aᴴ).trace.re : ℂ) :=
      Complex.ext rfl him.symm
    rw [trace_smul, smul_eq_mul, Complex.ofReal_inv]
    exact (congrArg (fun z : ℂ => ((A * Aᴴ).trace.re : ℂ)⁻¹ * z) he).trans
      (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hA.ne'))

/-- Dense rational Gram states with explicit factors for enumeration. -/
theorem exists_rational_gram_states (ρ : DensityMatrix ι) :
    ∃ (A : ℕ → Matrix ι ι ℂ) (σ : ℕ → DensityMatrix ι),
      (∀ n, RationalEntries (A n) ∧ 0 < (A n * (A n)ᴴ).trace.re ∧
        (σ n).matrix = ((((A n * (A n)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (A n * (A n)ᴴ) ∧
        RationalEntries (σ n).matrix) ∧
      Tendsto (fun n => (σ n).matrix) atTop (𝓝 ρ.matrix) := by
  let X := CFC.sqrt ρ.matrix
  have hx : X * Xᴴ = ρ.matrix := by
    have hX : X.IsHermitian := (CFC.sqrt_nonneg ρ.matrix).posSemidef.isHermitian
    rw [hX.eq]
    exact CFC.sqrt_mul_sqrt_self _ ρ.positive.nonneg
  obtain ⟨A, hA, ht⟩ := matrix_approx X
  have hG : Tendsto (fun n => A n * (A n)ᴴ) atTop (𝓝 ρ.matrix) := by
    rw [← hx]
    exact ht.mul ht.star
  have htrace : Tendsto (fun n => (A n * (A n)ᴴ).trace.re) atTop (𝓝 1) := by
    have hc : Continuous (fun M : Matrix ι ι ℂ => M.trace.re) :=
      Complex.continuous_re.comp continuous_id.matrix_trace
    simpa only [Function.comp_def, ρ.normalized, Complex.one_re] using
      (hc.tendsto _).comp hG
  obtain ⟨k, hk⟩ := eventually_atTop.mp (htrace.eventually_const_lt zero_lt_one)
  refine ⟨fun n => A (n + k), fun n => gramState (A (n + k)) (hk _ (Nat.le_add_left _ _)),
    fun n => ⟨hA _, hk _ (Nat.le_add_left _ _), rfl, (hA _).gram.normalize⟩, ?_⟩
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (htrace.inv₀ one_ne_zero)).smul hG
  rw [inv_one, Complex.ofReal_one, one_smul] at h
  exact h.comp (tendsto_add_atTop_nat k)

theorem exists_rational_states (ρ : DensityMatrix ι) :
    ∃ σ : ℕ → DensityMatrix ι, (∀ n, RationalEntries (σ n).matrix) ∧
      Tendsto (fun n => (σ n).matrix) atTop (𝓝 ρ.matrix) := by
  obtain ⟨_, σ, hσ, ht⟩ := exists_rational_gram_states ρ
  exact ⟨σ, fun n => (hσ n).2.2.2, ht⟩

variable [Fintype κ]

/-- Rational probability laws converging coordinatewise to a fixed finite law. -/
theorem exists_rational_probabilities (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    ∃ q : ℕ → κ → ℚ, (∀ n i, 0 ≤ q n i) ∧ (∀ n, ∑ i, q n i = 1) ∧
      ∀ i, Tendsto (fun n => (q n i : ℝ)) atTop (𝓝 (p i)) := by
  choose a ha using fun i => real_approx (p i)
  let u (n : ℕ) (i : κ) := |a i n|
  let z (n : ℕ) := ∑ i, u n i
  have hu (i : κ) : Tendsto (fun n => (u n i : ℝ)) atTop (𝓝 (p i)) := by
    simpa only [u, Rat.cast_abs, abs_of_nonneg (hp i)] using (ha i).abs
  have hz : Tendsto (fun n => (z n : ℝ)) atTop (𝓝 1) := by
    simpa only [z, Rat.cast_sum, hs] using tendsto_finsetSum Finset.univ (fun i _ => hu i)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hz.eventually_const_lt zero_lt_one)
  have hk' (n : ℕ) : 0 < z (n + k) := by exact_mod_cast hk (n + k) (Nat.le_add_left _ _)
  refine ⟨fun n i => u (n + k) i / z (n + k), fun n i => div_nonneg (abs_nonneg _) (hk' n).le,
    fun n => ?_, fun i => ?_⟩
  · rw [← Finset.sum_div]
    exact div_self (hk' n).ne'
  · simpa only [Function.comp_def, Pi.div_apply, div_one, Rat.cast_div] using
      ((hu i).div hz one_ne_zero).comp (tendsto_add_atTop_nat k)

/-- Simultaneous approximation of every state, the probability law and the
average input. The finite label type and the quantum dimension stay fixed. -/
theorem exists_rational_ensembles (p : κ → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ρ : κ → DensityMatrix ι) :
    ∃ (q : ℕ → κ → ℚ) (A : ℕ → κ → Matrix ι ι ℂ) (σ : ℕ → κ → DensityMatrix ι),
      (∀ n i, 0 ≤ q n i) ∧ (∀ n, ∑ i, q n i = 1) ∧
      (∀ n i, RationalEntries (A n i) ∧ 0 < (A n i * (A n i)ᴴ).trace.re ∧
        (σ n i).matrix = ((((A n i * (A n i)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) •
          (A n i * (A n i)ᴴ) ∧ RationalEntries (σ n i).matrix) ∧
      (∀ i, Tendsto (fun n => (q n i : ℝ)) atTop (𝓝 (p i))) ∧
      (∀ i, Tendsto (fun n => (σ n i).matrix) atTop (𝓝 (ρ i).matrix)) ∧
      Tendsto (fun n => ∑ i, (q n i : ℂ) • (σ n i).matrix) atTop
        (𝓝 (DensityMatrix.mixture p hp hs ρ).matrix) := by
  obtain ⟨q, hq, hsum, hqt⟩ := exists_rational_probabilities p hp hs
  choose A σ hσ ht using fun i => exists_rational_gram_states (ρ i)
  refine ⟨q, fun n i => A i n, fun n i => σ i n, hq, hsum, fun n i => hσ i n, hqt, ht, ?_⟩
  rw [DensityMatrix.mixture_matrix]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have h : Tendsto (fun n => (q n i : ℂ)) atTop (𝓝 (p i : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_ratCast] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hqt i)
  exact h.smul (ht i)

end CapacityPositivity
end
end

/- Positivity.Entropy -/
section
/-!
# Uniform polynomial bounds for entropy in nats

The r-term sum uses traces of matrix powers. Each trace uses just field
operations on entries, so no choice of eigenvectors is needed for evaluation.
The error estimate includes zero eigenvalues.
-/

noncomputable section
namespace CapacityPositivity
open Nonadditivity.Entropy
open Finset
open scoped ComplexOrder

def scalarEntropySum (x : ℝ) (r : ℕ) : ℝ :=
  ∑ k ∈ range r, x * ((1 - x) ^ (k + 1) / ((k : ℝ) + 1))

theorem scalarEntropySum_bounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (r : ℕ) :
    0 ≤ -(x * Real.log x) - scalarEntropySum x r ∧
      -(x * Real.log x) - scalarEntropySum x r ≤ 1 / ((r : ℝ) + 1) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [scalarEntropySum]
    positivity
  have hm := sub_nonneg.mpr hx'
  have hz : |1 - x| < 1 := by rw [abs_of_nonneg hm]; exact sub_lt_self _ h
  have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hz).mul_left x
  rw [sub_sub_cancel, mul_neg] at hs
  have ht := (hasSum_nat_add_iff' r).mpr hs
  have hg := (hasSum_geometric_of_abs_lt_one hz).mul_left (x / ((r : ℝ) + 1))
  rw [sub_sub_cancel, show x / ((r : ℝ) + 1) * x⁻¹ = 1 / ((r : ℝ) + 1) by field_simp] at hg
  refine ⟨ht.nonneg (fun i => by positivity), hasSum_le (fun i => ?_) ht hg⟩
  rw [mul_div_assoc', div_mul_eq_mul_div]
  have hpow : (1 - x) ^ (i + r + 1) ≤ (1 - x) ^ i :=
    pow_le_pow_of_le_one hm (sub_le_self 1 hx) (by omega)
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow hx)
    (by positivity) (by push_cast; linarith)

variable {I : Type*} [Fintype I] [DecidableEq I]

def entropySum (A : Matrix I I ℂ) (r : ℕ) : ℝ :=
  ∑ k ∈ range r, (A * (1 - A) ^ (k + 1)).trace.re / ((k : ℝ) + 1)

private theorem trace_term (ρ : DensityMatrix I) (k : ℕ) :
    (ρ.matrix * (1 - ρ.matrix) ^ k).trace.re =
      ∑ i, ρ.weights i * (1 - ρ.weights i) ^ k := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal fun i => (ρ.weights i : ℂ)
  let f := Unitary.conjStarAlgAut ℂ _ U
  have hs : ρ.matrix = f D := ρ.positive.isHermitian.spectral_theorem
  have ht : (ρ.matrix * (1 - ρ.matrix) ^ k).trace = (D * (1 - D) ^ k).trace := by
    have hf : ρ.matrix * (1 - ρ.matrix) ^ k = f (D * (1 - D) ^ k) := by
      rw [map_mul, map_pow, map_sub, map_one, ← hs]
    rw [hf, show f = Unitary.conjStarAlgAut ℂ _ U from rfl, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hd : 1 - D = Matrix.diagonal (fun i => 1 - (ρ.weights i : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [D, h]
  rw [ht, hd, Matrix.diagonal_pow]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum, Pi.pow_apply,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

theorem entropySum_eq (ρ : DensityMatrix I) (r : ℕ) :
    entropySum ρ.matrix r = ∑ i, scalarEntropySum (ρ.weights i) r := by
  unfold entropySum scalarEntropySum
  simp only [trace_term, Finset.sum_div, mul_div_assoc]
  exact Finset.sum_comm

/-- The entropy lies in a closed interval of width d/(r+1) in dimension d. -/
theorem entropySum_bounds (ρ : DensityMatrix I) (r : ℕ) :
    0 ≤ ρ.vonNeumann - entropySum ρ.matrix r ∧
      ρ.vonNeumann - entropySum ρ.matrix r ≤ (Fintype.card I : ℝ) / ((r : ℝ) + 1) := by
  have h (i : I) := scalarEntropySum_bounds (ρ.weights_nonneg i)
    (show ρ.weights i ≤ 1 from (single_le_sum (f := ρ.weights)
      (fun j _ => ρ.weights_nonneg j) (mem_univ i)).trans_eq ρ.weights_sum) r
  rw [entropySum_eq, DensityMatrix.vonNeumann, shannon, ← sum_neg_distrib, ← sum_sub_distrib]
  refine ⟨sum_nonneg fun i _ => (h i).1, ?_⟩
  have b := sum_le_sum (s := univ) (fun i _ => (h i).2)
  simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one] using b

end CapacityPositivity
end
end

/- Positivity.Continuity -/
section
/-!
# Stability of strict block witnesses

All convergence statements use entrywise convergence on a fixed finite
register. In particular a convergent sequence of inputs need not have
constant rank, and the limiting state may be singular.
-/

noncomputable section
namespace CapacityPositivity
open Nonadditivity Entropy Channels
open Noncomputability.Channel
open Filter Topology

variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K]

theorem entropySum_continuous (r : ℕ) :
    Continuous (fun A : Matrix I I ℂ => entropySum A r) := by
  unfold entropySum
  exact continuous_finsetSum _ fun k _ =>
    (Complex.continuous_re.comp
      (continuous_id.mul ((continuous_const.sub continuous_id).pow (k + 1))).matrix_trace).div_const _

theorem entropySum_tendsto (ρ : DensityMatrix I) :
    Tendsto (entropySum ρ.matrix) atTop (𝓝 ρ.vonNeumann) := by
  have ht : Tendsto (fun n : ℕ => (Fintype.card I : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (Fintype.card I : ℝ))
  have he := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => (entropySum_bounds ρ n).1) (fun n => (entropySum_bounds ρ n).2)
  simpa only [sub_sub_cancel, sub_zero] using
    (tendsto_const_nhds (x := ρ.vonNeumann)).sub he

theorem entropy_tendsto {α : Type*} {l : Filter α} {σ : α → DensityMatrix I} {ρ : DensityMatrix I}
    (h : Tendsto (fun j => (σ j).matrix) l (𝓝 ρ.matrix)) :
    Tendsto (fun j => (σ j).vonNeumann) l (𝓝 ρ.vonNeumann) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun n : ℕ => (Fintype.card I : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (Fintype.card I : ℝ))
  obtain ⟨r, hr⟩ := (ht.eventually (gt_mem_nhds (half_pos hε))).exists
  have hpoly := ((entropySum_continuous r).tendsto ρ.matrix).comp h
  filter_upwards [Metric.tendsto_nhds.mp hpoly (ε/2) (half_pos hε)] with i hi
  change dist (entropySum (σ i).matrix r) (entropySum ρ.matrix r) < ε / 2 at hi
  rw [Real.dist_eq, abs_lt] at hi ⊢
  have ha := entropySum_bounds ρ r
  have hb := entropySum_bounds (σ i) r
  constructor <;> linarith

omit [DecidableEq K] in
theorem output_tendsto (N : KrausChannel I O K) {α : Type*} {l : Filter α}
    {σ : α → DensityMatrix I} {ρ : DensityMatrix I}
    (h : Tendsto (fun j => (σ j).matrix) l (𝓝 ρ.matrix)) :
    Tendsto (fun j => (N.output (σ j)).matrix) l (𝓝 (N.output ρ).matrix) := by
  have hc : Continuous N.map := by
    unfold KrausChannel.map
    exact continuous_finsetSum _ fun k _ =>
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (hc.tendsto ρ.matrix).comp h

theorem coherent_tendsto (N : KrausChannel I O K) {α : Type*} {l : Filter α}
    {σ : α → DensityMatrix I} {ρ : DensityMatrix I}
    (h : Tendsto (fun j => (σ j).matrix) l (𝓝 ρ.matrix)) :
    Tendsto (fun j => coherent N (σ j)) l (𝓝 (coherent N ρ)) :=
  (entropy_tendsto (output_tendsto N h)).sub
    (entropy_tendsto (output_tendsto N.complementary h))

end CapacityPositivity
end
end

/- Positivity.PrivateWitness -/
section
/-!
# Strict private-information witnesses with rational factors

The mean input is fixed by the probabilities and signal states. In particular
it cannot be chosen independently when testing the strict inequality.
-/

noncomputable section
namespace CapacityPositivity

open Nonadditivity Entropy Channels StateEnsembles
open Noncomputability.Channel
open Filter Topology Matrix

variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] [DecidableEq K]

/-- Signals with a probability law given over the rationals. -/
def rationalSignals {m : ℕ} (p : Fin m → ℚ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (σ : Fin m → DensityMatrix I) : Signals I where
  size := m
  weight i := p i
  weight_nonneg i := by exact_mod_cast hp i
  weight_sum := by exact_mod_cast hs
  state := σ
  state_mem _ := Set.mem_univ _

theorem rationalSignals_average {m : ℕ} (p : Fin m → ℚ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (σ : Fin m → DensityMatrix I) :
    (rationalSignals p hp hs σ).average.matrix = ∑ i, (p i : ℂ) • (σ i).matrix := by
  change (∑ i, ((p i : ℝ) : ℂ) • (σ i).matrix) = _
  simp only [Complex.ofReal_ratCast]

/-- One can search using a finite rational probability vector and a finite
list of Gaussian-rational Gram factors. The original number of labels
suffices and the average input has the specified matrix. -/
theorem private_witness_iff (N : KrausChannel I O K) (x : ℝ) :
    (∃ e : Signals I, x < privateDifference N e) ↔
      ∃ (m : ℕ) (p : Fin m → ℚ) (A : Fin m → Matrix I I ℂ)
        (σ : Fin m → DensityMatrix I) (ρ : DensityMatrix I),
        (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        (∀ i, RationalEntries (A i) ∧ 0 < (A i * (A i)ᴴ).trace.re ∧
          (σ i).matrix = ((((A i * (A i)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (A i * (A i)ᴴ) ∧
          RationalEntries (σ i).matrix) ∧
        ρ.matrix = ∑ i, (p i : ℂ) • (σ i).matrix ∧
        x < coherent N ρ - ∑ i, (p i : ℝ) * coherent N (σ i) := by
  constructor
  · rintro ⟨e, hx⟩
    obtain ⟨p, A, σ, hp, hs, hA, hpt, hσ, hρ⟩ :=
      exists_rational_ensembles e.weight e.weight_nonneg e.weight_sum e.state
    let f (n : ℕ) := rationalSignals (p n) (hp n) (hs n) (σ n)
    have hmean : Tendsto (fun n => (f n).average.matrix) atTop (𝓝 e.average.matrix) := by
      simp only [f, rationalSignals_average]
      exact hρ
    have hsum : Tendsto (fun n => ∑ i, (p n i : ℝ) * coherent N (σ n i)) atTop
        (𝓝 (∑ i, e.weight i * coherent N (e.state i))) := by
      refine tendsto_finsetSum Finset.univ fun i _ => ?_
      exact (hpt i).mul (coherent_tendsto N (hσ i))
    rw [privateDifference_eq] at hx
    obtain ⟨n, hn⟩ := (((coherent_tendsto N hmean).sub hsum).eventually_const_lt hx).exists
    exact ⟨e.size, p n, A n, σ n, (f n).average, hp n, hs n, hA n,
      rationalSignals_average _ _ _ _, hn⟩
  · rintro ⟨m, p, A, σ, ρ, hp, hs, _, hρ, hx⟩
    let e := rationalSignals p hp hs σ
    have he : e.average = ρ := DensityMatrix.ext
      ((rationalSignals_average p hp hs σ).trans hρ.symm)
    refine ⟨e, ?_⟩
    rw [privateDifference_eq, he]
    exact hx

end CapacityPositivity
end
end

/- Positivity.EnsembleCode -/
section
/-!
# Codes for finite input ensembles

A list entry encodes a probability and a rational Gram factor. Exact fraction
arithmetic suffices to check the probability law, all the normalization
denominators and every entry of the mean input.
-/

namespace CapacityPositivity.EnsembleCode

open Noncomputability Noncomputability.Channel
open Nonadditivity Entropy Channels
open RationalMatrix Evaluate

abbrev Code := List (Fraction × Table)

def item (c : Code) (i : ℕ) : Fraction × Table := c.getD i ((0,0,0), [])

theorem item_get (c : Code) (i : Fin c.length) : item c i = c.get i := by
  simp [item, List.getD_eq_getElem?_getD, i.isLt]

/-- A valid code has a probability law and every Gram factor has positive mass. -/
def Valid (n : ℕ) (c : Code) : Prop :=
  (∀ t ∈ c, 0 ≤ t.1.val ∧ 0 < (mass (n, t.2)).val) ∧
  (∑ i : Fin c.length, (c.get i).1.val) = 1

private def weightTotal (c : Code) : Fraction :=
  (total c.length fun k => real (item c k).1).1

private theorem val_weightTotal (c : Code) :
    (weightTotal c).val = ∑ i : Fin c.length, (c.get i).1.val := by
  have h := congrArg Complex.re (eval_total c.length (fun k => real (item c k).1))
  simp only [Complex.re_sum, eval_real, Complex.ofReal_re, item_get] at h
  exact h

/-- The exact finite table of the mean input. -/
def average (n : ℕ) (c : Code) : Table :=
  pack n fun i j => total c.length fun k =>
    mul (real (item c k).1) (entry (Evaluate.normalize (n, (item c k).2)) i j)

theorem matrix_average (n : ℕ) (c : Code) :
    matrix n (average n c) =
      ∑ i : Fin c.length, ((c.get i).1.val : ℂ) •
        matrix n (Evaluate.normalize (n, (c.get i).2)) := by
  ext i j : 1
  simp only [average, matrix, Matrix.of_apply, entry_pack, eval_total, item_get, eval_mul,
    eval_real, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

section
open Primrec

theorem item_rec : Primrec₂ item := list_getD _

private theorem weightTotal_rec : Primrec weightTotal := by
  unfold weightTotal
  refine Primrec.comp fst ?_
  refine total_rec list_length ?_
  exact (real_rec.comp (fst.comp (item_rec.comp fst snd))).to₂

theorem valid_rec : PrimrecRel Valid := by
  have hz : Fraction.val (0,0,0) = 0 := by simp [Fraction.val_eq]
  have ho : Fraction.val (1,0,0) = 1 := by simp [Fraction.val_eq]
  have ok : PrimrecRel (fun (t : Fraction × Table) (n : ℕ) =>
      0 ≤ t.1.val ∧ 0 < (mass (n, t.2)).val) := by
    change PrimrecPred fun z : (Fraction × Table) × ℕ =>
      0 ≤ z.1.1.val ∧ 0 < (mass (z.2, z.1.2)).val
    refine ((Fraction.lt_rec.comp (fst.comp fst) (const (0,0,0))).not.and
      (Fraction.lt_rec.comp (const (0,0,0)) (mass_rec.comp (snd.pair (snd.comp fst))))).of_eq ?_
    intro z
    rw [hz, not_lt]
  have unit : PrimrecPred (fun c : Code => (∑ i : Fin c.length, (c.get i).1.val) = 1) := by
    refine ((Fraction.lt_rec.comp weightTotal_rec (const (1,0,0))).not.and
      (Fraction.lt_rec.comp (const (1,0,0)) weightTotal_rec).not).of_eq ?_
    intro c
    rw [ho, not_lt, not_lt, val_weightTotal, and_comm, le_antisymm_iff]
  exact (ok.forall_mem_list.comp snd fst).and (unit.comp snd)

theorem average_rec : Primrec₂ average := by
  change Primrec fun z : ℕ × Code => average z.1 z.2
  unfold average
  refine pack_rec fst ?_
  let B := ((ℕ × Code) × ℕ) × ℕ
  have hn : Primrec fun z : B => z.1.1.1 := fst.comp (fst.comp fst)
  have hc : Primrec fun z : B => z.1.1.2 := snd.comp (fst.comp fst)
  refine total_rec (list_length.comp hc) ?_
  have hi := item_rec.comp (hc.comp fst) (snd (α := B) (β := ℕ))
  exact (mul_rec.comp (real_rec.comp (fst.comp hi))
    (entry_rec (normalize_rec.comp ((hn.comp fst).pair (snd.comp hi)))
      (snd.comp (fst.comp fst)) (snd.comp fst))).to₂

end

variable {n : ℕ} {c : Code}

/-- Every accepted code supplies actual states for the entries and their mean. -/
theorem valid_states (hc : Valid n c) :
    ∃ (σ : Fin c.length → DensityMatrix (Fin n)) (ρ : DensityMatrix (Fin n)),
      (∀ i, (σ i).matrix = matrix n (Evaluate.normalize (n, (c.get i).2))) ∧
      ρ.matrix = matrix n (average n c) := by
  have hp (i : Fin c.length) := (hc.1 _ (c.get_mem i)).1
  have hm (i : Fin c.length) := (hc.1 _ (c.get_mem i)).2
  simp only [val_mass] at hm
  let σ (i : Fin c.length) := gramState (matrix n (c.get i).2) (hm i)
  have hσ (i : Fin c.length) : (σ i).matrix = matrix n (Evaluate.normalize (n, (c.get i).2)) :=
    (matrix_normalize _ _).symm
  refine ⟨σ, DensityMatrix.mixture (fun i => (c.get i).1.val) hp hc.2 σ, hσ, ?_⟩
  simp only [DensityMatrix.mixture_matrix, matrix_average, hσ]

private theorem list_of_signals {m : ℕ} (f : Fin m → Fraction × Table) :
    ∃ (c : Code) (h : c.length = m), ∀ i, c.get i = f (Fin.cast h i) :=
  ⟨List.ofFn f, List.length_ofFn, List.get_ofFn f⟩

variable {O K : Type} [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]

/-- A single finite code captures every strict private-information witness. -/
theorem private_code_iff (N : KrausChannel (Fin n) O K) (x : ℝ) :
    (∃ e : Signals (Fin n), x < privateDifference N e) ↔
      ∃ (c : Code) (σ : Fin c.length → DensityMatrix (Fin n)) (ρ : DensityMatrix (Fin n)),
        Valid n c ∧ (∀ i, (σ i).matrix = matrix n (Evaluate.normalize (n, (c.get i).2))) ∧
        ρ.matrix = matrix n (average n c) ∧
        x < coherent N ρ - ∑ i, (c.get i).1.val * coherent N (σ i) := by
  rw [private_witness_iff]
  constructor
  · rintro ⟨m, p, A, σ, ρ, hp, hs, hA, hρ, hx⟩
    choose w hw using fun i => Fraction.rat_surjective (p i)
    choose t ht using fun i => (table_iff (A i)).mpr (hA i).1
    obtain ⟨c, hlen, hget⟩ := list_of_signals (fun i => (w i, t i))
    subst m
    have hw' (i : Fin c.length) : (c.get i).1.val = (p i : ℝ) := by
      rw [hget]
      exact congrArg (fun q : ℚ => (q : ℝ)) (hw i)
    have ht' (i : Fin c.length) : matrix n (c.get i).2 = A i := by rw [hget]; exact ht i
    have hσ (i : Fin c.length) : (σ i).matrix = matrix n (Evaluate.normalize (n, (c.get i).2)) := by
      rw [matrix_normalize, ht']
      exact (hA i).2.2.1
    refine ⟨c, σ, ρ, ⟨?_, ?_⟩, hσ, ?_, ?_⟩
    · intro a ha
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      rw [hw', val_mass, ht']
      exact ⟨Rat.cast_nonneg.mpr (hp i), (hA i).2.1⟩
    · simp only [hw', ← Rat.cast_sum, hs, Rat.cast_one]
    · rw [matrix_average, hρ]
      simp only [hw', Complex.ofReal_ratCast, ← hσ]
    · simpa only [hw'] using hx
  · rintro ⟨c, σ, ρ, hc, hσ, hρ, hx⟩
    refine ⟨c.length, fun i => (c.get i).1.rat, fun i => matrix n (c.get i).2,
      σ, ρ, ?_, ?_, ?_, ?_, hx⟩
    · intro i
      exact Rat.cast_nonneg.mp (hc.1 _ (c.get_mem i)).1
    · have h := hc.2
      rw [show (∑ i : Fin c.length, (c.get i).1.val) =
        ((∑ i : Fin c.length, (c.get i).1.rat : ℚ) : ℝ) by simp [Fraction.val]] at h
      exact_mod_cast h
    · intro i
      refine ⟨(table_iff _).mp ⟨_, rfl⟩, ?_, (hσ i).trans (matrix_normalize _ _),
        (table_iff _).mp ⟨_, (hσ i).symm⟩⟩
      rw [← val_mass]
      exact (hc.1 _ (c.get_mem i)).2
    · rw [hρ, matrix_average]
      simp only [hσ, Fraction.val, Complex.ofReal_ratCast]

open scoped Matrix in
/-- A uniform procedure validates the code and computes all state tables
used to test the strict threshold. -/
theorem primitive_private_witness :
    ∃ (ok : ℕ → Code → Prop) (f : Input → Table) (avg : ℕ → Code → Table),
      PrimrecRel ok ∧ Primrec f ∧ Primrec₂ avg ∧
      (∀ n c, ok n c ↔
        (∀ t ∈ c, 0 ≤ t.1.val ∧ 0 < (matrix n t.2 * (matrix n t.2)ᴴ).trace.re) ∧
          (∑ i : Fin c.length, (c.get i).1.val) = 1) ∧
      (∀ n t, matrix n (f (n,t)) =
        ((((matrix n t * (matrix n t)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (matrix n t * (matrix n t)ᴴ)) ∧
      (∀ n c, matrix n (avg n c) =
        ∑ i : Fin c.length, ((c.get i).1.val : ℂ) • matrix n (f (n, (c.get i).2))) ∧
      (∀ n c, ok n c →
        ∃ (σ : Fin c.length → DensityMatrix (Fin n)) (ρ : DensityMatrix (Fin n)),
          (∀ i, (σ i).matrix = matrix n (f (n, (c.get i).2))) ∧
          ρ.matrix = matrix n (avg n c)) ∧
      ∀ (n : ℕ) {R E : Type} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]
        (N : KrausChannel (Fin n) R E) (x : ℝ),
        (∃ e : Signals (Fin n), x < privateDifference N e) ↔
          ∃ (c : Code) (σ : Fin c.length → DensityMatrix (Fin n)) (ρ : DensityMatrix (Fin n)),
            ok n c ∧ (∀ i, (σ i).matrix = matrix n (f (n, (c.get i).2))) ∧
            ρ.matrix = matrix n (avg n c) ∧
            x < coherent N ρ - ∑ i, (c.get i).1.val * coherent N (σ i) := by
  refine ⟨Valid, Evaluate.normalize, average, valid_rec, normalize_rec, average_rec, ?_,
    matrix_normalize, matrix_average, fun _ _ hc => valid_states hc, ?_⟩
  · intro n c
    simp only [Valid, val_mass]
  · intro n R E _ _ _ _ N x
    exact private_code_iff N x

end CapacityPositivity.EnsembleCode
end

/- Advances.Threshold.Coding -/
section
/-!
# Uniform strict lower thresholds for classical capacity

The optimization can be searched using arbitrary finite lists of rational
probabilities and complex rational Gram factors. The mean state is computed
from the list, so it cannot be changed independently of the signals.
-/

noncomputable section
namespace Noncomputability.Advances
open CapacityPositivity Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
open CapacityPositivity.RationalMatrix (matrix Table)
open CapacityPositivity.EnsembleCode
open Channel Filter Topology
open scoped Matrix

namespace Threshold

theorem classical_blocks (T : Channel) (r : ℝ) :
    r < T.C ↔ ∃ n, r * (↑(n+1 : ℕ) : ℝ) < (T.power n).c 0 := by
  have hb : r < T.C ↔ ∃ n, r < T.c n := by
    constructor
    · intro h
      exact (T.c_tendsto_C.eventually_const_lt h).exists
    · rintro ⟨n,hn⟩
      exact hn.trans_le (T.c_le_C n)
  rw [hb]
  refine exists_congr fun n => ?_
  rw [T.c_power, grouped, mul_comm r, mul_lt_mul_iff_right₀ (by positivity)]

private theorem single (T : Channel) (x : ℝ) :
    x < T.c 0 ↔ ∃ e : Signals (Fin T.input),
      x * Real.log 2 < (T.kraus.output e.average).vonNeumann -
        ∑ i, e.weight i * (T.kraus.output (e.state i)).vonNeumann := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let _ : NeZero T.output := ⟨T.output_pos.ne'⟩
  rw [c, normalizedPowerHolevo_zero, KrausChannel.holevoBits_def, lt_div_iff₀ Scalar.log_two_pos]
  have h (e : Signals (Fin T.input)) :
      (imageEnsemble T.kraus e).information =
        (T.kraus.output e.average).vonNeumann -
          ∑ i, e.weight i * (T.kraus.output (e.state i)).vonNeumann := by
    rw [Ensemble.information, average_image]
    rfl
  constructor
  · intro hx
    by_contra! hn
    apply hx.not_ge
    refine csSup_le ⟨_,imageEnsemble T.kraus (spectralSignals (maximallyMixed _)),rfl⟩ ?_
    rintro _ ⟨e,rfl⟩
    choose ρ hρ using fun i => (show ∃ a, T.kraus.output a = e.state i from e.state_mem i)
    let f : Signals (Fin T.input) :=
      ⟨e.size, e.weight, e.weight_nonneg, e.weight_sum, ρ, fun _ => Set.mem_univ _⟩
    have hf : imageEnsemble T.kraus f = e := by
      have he : (fun i => T.kraus.output (ρ i)) = e.state := funext hρ
      simp only [imageEnsemble, f, he]
    change e.information ≤ _
    rw [← hf, h]
    exact hn f
  · rintro ⟨e,he⟩
    rw [← h] at he
    exact he.trans_le (le_csSup (information_bddAbove _) ⟨_,rfl⟩)

/-- Replace an ensemble by a nearby rational ensemble of the same size. -/
private theorem rational_ensemble {T : Channel} {x : ℝ} (hx : x < T.c 0) :
    ∃ (m : ℕ) (p : Fin m → ℚ) (A : Fin m → Matrix (Fin T.input) (Fin T.input) ℂ)
      (σ : Fin m → DensityMatrix (Fin T.input)) (ρ : DensityMatrix (Fin T.input)),
      (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
      (∀ i, RationalEntries (A i) ∧ 0 < (A i * (A i)ᴴ).trace.re ∧
        (σ i).matrix = ((((A i * (A i)ᴴ).trace.re)⁻¹ : ℝ) : ℂ) • (A i * (A i)ᴴ) ∧
        RationalEntries (σ i).matrix) ∧
      ρ.matrix = ∑ i, (p i : ℂ) • (σ i).matrix ∧
      x * Real.log 2 < (T.kraus.output ρ).vonNeumann -
        ∑ i, (p i : ℝ) * (T.kraus.output (σ i)).vonNeumann := by
  obtain ⟨e,he⟩ := (single T x).mp hx
  obtain ⟨p,A,σ,hp,hs,hA,hpt,hσ,hρ⟩ :=
    exists_rational_ensembles e.weight e.weight_nonneg e.weight_sum e.state
  let f (n : ℕ) := rationalSignals (p n) (hp n) (hs n) (σ n)
  have hmean : Tendsto (fun n => (f n).average.matrix) atTop (𝓝 e.average.matrix) := by
    simp only [f, rationalSignals_average]
    exact hρ
  have hsum : Tendsto (fun n => ∑ i, (p n i : ℝ) * (T.kraus.output (σ n i)).vonNeumann)
      atTop (𝓝 (∑ i, e.weight i * (T.kraus.output (e.state i)).vonNeumann)) :=
    tendsto_finsetSum _ fun i _ => (hpt i).mul (entropy_tendsto (output_tendsto T.kraus (hσ i)))
  have ht := (entropy_tendsto (output_tendsto T.kraus hmean)).sub hsum
  obtain ⟨n, hn⟩ := (ht.eventually_const_lt he).exists
  exact ⟨e.size, p n, A n, σ n, (f n).average, hp n, hs n, hA n,
    rationalSignals_average _ _ _ _, hn⟩

private theorem list_signals {m : ℕ} (f : Fin m → Fraction × Table) :
    ∃ (c : EnsembleCode.Code) (h : c.length = m), ∀ i, c.get i = f (Fin.cast h i) :=
  ⟨List.ofFn f, List.length_ofFn, List.get_ofFn f⟩

/-- The table of the mean state is the weighted sum of the signal tables. -/
theorem code_iff (T : Channel) (x : ℝ) :
    x < T.c 0 ↔
      ∃ (c : EnsembleCode.Code) (σ : Fin c.length → DensityMatrix (Fin T.input))
        (ρ : DensityMatrix (Fin T.input)),
        Valid T.input c ∧
        (∀ i, (σ i).matrix = matrix T.input (Evaluate.normalize (T.input, (c.get i).2))) ∧
        ρ.matrix = matrix T.input (average T.input c) ∧
        x * Real.log 2 < (T.kraus.output ρ).vonNeumann -
          ∑ i, (c.get i).1.val * (T.kraus.output (σ i)).vonNeumann := by
  constructor
  · intro h
    obtain ⟨m,p,A,σ,ρ,hp,hs,hA,hρ,hx⟩ := rational_ensemble h
    choose w hw using fun i => Fraction.rat_surjective (p i)
    choose t ht using fun i => (RationalMatrix.table_iff (A i)).mpr (hA i).1
    obtain ⟨c,hlen,hget⟩ := list_signals (fun i => (w i, t i))
    subst m
    have hw' (i : Fin c.length) : (c.get i).1.val = (p i : ℝ) := by
      rw [hget]
      exact congrArg (fun q : ℚ => (q : ℝ)) (hw i)
    have ht' (i : Fin c.length) : matrix T.input (c.get i).2 = A i := by rw [hget]; exact ht i
    have hσ (i : Fin c.length) :
        (σ i).matrix = matrix T.input (Evaluate.normalize (T.input, (c.get i).2)) := by
      rw [Evaluate.matrix_normalize, ht']
      exact (hA i).2.2.1
    refine ⟨c, σ, ρ, ⟨?_, ?_⟩, hσ, ?_, ?_⟩
    · intro a ha
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
      rw [hw', Evaluate.val_mass, ht']
      exact ⟨Rat.cast_nonneg.mpr (hp i), (hA i).2.1⟩
    · simp only [hw', ← Rat.cast_sum, hs, Rat.cast_one]
    · rw [matrix_average, hρ]
      simp only [hw', Complex.ofReal_ratCast, ← hσ]
    · simpa only [hw'] using hx
  · rintro ⟨c,σ,ρ,hc,hσ,hρ,hx⟩
    let e : Signals (Fin T.input) :=
      ⟨c.length, fun i => (c.get i).1.val, fun i => (hc.1 _ (c.get_mem i)).1,
        hc.2, σ, fun _ => Set.mem_univ _⟩
    have he : e.average = ρ := by
      apply DensityMatrix.ext
      rw [hρ, matrix_average]
      simp only [e, Ensemble.average, DensityMatrix.mixture_matrix, hσ]
    apply (single T x).mpr
    refine ⟨e,?_⟩
    rw [he]
    exact hx

end Threshold
end Noncomputability.Advances
end
end

/- Advances.Threshold.Output -/
section
/-!
# Uniform strict upper thresholds for minimum output entropy

The same polynomial enclosures give both sides of the output entropy.
Here the test uses the upper endpoint and a lower approximation to log 2.
-/

noncomputable section
namespace Noncomputability.Advances
open CapacityPositivity Nonadditivity Entropy Channels
open CapacityPositivity.RationalMatrix (Table matrix)
open Filter Topology

namespace Threshold

def outputLower (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  (RationalMatrix.entropySum (s.2.1, Evaluate.receiver s t) k).val

def outputUpper (s : MatrixCode) (t : Table) (k : ℕ) : ℝ :=
  outputLower s t k + (s.2.1 : ℝ) / ((k : ℝ) + 1)

section Output
variable {T : Channel} {s : MatrixCode} {t : Table} {ρ : DensityMatrix (Fin T.input)}
    (he : Encodes s T) (hρ : ρ.matrix = matrix T.input t)
include he hρ

theorem outputLower_eq (k : ℕ) :
    outputLower s t k = entropySum (T.kraus.output ρ).matrix k := by
  rw [outputLower, he.dims.2, RationalMatrix.val_entropySum,
    Evaluate.matrix_receiver he, ← hρ, KrausChannel.output_matrix]
  rfl

theorem output_bounds (k : ℕ) :
    outputLower s t k ≤ (T.kraus.output ρ).vonNeumann ∧
      (T.kraus.output ρ).vonNeumann ≤ outputUpper s t k := by
  rw [outputUpper, outputLower_eq he hρ, he.dims.2]
  have h := entropySum_bounds (T.kraus.output ρ) k
  rw [Fintype.card_fin] at h
  exact ⟨sub_nonneg.mp h.1, sub_le_iff_le_add'.mp h.2⟩

theorem output_limits :
    Tendsto (outputLower s t) atTop (𝓝 (T.kraus.output ρ).vonNeumann) ∧
    Tendsto (outputUpper s t) atTop (𝓝 (T.kraus.output ρ).vonNeumann) := by
  have h := (entropySum_tendsto (T.kraus.output ρ)).congr
    (fun k => (outputLower_eq he hρ k).symm)
  have h0 : Tendsto (fun k : ℕ => (s.2.1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (tendsto_add_atTop_iff_nat 1).2
      (tendsto_const_div_atTop_nhds_zero_nat (s.2.1 : ℝ))
  exact ⟨h, by simpa only [outputUpper, add_zero] using! h.add h0⟩

end Output

def logLower (k : ℕ) : ℝ := entropySum (maximallyMixed (Fin 2)).matrix k

theorem upper_test {T : Channel} {s : MatrixCode} {t : Table}
    {ρ : DensityMatrix (Fin T.input)} (he : Encodes s T) (hρ : ρ.matrix = matrix T.input t)
    {x : ℝ} (hx : 0 ≤ x) :
    (T.kraus.output ρ).vonNeumann < x * Real.log 2 ↔
      ∃ k, outputUpper s t k < x * logLower k := by
  have hlog : Tendsto logLower atTop (𝓝 (Real.log 2)) := by
    simpa [logLower, maximallyMixed_entropy] using! entropySum_tendsto (maximallyMixed (Fin 2))
  constructor
  · intro h
    have ht := ((tendsto_const_nhds (x := x)).mul hlog).sub (output_limits he hρ).2
    obtain ⟨k,hk⟩ := (ht.eventually_const_lt (sub_pos.mpr h)).exists
    exact ⟨k, sub_pos.mp hk⟩
  · rintro ⟨k,hk⟩
    have hl : logLower k ≤ Real.log 2 := by
      simpa [logLower, maximallyMixed_entropy] using
        sub_nonneg.mp (entropySum_bounds (maximallyMixed (Fin 2)) k).1
    exact ((output_bounds he hρ k).2.trans_lt hk).trans_le (mul_le_mul_of_nonneg_left hl hx)

def entropyTest (r : Fraction) (s : MatrixCode) (n : ℕ) (w : Table × ℕ) : Prop :=
  0 < r.val ∧ 0 < (Evaluate.mass (s.1,w.1)).val ∧
    outputUpper s (Evaluate.normalize (s.1,w.1)) w.2 < r.val * (↑(n+1 : ℕ) : ℝ) * logLower w.2

theorem entropyTest_iff {T : Channel} {s : MatrixCode} (he : Encodes s T)
    (r : Fraction) (n : ℕ) :
    T.h 0 < r.val * (↑(n+1 : ℕ) : ℝ) ↔ ∃ w, entropyTest r s n w := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  let x := r.val * (↑(n+1 : ℕ) : ℝ)
  have positive : 0 < x ↔ 0 < r.val := mul_pos_iff_of_pos_right (by positivity)
  have block : T.h 0 < x ↔ ∃ ρ, (T.kraus.output ρ).vonNeumann < x * Real.log 2 := by
    rw [Channel.h, zero_add, Nat.cast_one, div_one, div_lt_iff₀ Scalar.log_two_pos]
    change T.kraus.minimumEntropy < _ ↔ _
    rw [KrausChannel.minimumEntropy, StateEnsembles.minimumEntropy,
      csInf_lt_iff (StateEnsembles.entropy_bddBelow _) (T.kraus.outputs_nonempty.image _)]
    simp only [KrausChannel.outputs, Set.mem_image, Set.mem_range, exists_exists_eq_and]
  constructor
  · intro h
    have hx := (T.h_nonneg 0).trans_lt h
    obtain ⟨ρ,hρ⟩ := block.mp h
    obtain ⟨A,σ,hA,ht⟩ := exists_rational_gram_states ρ
    obtain ⟨j,hj⟩ := ((entropy_tendsto (output_tendsto T.kraus ht)).eventually_lt_const hρ).exists
    obtain ⟨t,ht'⟩ := (RationalMatrix.table_iff _).mpr (hA j).1
    have hm : (σ j).matrix = matrix T.input (Evaluate.normalize (T.input,t)) := by
      rw [Evaluate.matrix_normalize, ht']
      exact (hA j).2.2.1
    obtain ⟨k,hk⟩ := (upper_test he hm hx.le).mp hj
    refine ⟨(t,k),positive.mp hx,?_,?_⟩
    · rw [he.dims.1, Evaluate.val_mass, ht']
      exact (hA j).2.1
    · simpa only [he.dims.1] using hk
  · rintro ⟨⟨t,k⟩,hr,hm,hk⟩
    rw [he.dims.1, Evaluate.val_mass] at hm
    rw [he.dims.1] at hk
    let ρ := gramState (matrix T.input t) hm
    have ht : ρ.matrix = matrix T.input (Evaluate.normalize (T.input,t)) :=
      (Evaluate.matrix_normalize T.input t).symm
    exact block.mpr ⟨ρ, (upper_test he ht (positive.mpr hr).le).mpr ⟨k,hk⟩⟩

end Threshold
end Noncomputability.Advances
end
end

/- Advances.Threshold.Uniform -/
section
/-!
# Strict, uniform capacity thresholds

Section I, lines 162–195. The rational threshold is an input to the
single program, alongside the Choi table. The search over block indices
and finite witnesses is unrestricted in both coordinates.
-/

noncomputable section
namespace Noncomputability.Advances
open Encodable

namespace Threshold

abbrev Instance (W : Type) := (MatrixCode × Fraction) × ℕ × W

/-- The block table is calculated from the supplied one-use table. -/
theorem enumerate {W : Type} [Primcodable W] [Inhabited W]
    (test : Fraction → MatrixCode → ℕ → W → Prop)
    (ht : ComputablePred (fun z : Instance W => test z.1.2 z.1.1 z.2.1 z.2.2)) :
    REPred (fun z : MatrixCode × Fraction =>
      ∃ n w, test z.2 (z.1.power n).rebuild n w) := by
  let d := fun k : ℕ => (decode (α := ℕ × W) k).getD default
  have hd : Computable d := Primrec.option_getD_default.to_comp.comp Computable.decode
  let pair := fun z : (MatrixCode × Fraction) × ℕ =>
    (((z.1.1.power (d z.2).1).rebuild,z.1.2), d z.2)
  have hp : Computable pair := by
    have hw := hd.comp (Computable.snd (α := MatrixCode × Fraction))
    have hs := Computable.fst.comp (Computable.fst (α := MatrixCode × Fraction) (β := ℕ))
    have hb := MatrixCode.rebuild_rec.to_comp.comp
      (MatrixCode.power_rec.to_comp.comp hs (Computable.fst.comp hw))
    exact (hb.pair (Computable.snd.comp Computable.fst)).pair hw
  refine (search_re (comp_pred ht hp)).of_eq fun z => ⟨?_, ?_⟩
  · rintro ⟨k,hk⟩
    exact ⟨(d k).1,(d k).2,hk⟩
  · rintro ⟨n,w,hw⟩
    exact ⟨encode (n,w), by simpa only [pair,d,encodek,Option.getD_some] using hw⟩

private theorem disjoin {α : Type} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∨ q a) := by
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, rfl⟩ := ComputablePred.computable_iff.mp hq
  exact ComputablePred.computable_iff.mpr
    ⟨_, Primrec.or.to_comp.comp hf hg, funext fun x => propext (by simp)⟩

/-- A negative threshold always succeeds. Nonnegative thresholds allow finite
witnesses whose comparisons use the upper approximants to the logarithm. -/
theorem capacity {W : Type} [Primcodable W] [Inhabited W]
    (F one : Channel → ℝ) (test : ℚ → MatrixCode → ℕ → W → Prop)
    (ht : ComputablePred (fun z : Instance W => test z.1.2.rat z.1.1 z.2.1 z.2.2))
    (h0 : ∀ T, 0 ≤ F T)
    (hF : ∀ T : Channel, ∀ r : ℝ,
      r < F T ↔ ∃ n, r * (↑(n+1 : ℕ) : ℝ) < one (T.power n))
    (hw : ∀ s T, Encodes s T → ∀ r : ℚ, 0 ≤ r → ∀ n : ℕ,
      (r : ℝ) * (↑(n+1 : ℕ) : ℝ) < one T ↔ ∃ w, test r s n w) :
    ∃ p : MatrixCode × Fraction → Prop, REPred p ∧
      ∀ s T, Encodes s T → ∀ r : Fraction, p (s,r) ↔ r.val < F T := by
  have hr : Named fun z : Instance W => z.1.2.val :=
    ⟨_, Computable.snd.comp Computable.fst, fun _ => rfl⟩
  have hz : Named fun _ : Instance W => (0 : ℝ) := by simpa using Named.const (α := Instance W) 0
  refine ⟨_, enumerate (fun r s n w => r.val < 0 ∨ test r.rat s n w) (disjoin (hr.lt hz) ht),
    fun s T he r => ?_⟩
  by_cases h : r.val < 0
  · exact ⟨fun _ => h.trans_le (h0 T), fun _ => ⟨0, default, Or.inl h⟩⟩
  have hp : 0 ≤ r.rat := Rat.cast_nonneg.mp (not_lt.mp h : (0 : ℝ) ≤ r.rat)
  rw [hF]
  refine exists_congr fun n => ?_
  simp only [h, false_or]
  exact (hw _ _ (he.power n) _ hp n).symm

end Threshold
end Noncomputability.Advances
end
end

/- Noncomputability.RadicalModel -/
section
/-! # The commutation radical of a family of binary Pauli labels -/
namespace Noncomputability.RealPauli

open Survival Finset

variable {S : Type} [AddCommGroup S] {b m : ℕ} (p : S →+ Label b m)

/-- The exponent of the commutator sign. -/
def commForm (x y : S) : ZMod 2 := cross (p x) (p y) + cross (p y) (p x)

theorem commForm_add (x y z : S) : commForm p (x+y) z = commForm p x z + commForm p y z := by
  simp only [commForm, map_add, cross, Prod.snd_add, Prod.fst_add, Pi.add_apply,
    dot_add_left, dot_add, sum_add_distrib]
  exact add_add_add_comm _ _ _ _

theorem commForm_zero (y : S) : commForm p 0 y = 0 := by
  simp [commForm, cross, dot]

variable [Module (ZMod 2) S]

theorem commForm_smul (c : ZMod 2) (x y : S) : commForm p (c • x) y = c * commForm p x y := by
  rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c with rfl | rfl <;>
    simp [commForm_zero]

/-- Labels commuting with the entire family, including any kernel of p. -/
def radical : Submodule (ZMod 2) S where
  carrier := {x | ∀ y, commForm p x y = 0}
  zero_mem' := commForm_zero p
  add_mem' := by
    intro x y hx hy z
    rw [commForm_add, hx z, hy z, zero_add]
  smul_mem' := by
    intro c x hx z
    rw [commForm_smul, hx z, mul_zero]

theorem mem_radical (x : S) : x ∈ radical p ↔
    ∀ y, cross (p x) (p y) + cross (p y) (p x) = 0 := Iff.rfl

end Noncomputability.RealPauli
end

/- Noncomputability.ReferenceModel -/
section
/-! # Operator coefficients for the reference estimate in Section IV -/

noncomputable section
namespace Noncomputability.ReferencePurity
open Finset Purity

variable {E B V F Ω : Type} [Fintype E] [DecidableEq E] [Fintype B] [DecidableEq B]
  [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq Ω]

/-- Squared Hilbert–Schmidt norm in the computational basis. -/
def hsSq (X : Matrix E E ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

/-- The B-block at reference indices i,j. This block can be non-Hermitian. -/
def block (X : Matrix (E × B) (E × B) ℂ) (i j : E) : Matrix B B ℂ :=
  fun a c => X (i,a) (j,c)

/-- The operator-valued trace coefficient on the reference. -/
def coeff (X : Matrix (E × B) (E × B) ℂ) (W : Matrix B B ℂ) : Matrix E E ℂ :=
  fun i j => (block X i j * W).trace

/-- Labels with exactly the given support. -/
def fibre (support : V → Finset Ω) (U : Finset Ω) : Finset V :=
  univ.filter fun v => support v = U

/-- Total probability of the flags that keep a label. -/
def survive (p : F → ℝ) (keep : F → V → Bool) (v : V) : ℝ :=
  ∑ f, if keep f v then p f else 0

/-- Each conditional output preserves or kills every operator coefficient. -/
def MaskAction (P : V → Matrix B B ℂ) (ρ : QIT.State (E × B))
    (σ : F → QIT.State (E × B)) (keep : F → V → Bool) : Prop :=
  ∀ f v, coeff (σ f).matrix (P v) = if keep f v then coeff ρ.matrix (P v) else 0

/-- A factor with a complete basis that extends the labels of one support.
The matching condition compares reference matrices and allows correlations
between the reference and every input register. -/
structure Enclosure (P : V → Matrix B B ℂ) (ρ : QIT.State (E × B)) (s : Finset V) where
  A : Type
  W : Type
  [finite : Fintype A]
  [decidable : DecidableEq A]
  [nonempty : Nonempty A]
  [labels : Fintype W]
  [eqLabel : DecidableEq W]
  reduced : QIT.State (E × A)
  basis : W → Matrix A A ℂ
  full : TraceBasis basis
  index : ↥s ↪ W
  matching : ∀ v : ↥s, coeff ρ.matrix (P v) = coeff reduced.matrix (basis (index v))

variable {P : V → Matrix B B ℂ} {ρ : QIT.State (E × B)} {s : Finset V}

def Enclosure.dim (r : Enclosure P ρ s) : ℕ := @Fintype.card r.A r.finite

def Enclosure.purity (r : Enclosure P ρ s) : ℝ :=
  letI := r.finite
  letI := r.decidable
  (density r.reduced).purity

end Noncomputability.ReferencePurity
end
end

/- Noncomputability.MaskModel -/
section
/-! # Independent binary half-space masks for Section IV

In a block of width b a label is a pair of b-bit words. A flag chooses a
binary change of basis. The mask keeps the inverse image of the subspace
on which the second word vanishes.
-/

noncomputable section
namespace Noncomputability.Mask

open Finset Sharing

abbrev Block (b : ℕ) := Word b × Word b
abbrev Change (b : ℕ) := Block b ≃ₗ[ZMod 2] Block b

instance changeFintype (b : ℕ) : Fintype (Change b) :=
  Fintype.ofInjective (fun g : Change b => (g : Block b → Block b))
    (fun _ _ h => LinearEquiv.ext (congrFun h))

variable {Ω : Type} (d : Ω → ℕ)

abbrev Label := ∀ i, Block (d i)
abbrev Flag := ∀ i, Change (d i)

def width (U : Finset Ω) : ℕ := ∑ i ∈ U, d i

variable [Fintype Ω]

def support (x : Label d) : Finset Ω := univ.filter fun i => x i ≠ 0

def keep (g : Flag d) (x : Label d) : Bool := decide (∀ i, (g i (x i)).2 = 0)

variable [DecidableEq Ω]

/-- The uniform law on the product of the local general linear groups. -/
def weight (_ : Flag d) : ℝ := 1 / (Fintype.card (Flag d) : ℝ)

end Noncomputability.Mask
end
end

/- Noncomputability.DisplacementModel -/
section
/-!
# Dual coordinates for the displacements

A displacement is named by its binary commutation character on the
whole label space. A mask with flag g averages exactly the characters
that vanish on every retained label.
-/
noncomputable section
namespace Noncomputability.Mask

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)

abbrev Dual := Label d →+ ZMod 2

instance dualFintype : Fintype (Dual d) :=
  Fintype.ofInjective (fun φ : Dual d => (φ : Label d → ZMod 2))
    (fun _ _ h => AddMonoidHom.ext (congrFun h))

def erase (g : Flag d) : AddSubgroup (Dual d) where
  carrier := {φ | ∀ x, keep d g x = true → φ x = 0}
  add_mem' := by
    intro φ ψ hφ hψ x hx
    rw [AddMonoidHom.add_apply,hφ x hx,hψ x hx,zero_add]
  zero_mem' := fun _ _ => rfl
  neg_mem' := by
    intro φ hφ x hx
    rw [AddMonoidHom.neg_apply,hφ x hx,neg_zero]

end Noncomputability.Mask
end
end

/- Noncomputability.UnionModel -/
section
/-! # Restriction of the commutation form to a union of blocks -/
noncomputable section
namespace Noncomputability.Mask
open RealPauli

variable {Ω : Type} [DecidableEq Ω] (d : Ω → ℕ)
  {b m : ℕ} (e : Label d ≃+ Survival.Label b m)

abbrev Pieces (S : Finset Ω) := ∀ i : ↥S, Block (d i.val)

/-- Insert zero labels in all blocks outside S. -/
def includeBlocks (S : Finset Ω) : Pieces d S →+ Label d where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_zero' := by funext i; simp
  map_add' x y := by
    funext i
    by_cases h : i ∈ S <;> simp [h]

def localLabels (S : Finset Ω) : Pieces d S →+ Survival.Label b m :=
  e.toAddMonoidHom.comp (includeBlocks d S)

/-- The radical counts the labels in the union commuting with all
other labels in that same union. -/
def nullity (S : Finset Ω) : ℕ :=
  Module.finrank (ZMod 2) (radical (localLabels d e S))

end Noncomputability.Mask
end
end


