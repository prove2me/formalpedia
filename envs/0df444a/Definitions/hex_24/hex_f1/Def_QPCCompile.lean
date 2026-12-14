-- Prove2me | Definitions.hex_24.hex_f1.Def_QPCCompile
-- name    : QPCCompile
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:42:33.026135+00:00
-- url     : https://prove2.me/theorems/24f1afc3-9d99-51b5-8a5c-80e1d9d1de23
-- title:
--   Matrix words for a synchronous game
-- statement:
--   The game payoff and the penalties for measurement defects are expanded as finite products of normalized operators. A high scoring projective strategy gives a positive integral for this expression.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.WordsGame, Positivity.WordsPoly, Positivity.WordsFilter, Positivity.WordsPenalty, Positivity.WordsCompile.

import Definitions.hex_21.hex_72.Def_QPCScore
import Definitions.hex_de.hex_8b.Def_QPCSeries
import Definitions.hex_ba.hex_81.Def_QPCPencil
import Definitions.hex_ec.hex_a9.Def_QPCGames
import Definitions.hex_50.hex_0b.Def_QPCCycles

/- Positivity.WordsGame -/
section
/-!
# Compiling the mixed score

The integer game table already lists a winning event four times its raw
weight. One rational factor therefore suffices for the whole list.
-/

namespace CapacityPositivity.Words

open Noncomputability GameEncoding FilterVector
open scoped Matrix

def mixed (t : Table) (e : Event) : Atom :=
  .inr (index t e.1.1 e.1.2, index t e.2.1 e.2.2)

def game (t : Table) : Expr :=
  t.winning.map fun e => (gameScale t, mixed t e)

private theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih,
      List.map_cons, List.sum_cons]

private theorem sum_cart {α β : Type} (l : List α) (r : List β) (f : α × β → ℝ) :
    ((cart l r).map f).sum = (l.map fun x => (r.map fun y => f (x,y)).sum).sum := by
  simp [cart, sum_flat, Function.comp_def]

private theorem sum_range (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i.val := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]

theorem winning_sum (t : Table) (f : Event → ℝ) :
    (t.winning.map f).sum =
      4 * (t.denominator : ℝ) * t.value (fun x a y b => f ((x.val,a.val),(y.val,b.val))) := by
  rw [Table.winning, sum_flat, sum_cart]
  simp only [GameEncoding.square, sum_cart, sum_range, Table.value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  cases h : t.D x y a b <;>
    simp [Table.copies, Table.accept_eq, h, List.map_const', nsmul_eq_mul, Table.weight_eq]
  ring

variable {M I : Type*} [Fintype M] [DecidableEq M]

theorem eval_game (t : Table) (A B : ℕ → Matrix M M ℂ) (v : M → ℂ)
    (x : t.Letters I) (P Q : I → Matrix M M ℂ)
    (hp : ∀ q a, A (index t q.val a.val) = P (x q a))
    (hq : ∀ q a, B (index t q.val a.val) = Q (x q a)) :
    eval A B v (game t) = t.score x P Q v := by
  let f := fun e => atom A B v (mixed t e)
  have he : eval A B v (game t) = (gameScale t).val * (t.winning.map f).sum := by
    rw [eval, game, List.map_map]
    exact List.sum_map_mul_left t.winning f (gameScale t).val
  rw [he, winning_sum, ← mul_assoc, gameScale_val, t.score_eq_value x P Q v]
  simp only [Table.value, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [f, mixed, atom, hp, hq, Table.symmPair, Table.rawPair]
  ring

section Effective
open Primrec

theorem mixed_rec : Primrec₂ mixed :=
  sumInr.comp ((index_rec fst (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd))).pair
    (index_rec fst (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))))

theorem game_rec : Primrec game :=
  list_map (g := fun t e => (gameScale t, mixed t e)) winning_rec
    ((gameScale_rec.comp fst).pair mixed_rec).to₂

end Effective

end CapacityPositivity.Words
end

/- Positivity.WordsPoly -/
section
/-!
# Expansion of noncommutative polynomials

Concatenation implements matrix multiplication, and word reversal
implements the adjoint for Hermitian letters. Lifting the squared
polynomial to a score gives the two squared residual norms at once.
-/

namespace CapacityPositivity.Words

open Noncomputability FilterVector
open scoped Matrix

def unitPoly : Poly := [((1,0,0),[])]

def letter (i : ℕ) : Poly := [((1,0,0),[i])]

def minus (p q : Poly) := p ++ scale (0,1,0) q

def times (p q : Poly) : Poly :=
  p.flatMap fun x => q.map fun y => (x.1.times y.1, x.2 ++ y.2)

def power (p : Poly) (n : ℕ) : Poly :=
  Nat.rec (motive := fun _ => Poly) unitPoly (fun _ a => times a p) n

def adjoint (p : Poly) : Poly := p.map fun x => (x.1, x.2.reverse)

def both (p : Poly) : Expr := p.map fun x => (x.1, .inl x.2)

def square (p : Poly) := both (times (adjoint p) p)

variable {M : Type*} [Fintype M] [DecidableEq M]
  (A B : ℕ → Matrix M M ℂ) (v : M → ℂ)

noncomputable def peval (p : Poly) : Matrix M M ℂ :=
  (p.map fun x => x.1.val • (x.2.map A).prod).sum

theorem peval_unit : peval A unitPoly = 1 := by simp [unitPoly, peval, Fraction.val_eq]

theorem peval_letter (i : ℕ) : peval A (letter i) = A i := by
  simp [letter, peval, Fraction.val_eq]

theorem peval_append (p q : Poly) : peval A (p ++ q) = peval A p + peval A q := by
  simp [peval]

theorem peval_scale (c : Fraction) (p : Poly) :
    peval A (scale c p) = c.val • peval A p := by
  induction p with
  | nil => simp [peval, scale]
  | cons x p ih =>
    unfold peval scale at *
    simp only [List.map_cons, List.sum_cons, ih, RationalMatrix.val_times, smul_add, smul_smul]

theorem peval_minus (p q : Poly) : peval A (minus p q) = peval A p - peval A q := by
  rw [minus, peval_append, peval_scale]
  simp [Fraction.val_eq, sub_eq_add_neg]

theorem peval_total (n : ℕ) (f : ℕ → Poly) :
    peval A (total n f) = ∑ i ∈ Finset.range n, peval A (f i) := by
  induction n with
  | zero => simp [total, peval]
  | succ n ih =>
    unfold total at *
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, peval_append, ih,
      Finset.sum_range_succ]

theorem peval_fin (n : ℕ) (f : ℕ → Poly) :
    peval A (total n f) = ∑ i : Fin n, peval A (f i.val) := by
  rw [peval_total, Finset.sum_range]

private theorem peval_monomial (x : Fraction × List ℕ) (q : Poly) :
    peval A (q.map fun y => (x.1.times y.1, x.2 ++ y.2)) =
      (x.1.val • (x.2.map A).prod) * peval A q := by
  induction q with
  | nil => simp [peval]
  | cons y q ih =>
    unfold peval at *
    simp only [List.map_cons, List.sum_cons, ih, RationalMatrix.val_times, List.map_append,
      List.prod_append, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm x.1.val y.1.val]

theorem peval_times (p q : Poly) : peval A (times p q) = peval A p * peval A q := by
  induction p with
  | nil => simp [times, peval]
  | cons x p ih =>
    rw [times, List.flatMap_cons, peval_append, peval_monomial]
    unfold times at ih
    rw [ih]
    simp only [peval, List.map_cons, List.sum_cons, add_mul]

theorem peval_power (p : Poly) (n : ℕ) : peval A (power p n) = peval A p ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact peval_unit A
  | succ n ih =>
    change peval A (times (power p n) p) = _
    rw [peval_times, ih, pow_succ]

private theorem reverse_prod (h : ∀ i, (A i).IsHermitian) (w : List ℕ) :
    (w.reverse.map A).prod = ((w.map A).prod)ᴴ := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons, List.map_append, List.prod_append, ih, List.map_cons,
      List.prod_cons, Matrix.conjTranspose_mul, (h i).eq, List.map_nil, List.prod_nil, mul_one]

theorem peval_adjoint (h : ∀ i, (A i).IsHermitian) (p : Poly) :
    peval A (adjoint p) = (peval A p)ᴴ := by
  induction p with
  | nil => simp [peval, adjoint]
  | cons x p ih =>
    unfold peval adjoint at *
    simp only [List.map_cons, List.sum_cons, ih, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, star_trivial, reverse_prod A h]

theorem eval_both (p : Poly) :
    eval A B v (both p) = pair v ((peval A p + peval B p) *ᵥ v) := by
  induction p with
  | nil => simp [eval, both, peval, pair]
  | cons x p ih =>
    unfold eval both peval at *
    simp only [List.map_cons, List.sum_cons]
    rw [ih, atom]
    conv => rhs; rw [add_add_add_comm, ← smul_add, Matrix.add_mulVec, Matrix.smul_mulVec]
    simp only [pair, dotProduct_add, dotProduct_smul, Complex.add_re, Complex.smul_re, smul_eq_mul]

omit [DecidableEq M] in
private theorem gram_pair (P : Matrix M M ℂ) :
    pair v ((Pᴴ * P) *ᵥ v) = length (P *ᵥ v) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← pair_self, pair, Matrix.dotProduct_mulVec, pair,
    Matrix.star_mulVec]

theorem eval_square (ha : ∀ i, (A i).IsHermitian) (hb : ∀ i, (B i).IsHermitian) (p : Poly) :
    eval A B v (square p) = length (peval A p *ᵥ v) ^ 2 + length (peval B p *ᵥ v) ^ 2 := by
  rw [square, eval_both, peval_times, peval_times, peval_adjoint A ha, peval_adjoint B hb,
    Matrix.add_mulVec, ← gram_pair, ← gram_pair]
  simp only [pair, dotProduct_add, Complex.add_re]

section Effective
open Primrec

theorem letter_rec : Primrec letter :=
  list_cons.comp ((const (1,0,0)).pair (list_cons.comp .id (const []))) (const [])

theorem minus_rec : Primrec₂ minus :=
  list_append.comp fst (scale_rec.comp (const (0,1,0)) snd)

theorem times_rec : Primrec₂ times := by
  refine (list_flatMap (g := fun (z : Poly × Poly) (x : Fraction × List ℕ) =>
    z.2.map fun y => (x.1.times y.1, x.2 ++ y.2)) fst ?_).to₂
  refine (list_map (g := fun (z : (Poly × Poly) × Fraction × List ℕ)
    (y : Fraction × List ℕ) => (z.2.1.times y.1, z.2.2 ++ y.2)) (snd.comp fst) ?_).to₂
  exact ((Fraction.times_rec.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
    (list_append.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂

theorem power_rec : Primrec₂ power :=
  (nat_rec' (h := fun (z : Poly × ℕ) (r : ℕ × Poly) => times r.2 z.1)
    snd (const unitPoly) (times_rec.comp (snd.comp snd) (fst.comp fst)).to₂).to₂

theorem adjoint_rec : Primrec adjoint :=
  list_map (g := fun (_ : Poly) (x : Fraction × List ℕ) => (x.1,x.2.reverse)) .id
    ((fst.comp snd).pair (list_reverse.comp (snd.comp snd))).to₂

theorem both_rec : Primrec both :=
  list_map (g := fun (_ : Poly) (x : Fraction × List ℕ) =>
    (x.1, (Sum.inl x.2 : Atom))) .id
    ((fst.comp snd).pair (sumInl.comp (snd.comp snd))).to₂

theorem square_rec : Primrec square := both_rec.comp (times_rec.comp adjoint_rec .id)

end Effective

end CapacityPositivity.Words
end

/- Positivity.WordsFilter -/
section
/-!
# Compiling the filter and the commutator

The spectral variable is the distinguished letter zero. The two
orientations therefore use identical syntax even when the spectra of
the endpoint marginals differ.
-/

namespace CapacityPositivity.Words

open Noncomputability FilterVector
open scoped Matrix

def complement : Poly := minus unitPoly (letter 0)
def centered : Poly := minus (scale (2,0,0) (letter 0)) unitPoly

def rootPoly (k : ℕ) : Poly :=
  times (letter 0) (total k fun n => scale (coeff n) (power complement n))

def yPoly (k n : ℕ) : Poly :=
  times (times (power centered n) (rootPoly k)) complement

def commutator (k i : ℕ) : Poly :=
  scale (4,0,0) (total k fun n => times (power centered n)
    (minus (times (letter i) (yPoly k n)) (times (yPoly k n) (letter i))))

variable {M : Type*} [Fintype M] [DecidableEq M]

omit [Fintype M] in
private theorem diag_one : diag (fun _ : M => 1) = 1 := by
  simp [diag]

omit [Fintype M] in
private theorem diag_smul (s : M → ℝ) (r : ℝ) : r • diag s = diag (fun i => r * s i) := by
  ext i j : 1
  by_cases h : i = j <;> simp [diag, h, Complex.real_smul]

private theorem diag_power (s : M → ℝ) (n : ℕ) :
    (diag s) ^ n = diag (fun i => s i ^ n) := by
  induction n with
  | zero => simp only [pow_zero, diag_one]
  | succ n ih => simp only [pow_succ, ih, diag_mul]

omit [Fintype M] in
private theorem diag_sum (f : ℕ → M → ℝ) (k : ℕ) :
    (∑ n ∈ Finset.range k, diag (f n)) = diag (fun i => ∑ n ∈ Finset.range k, f n i) := by
  ext i j : 1
  by_cases h : i = j <;> simp [diag, Matrix.sum_apply, h]

variable (A : ℕ → Matrix M M ℂ) {s : M → ℝ} (h : A 0 = diag s)

include h in
theorem peval_complement : peval A complement = diag (fun i => 1 - s i) := by
  rw [complement, peval_minus, peval_unit, peval_letter, h, ← diag_one, diag_sub]

include h in
theorem peval_centered (n : ℕ) :
    peval A (power centered n) = filterPower s n := by
  have h₂ : Fraction.val (2,0,0) = 2 := by norm_num [Fraction.val_eq]
  rw [peval_power, centered, peval_minus, peval_scale, h₂, peval_letter, peval_unit, h,
    diag_smul, ← diag_one, diag_sub, diag_power]
  rfl

include h in
theorem peval_rootPoly (k : ℕ) :
    peval A (rootPoly k) = diag (fun i => filterPolynomial k (s i)) := by
  rw [rootPoly, peval_times, peval_letter, h, peval_total]
  simp only [peval_scale, coeff_val, peval_power, peval_complement A h, diag_power, diag_smul]
  rw [diag_sum, diag_mul]
  rfl

include h in
theorem peval_yPoly (k n : ℕ) : peval A (yPoly k n) = Y s k n := by
  rw [yPoly, peval_times, peval_times, peval_centered A h, peval_rootPoly A h,
    complement, peval_minus, peval_unit, peval_letter, h, Y]

include h in
theorem peval_commutator (k i : ℕ) :
    peval A (commutator k i) = Xi s (A i) k := by
  have h₄ : Fraction.val (4,0,0) = 4 := by norm_num [Fraction.val_eq]
  rw [commutator, peval_scale, h₄, peval_total, Xi]
  simp only [peval_times, peval_minus, peval_centered A h, peval_yPoly A h, peval_letter]

section Effective
open Primrec

theorem rootPoly_rec : Primrec rootPoly :=
  times_rec.comp (const (letter 0)) (total_rec
    (f := fun (_ : ℕ) n => scale (coeff n) (power complement n)) .id
    (scale_rec.comp (coeff_rec.comp snd) (power_rec.comp (const complement) snd)).to₂)

theorem yPoly_rec : Primrec₂ yPoly :=
  times_rec.comp (times_rec.comp (power_rec.comp (const centered) snd) (rootPoly_rec.comp fst))
    (const complement)

theorem commutator_rec : Primrec₂ commutator := by
  have hl : Primrec fun z : (ℕ × ℕ) × ℕ => letter z.1.2 := letter_rec.comp (snd.comp fst)
  have hy : Primrec fun z : (ℕ × ℕ) × ℕ => yPoly z.1.1 z.2 := yPoly_rec.comp (fst.comp fst) snd
  have hc : Primrec fun z : (ℕ × ℕ) × ℕ =>
      minus (times (letter z.1.2) (yPoly z.1.1 z.2)) (times (yPoly z.1.1 z.2) (letter z.1.2)) :=
    minus_rec.comp (times_rec.comp hl hy) (times_rec.comp hy hl)
  exact scale_rec.comp (const (4,0,0)) (total_rec (f := fun (z : ℕ × ℕ) n =>
    times (power centered n) (minus (times (letter z.2) (yPoly z.1 n))
      (times (yPoly z.1 n) (letter z.2)))) fst
    (times_rec.comp (power_rec.comp (const centered) snd) hc).to₂)

end Effective

end CapacityPositivity.Words
end

/- Positivity.WordsPenalty -/
section
/-!
# Compiling the quadratic penalty

Both sums run over genuine letters of the game alphabet. The
distinguished sum letter occurs in the question residual and as the
argument of each filter polynomial.
-/

namespace CapacityPositivity.Words

open Noncomputability GameEncoding FilterVector
open scoped Matrix

def questionPoly (t : Table) (q : ℕ) : Poly :=
  minus (scale (questionScale t) (total t.answers fun a => letter (index t q a))) (letter 0)

def penalty (t : Table) : Expr :=
  scale (t.degree,0,0) (total t.questions fun q => square (questionPoly t q)) ++
    total t.questions fun q => total t.answers fun a =>
      square (commutator t.degree (index t q a))

variable {M I : Type*} [Fintype M] [DecidableEq M]

theorem peval_questionPoly (t : Table) (A : ℕ → Matrix M M ℂ) {h : M → ℝ}
    (ha : A 0 = diag h) (x : t.Letters I) (P : I → Matrix M M ℂ)
    (hp : ∀ q a, A (index t q.val a.val) = P (x q a)) (q : Fin t.questions) :
    peval A (questionPoly t q.val) =
      t.scale • (∑ a, P (x q a)) - diag h := by
  rw [questionPoly, peval_minus, peval_scale, questionScale_val, peval_fin, peval_letter, ha]
  simp only [peval_letter, hp]

theorem eval_penalty (t : Table) (A B : ℕ → Matrix M M ℂ) (v : M → ℂ)
    {h j : M → ℝ} (ha : A 0 = diag h) (hb : B 0 = diag j)
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (x : t.Letters I) (P Q : I → Matrix M M ℂ)
    (hp : ∀ q a, A (index t q.val a.val) = P (x q a))
    (hq : ∀ q a, B (index t q.val a.val) = Q (x q a)) :
    eval A B v (penalty t) = t.penalty x h j P Q v := by
  have val : Fraction.val (t.degree,0,0) = t.degree := by simp [Fraction.val_eq]
  rw [penalty, eval_append, eval_scale, val, Table.penalty]
  simp only [eval_fin, eval_square A B v hA hB,
    peval_questionPoly t A ha x P hp, peval_questionPoly t B hb x Q hq,
    peval_commutator A ha, peval_commutator B hb, hp, hq,
    Table.questionError, Table.letterError]

section Effective
open Primrec

theorem questionPoly_rec : Primrec₂ questionPoly :=
  minus_rec.comp (scale_rec.comp (questionScale_rec.comp fst)
    (total_rec (f := fun (z : Table × ℕ) a => letter (index z.1 z.2 a))
      (answers_rec.comp fst)
      (letter_rec.comp (index_rec (fst.comp fst) (snd.comp fst) snd)).to₂)) (const (letter 0))

theorem penalty_rec : Primrec penalty := by
  have hi : Primrec fun z : (Table × ℕ) × ℕ => index z.1.1 z.1.2 z.2 :=
    index_rec (fst.comp fst) (snd.comp fst) snd
  have hc : Primrec₂ fun (z : Table × ℕ) a => square (commutator z.1.degree (index z.1 z.2 a)) :=
    square_rec.comp (commutator_rec.comp (degree_rec.comp (fst.comp fst)) hi)
  have hl : Primrec₂ fun t q => total t.answers fun a =>
      square (commutator t.degree (index t q a)) :=
    total_rec (answers_rec.comp fst) hc
  have hq : Primrec₂ fun t q => square (questionPoly t q) := square_rec.comp questionPoly_rec
  exact list_append.comp (scale_rec.comp (degree_rec.pair (const (0,0)))
    (total_rec questions_rec hq)) (total_rec questions_rec hl)

end Effective

end CapacityPositivity.Words
end

/- Positivity.WordsCompile -/
section
/-!
# A primitive recursive expansion of the penalized game score

The empty word contributes twice the squared norm. The distinguished
letter and its square yield the weighted norm by complementary
diagonalization. All coefficients and all words are computed solely
from the integer game table.
-/

namespace CapacityPositivity.Words

open Noncomputability GameEncoding FilterVector
open scoped Matrix

def base : Expr := [((1,0,1), .inl [])]

def weight : Expr := both (scale (1,0,1) (times (letter 0) complement))

def compile (t : Table) : Expr :=
  game t ++ scale (0,3,3) weight ++ scale (0,1,99) base ++
    scale (penaltyScale t).flip (penalty t)

open Primrec in
theorem compile_rec : Primrec compile :=
  list_append.comp (list_append.comp
    (list_append.comp game_rec (const (scale (0,3,3) weight))) (const (scale (0,1,99) base)))
    (scale_rec.comp (Fraction.flip_rec.comp penaltyScale_rec) penalty_rec)

variable {M I : Type*} [Fintype M] [DecidableEq M]
  (A B : ℕ → Matrix M M ℂ) (v : M → ℂ)

theorem eval_base : eval A B v base = length v ^ 2 := by
  have h : Fraction.val (1,0,1) = 1 / 2 := by norm_num [Fraction.val_eq]
  simp only [base, eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    atom, List.prod_nil, Matrix.add_mulVec, Matrix.one_mulVec, h]
  rw [← pair_self]
  simp only [pair, dotProduct_add, Complex.add_re]
  ring

theorem eval_weight {h : M → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (ha : A 0 = diag h) (hb : B 0 = diag (fun i => 1 - h i)) :
    eval A B v weight = length (psi h v) ^ 2 := by
  have hf : Fraction.val (1,0,1) = 1 / 2 := by norm_num [Fraction.val_eq]
  have he : (fun i => (1 - h i) * (1 - (1 - h i))) = fun i => h i * (1 - h i) := by
    funext i
    ring
  rw [weight, eval_both, peval_scale, peval_scale, peval_times, peval_times, peval_letter,
    peval_letter, ha, hb, peval_complement A ha, peval_complement B hb, diag_mul, diag_mul,
    he, ← add_smul, hf, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul,
    ← pair_self, psi, pair_move (diag_hermitian _), Matrix.mulVec_mulVec, diag_mul]
  have hp (i : M) : 0 ≤ h i * (1 - h i) :=
    mul_nonneg (hh i).1 (sub_nonneg.mpr (hh i).2)
  simp only [← sq, Real.sq_sqrt (hp _)]

/-- Exact equality in arbitrary finite dimension, with any interpretation
of the letter indices agreeing with the selected game letters. -/
theorem eval_compile (t : Table) (A B : ℕ → Matrix M M ℂ) (v : M → ℂ)
    {h : M → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    (ha : A 0 = diag h) (hb : B 0 = diag (fun i => 1 - h i))
    (hA : ∀ i, (A i).IsHermitian) (hB : ∀ i, (B i).IsHermitian)
    (x : t.Letters I) (P Q : I → Matrix M M ℂ)
    (hp : ∀ q a, A (index t q.val a.val) = P (x q a))
    (hq : ∀ q a, B (index t q.val a.val) = Q (x q a)) :
    eval A B v (compile t) =
      penalizedScore t.size t.eta (length v ^ 2) (length (psi h v) ^ 2)
        (t.penalty x h (fun i => 1 - h i) P Q v) (t.score x P Q v) := by
  have hf : Fraction.val (0,3,3) = -(3 / 4) := by norm_num [Fraction.val_eq]
  have hg : Fraction.val (0,1,99) = -(1 / 100) := by norm_num [Fraction.val_eq]
  rw [compile, eval_append, eval_append, eval_append, eval_scale, eval_scale, eval_scale,
    eval_base, eval_weight A B v hh ha hb, eval_game t A B v x P Q hp hq,
    eval_penalty t A B v ha hb hA hB x P Q hp hq, hf, hg, Fraction.val_flip, penaltyScale_val,
    penalizedScore]
  ring

end CapacityPositivity.Words
end

/- Positivity.GameBlocks -/
section
/-!
# Two endpoint states for a synchronous witness

Each question shares a single measurement between row and column. The two
auxiliary letters exchange their weights between the endpoints. Both memory
marginals are maximally mixed, even for singular measurement effects.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open Nonadditivity Entropy Preparation
open Matrix
open scoped ComplexOrder MatrixOrder Kronecker

abbrev Alphabet (t : Table) := (Fin t.questions × Fin t.answers) ⊕ Bool

namespace Scalar

variable {t : Table} {I : Type} {d : ℕ}

def aux (t : Table) (b z : Bool) : ℝ := (if z = b then 3 else 1) / (2 * t.size)

def part (E : t.Effects d) (e : t.Alphabet ≃ I) (b : Bool) (i : I) : Mat d ℂ :=
  (d : ℝ)⁻¹ • match e.symm i with
    | .inl (q,a) => t.scale⁻¹ • E q a
    | .inr z => aux t b z • (1 : Mat d ℂ)

theorem size_pos (t : Table) : 0 < (t.size : ℝ) :=
  lt_of_lt_of_le (by norm_num) t.size_ge

theorem scale_pos (t : Table) : 0 < t.scale := by
  have h : 0 < (t.questions : ℝ) := by unfold questions; positivity
  unfold scale
  positivity

theorem aux_pos (t : Table) (b z : Bool) : 0 < aux t b z := by
  have hs := size_pos t
  unfold aux
  split <;> positivity

theorem part_letter (E : t.Effects d) (e : t.Alphabet ≃ I) (b : Bool) (q a) :
    part E e b (e (.inl (q,a))) = (d : ℝ)⁻¹ • (t.scale⁻¹ • E q a) := by
  simp [part]

theorem part_aux (E : t.Effects d) (e : t.Alphabet ≃ I) (b z : Bool) :
    part E e b (e (.inr z)) = (d : ℝ)⁻¹ • (aux t b z • (1 : Mat d ℂ)) := by
  simp [part]

theorem part_psd (E : t.Effects d) (e : t.Alphabet ≃ I) (he : t.Normalized E)
    (b : Bool) (i : I) : (part E e b i).PosSemidef := by
  apply Matrix.PosSemidef.smul _ (by positivity : 0 ≤ (d : ℝ)⁻¹)
  cases h : e.symm i with
  | inl p => exact (he.1 p.1 p.2).smul (inv_nonneg.mpr t.scale_nonneg)
  | inr z => exact Matrix.PosSemidef.one.smul (aux_pos t b z).le

private theorem weights (t : Table) (b : Bool) :
    (t.questions : ℝ) * t.scale⁻¹ + (aux t b true + aux t b false) = 1 := by
  have hs := size_pos t
  have hc := scale_pos t
  have h := t.scale_card
  rw [Fintype.card_fin] at h
  have hq : (t.questions : ℝ) * t.scale⁻¹ =
      ((t.size : ℝ) - 2) / (t.size : ℝ) := by
    have h' : (t.size : ℝ) - 2 = (t.questions : ℝ) * t.answers := by
      simp [size]
    rw [h', ← h, mul_div_mul_right _ _ (by unfold answers; positivity : (t.answers : ℝ) ≠ 0),
      div_eq_mul_inv]
  rw [hq]
  cases b <;> norm_num [aux] <;> field_simp <;> ring

variable [Fintype I]

theorem part_sum (E : t.Effects d) (e : t.Alphabet ≃ I) (he : t.Normalized E) (b : Bool) :
    ∑ i, part E e b i = (d : ℝ)⁻¹ • (1 : Mat d ℂ) := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [part_letter, part_aux, ← Finset.smul_sum, he.2, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [← smul_add, ← smul_add, smul_smul, ← add_smul, ← add_smul,
    mul_comm t.scale⁻¹, weights, one_smul]

def marginal (E : t.Effects d) (e : t.Alphabet ≃ I) (hd : 0 < d)
    (he : t.Normalized E) (b : Bool) : Marginal I (Fin d) where
  x := fun _ => (d : ℝ)⁻¹
  part := part E e b
  pos := fun _ => by positivity
  psd := part_psd E e he b
  total := by
    rw [part_sum E e he b]
    ext i j
    by_cases hij : i = j <;> simp [hij, Complex.real_smul]

def model (E : t.Effects d) (e : t.Alphabet ≃ I) (hd : 0 < d)
    (he : t.Normalized E) : Coordinates I (Fin d) where
  row := marginal E e hd he true
  col := marginal E e hd he false
  diff := fun i => part E e true i - part E e false i

variable [DecidableEq I]

private def state (E : t.Effects d) (e : t.Alphabet ≃ I) (hd : 0 < d)
    (he : t.Normalized E) (b : Bool) : DensityMatrix (I × Fin d) where
  matrix := ∑ i, (ClassicalCopy.basis i).matrix ⊗ₖ part E e b i
  positive := Matrix.posSemidef_sum _ fun i _ =>
    (ClassicalCopy.basis i).positive.kronecker (part_psd E e he b i)
  normalized := by
    have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    simp only [Matrix.trace_sum, Matrix.trace_kronecker, DensityMatrix.normalized, one_mul]
    rw [← Matrix.trace_sum, part_sum E e he b, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ hn]

private theorem state_block (E : t.Effects d) (e : t.Alphabet ≃ I) (hd : 0 < d)
    (he : t.Normalized E) (b : Bool) (i : I) :
    block (state E e hd he b) i = part E e b i := by
  ext a c : 1
  simp [block, state, Matrix.sum_apply, ClassicalCopy.basis_matrix,
    Matrix.single_apply]

theorem inputs (E : t.Effects d) (e : t.Alphabet ≃ I) (hd : 0 < d) (he : t.Normalized E) :
    ∃ ρ σ : DensityMatrix (I × Fin d), (model E e hd he).Represents ρ σ 1 1 ∧
      (block ρ (e (.inr true))).PosDef ∧ (block σ (e (.inr true))).PosDef := by
  have pd (b : Bool) : (block (state E e hd he b) (e (.inr true))).PosDef := by
    rw [state_block, part_aux]
    exact (Matrix.PosDef.one.smul (aux_pos t b true)).smul (by positivity)
  refine ⟨state E e hd he true,state E e hd he false,?_,pd true,pd false⟩
  simp [Coordinates.Represents, model, marginal, state_block]

end Scalar
end CapacityPositivity.GameEncoding.Table
end
end

/- Positivity.GameProduct -/
section
/-!
# Acceptance on two local registers

Both arguments of the tensor product are effects on the Hilbert spaces
themselves. A matrix acting by right multiplication on coefficients is
therefore transposed before applying the column operator.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix FilterVector
open scoped ComplexOrder MatrixOrder Kronecker

abbrev Joint (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ
abbrev StateVec (d : ℕ) := Fin d × Fin d → ℂ

variable {d : ℕ}

def onRow (A : Mat d ℂ) : Joint d := A ⊗ₖ (1 : Mat d ℂ)
def onCol (B : Mat d ℂ) : Joint d := (1 : Mat d ℂ) ⊗ₖ B

theorem tensor_nonneg {E F : Mat d ℂ} (he : 0 ≤ E) (hf : 0 ≤ F) : 0 ≤ E ⊗ₖ F :=
  ((Matrix.nonneg_iff_posSemidef.mp he).kronecker (Matrix.nonneg_iff_posSemidef.mp hf)).nonneg

theorem onRow_nonneg {E : Mat d ℂ} (he : 0 ≤ E) : 0 ≤ onRow E :=
  tensor_nonneg he zero_le_one

theorem onCol_nonneg {E : Mat d ℂ} (he : 0 ≤ E) : 0 ≤ onCol E :=
  tensor_nonneg zero_le_one he

theorem onRow_le {E : Mat d ℂ} {m : ℝ} (h : E ≤ m • (1 : Mat d ℂ)) :
    onRow E ≤ m • (1 : Joint d) := by
  have h' := onRow_nonneg (sub_nonneg.mpr h)
  have hs (A B : Mat d ℂ) : onRow (A - B) = onRow A - onRow B := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [onRow, kronecker_apply, Matrix.sub_apply, sub_mul]
  rwa [hs, onRow, smul_kronecker, one_kronecker_one, sub_nonneg] at h'

theorem onRow_mul (E F : Mat d ℂ) : onRow E * onRow F = onRow (E * F) := by
  rw [onRow, onRow, ← mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem onCol_mul (E F : Mat d ℂ) : onCol E * onCol F = onCol (E * F) := by
  rw [onCol, onCol, ← mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem onRow_onCol (E F : Mat d ℂ) : onRow E * onCol F = E ⊗ₖ F := by
  rw [onRow, onCol, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem product_pair {E : Mat d ℂ} (he : 0 ≤ E) (F : Mat d ℂ) (ψ : StateVec d) :
    pair (onRow E *ᵥ ψ) (onCol F *ᵥ ψ) = pair ψ ((E ⊗ₖ F) *ᵥ ψ) := by
  rw [pair_move (Matrix.nonneg_iff_posSemidef.mp (onRow_nonneg he)).isHermitian,
    Matrix.mulVec_mulVec, onRow_onCol]

theorem sandwich_pair {E F S T : Mat d ℂ} (he : 0 ≤ E) (hs : 0 ≤ S) (ht : 0 ≤ T)
    (M N : Mat d ℂ) (hm : S * M * S = E) (hn : T * N * T = F) (ψ : StateVec d) :
    pair (onRow E *ᵥ ψ) (onCol F *ᵥ ψ) =
    pair ((S ⊗ₖ T) *ᵥ ψ) ((M ⊗ₖ N) *ᵥ ((S ⊗ₖ T) *ᵥ ψ)) := by
  rw [product_pair he, pair_move (Matrix.nonneg_iff_posSemidef.mp
    (tensor_nonneg hs ht)).isHermitian, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← mul_kronecker_mul, ← mul_kronecker_mul, hm, hn]

variable {A B : Type} [Fintype A] [Fintype B]

def accepting (V : A × B → Bool) (M : A → Mat d ℂ) (N : B → Mat d ℂ) : Joint d :=
  ∑ p, if V p then M p.1 ⊗ₖ N p.2 else 0

theorem accepting_effect (V : A × B → Bool) {M : A → Mat d ℂ} {N : B → Mat d ℂ}
    (hm : ∀ a, 0 ≤ M a) (hn : ∀ b, 0 ≤ N b) (hms : ∑ a, M a = 1) (hns : ∑ b, N b = 1) :
    0 ≤ accepting V M N ∧ accepting V M N ≤ 1 := by
  have hall : ∑ p : A × B, M p.1 ⊗ₖ N p.2 = (1 : Joint d) := by
    have hs : (∑ a, M a) ⊗ₖ (∑ b, N b) = (1 : Joint d) := by
      rw [hms, hns, one_kronecker_one]
    rw [Fintype.sum_prod_type, ← hs]
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [Matrix.sum_apply, kronecker_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  constructor
  · apply Finset.sum_nonneg
    intro p _
    split
    · exact tensor_nonneg (hm _) (hn _)
    · exact le_rfl
  · refine le_trans ?_ hall.le
    apply Finset.sum_le_sum
    intro p _
    split
    · exact le_rfl
    · exact tensor_nonneg (hm _) (hn _)

theorem accepting_pair (V : A × B → Bool) (M : A → Mat d ℂ) (N : B → Mat d ℂ)
    (ψ : StateVec d) :
    pair ψ (accepting V M N *ᵥ ψ) =
      ∑ p, (if V p then 1 else 0) * pair ψ ((M p.1 ⊗ₖ N p.2) *ᵥ ψ) := by
  rw [pair, accepting, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases V p <;> simp [pair]

end CapacityPositivity.GameEncoding
end
end

/- Positivity.GameUniform -/
section
/-!
# Coordinates of the maximally mixed marginals

The whitening matrix is a scalar multiple of the identity, independent
of the interpolation parameter. The total displacement vanishes and the
two auxiliary displacements are negatives of each other.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table.Scalar

open Matrix FilterVector
open scoped ComplexOrder MatrixOrder Kronecker

variable {t : Table} {I : Type} {d : ℕ}

theorem diag_const {L : Type} [DecidableEq L] (r : ℝ) :
    FilterVector.diag (fun _ : L => r) = r • (1 : Matrix L L ℂ) := by
  ext i j
  by_cases hij : i = j <;> simp [FilterVector.diag, hij, Complex.real_smul]

def amp (t : Table) (d : ℕ) : ℝ := Real.sqrt (d : ℝ)⁻¹ / (t.size : ℝ)

def witness (t : Table) (d : ℕ) : StateVec d := amp t d • vector (1 : Mat d ℂ)

theorem amp_sq (t : Table) (d : ℕ) : amp t d ^ 2 = (d : ℝ)⁻¹ / (t.size : ℝ) ^ 2 := by
  rw [amp, div_pow, Real.sq_sqrt (by positivity)]

theorem length_witness (t : Table) (hd : 0 < d) :
    length (witness t d) ^ 2 = 1 / (t.size : ℝ) ^ 2 := by
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hs := size_pos t
  rw [witness, length_smul, mul_pow, sq_abs, amp_sq, ← pair_self, pair, vector_unit,
    Complex.ofReal_re, massC_trace, conjTranspose_one, Matrix.one_mul, Matrix.trace_one,
    Fintype.card_fin, Complex.natCast_re]
  field_simp

variable [Fintype I] (E : t.Effects d) (e : t.Alphabet ≃ I) (hd : 0 < d) (he : t.Normalized E)
    (s : ℝ)

theorem den_eq (p : Fin d × Fin d) : (model E e hd he).den s p = (d : ℝ)⁻¹ := by
  change (1 - s) * (d : ℝ)⁻¹ + s * (d : ℝ)⁻¹ = _
  ring

theorem h_eq : (model E e hd he).h s = fun _ => 1 - s := by
  funext p
  rw [Coordinates.h, den_eq]
  exact mul_div_cancel_right₀ _ (show (d : ℝ)⁻¹ ≠ 0 by positivity)

theorem j_eq : (model E e hd he).j s = fun _ => s := by
  funext p
  rw [Coordinates.j, h_eq, sub_sub_cancel]

theorem W_eq :
    (model E e hd he).W s = (Real.sqrt (d : ℝ)⁻¹)⁻¹ • (1 : Joint d) := by
  simp only [Coordinates.W,den_eq,diag_const]

private theorem whiten (hd : 0 < d) (u r : ℝ) :
    (Real.sqrt (d : ℝ)⁻¹)⁻¹ * (u * ((d : ℝ)⁻¹ * (r * (Real.sqrt (d : ℝ)⁻¹)⁻¹))) =
    u * r := by
  have hs : 0 < Real.sqrt (d : ℝ)⁻¹ := Real.sqrt_pos.mpr (by positivity)
  have hd' := Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ)⁻¹)
  field_simp
  rw [one_div,hd']
  field_simp

theorem A_eq (q a) :
    (model E e hd he).A s (e (.inl (q,a))) =
      ((1-s) * t.scale⁻¹) • onRow (E q a) := by
  rw [Coordinates.A, W_eq]
  change _ * ((1-s) • (part E e true (e (.inl (q,a))) ⊗ₖ (1 : Mat d ℂ))) * _ = _
  rw [part_letter]
  simp only [onRow, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.one_mul, smul_smul]
  congr 1
  convert whiten hd (1-s) t.scale⁻¹ using 1
  ring

theorem B_eq (q a) :
    (model E e hd he).B s (e (.inl (q,a))) =
      (s * t.scale⁻¹) • onCol (E q a)ᵀ := by
  rw [Coordinates.B, W_eq]
  change _ * (s • ((1 : Mat d ℂ) ⊗ₖ (part E e false (e (.inl (q,a))))ᵀ)) * _ = _
  rw [part_letter]
  simp only [onCol, Matrix.transpose_smul, Matrix.kronecker_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul]
  congr 1
  convert whiten hd s t.scale⁻¹ using 1
  ring

private theorem total_zero : (model E e hd he).total s = 0 := by
  have h : (∑ i, vector ((model E e hd he).diff i)) = 0 := by
    funext p
    simp only [Finset.sum_apply, vector, ← Matrix.sum_apply]
    simp only [model, Finset.sum_sub_distrib, part_sum E e he, sub_self, Matrix.zero_apply,
      Pi.zero_apply]
  change ∑ i, (model E e hd he).W s *ᵥ vector ((model E e hd he).diff i) = _
  rw [← Matrix.mulVec_sum,h,Matrix.mulVec_zero]

theorem v_eq (i : I) :
    (model E e hd he).v s i =
    (Real.sqrt (d : ℝ)⁻¹)⁻¹ • vector (part E e true i - part E e false i) := by
  rw [Coordinates.v, total_zero, Matrix.mulVec_zero, sub_zero, Coordinates.raw, W_eq,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

theorem v_letter (q a) : (model E e hd he).v s (e (.inl (q,a))) = 0 := by
  rw [v_eq,part_letter,part_letter,sub_self]
  exact smul_zero _

theorem v_plus : (model E e hd he).v s (e (.inr true)) = witness t d := by
  rw [v_eq, part_aux, part_aux, ← smul_sub, ← sub_smul]
  have h : (Real.sqrt (d : ℝ)⁻¹)⁻¹ * ((d : ℝ)⁻¹ * (aux t true true - aux t false true)) =
      amp t d := by
    have hs := size_pos t
    have hr : 0 < Real.sqrt (d : ℝ)⁻¹ := Real.sqrt_pos.mpr (by positivity)
    norm_num [amp,aux]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    ring
  change _ • ((d : ℝ)⁻¹ • ((aux t true true - aux t false true) • vector (1 : Mat d ℂ))) = _
  rw [smul_smul, smul_smul, mul_assoc, h]
  rfl

theorem v_minus : (model E e hd he).v s (e (.inr false)) = -witness t d := by
  rw [← v_plus E e hd he s, v_eq, v_eq, part_aux, part_aux, part_aux, part_aux]
  have h₁ : aux t true false = aux t false true := by simp [aux]
  have h₂ : aux t false false = aux t true true := by simp [aux]
  rw [h₁,h₂, ← smul_neg]
  funext p
  simp [vector,sub_eq_add_neg,add_comm]

end CapacityPositivity.GameEncoding.Table.Scalar
end
end

/- Positivity.GameScalar -/
section
/-!
# The high-value score for the scalar pencil

The two commutators vanish independently of the truncation degree. For
the identity coefficient vector, swapping the effects preserves their
trace pairing. Thus both orientations have the same tracial score.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table.Scalar

open Matrix FilterVector
open scoped ComplexOrder MatrixOrder Kronecker

variable {t : Table} {I : Type} {d : ℕ}

def letters (e : t.Alphabet ≃ I) : t.Letters I :=
  fun q a => e (.inl (q,a))

private theorem Xi_zero {L : Type} [Fintype L] [DecidableEq L] (s : ℝ) (A : Matrix L L ℂ)
    (k : ℕ) : Xi (fun _ => s) A k = 0 := by
  have h (n : ℕ) : ∃ r : ℝ, Y (fun _ : L => s) k n = r • (1 : Matrix L L ℂ) := by
    have hf : filterPower (fun _ : L => s) n = ((2 * s - 1) ^ n) • (1 : Matrix L L ℂ) :=
      diag_const _
    rw [Y, hf, diag_const, diag_const,
      show (1 : Matrix L L ℂ) - s • 1 = (1 - s) • (1 : Matrix L L ℂ) by
        rw [sub_smul,one_smul]]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,smul_smul]
    exact ⟨_,rfl⟩
  unfold Xi
  rw [Finset.sum_eq_zero,smul_zero]
  intro n _
  obtain ⟨r,hr⟩ := h n
  rw [hr,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,sub_self,Matrix.mul_zero]

private theorem rows (E : t.Effects d) (he : t.Normalized E) (q : Fin t.questions) :
    ∑ a, onRow (E q a) = 1 := by
  rw [← Matrix.one_kronecker_one (m := Fin d) (n := Fin d)]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  rw [Matrix.sum_apply]
  simp only [onRow,Matrix.kronecker_apply,← Finset.sum_mul,
    ← Matrix.sum_apply,he.2]

private theorem cols (E : t.Effects d) (he : t.Normalized E) (q : Fin t.questions) :
    ∑ a, onCol (E q a)ᵀ = 1 := by
  rw [← Matrix.one_kronecker_one (m := Fin d) (n := Fin d)]
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  rw [Matrix.sum_apply]
  simp only [onCol,Matrix.kronecker_apply,Matrix.transpose_apply,
    ← Finset.mul_sum,← Matrix.sum_apply,he.2, Matrix.one_apply,eq_comm]

private theorem trace_pair (E F : Mat d ℂ) (he : 0 ≤ E) :
    pair (onRow E *ᵥ vector (1 : Mat d ℂ)) (onCol Fᵀ *ᵥ vector (1 : Mat d ℂ)) =
      (E * F).trace.re := by
  rw [product_pair he, pair, ← born_tensor]
  simp [born]

private theorem pair_smul (c u : ℝ) (v w : StateVec d) :
    pair (c • v) (u • w) = c * u * pair v w := by
  rw [pair,star_smul,star_trivial,smul_dotProduct,dotProduct_smul,
    Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,pair,mul_assoc]

variable [Fintype I] (E : t.Effects d) (e : t.Alphabet ≃ I) (hd : 0 < d) (he : t.Normalized E)
    (s : ℝ)

theorem penalty_zero (v : StateVec d) :
    let C := model E e hd he
    t.penalty (letters e) (C.h s) (C.j s) (C.A s) (C.B s) v = 0 := by
  have sc (u : ℝ) : t.scale * (u * t.scale⁻¹) = u := by
    have hn := scale_pos t
    field_simp
  simp only [penalty,questionError,letterError,letters,A_eq,B_eq,h_eq,j_eq,
    ← Finset.smul_sum, rows E he,cols E he,smul_smul,sc,diag_const,sub_self,Xi_zero,
    Matrix.zero_mulVec]
  simp [length]

theorem psi_length (hs : s ∈ Set.Ioo (0:ℝ) 1) (v : StateVec d) :
    length (psi ((model E e hd he).h s) v) ^ 2 = s * (1-s) * length v ^ 2 := by
  rw [h_eq,psi,sub_sub_cancel,diag_const,Matrix.smul_mulVec,Matrix.one_mulVec,
    length_smul,mul_pow,sq_abs,Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hs.2.le) hs.1.le),
    mul_comm (1-s)]

theorem raw_trace (q a y b) :
    let C := model E e hd he
    rawPair (C.A s) (C.B s) (witness t d) (letters e q a) (letters e y b) =
      (1-s) * s * t.scale⁻¹ ^ 2 * amp t d ^ 2 * (E q a * E y b).trace.re := by
  simp only [rawPair,letters,A_eq,B_eq,witness,Matrix.smul_mulVec,Matrix.mulVec_smul,
    pair_smul]
  rw [trace_pair _ _ (he.1 q a).nonneg]
  ring

def success (E : t.Effects d) : ℝ :=
  t.value (fun q a y b => (E q a * E y b).trace.re / (d : ℝ))

theorem score_eq :
    let C := model E e hd he
    t.score (letters e) (C.A s) (C.B s) (witness t d) =
      success E * (s * (1-s) * length (witness t d) ^ 2) := by
  have h (q a y b) :
      let C := model E e hd he
      t.scale ^ 2 * t.symmPair (letters e) (rawPair (C.A s) (C.B s) (witness t d))
        (q,y) (a,b) =
        (E q a * E y b).trace.re / (d : ℝ) * (s * (1-s) * length (witness t d) ^ 2) := by
    have hc := scale_pos t
    have hs := size_pos t
    simp only [symmPair,raw_trace,amp_sq,length_witness t hd]
    rw [Matrix.trace_mul_comm (E y b)]
    field_simp
    ring
  simp only [score_eq_value,h,success,value,Finset.sum_mul,mul_assoc]

end CapacityPositivity.GameEncoding.Table.Scalar
end
end

/- Positivity.GameHigh -/
section
/-!
# High-value endpoint witnesses

The same pair of states works for every interior interpolation parameter.
A full-rank auxiliary block survives at both endpoints, so the measurement
effects themselves can have a kernel.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open Nonadditivity Entropy Preparation FilterVector
open scoped ComplexOrder

theorem high_coordinates {I : Type} [Fintype I] [DecidableEq I] {t : Table}
    (h : t.High) (e : ((Fin t.questions × Fin t.answers) ⊕ Bool) ≃ I) :
    ∃ (d : ℕ) (_ : 0 < d) (ρ σ : DensityMatrix (I × Fin d))
      (C : Coordinates I (Fin d)) (p : ℝ),
      C.Represents ρ σ 1 1 ∧ (block ρ (e (.inr true))).PosDef ∧
      (block σ (e (.inr true))).PosDef ∧ 9 / 10 < p ∧ ∀ s ∈ Set.Ioo (0:ℝ) 1,
      let v := C.v s (e (.inr true))
      let x : t.Letters I := fun q a => e (.inl (q,a))
      (∀ q a, C.v s (x q a) = 0) ∧ C.v s (e (.inr false)) = -v ∧
      length v ^ 2 = 1 / (t.size : ℝ) ^ 2 ∧
      length (psi (C.h s) v) ^ 2 = s * (1-s) * length v ^ 2 ∧
      t.penalty x (C.h s) (C.j s) (C.A s) (C.B s) v = 0 ∧
      t.score x (C.A s) (C.B s) v = p * (s * (1-s) * length v ^ 2) := by
  obtain ⟨d,hd,E,he,_,hp⟩ := h
  obtain ⟨ρ,σ,hr,hρ,hσ⟩ := Scalar.inputs E e hd he
  refine ⟨d,hd,ρ,σ,Scalar.model E e hd he,Scalar.success E,hr,hρ,hσ,hp,fun s hs => ?_⟩
  dsimp only
  rw [Scalar.v_plus]
  exact ⟨Scalar.v_letter E e hd he s, Scalar.v_minus E e hd he s,
    Scalar.length_witness t hd, Scalar.psi_length E e hd he s hs _,
    Scalar.penalty_zero E e hd he s _, Scalar.score_eq E e hd he s⟩

end CapacityPositivity.GameEncoding.Table
end
end


