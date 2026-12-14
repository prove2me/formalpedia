-- Prove2me | Definitions.hex_41.hex_91.Def_QPCCoding
-- name    : QPCCoding
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:35:40.834087+00:00
-- url     : https://prove2.me/theorems/4191d7e6-4fdf-5c8a-90ce-0fb7c6ac7712
-- title:
--   Effective dilation and rational matrix arithmetic
-- statement:
--   These operations on rational codes compute finite sums and products and search for a Gram factorization. They yield a computable choice of Kraus data from any valid real rational Choi table.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Noncomputability.GramSearch, Noncomputability.Search, Noncomputability.FractionSum, Noncomputability.Binary, Noncomputability.RationalRates.

import Definitions.hex_f0.hex_fb.Def_QPCBlocks
import Mathlib.Computability.Primrec.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Star.Rat

/- Noncomputability.GramSearch -/
section
/-! # Searching for rational Kraus tables

The check compares exact rational numbers at all matrix units. Neither the
Gram factors nor a bound on their denominators are given to the program.
-/
namespace Noncomputability
open Encodable

theorem comp_pred {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} {f : α → β} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun a => p (f a) := by
  obtain ⟨d, h⟩ := hp
  exact ⟨fun a => d (f a), h.comp hf⟩

/-- An exhaustive search through codes, total when the relation has a
witness on every input. The selected witness need not be unique. -/
theorem computable_witness {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    (R : α → β → Prop) (hr : ComputablePred (fun x : α × β => R x.1 x.2))
    (exists_witness : ∀ a, ∃ b, R a b) :
    ∃ f : α → β, Computable f ∧ ∀ a, R a (f a) := by
  let d := fun i : ℕ => (decode (α := β) i).getD default
  have hd : Computable d := Primrec.option_getD_default.to_comp.comp Computable.decode
  let p := fun t : α × ℕ => R t.1 (d t.2)
  have hp : ComputablePred p := comp_pred hr (Computable.fst.pair (hd.comp Computable.snd))
  obtain ⟨dec, h⟩ := hp
  let search := fun a => Nat.rfind fun j => Part.some (decide (p (a,j)))
  have hs : Partrec search := Partrec.rfind h.partrec
  have hh (a) : (search a).Dom := by
    obtain ⟨b,hb⟩ := exists_witness a
    refine (Nat.rfind_dom (p := fun j => Part.some (decide (p (a,j))))).mpr ?_
    exact ⟨encode b, by simp [p,d,hb], fun {_} _ => trivial⟩
  let g := fun a => (search a).get (hh a)
  have hg (a) : g a ∈ search a := Part.get_mem _
  refine ⟨fun a => d (g a), hd.comp (hs.of_eq_tot hg), fun a => ?_⟩
  have he := Nat.rfind_spec (hg a)
  simpa [p] using he

/-- A three-dimensional rational array preceded by the number of rows. -/
abbrev GramCode := ℕ × List (List (List Fraction))

namespace GramCode

def value (w : GramCode) (k i x : ℕ) : Fraction :=
  (((w.2.getD k []).getD i []).getD x (0,0,0))

def dot (w : GramCode) (i x j y n : ℕ) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) (0,0,0)
    (fun k acc => acc.plus ((value w k i x).times (value w k j y))) n

def Fits (z : MatrixCode) (w : GramCode) : Prop :=
  ∀ i < z.1, ∀ x < z.2.1, ∀ j < z.1, ∀ y < z.2.1,
    (z.entry i x j y).rat = (dot w i x j y w.1).rat

theorem dot_rat (w : GramCode) (i x j y n : ℕ) :
    (dot w i x j y n).rat =
      ∑ k : Fin n, (value w k i x).rat * (value w k j y).rat := by
  induction n with
  | zero => simp [dot, Fraction.rat]
  | succ n ih =>
    have add (u v : Fraction) : (u.plus v).rat = u.rat + v.rat := by
      exact_mod_cast (show ((u.plus v).rat : ℝ) = (u.rat : ℝ) + v.rat from u.val_plus v)
    rw [Fin.sum_univ_castSucc, show dot w i x j y (n+1) =
      (dot w i x j y n).plus ((value w n i x).times (value w n j y)) from rfl, add,
      Fraction.rat_times, ih]
    rfl

section
open Primrec
variable {α : Type} [Primcodable α]

theorem bounded {f : α → ℕ} {p : α → ℕ → Prop} (hf : Primrec f)
    (hp : PrimrecPred (fun z : α × ℕ => p z.1 z.2)) :
    PrimrecPred fun a => ∀ i < f a, p a i := by
  have h : PrimrecRel (fun i a => p a i) := hp.comp (snd.pair fst)
  exact (h.forall_mem_list.comp (list_range.comp hf) .id).of_eq fun a => by simp

theorem value_rec {w : α → GramCode} {k i x : α → ℕ} (hw : Primrec w)
    (hk : Primrec k) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun a => value (w a) (k a) (i a) (x a) :=
  (list_getD (0,0,0)).comp ((list_getD []).comp
    ((list_getD []).comp (snd.comp hw) hk) hi) hx

theorem dot_rec {w : α → GramCode} {i x j y : α → ℕ} (hw : Primrec w)
    (hi : Primrec i) (hx : Primrec x) (hj : Primrec j) (hy : Primrec y) :
    Primrec fun a => dot (w a) (i a) (x a) (j a) (y a) (w a).1 :=
  nat_rec' (β := Fraction) (h := fun a v => Fraction.plus v.2 ((value (w a) v.1 (i a) (x a)).times
    (value (w a) v.1 (j a) (y a)))) (fst.comp hw) (const (0,0,0))
    (Fraction.plus_rec.comp (snd.comp snd) (Fraction.times_rec.comp
      (value_rec (hw.comp fst) (fst.comp snd) (hi.comp fst) (hx.comp fst))
      (value_rec (hw.comp fst) (fst.comp snd) (hj.comp fst) (hy.comp fst)))).to₂

theorem rat_eq_rec {a b : α → Fraction} (ha : Primrec a) (hb : Primrec b) :
    PrimrecPred fun x => (a x).rat = (b x).rat := by
  refine ((Fraction.lt_rec.comp ha hb).not.and (Fraction.lt_rec.comp hb ha).not).of_eq ?_
  intro x
  simp only [not_lt, Fraction.val, Rat.cast_le]
  exact (and_comm.trans le_antisymm_iff.symm)

theorem fits_rec : PrimrecRel Fits := by
  change PrimrecPred (fun z : MatrixCode × GramCode => ∀ i < z.1.1, ∀ x < z.1.2.1,
    ∀ j < z.1.1, ∀ y < z.1.2.1,
    (z.1.entry i x j y).rat = (dot z.2 i x j y z.2.1).rat)
  refine bounded (fst.comp fst) ?_
  refine bounded (fst.comp (snd.comp (fst.comp fst))) ?_
  refine bounded (fst.comp (fst.comp (fst.comp fst))) ?_
  refine bounded (fst.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))) ?_
  exact rat_eq_rec
    (MatrixCode.entry_rec (fst.comp (fst.comp (fst.comp (fst.comp fst))))
      (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd)
    (dot_rec (snd.comp (fst.comp (fst.comp (fst.comp fst))))
      (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd)

end
end GramCode
end Noncomputability
end

/- Noncomputability.Search -/
section
namespace Noncomputability
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable

theorem search_re {α : Type} [Primcodable α] {p : α × ℕ → Prop}
    (hp : ComputablePred p) : REPred fun a => ∃ j, p (a,j) := by
  obtain ⟨d, h⟩ := hp
  have hf : Partrec (fun a => Nat.rfind fun j => Part.some (decide (p (a,j)))) :=
    Partrec.rfind h.partrec
  refine hf.dom_re.of_eq fun a => ?_
  refine (@Nat.rfind_dom (fun j => Part.some (decide (p (a,j))))).trans ?_
  simp
end Noncomputability
end

/- Noncomputability.FractionSum -/
section
/-! # Finite sums and division by a positive integer on exact codes -/

namespace Noncomputability.Fraction

def sum (n : ℕ) (f : ℕ → Fraction) : Fraction :=
  Nat.rec (motive := fun _ => Fraction) (0,0,0) (fun i x => x.plus (f i)) n

def over (x : Fraction) (n : ℕ) : Fraction :=
  (x.1, x.2.1, (x.2.2+1)*n - 1)

theorem rat_sum (n : ℕ) (f : ℕ → Fraction) :
    (sum n f).rat = ∑ i : Fin n, (f i).rat := by
  induction n with
  | zero => simp [sum,rat]
  | succ n ih =>
    have add (u v : Fraction) : (u.plus v).rat = u.rat + v.rat := by
      exact_mod_cast (show ((u.plus v).rat : ℝ) = (u.rat : ℝ) + v.rat from u.val_plus v)
    rw [Fin.sum_univ_castSucc, show sum (n+1) f = (sum n f).plus (f n) by rfl, add, ih]
    rfl

theorem rat_over (x : Fraction) (n : ℕ) (hn : 0 < n) :
    (over x n).rat = x.rat / (n : ℚ) := by
  have h : 1 ≤ (x.2.2+1)*n := Nat.mul_pos (Nat.succ_pos _) hn
  simp only [rat, over, ← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel h,
    Nat.cast_mul, div_div]

variable {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → Fraction}

open Primrec in
theorem over_rec : Primrec₂ over :=
  (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    (nat_sub.comp (nat_mul.comp (succ.comp (snd.comp (snd.comp fst))) snd) (const 1)))

open Primrec in
theorem sum_rec (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun a => sum (n a) (f a) :=
  nat_rec' (β := Fraction) (h := fun a p => p.2.plus (f a p.1)) hn (const (0,0,0))
    (plus_rec.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

open Computable in
theorem sum_comp (hn : Computable n) (hf : Computable₂ f) :
    Computable fun a => sum (n a) (f a) :=
  nat_rec (σ := Fraction) (h := fun a p => p.2.plus (f a p.1)) hn (const (0,0,0))
    (plus_rec.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))).to₂

end Noncomputability.Fraction
end

/- Noncomputability.Binary -/
section
namespace Noncomputability.Binary


section Correctness

variable {b m : ℕ}

end Correctness

section Recursive
open Primrec

variable {α : Type} [Primcodable α]

theorem pow_rec : Primrec₂ (fun d i : ℕ ↦ d ^ i) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow
end Recursive
end Noncomputability.Binary
end

/- Noncomputability.RationalRates -/
section
namespace Noncomputability.Named

variable {α : Type} [Primcodable α] {f g p : α → ℝ} {n k b d : α → ℕ}

theorem mul (hf : Named f) (hg : Named g) : Named (fun a => f a * g a) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  refine ⟨_, Fraction.times_rec.to_comp.comp hu hv, fun a => ?_⟩
  change ((u a).times (v a)).val = f a * g a
  rw [← eu, ← ev, Fraction.val, Fraction.rat_times, Rat.cast_mul]
  rfl

theorem invNat (hn : Computable n) (pos : ∀ a, 1 ≤ n a) :
    Named (fun a => (n a : ℝ)⁻¹) := by
  refine ⟨_, Fraction.over_rec.to_comp.comp (Computable.const (1,0,0)) hn, fun a => ?_⟩
  rw [Fraction.val, Fraction.rat_over _ _ (pos a)]
  simp [Fraction.rat]

theorem divNat (hf : Named f) (hn : Computable n) (pos : ∀ a, 1 ≤ n a) :
    Named (fun a => f a / n a) := by
  simpa only [div_eq_mul_inv] using hf.mul (invNat hn pos)

theorem finSum {u : α × ℕ → ℝ} (hn : Computable n) (hu : Named u) :
    Named (fun a => ∑ i : Fin (n a), u (a,i.val)) := by
  obtain ⟨v,hv,ev⟩ := hu
  refine ⟨_, Fraction.sum_comp (f := fun a i => v (a,i)) hn hv.to₂, fun a => ?_⟩
  rw [Fraction.val, Fraction.rat_sum, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => ev (a,i.val)
end Noncomputability.Named
end

/- Noncomputability.RationalGram -/
section
namespace Noncomputability
open Finset
open scoped Matrix ComplexOrder

namespace RationalGram

/-- Clear the denominator before applying the integer four-square theorem. -/
theorem four_squares (q : ℚ) (hq : 0 ≤ q) :
    ∃ u : Fin 4 → ℚ, ∑ k, u k * u k = q := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (q.num.natAbs * q.den)
  let v : Fin 4 → ℚ := ![a,b,c,d]
  have habs : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hv : ∑ k, v k * v k = (q.num : ℚ) * q.den := by
    rw [← habs, Fin.sum_univ_four]
    change (a : ℚ) * a + (b : ℚ) * b + (c : ℚ) * c + (d : ℚ) * d = _
    simp only [← sq]
    exact_mod_cast h
  refine ⟨fun k ↦ v k / q.den, ?_⟩
  simp_rw [div_mul_div_comm]
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [← Finset.sum_div, hv, mul_div_mul_right _ _ hd, Rat.num_div_den]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Eliminate the column at p by a congruence. In the resulting product
the right-hand correction vanishes because that column is already zero. -/
theorem pivot (X : Matrix I I ℂ) (hpos : X.PosSemidef) (p : I) (d : ℂ)
    (hd : d * X p p = 1) :
    (Matrix.of fun i j ↦ X i j - d * X i p * X p j).PosSemidef := by
  let B : Matrix I I ℂ := Matrix.of fun i j ↦ if p = j then d * X i p else 0
  let Y : Matrix I I ℂ := Matrix.of fun i j ↦ X i j - d * X i p * X p j
  have hl : (1 - B) * X = Y := by
    rw [sub_mul, one_mul]
    ext i j : 1
    simp [B, Y, Matrix.mul_apply, ite_mul]
  have col (i : I) : Y i p = 0 := by
    change X i p - d * X i p * X p p = 0
    rw [mul_comm d, mul_assoc, hd, mul_one, sub_self]
  have hr : Y * Bᴴ = 0 := by
    ext i j : 1
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases e : p = k
    · rw [← e, col, zero_mul]
    · simp [B, e]
  have hy := hpos.mul_mul_conjTranspose_same (1 - B)
  rw [hl, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, mul_sub, mul_one, hr, sub_zero] at hy
  exact hy

/-- Induct over a set containing the possible nonzero rows. Each pivot
is assigned its own four slots. Rows that need no pivot may use zeros. -/
theorem on_rows (s : Finset I) (X : Matrix I I ℂ) (hpos : X.PosSemidef)
    (h : ∀ i j, ∃ q : ℚ, X i j = (q : ℂ)) (hs : ∀ i ∉ s, ∀ j, X i j = 0) :
    ∃ A : I → Fin 4 → I → ℚ, ∀ i j,
      X i j = ∑ p ∈ s, ∑ k, (A p k i : ℂ) * (A p k j : ℂ) := by
  induction s using Finset.strongInductionOn generalizing X with
  | _ s ih =>
    by_cases h0 : X = 0
    · exact ⟨fun _ _ _ ↦ 0, by simp [h0]⟩
    have ex : ∃ p, X p p ≠ 0 := by
      by_contra! hz
      exact h0 (hpos.trace_eq_zero_iff.mp (by simp [Matrix.trace, hz]))
    obtain ⟨p,hp⟩ := ex
    have hmem : p ∈ s := by
      by_contra hn
      exact hp (hs p hn p)
    choose q hq using h
    have sym (j : I) : X p j = X j p := by
      rw [← hpos.isHermitian.apply p j, hq j p, star_ratCast]
    have hnonneg : 0 ≤ q p p := by
      have hC : (0 : ℂ) ≤ (q p p : ℂ) := by rw [← hq]; exact hpos.diag_nonneg
      have hR : (0 : ℝ) ≤ (q p p : ℝ) := (Complex.nonneg_iff.mp hC).1
      exact_mod_cast hR
    let d := (q p p)⁻¹
    have hd : (d : ℂ) * X p p = 1 := by
      unfold d
      rw [Rat.cast_inv, ← hq]
      exact inv_mul_cancel₀ hp
    let Y := Matrix.of fun i j ↦ X i j - (d : ℂ) * X i p * X p j
    have hy (i j : I) : Y i j = X i j - (d : ℂ) * X i p * X p j := rfl
    have hrat (i j : I) : ∃ r : ℚ, Y i j = (r : ℂ) :=
      ⟨q i j - d * q i p * q p j, by simp only [hy, hq, Rat.cast_sub, Rat.cast_mul]⟩
    have hrows (i : I) (hi : i ∉ s.erase p) (j : I) : Y i j = 0 := by
      rw [hy]
      by_cases e : i = p
      · rw [e, hd, one_mul, sub_self]
      · have hn : i ∉ s := fun h' ↦ hi (Finset.mem_erase.mpr ⟨e,h'⟩)
        rw [hs i hn, hs i hn, mul_zero, zero_mul, sub_self]
    obtain ⟨W,hW⟩ := ih (s.erase p) (Finset.erase_ssubset hmem) Y
      (pivot X hpos p d hd) hrat hrows
    obtain ⟨u,hu⟩ := four_squares d (inv_nonneg.mpr hnonneg)
    let A (r : I) (k : Fin 4) (i : I) := if r = p then u k * q i p else W r k i
    refine ⟨A, ?_⟩
    intro i j
    have first : ∑ k, (A p k i : ℂ) * (A p k j : ℂ) =
        (d : ℂ) * X i p * X p j := by
      calc
        _ = ∑ k, ((u k * u k : ℚ) : ℂ) * X i p * X p j := by
          apply sum_congr rfl
          intro k _
          rw [sym j]
          simp only [A, if_true, Rat.cast_mul, hq]
          ring
        _ = _ := by rw [← sum_mul, ← sum_mul, ← Rat.cast_sum, hu]
    have rest : ∑ r ∈ s.erase p, ∑ k, (A r k i : ℂ) * (A r k j : ℂ) = Y i j := by
      rw [hW]
      exact sum_congr rfl fun r hr ↦ by simp [A, (Finset.mem_erase.mp hr).1]
    rw [← add_sum_erase _ _ hmem, first, rest, hy]
    ring

end RationalGram

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A uniform row count for searches over rational Gram factors. -/
theorem rational_gram_fixed (X : Matrix I I ℂ) (hpos : X.PosSemidef)
    (h : ∀ i j, ∃ q : ℚ, X i j = (q : ℂ)) :
    ∃ A : Fin (Fintype.card I * 4) → I → ℚ, ∀ i j,
      X i j = ∑ k, (A k i : ℂ) * (A k j : ℂ) := by
  obtain ⟨B,hB⟩ := RationalGram.on_rows univ X hpos h (by simp)
  let e : (I × Fin 4) ≃ Fin (Fintype.card I * 4) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun k ↦ B (e.symm k).1 (e.symm k).2, ?_⟩
  intro i j
  refine (hB i j).trans ?_
  exact (Equiv.sum_comp e.symm
    (fun z ↦ (B z.1 z.2 i : ℂ) * (B z.1 z.2 j : ℂ))).trans
      (Fintype.sum_prod_type _) |>.symm
end Noncomputability
end

/- Noncomputability.RationalDilation -/
section
namespace Noncomputability
open Nonadditivity Channels Finset
open scoped Matrix ComplexOrder

namespace Channel

variable (T : Channel)

/-- The input index comes before the output index in the Choi convention. -/
theorem choi_entry (i j : Fin T.input) (x y : Fin T.output) :
    T.choi (i,x) (j,y) =
      ∑ k, T.kraus.kraus k x i * star (T.kraus.kraus k y j) := by
  change T.kraus.map (Matrix.single i j 1) x y = _
  rw [KrausChannel.map, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ j)]
  · simp
  · intro a _ ha
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ ha, zero_mul]

theorem choi_posSemidef : T.choi.PosSemidef := by
  let v (k : Fin T.env) (a : Fin T.input × Fin T.output) := T.kraus.kraus k a.2 a.1
  have he : T.choi = ∑ k, Matrix.vecMulVec (v k) (star (v k)) := by
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    rw [choi_entry, Matrix.sum_apply]
    rfl
  rw [he]
  exact Matrix.posSemidef_sum univ fun k _ => Matrix.posSemidef_vecMulVec_self_star (v k)

/-- Tracing out the output register gives the input identity. -/
theorem choi_trace (i j : Fin T.input) :
    ∑ x, T.choi (i,x) (j,x) = (1 : Matrix (Fin T.input) (Fin T.input) ℂ) i j := by
  change (T.kraus.map (Matrix.single i j 1)).trace = _
  rw [T.kraus.trace_map, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    rw [Matrix.trace_single_eq_same, if_pos rfl]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ h, if_neg h]

variable (n : ℕ) (A : Fin n → (Fin T.input × Fin T.output) → ℚ)
  (hA : ∀ i j, T.choi i j = ∑ k, (A k i : ℂ) * (A k j : ℂ))

include hA in
theorem gram_complete :
    let K : Fin n → Matrix (Fin T.output) (Fin T.input) ℂ := fun k => Matrix.of fun x i => (A k (i,x) : ℂ)
    ∑ k, (K k)ᴴ * K k = 1 := by
  ext i j : 1
  rw [← T.choi_trace i j]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_ratCast, hA]
  rw [sum_comm]

/-- A particular realization, retaining the row order of the rational factor. -/
def ofGram : Channel where
  input := T.input
  output := T.output
  env := n
  input_pos := T.input_pos
  output_pos := T.output_pos
  kraus :=
    { kraus := fun k x i => (A k (i,x) : ℂ)
      complete := T.gram_complete n A hA }

theorem ofGram_choi : (T.ofGram n A hA).choi = T.choi := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  erw [choi_entry, hA (i,x) (j,y)]
  change (∑ k : Fin n, (A k (i,x) : ℂ) * star (A k (j,y) : ℂ)) =
    ∑ k : Fin n, (A k (i,x) : ℂ) * (A k (j,y) : ℂ)
  exact sum_congr rfl fun k _ =>
    congrArg (fun a : ℂ => (A k (i,x) : ℂ) * a) (star_ratCast (A k (j,y)))
end Channel
end Noncomputability
end

/- Noncomputability.GramEncoding -/
section
/-! # Soundness and completeness of the finite Gram table check -/
namespace Noncomputability.GramCode
variable {T : Channel} {z : MatrixCode}

/-- The array of rational entries selected by the table. -/
def factor (T : Channel) (w : GramCode) :
    Fin w.1 → Fin T.input × Fin T.output → ℚ :=
  fun k i => (value w k i.1 i.2).rat

theorem fits_iff (h : Encodes z T) (w : GramCode) :
    Fits z w ↔ ∀ i j, T.choi i j =
      ∑ k, (factor T w k i : ℂ) * (factor T w k j : ℂ) := by
  have he (i j : Fin T.input) (x y : Fin T.output) :
      T.choi (i,x) (j,y) = ((z.entry i x j y).rat : ℂ) := h.entry i j x y
  unfold Fits
  rw [h.dims.1, h.dims.2]
  constructor
  · intro ok
    rintro ⟨i,x⟩ ⟨j,y⟩
    rw [he, ok i i.isLt x x.isLt j j.isLt y y.isLt, dot_rat]
    simp only [factor, Rat.cast_sum, Rat.cast_mul]
  · intro eq i hi x hx j hj y hy
    have e := eq (⟨i,hi⟩,⟨x,hx⟩) (⟨j,hj⟩,⟨y,hy⟩)
    rw [he] at e
    rw [dot_rat]
    apply Rat.cast_injective (α := ℂ)
    simpa only [factor, Rat.cast_sum, Rat.cast_mul] using e

/-- Every finite rational factor can be represented by a table that passes
the check, including matrices with zero rows. -/
theorem of_factor (h : Encodes z T) (n : ℕ)
    (A : Fin n → Fin T.input × Fin T.output → ℚ)
    (hA : ∀ i j, T.choi i j = ∑ k, (A k i : ℂ) * (A k j : ℂ)) :
    ∃ w : GramCode, w.1 = n ∧ Fits z w := by
  choose q hq using Fraction.rat_surjective
  let w : GramCode := (n, List.ofFn fun k => List.ofFn fun i => List.ofFn fun x => q (A k (i,x)))
  have eq : factor T w = A := by
    funext k i
    change (value w (k : Fin n) i.1 i.2).rat = _
    simp [value, w, List.getD_eq_getElem?_getD, k.isLt, i.1.isLt, i.2.isLt, hq]
  refine ⟨w, rfl, (fits_iff h w).mpr ?_⟩
  rw [eq]
  exact hA

end Noncomputability.GramCode
end

/- Noncomputability.EffectiveDilation -/
section
/-! # Effective rational Stinespring dilation from a Choi description -/

namespace Noncomputability
open GramCode

/-- The table has a prescribed number of rows. Its entries can have
arbitrarily large numerators and denominators. -/
def DilationTable (z : MatrixCode) (w : GramCode) : Prop :=
  w.1 = z.1 * z.2.1 * 4 ∧ Fits z w

open Primrec in
theorem dilation_check : PrimrecRel DilationTable :=
  PrimrecPred.and (Primrec.eq.comp (fst.comp snd)
    (nat_mul.comp (nat_mul.comp (fst.comp fst) (fst.comp (snd.comp fst))) (const 4)))
    (fits_rec.comp fst snd)

theorem Encodes.has_dilation_table {z : MatrixCode} {T : Channel} (h : Encodes z T) :
    ∃ w, DilationTable z w := by
  have rat : T.realRationalChoi := (realRationalChoi_iff T).mpr ⟨z,h⟩
  obtain ⟨A,hA⟩ := rational_gram_fixed T.choi T.choi_posSemidef
    (fun i j => rat i.1 j.1 i.2 j.2)
  obtain ⟨w,hw,hf⟩ := of_factor h _ A hA
  exact ⟨w, by rw [hw,h.dims.1,h.dims.2,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin], hf⟩

/-- On any computable family of valid inputs, exhaustive exact search
computes the Kraus array itself. The search receives only the Choi codes. -/
theorem effective_dilation {α : Type} [Primcodable α] (N : α → Channel)
    (z : α → MatrixCode) (hz : Computable z) (h : ∀ a, Encodes (z a) (N a)) :
    ∃ w : α → GramCode, Computable w ∧ ∀ a,
      (w a).1 = (N a).input * (N a).output * 4 ∧
      ∀ i j, (N a).choi i j = ∑ k, (factor (N a) (w a) k i : ℂ) *
        (factor (N a) (w a) k j : ℂ) := by
  have test : ComputablePred (fun x : α × GramCode => DilationTable (z x.1) x.2) :=
    comp_pred (PrimrecPred.computablePred dilation_check)
      ((hz.comp Computable.fst).pair Computable.snd)
  obtain ⟨w,hw,ok⟩ := computable_witness (fun a => DilationTable (z a)) test
    (fun a => (h a).has_dilation_table)
  refine ⟨w,hw,fun a => ⟨?_,(fits_iff (h a) _).mp (ok a).2⟩⟩
  rw [(ok a).1,(h a).dims.1,(h a).dims.2]

end Noncomputability
end


