-- Prove2me | Definitions.hex_b3.hex_f0.Def_RecGaussColoring_T15R_SPTBase
-- name    : RecGaussColoring_T15R_SPTBase
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T20:22:00.856156+00:00
-- url     : https://prove2.me/theorems/b3f05c68-6201-584e-873a-44dd3fb870de
-- title:
--   Raw exact linear algebra for ellipsoid methods (pivoting test, central cut, heights, polytime)
-- statement:
--   Generic raw (list-based) exact linear algebra for ellipsoid-method implementations, with polynomial-time certificates on multitape Turing machines (complexitylib).
--
--   Matrices are lists of rows of rationals. The file provides:
--
--   1. the exact symmetric pivoting test `psdRaw b A`, a list version of `psdWitness`, and the proof that it equals `psdWitness` whenever no entry met by the recursion has height above $2^b$ (`psdRaw_rawMat`);
--   2. an Edmonds-type height bound: if $A \cdot L$ is an integer matrix with entries of absolute value at most $H$ and $(m+2)^{4m+8}(LH+1)^{8m+16} \le 2^b$, then every matrix met by the pivoting recursion and the witness have height at most $2^b$ (`psd_small`), via the minor invariant `Edm.Inv`;
--   3. the raw rounded central cut `cutR` (a list version of `cutUpdate`), integer square roots, dyadic rounding, and the invariants of the rounded ellipsoid iteration (`cut_lower`, `cut_mag`, `cut_int`, `prec_ok`);
--   4. `ComputableInPolyTime` certificates for `psdRaw`, `cutR`, `sqrtLowR`, `dyRoundR` and the clipping guard `clip`.
--
--   This is the instance-independent part of the accepted proof of `STOC2027BoolCSP.Approximation.Raw.sdp_polytime`, extracted for reuse by the raw ellipsoid method of the RecGaussColoring Theorem 1.5 algorithm.
-- source:
--   Accepted Prove2Me proofs of STOC2027BoolCSP.Approximation.Raw.sdp_polytime (submission f950abd4) and Raw.sampler_polytime (submission cd1a1b10); Grötschel–Lovász–Schrijver, Geometric Algorithms and Combinatorial Optimization, Ch. 3 (rounded central-cut ellipsoid method), Edmonds 1967 (Gaussian elimination heights)

import Mathlib
import Definitions.hex_c2.hex_e7.Def_STOC2027BoolCSP_Approximation_SDPSolver
import Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat
import Definitions.hex_67.hex_82.Def_BuhaiPapers_Background_PolyTime_Lists

-- ===== Solutions/Sol_sdppt_Defs.lean =====
section

/-!
# Raw (list-based) ellipsoid solver: shared definitions for the proof of `Raw.sdp_polytime`

Everything is computed on lists of rationals indexed by natural numbers (`getE`, `getV`, `mk`,
`mkV`). Loop states are protected by a clipping guard `clip b` that replaces a rational of height
above `2^b` by `0`; on valid inputs the guard never fires (proved separately).
-/

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT

/-! ## Generic list helpers -/

def getE (M : RawMat) (i j : ℕ) : ℚ := (M.getD i []).getD j 0
def getV (v : List ℚ) (i : ℕ) : ℚ := v.getD i 0
def mk (N : ℕ) (g : ℕ → ℕ → ℚ) : RawMat :=
  (List.range N).map fun i => (List.range N).map fun j => g i j
def mkV (N : ℕ) (g : ℕ → ℚ) : List ℚ := (List.range N).map g

/-- `q` has height at most `2^b`: `|q| ≤ 2^b` and denominator at most `2^b`. -/
def small (b : ℕ) (q : ℚ) : Prop := |q| ≤ 2 ^ b ∧ (q.den : ℚ) ≤ 2 ^ b

/-- The clipping guard. -/
def clip (b : ℕ) (q : ℚ) : ℚ :=
  if (decide (|q| ≤ 2 ^ b) && decide ((q.den : ℚ) ≤ 2 ^ b)) = true then q else 0

/-- Raw slot-indexed matrix of a matrix over an enumeration `es`. -/
def rmE {σ : Type} (es : List σ) (Q : Matrix σ σ ℚ) : RawMat :=
  es.map fun i => es.map fun j => Q i j

/-! ## Exact pivoting test on raw matrices -/

/-- State of the forward pass: current size, current matrix, recorded lifts (`(0, [])` for a
deleted zero row, `(a, b)` for a pivot), termination flag, base witness. -/
abbrev PState := ℕ × RawMat × List (ℚ × List ℚ) × Bool × List ℚ

/-- Index of the first nonzero entry in row `0`, columns `1 … m-1` (shifted by one). -/
def pivIdx (B : RawMat) (m : ℕ) : ℕ :=
  ((List.range (m - 1)).map fun j => decide (getE B 0 (j + 1) ≠ 0)).idxOf true

def fwd (b : ℕ) (st : PState) : PState :=
  if (st.2.2.2.1 || st.1 == 0) = true then st else
  if getE st.2.1 0 0 < 0 then
    (st.1, st.2.1, st.2.2.1, true, mkV st.1 fun i => if i = 0 then 1 else 0)
  else if getE st.2.1 0 0 = 0 then
    if pivIdx st.2.1 st.1 < st.1 - 1 then
      (st.1, st.2.1, st.2.2.1, true, mkV st.1 fun i =>
        if i = 0 then
          clip b (-(getE st.2.1 (pivIdx st.2.1 st.1 + 1) (pivIdx st.2.1 st.1 + 1) + 1) /
            (2 * getE st.2.1 0 (pivIdx st.2.1 st.1 + 1)))
        else if i = pivIdx st.2.1 st.1 + 1 then 1 else 0)
    else
      (st.1 - 1, mk (st.1 - 1) (fun i j => getE st.2.1 (i + 1) (j + 1)), (0, []) :: st.2.2.1,
        false, [])
  else
    (st.1 - 1, mk (st.1 - 1) (fun i j => clip b (getE st.2.1 (i + 1) (j + 1) -
        getE st.2.1 (i + 1) 0 * getE st.2.1 0 (j + 1) / getE st.2.1 0 0)),
      (getE st.2.1 0 0, mkV (st.1 - 1) fun j => getE st.2.1 0 (j + 1)) :: st.2.2.1, false, [])

/-- Back-substitution step. -/
def liftStep (b : ℕ) (v : List ℚ) (e : ℚ × List ℚ) : List ℚ :=
  if e.1 = 0 then 0 :: v
  else clip b (-((List.range e.2.length).map fun j => getV e.2 j * getV v j).sum / e.1) :: v

def psdInit (b : ℕ) (A : RawMat) : PState :=
  (A.length, mk A.length (fun i j => clip b (getE A i j)), [], false, [])

/-- Raw version of `psdWitness`. -/
def psdRaw (b : ℕ) (A : RawMat) : Option (List ℚ) :=
  if ((fwd b)^[A.length] (psdInit b A)).2.2.2.1 = true then
    some (((fwd b)^[A.length] (psdInit b A)).2.2.1.foldl (liftStep b)
      ((fwd b)^[A.length] (psdInit b A)).2.2.2.2)
  else none

/-- Every matrix met by the recursion of `psdWitness` has all entries satisfying `P`. -/
def TraceAll (P : ℚ → Prop) : (m : ℕ) → Matrix (Fin m) (Fin m) ℚ → Prop
  | 0, _ => True
  | m + 1, A => (∀ i j, P (A i j)) ∧
      (A 0 0 = 0 → (∀ j : Fin m, A 0 j.succ = 0) →
        TraceAll P m (fun i j => A i.succ j.succ)) ∧
      (0 < A 0 0 → TraceAll P m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0))

/-! ## Rounding, square root, central cut -/

def sqrtStep (n t m : ℕ) : ℕ := if (2 * t + 1) ^ 2 ≤ n / 2 ^ (2 * m) then 2 * t + 1 else 2 * t
def sqrtR (n M : ℕ) : ℕ := (List.range M).reverse.foldl (fun t m => sqrtStep n t m) 0

def sqrtLowR (m : ℕ) (x : ℚ) : ℚ :=
  (sqrtR (x.num.toNat * x.den * 4 ^ m) (x.num.toNat * x.den * 4 ^ m).size : ℚ) /
    (2 ^ m * x.den)

def dyRoundR (p : ℕ) (x : ℚ) : ℚ := (⌊x * 2 ^ p⌋ : ℚ) / 2 ^ p

/-- Raw central cut (`cutUpdate`) on `d`-dimensional data. -/
def cutR (p d : ℕ) (c : List ℚ) (Q : RawMat) (a : List ℚ) : List ℚ × RawMat :=
  if ((List.range d).map fun i => getV a i *
      ((List.range d).map fun j => getE Q i j * getV a j).sum).sum ≤ 0 then (c, Q) else
  (mkV d fun i => dyRoundR p (getV c i +
      ((List.range d).map fun j => getE Q i j * getV a j).sum /
        (((d : ℚ) + 1) * sqrtLowR p ((List.range d).map fun i => getV a i *
          ((List.range d).map fun j => getE Q i j * getV a j).sum).sum)),
    mk d fun i j => dyRoundR p ((1 + 2 * (1 / (12 * (d : ℚ) ^ 2))) *
      ((d : ℚ) ^ 2 / ((d : ℚ) ^ 2 - 1) * (getE Q i j - 2 / ((d : ℚ) + 1) *
        (((List.range d).map fun l => getE Q i l * getV a l).sum *
          ((List.range d).map fun l => getE Q j l * getV a l).sum) /
        ((List.range d).map fun i => getV a i *
          ((List.range d).map fun j => getE Q i j * getV a j).sum).sum))))

end SPT

end


-- ===== Solutions/Sol_sdppt_Cut.lean =====
section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)

namespace SPT.Cut

theorem sqrt_rec (n : ℕ) : Nat.sqrt n =
    if (2 * Nat.sqrt (n / 4) + 1) ^ 2 ≤ n then 2 * Nat.sqrt (n / 4) + 1 else 2 * Nat.sqrt (n / 4) := by
  set r := Nat.sqrt (n / 4)
  have h1 : r * r ≤ n / 4 := Nat.sqrt_le _
  have h2 : n / 4 < (r + 1) * (r + 1) := Nat.lt_succ_sqrt _
  have h1' : 4 * (r * r) ≤ n := by omega
  have h2' : n < 4 * ((r + 1) * (r + 1)) := by omega
  split_ifs with h
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · nlinarith
  · symm; rw [Nat.eq_sqrt]; constructor
    · nlinarith
    · push Not at h; nlinarith

theorem sqrtStep_eq (n m : ℕ) : sqrtStep n (Nat.sqrt (n / 4 ^ (m + 1))) m = Nat.sqrt (n / 4 ^ m) := by
  have e1 : n / 4 ^ (m + 1) = n / 4 ^ m / 4 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 : 2 ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  rw [sqrt_rec (n / 4 ^ m), sqrtStep, e1, e2]

theorem sqrtR_fold (n : ℕ) : ∀ M, (List.range M).reverse.foldl (fun t m => sqrtStep n t m)
    (Nat.sqrt (n / 4 ^ M)) = Nat.sqrt n := by
  intro M
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, sqrtStep_eq, ih]

theorem sqrtR_of_lt (n M : ℕ) (h : n < 4 ^ M) : sqrtR n M = Nat.sqrt n := by
  have h0 : n / 4 ^ M = 0 := Nat.div_eq_of_lt h
  have := sqrtR_fold n M
  rw [h0, Nat.sqrt_zero] at this
  exact this

theorem sqrtR_size (n : ℕ) : sqrtR n n.size = Nat.sqrt n := by
  apply sqrtR_of_lt
  calc n < 2 ^ n.size := Nat.lt_size_self n
    _ ≤ 4 ^ n.size := Nat.pow_le_pow_left (by norm_num) _

theorem sqrtLowR_eq (m : ℕ) (x : ℚ) : sqrtLowR m x = sqrtLow m x := by
  unfold sqrtLowR sqrtLow; rw [sqrtR_size]

theorem range_map_eq {σ β : Type} (es : List σ) (F : ℕ → β) (G : σ → β)
    (h : ∀ j (hj : j < es.length), F j = G es[j]) : (List.range es.length).map F = es.map G := by
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range]
  simp at h1
  exact h _ h1

theorem getV_map {σ : Type} (es : List σ) (a : σ → ℚ) (j : ℕ) (hj : j < es.length) :
    getV (es.map a) j = a es[j] := by
  unfold getV; simp [hj]

theorem getE_rmE {σ : Type} (es : List σ) (Q : Matrix σ σ ℚ) (i j : ℕ) (hi : i < es.length)
    (hj : j < es.length) : getE (rmE es Q) i j = Q es[i] es[j] := by
  unfold getE rmE; simp [hi, hj]

theorem card_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) : Fintype.card σ = es.length := by
  rw [← Finset.card_univ, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x; simp [hall]

theorem sum_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (f : σ → ℚ) : ∑ i, f i = (es.map f).sum := by
  rw [← List.sum_toFinset f hnd]
  congr 1
  ext x; simp [hall]

theorem row_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (a : σ → ℚ) (Q : Matrix σ σ ℚ) (i : ℕ) (hi : i < es.length) :
    ((List.range es.length).map fun j => getE (rmE es Q) i j * getV (es.map a) j).sum =
      (Matrix.mulVec Q a) es[i] := by
  rw [range_map_eq es _ (fun j => Q es[i] j * a j), Matrix.mulVec, dotProduct, sum_eq es hnd hall]
  intro j hj
  rw [getE_rmE es Q i j hi hj, getV_map es a j hj]

theorem quad_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (a : σ → ℚ) (Q : Matrix σ σ ℚ) :
    ((List.range es.length).map fun i => getV (es.map a) i *
      ((List.range es.length).map fun j => getE (rmE es Q) i j * getV (es.map a) j).sum).sum =
      a ⬝ᵥ (Matrix.mulVec Q a) := by
  rw [range_map_eq es _ (fun i => a i * (Matrix.mulVec Q a) i), dotProduct, sum_eq es hnd hall]
  intro j hj
  rw [getV_map es a j hj, row_eq es hnd hall a Q j hj]

end SPT.Cut

namespace SPT.Cut

theorem sqrtStep_growth (n t m : ℕ) : (encNat (sqrtStep n t m)).length ≤ (encNat t).length + 1 := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  unfold sqrtStep
  split_ifs
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega
  · rw [Nat.size_le]
    have := Nat.lt_size_self t
    rw [pow_succ]; omega

abbrev eS := encPair (encPair (encPair encNat encUnary) encNat) encUnary

theorem sqrtStep_pt :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => sqrtStep p.1.1.1 p.1.2 p.2) eS encNat := by
  have h1 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2 + 1) eS encNat := by
    fun_prop
  have h0 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.1.2) eS encNat := by
    fun_prop
  have h2 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => (2 * p.1.2 + 1) ^ 2) eS encNat :=
    ComputableTidilyInPolyTime.binary_pow' h1 (ComputableTidilyInPolyTime.const 2)
  have h3 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => 2 * p.2) eS encUnary := by
    fun_prop
  have h4 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1) eS encNat := by
    fun_prop
  have h5 : ComputableTidilyInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.1.1 / 2 ^ (2 * p.2)) eS
      encNat :=
    ComputableTidilyInPolyTime.binary_div' h4 (ComputableTidilyInPolyTime.binary_two_pow.comp h3)
  exact .of_tidy (ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.binary_le' h2 h5) h1 h0)

theorem sqrtR_pt : ComputableInPolyTime (fun p : ℕ × ℕ => sqrtR p.1 p.2) (encPair encNat encUnary) encNat := by
  have hl : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.2).reverse) (encPair encNat encUnary)
      (encList encUnary) := by
    fun_prop
  unfold sqrtR
  exact foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary) (par := id)
    (step := fun (p : ℕ × ℕ) t m => sqrtStep p.1 t m) id' hl (const 0) sqrtStep_pt
    (growth := fun _ => 1) (.const 1) (fun x state value _ => sqrtStep_growth _ _ _)

@[fun_prop] theorem sqrtR_pt' {α : Type} {input : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f input encNat) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => sqrtR (f a) (g a)) input encNat :=
  sqrtR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

@[fun_prop] theorem toNat_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f input encIntBin) :
    ComputableInPolyTime (fun a => (f a).toNat) input encNat :=
  intBin_toNat.comp hf

theorem sqrtLowR_pt : ComputableInPolyTime (fun p : ℕ × ℚ => sqrtLowR p.1 p.2)
    (encPair encUnary encRat) encRat := by
  unfold sqrtLowR
  fun_prop

@[fun_prop] theorem sqrtLowR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => sqrtLowR (f a) (g a)) input encRat :=
  sqrtLowR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem dyRoundR_pt : ComputableInPolyTime (fun p : ℕ × ℚ => dyRoundR p.1 p.2)
    (encPair encUnary encRat) encRat := by
  unfold dyRoundR
  fun_prop

@[fun_prop] theorem dyRoundR_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => dyRoundR (f a) (g a)) input encRat :=
  dyRoundR_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

end SPT.Cut

namespace SPT

theorem cutR_eq {σ : Type} [Fintype σ] [DecidableEq σ] (es : List σ) (hnd : es.Nodup)
    (hall : ∀ i, i ∈ es) (p : ℕ) (c a : σ → ℚ) (Q : Matrix σ σ ℚ) :
    cutR p es.length (es.map c) (rmE es Q) (es.map a) =
      (es.map (cutUpdate p c Q a).1, rmE es (cutUpdate p c Q a).2) := by
  unfold cutR
  rw [Cut.quad_eq es hnd hall]
  simp only [cutUpdate, qStar, slack, Cut.card_eq es hnd hall, Cut.sqrtLowR_eq]
  split_ifs with h
  · rfl
  · refine Prod.ext ?_ ?_
    · simp only [mkV]
      apply Cut.range_map_eq
      intro j hj
      rw [Cut.getV_map es c j hj, Cut.row_eq es hnd hall a Q j hj, dyRoundR, dyRound]
    · simp only [mk]
      conv_rhs => rw [rmE]
      apply Cut.range_map_eq
      intro i hi
      apply Cut.range_map_eq
      intro j hj
      rw [Cut.getE_rmE es Q i j hi hj, Cut.row_eq es hnd hall a Q i hi,
        Cut.row_eq es hnd hall a Q j hj, Matrix.of_apply, Matrix.of_apply, dyRoundR, dyRound]


theorem cutR_pt : ComputableInPolyTime
    (fun z : (ℕ × ℕ) × (List ℚ × RawMat × List ℚ) => cutR z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    (encPair (encPair encUnary encUnary)
      (encPair (encList Encoding.encRat) (encPair encRawMat (encList Encoding.encRat))))
    (encPair (encList Encoding.encRat) encRawMat) := by
  unfold cutR mkV mk getE getV encRawMat
  fun_prop

end SPT


end

-- ===== Solutions/Sol_sdppt_PsdRef.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT

namespace PsdRef

/-- Output of a forward state after back-substitution. -/
def result (b : ℕ) (st : PState) : Option (List ℚ) :=
  if st.2.2.2.1 = true then some (st.2.2.1.foldl (liftStep b) st.2.2.2.2) else none

lemma fwd_done (b : ℕ) (st : PState) (h : st.2.2.2.1 = true) : fwd b st = st := by
  unfold fwd; simp [h]

lemma iter_done (b k : ℕ) (st : PState) (h : st.2.2.2.1 = true) : (fwd b)^[k] st = st :=
  Function.iterate_fixed (fwd_done b st h) k

lemma getE_mk (N : ℕ) (g : ℕ → ℕ → ℚ) (i j : ℕ) (hi : i < N) (hj : j < N) :
    getE (mk N g) i j = g i j := by
  simp [getE, mk, hi, hj]

lemma getV_mkV (N : ℕ) (g : ℕ → ℚ) (i : ℕ) (hi : i < N) : getV (mkV N g) i = g i := by
  simp [getV, mkV, hi]

lemma getV_ofFn {n : ℕ} (v : Fin n → ℚ) (i : ℕ) (hi : i < n) : getV (List.ofFn v) i = v ⟨i, hi⟩ := by
  simp [getV, hi]

lemma clip_of_small {b : ℕ} {q : ℚ} (h : small b q) : clip b q = q := by
  simp [clip, h.1, h.2]

lemma trace_entries {P : ℚ → Prop} : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ},
    TraceAll P m A → ∀ i j, P (A i j)
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, h => h.1

lemma ofFn_eq_mkV {n : ℕ} (f : Fin n → ℚ) (g : ℕ → ℚ) (h : ∀ i : Fin n, f i = g i) :
    List.ofFn f = mkV n g := by
  apply List.ext_getElem
  · simp [mkV]
  · intro i h1 h2; simp [mkV, h]

lemma sum_range_eq (n : ℕ) (f : ℕ → ℚ) : ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f i)]
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ]; simp [ih]

lemma idx_find {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α) (x : α), l.find? p = some x → (l.map p).idxOf true = l.idxOf x
  | [], x, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · simp [ha] at h
      subst h
      simp [ha]
    · have ha' : p a = false := by simpa using ha
      rw [List.find?_cons, ha'] at h
      have hx : p x = true := List.find?_some h
      have hxa : x ≠ a := by rintro rfl; simp [hx] at ha'
      rw [List.map_cons, ha', List.idxOf_cons_ne _ (by simp), List.idxOf_cons_ne _ (Ne.symm hxa),
        idx_find p l x h]

lemma idx_none {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.find? p = none → (l.map p).idxOf true = l.length
  | [], _ => by simp
  | a :: l, h => by
    rw [List.find?_cons] at h
    cases ha : p a
    · rw [ha] at h
      rw [List.map_cons, ha, List.idxOf_cons_ne _ (by simp), idx_none p l h]; simp
    · rw [ha] at h; simp at h

theorem main (b : ℕ) : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (B : RawMat)
    (L : List (ℚ × List ℚ)) (k : ℕ), TraceAll (small b) m A →
    (∀ v, psdWitness m A = some v → ∀ i, small b (v i)) →
    (∀ i j : Fin m, getE B i j = A i j) →
    result b ((fwd b)^[m + k] (m, B, L, false, [])) =
      (psdWitness m A).map (fun v => L.foldl (liftStep b) (List.ofFn v)) := by
  intro m
  induction m with
  | zero =>
    intro A B L k _ _ _
    rw [Function.iterate_fixed (by unfold fwd; simp)]
    simp [result, psdWitness]
  | succ m ih =>
    intro A B L k hT hv hB
    rw [show m + 1 + k = (m + k) + 1 by omega, Function.iterate_succ_apply]
    have h00 : getE B 0 0 = A 0 0 := by simpa using hB 0 0
    have h0s : ∀ j : Fin m, getE B 0 (j + 1) = A 0 j.succ := fun j => by simpa using hB 0 j.succ
    have hs0 : ∀ j : Fin m, getE B (j + 1) 0 = A j.succ 0 := fun j => by simpa using hB j.succ 0
    have hss : ∀ i j : Fin m, getE B (i + 1) (j + 1) = A i.succ j.succ := fun i j => by
      simpa using hB i.succ j.succ
    by_cases hneg : A 0 0 < 0
    · have hf : fwd b (m + 1, B, L, false, []) =
          (m + 1, B, L, true, mkV (m + 1) fun i => if i = 0 then 1 else 0) := by
        unfold fwd; simp [h00, hneg]
      rw [hf, iter_done _ _ _ rfl]
      simp only [result, psdWitness, hneg, if_true, Option.map_some]
      congr 2
      symm; apply ofFn_eq_mkV
      intro i; cases i using Fin.cases <;> simp
    by_cases hz : A 0 0 = 0
    · have hpiv : pivIdx B (m + 1) =
          ((List.finRange m).map fun j => decide (A 0 j.succ ≠ 0)).idxOf true := by
        unfold pivIdx
        rw [Nat.add_sub_cancel, ← List.map_coe_finRange_eq_range, List.map_map]
        congr 1
        apply List.map_congr_left
        intro j _
        simp [h0s j]
      cases hfind : (List.finRange m).find? (fun j => A 0 j.succ ≠ 0) with
      | some j =>
        have hpj : pivIdx B (m + 1) = j.val := by
          rw [hpiv, idx_find _ _ _ hfind, List.idxOf_finRange]
        have hW : psdWitness (m + 1) A =
            some (Fin.cons (-(A j.succ j.succ + 1) / (2 * A 0 j.succ)) (Pi.single j 1)) := by
          rw [psdWitness]; simp only [hz, lt_irrefl, if_false, if_true, hfind]
        have ht := hv _ hW 0
        simp only [Fin.cons_zero] at ht
        have hf : fwd b (m + 1, B, L, false, []) =
            (m + 1, B, L, true, mkV (m + 1) fun i =>
              if i = 0 then -(A j.succ j.succ + 1) / (2 * A 0 j.succ)
              else if i = j.val + 1 then 1 else 0) := by
          unfold fwd
          simp only [hpj, h00, hz, lt_irrefl, if_false, if_true, j.2, Nat.add_sub_cancel,
            Bool.false_or, beq_iff_eq, Nat.add_one_ne_zero]
          simp only [hss j j, h0s j, clip_of_small ht]
        rw [hf, iter_done _ _ _ rfl, hW]
        simp only [result, if_true, Option.map_some]
        congr 2
        symm; apply ofFn_eq_mkV
        intro i; cases i using Fin.cases with
        | zero => simp
        | succ i =>
          simp only [Fin.cons_succ, Fin.val_succ, Nat.add_one_ne_zero, if_false, Nat.add_right_cancel_iff,
            Pi.single_apply, Fin.ext_iff]
      | none =>
        have hpj : pivIdx B (m + 1) = m := by
          rw [hpiv, idx_none _ _ hfind, List.length_finRange]
        have hzero : ∀ j : Fin m, A 0 j.succ = 0 := by
          intro j
          have := List.find?_eq_none.mp hfind j (List.mem_finRange j)
          simpa using this
        have hW : psdWitness (m + 1) A =
            (psdWitness m (fun i j => A i.succ j.succ)).map (Fin.cons 0) := by
          rw [psdWitness]; simp only [hz, lt_irrefl, if_false, if_true, hfind]
        have hf : fwd b (m + 1, B, L, false, []) =
            (m, mk m (fun i j => getE B (i + 1) (j + 1)), (0, []) :: L, false, []) := by
          unfold fwd
          simp [hpj, h00, hz]
        rw [hf, ih (fun i j => A i.succ j.succ) _ _ k (hT.2.1 hz hzero) ?_ ?_, hW]
        · cases hw : psdWitness m (fun i j => A i.succ j.succ) with
          | none => simp
          | some w =>
            simp [List.ofFn_succ, liftStep]
        · intro v hv' i
          have := hv _ (by rw [hW, hv']; rfl) i.succ
          simpa using this
        · intro i j
          rw [getE_mk _ _ _ _ i.2 j.2, hss]
    · have hpos : 0 < A 0 0 := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hz)
      have hW : psdWitness (m + 1) A =
          (psdWitness m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0)).map
            (fun v => Fin.cons (-(∑ j, A 0 j.succ * v j) / A 0 0) v) := by
        rw [psdWitness]; simp only [hneg, hz, if_false]
      have hT' := hT.2.2 hpos
      have hf : fwd b (m + 1, B, L, false, []) =
          (m, mk m (fun i j => clip b (getE B (i + 1) (j + 1) -
              getE B (i + 1) 0 * getE B 0 (j + 1) / getE B 0 0)),
            (getE B 0 0, mkV m fun j => getE B 0 (j + 1)) :: L, false, []) := by
        unfold fwd
        simp [h00, hneg, hz]
      rw [hf, ih _ _ _ k hT' ?_ ?_, hW]
      · cases hw : psdWitness m (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) with
        | none => simp
        | some w =>
          have hx := hv _ (by rw [hW, hw]; rfl) 0
          simp only [Fin.cons_zero] at hx
          have hl : liftStep b (List.ofFn w) (getE B 0 0, mkV m fun j => getE B 0 (j + 1)) =
              List.ofFn (Fin.cons (-(∑ j, A 0 j.succ * w j) / A 0 0) w : Fin (m + 1) → ℚ) := by
            rw [List.ofFn_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            unfold liftStep
            rw [if_neg (by rw [h00]; exact hz)]
            have hlen : (mkV m fun j => getE B 0 (j + 1)).length = m := by simp [mkV]
            rw [hlen, sum_range_eq, h00]
            congr 1
            rw [← clip_of_small hx]
            congr 3
            apply Finset.sum_congr rfl
            intro j _
            rw [getV_mkV _ _ _ j.2, getV_ofFn _ _ j.2, h0s]
          simp only [Option.map_some, List.foldl_cons, hl]
      · intro v hv' i
        have := hv _ (by rw [hW, hv']; rfl) i.succ
        simpa using this
      · intro i j
        rw [getE_mk _ _ _ _ i.2 j.2, hss, hs0, h0s, h00, clip_of_small (trace_entries hT' i j)]

end PsdRef

/-- Refinement of the raw pivoting test (no clip fires). -/
theorem psdRaw_rawMat (b m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ)
    (hT : TraceAll (small b) m A) (hv : ∀ v, psdWitness m A = some v → ∀ i, small b (v i)) :
    psdRaw b (rawMat A) = (psdWitness m A).map List.ofFn := by
  have hlen : (rawMat A).length = m := by simp [rawMat]
  have key := PsdRef.main b m A (mk m (fun i j => clip b (getE (rawMat A) i j))) [] 0 hT hv
    (fun i j => by
      rw [PsdRef.getE_mk _ _ _ _ i.2 j.2, PsdRef.clip_of_small]
      · simp [getE, rawMat]
      · simpa [getE, rawMat] using PsdRef.trace_entries hT i j)
  simp only [Nat.add_zero, List.foldl_nil] at key
  rw [← key]
  unfold psdRaw psdInit PsdRef.result
  rw [hlen]

end SPT

end

-- ===== Solutions/Sol_sdppt_Edm.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT.Edm

open Matrix

def Ht (K : ℕ) (q : ℚ) : Prop := ∃ z w : ℤ, w ≠ 0 ∧ q * w = z ∧ |z| ≤ K ∧ |w| ≤ K

theorem Ht.mono {K K' : ℕ} (h : K ≤ K') {q : ℚ} (hq : Ht K q) : Ht K' q := by
  obtain ⟨z, w, hw, hqw, hz, hw'⟩ := hq
  exact ⟨z, w, hw, hqw, hz.trans (by exact_mod_cast h), hw'.trans (by exact_mod_cast h)⟩

theorem Ht.small {K b : ℕ} (hK : K ≤ 2 ^ b) {q : ℚ} (hq : Ht K q) : small b q := by
  obtain ⟨z, w, hw, hqw, hz, hw'⟩ := hq
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hq : q = z / w := by rw [← hqw]; field_simp
  have hK' : ((K : ℤ) : ℚ) ≤ 2 ^ b := by exact_mod_cast hK
  constructor
  · rw [hq, abs_div]
    have h1 : (1 : ℚ) ≤ |(w : ℚ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hw
    have h2 : |(z : ℚ)| ≤ K := by rw [← Int.cast_abs]; exact_mod_cast hz
    calc |(z : ℚ)| / |(w : ℚ)| ≤ |(z : ℚ)| := div_le_self (abs_nonneg _) h1
      _ ≤ K := h2
      _ ≤ 2 ^ b := by exact_mod_cast hK
  · have hd : ((q.den : ℤ)) ∣ w := by
      have := Rat.den_dvd z w
      rwa [Rat.divInt_eq_div, ← hq] at this
    have h3 : (q.den : ℤ) ≤ |w| := by
      have := Int.le_of_dvd (abs_pos.mpr hw) ((dvd_abs _ _).mpr hd)
      exact this
    have h4 : (q.den : ℤ) ≤ K := h3.trans hw'
    have h5 : (q.den : ℕ) ≤ K := by exact_mod_cast h4
    exact (by exact_mod_cast h5 : (q.den : ℚ) ≤ K).trans (by exact_mod_cast hK)

/-- Integer-scaled minors. -/
theorem minor_int {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) (L H : ℕ)
    (hA : ∀ i j, ∃ z : ℤ, A i j * L = z ∧ |z| ≤ H)
    {ι : Type} [Fintype ι] [DecidableEq ι] (u w : ι → Fin N) :
    ∃ z : ℤ, (A.submatrix u w).det * (L : ℚ) ^ Fintype.card ι = z ∧
      |z| ≤ ((Fintype.card ι).factorial * H ^ Fintype.card ι : ℕ) := by
  choose Z hZ using hA
  let Zm : Matrix ι ι ℤ := Matrix.of fun i j => Z (u i) (w j)
  refine ⟨Zm.det, ?_, ?_⟩
  · rw [Int.cast_det]
    have : (Zm.map fun x => (x : ℚ)) = (L : ℚ) • A.submatrix u w := by
      ext i j; simp [Zm, Matrix.map_apply, (hZ _ _).1, mul_comm]
    rw [this, det_smul, mul_comm]
  · have := Matrix.det_le (A := Zm) (abv := AbsoluteValue.abs) (x := (H : ℤ))
      (fun i j => (hZ _ _).2)
    simpa [nsmul_eq_mul] using this

/-- The invariant of the pivoting recursion relative to the original matrix `A0`. -/
def Inv {N m : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) (A : Matrix (Fin m) (Fin m) ℚ) (s : ℕ)
    (σ : Fin s → Fin N) (e : Fin m → Fin N) (D : ℚ) : Prop :=
  D ≠ 0 ∧ ∀ (r : ℕ) (f g : Fin r → Fin m),
    (A0.submatrix (Sum.elim σ (e ∘ f)) (Sum.elim σ (e ∘ g))).det = D * (A.submatrix f g).det

theorem inv_init {N : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) :
    Inv A0 A0 0 Fin.elim0 id 1 := by
  refine ⟨one_ne_zero, fun r f g => ?_⟩
  rw [one_mul, ← det_submatrix_equiv_self (Equiv.emptySum (Fin 0) (Fin r)).symm]
  congr 1

theorem inv_del {N m : ℕ} {A0 : Matrix (Fin N) (Fin N) ℚ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ}
    {s : ℕ} {σ : Fin s → Fin N} {e : Fin (m+1) → Fin N} {D : ℚ} (h : Inv A0 A s σ e D) :
    Inv A0 (fun i j => A i.succ j.succ) s σ (e ∘ Fin.succ) D :=
  ⟨h.1, fun r f g => h.2 r (Fin.succ ∘ f) (Fin.succ ∘ g)⟩

/-- Reindexing equivalence for the pivot step. -/
def pivEquiv (s r : ℕ) : Fin (s+1) ⊕ Fin r ≃ Fin s ⊕ Fin (r+1) where
  toFun := Sum.elim (Fin.cases (Sum.inr 0) (fun i => Sum.inl i)) (fun j => Sum.inr j.succ)
  invFun := Sum.elim (fun i => Sum.inl i.succ) (Fin.cases (Sum.inl 0) (fun j => Sum.inr j))
  left_inv := by
    rintro (x | x)
    · cases x using Fin.cases <;> simp
    · simp
  right_inv := by
    rintro (x | x)
    · simp
    · cases x using Fin.cases <;> simp

theorem det_schur {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (h : A 0 0 ≠ 0) :
    A.det = A 0 0 * (Matrix.of fun i j : Fin m =>
      A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0).det := by
  set c : Fin (m+1) → ℚ := Fin.cons 0 (fun i => A i.succ 0 / A 0 0) with hc
  set B : Matrix (Fin (m+1)) (Fin (m+1)) ℚ := Matrix.of fun i j => A i j - c i * A 0 j with hB
  have hB0 : ∀ j, B 0 j = A 0 j := by intro j; simp [hB, hc]
  have h1 : A.det = B.det := by
    apply det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [hc])
    intro i j; rw [hB0]; simp [hB]
  rw [h1, det_succ_column_zero, Fin.sum_univ_succ]
  have hz : ∀ i : Fin m, B i.succ 0 = 0 := by
    intro i; simp only [hB, hc, Matrix.of_apply, Fin.cons_succ]; field_simp; ring
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
    one_mul, Fin.succAbove_zero, hB0]
  congr 1
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, hB, hc, Matrix.of_apply, Fin.cons_succ]
  ring

theorem inv_piv {N m : ℕ} {A0 : Matrix (Fin N) (Fin N) ℚ} {A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ}
    {s : ℕ} {σ : Fin s → Fin N} {e : Fin (m+1) → Fin N} {D : ℚ} (h : Inv A0 A s σ e D)
    (ha : A 0 0 ≠ 0) :
    Inv A0 (fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0) (s+1)
      (Fin.cons (e 0) σ) (e ∘ Fin.succ) (D * A 0 0) := by
  refine ⟨mul_ne_zero h.1 ha, fun r f g => ?_⟩
  have key := h.2 (r+1) (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons 0 (Fin.succ ∘ g))
  rw [← det_submatrix_equiv_self (pivEquiv s r)] at key
  have e1 : ((A0.submatrix (Sum.elim σ (e ∘ (Fin.cons 0 (Fin.succ ∘ f) : Fin (r+1) → Fin (m+1))))
      (Sum.elim σ (e ∘ (Fin.cons 0 (Fin.succ ∘ g) : Fin (r+1) → Fin (m+1))))).submatrix
      (pivEquiv s r) (pivEquiv s r)) =
      A0.submatrix (Sum.elim (Fin.cons (e 0) σ) ((e ∘ Fin.succ) ∘ f))
        (Sum.elim (Fin.cons (e 0) σ) ((e ∘ Fin.succ) ∘ g)) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;> (try cases x using Fin.cases) <;>
      (try cases y using Fin.cases) <;> simp [pivEquiv]
  rw [e1] at key
  rw [key, det_schur _ (by simpa using ha), mul_assoc]
  congr 2

theorem inv_entry {N m : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) (L H : ℕ) (hL : 1 ≤ L)
    (hA : ∀ i j, ∃ z : ℤ, A0 i j * L = z ∧ |z| ≤ H)
    {A : Matrix (Fin m) (Fin m) ℚ} {s : ℕ} {σ : Fin s → Fin N} {e : Fin m → Fin N} {D : ℚ}
    (h : Inv A0 A s σ e D) (hs : s + m ≤ N) (i j : Fin m) :
    Ht ((L*H+1) * N.factorial * (H+1)^N) (A i j) := by
  have hK1 : 1 ≤ (L*H+1) * N.factorial * (H+1)^N :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  by_cases h0 : A i j = 0
  · exact ⟨0, 1, one_ne_zero, by simp [h0], by simp; positivity, by rw [abs_one]; exact_mod_cast hK1⟩
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact i.elim0)
  have h1 := h.2 1 ![i] ![j]
  have h0' := h.2 0 Fin.elim0 Fin.elim0
  rw [det_fin_one] at h1
  rw [show (A.submatrix (Fin.elim0 : Fin 0 → Fin m) Fin.elim0).det = 1 from det_isEmpty,
    mul_one] at h0'
  obtain ⟨z1, hz1, hz1b⟩ := minor_int A0 L H hA (Sum.elim σ (e ∘ ![i])) (Sum.elim σ (e ∘ ![j]))
  obtain ⟨z0, hz0, hz0b⟩ := minor_int A0 L H hA (Sum.elim σ (e ∘ (Fin.elim0 : Fin 0 → Fin m)))
    (Sum.elim σ (e ∘ Fin.elim0))
  simp only [Fintype.card_sum, Fintype.card_fin, add_zero] at hz1 hz1b hz0 hz0b
  rw [h1] at hz1
  rw [h0'] at hz0
  simp only [submatrix_apply, Matrix.cons_val_zero] at hz1
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  have hz1ne : z1 ≠ 0 := by
    intro hc; rw [hc] at hz1; push_cast at hz1
    exact (mul_ne_zero (mul_ne_zero h.1 h0) (pow_ne_zero _ hLq)) hz1
  have hz0ne : z0 ≠ 0 := by
    intro hc; rw [hc] at hz0; push_cast at hz0
    exact (mul_ne_zero h.1 (pow_ne_zero _ hLq)) hz0
  have hH : 1 ≤ H := by
    by_contra hH
    have : H = 0 := by omega
    subst this
    rw [zero_pow (by omega), mul_zero] at hz1b
    push_cast at hz1b
    exact hz1ne (abs_nonpos_iff.mp hz1b)
  refine ⟨z1, L * z0, mul_ne_zero (by exact_mod_cast (show L ≠ 0 by omega)) hz0ne, ?_, ?_, ?_⟩
  · push_cast
    rw [← hz0, ← hz1]; ring
  · refine hz1b.trans ?_
    have : (s+1).factorial * H^(s+1) ≤ (L*H+1) * N.factorial * (H+1)^N := by
      calc (s+1).factorial * H^(s+1) ≤ N.factorial * (H+1)^N :=
            Nat.mul_le_mul (Nat.factorial_le (by omega))
              ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        _ = 1 * N.factorial * (H+1)^N := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
    exact_mod_cast this
  · rw [abs_mul]
    have h2 : |(L : ℤ)| = L := abs_of_nonneg (by positivity)
    rw [h2]
    have h3 : (L : ℤ) * |z0| ≤ L * ((s.factorial * H^s : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_left hz0b (by positivity)
    refine h3.trans ?_
    have : L * (s.factorial * H^s) ≤ (L*H+1) * N.factorial * (H+1)^N := by
      calc L * (s.factorial * H^s) ≤ (L*H+1) * (N.factorial * (H+1)^N) :=
            Nat.mul_le_mul (by nlinarith)
              (Nat.mul_le_mul (Nat.factorial_le (by omega))
                ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
        _ = _ := by ring
    exact_mod_cast this

theorem trace_ht {N : ℕ} (A0 : Matrix (Fin N) (Fin N) ℚ) (K : ℕ)
    (hent : ∀ {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ} {s : ℕ} {σ : Fin s → Fin N}
      {e : Fin m → Fin N} {D : ℚ}, Inv A0 A s σ e D → s + m ≤ N → ∀ i j, Ht K (A i j)) :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (s : ℕ) (σ : Fin s → Fin N) (e : Fin m → Fin N)
      (D : ℚ), Inv A0 A s σ e D → s + m ≤ N → TraceAll (Ht K) m A
  | 0, _, _, _, _, _, _, _ => trivial
  | m+1, A, s, σ, e, D, h, hs =>
    ⟨hent h hs, fun _ _ => trace_ht A0 K hent m _ s σ _ D (inv_del h) (by omega),
      fun ha => trace_ht A0 K hent m _ (s+1) _ _ _ (inv_piv h ha.ne') (by omega)⟩

theorem trace_mono {P Q : ℚ → Prop} (hPQ : ∀ q, P q → Q q) :
    ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ), TraceAll P m A → TraceAll Q m A
  | 0, _, _ => trivial
  | m+1, _, h => ⟨fun i j => hPQ _ (h.1 i j), fun h1 h2 => trace_mono hPQ m _ (h.2.1 h1 h2),
      fun h1 => trace_mono hPQ m _ (h.2.2 h1)⟩

/-- Structure of the output of `psdWitness`. -/
def Struct (P : ℚ → Prop) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ) : Prop :=
  ∃ (s : ℕ) (σ : Fin s → Fin m) (r0 r1 : Fin m) (x0 x1 : ℚ), Function.Injective σ ∧
    (∀ i, σ i ≠ r0) ∧ (∀ i, σ i ≠ r1) ∧ (A.submatrix σ σ).det ≠ 0 ∧
    (∀ i, (A *ᵥ v) (σ i) = 0) ∧
    (∀ q, (∀ i, σ i ≠ q) → v q = (if q = r0 then x0 else 0) + (if q = r1 then x1 else 0)) ∧
    (x1 = 0 ∨ x1 = 1) ∧ (x0 = 1 ∨ ∃ e1 e2, P e1 ∧ P e2 ∧ e2 ≠ 0 ∧ x0 = -(e1 + 1) / (2 * e2))

theorem mulVec_cons {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (t : ℚ) (v : Fin m → ℚ)
    (p : Fin (m+1)) :
    (A *ᵥ (Fin.cons t v : Fin (m+1) → ℚ)) p = A p 0 * t + ∑ k, A p k.succ * v k := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ]

theorem schur_mulVec {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (ha : A 0 0 ≠ 0)
    (v : Fin m → ℚ) (p : Fin m) :
    (A *ᵥ (Fin.cons (-(∑ j, A 0 j.succ * v j) / A 0 0) v : Fin (m+1) → ℚ)) p.succ =
      ((fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0 : Matrix (Fin m) (Fin m) ℚ)
        *ᵥ v) p := by
  rw [mulVec_cons]
  simp only [mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
  have : ∑ k, A p.succ 0 * A 0 k.succ / A 0 0 * v k =
      A p.succ 0 / A 0 0 * ∑ k, A 0 k.succ * v k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [this]; field_simp; ring

theorem struct (P : ℚ → Prop) : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (v : Fin m → ℚ),
    TraceAll P m A → psdWitness m A = some v → Struct P A v
  | 0, A, v, _, hv => by simp [psdWitness] at hv
  | m+1, A, v, hT, hv => by
    rw [psdWitness] at hv
    split_ifs at hv with ha hb
    · -- a < 0
      obtain rfl := (Option.some_inj.mp hv).symm
      refine ⟨0, Fin.elim0, 0, 0, 1, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        by rw [det_isEmpty]; exact one_ne_zero, fun i => i.elim0, ?_, Or.inl rfl, Or.inl rfl⟩
      intro q _
      cases q using Fin.cases <;> simp
    · rcases hf : List.find? (fun j => decide (A 0 j.succ ≠ 0)) (List.finRange m) with _ | j
      · rw [hf] at hv
        have hb0 : ∀ j : Fin m, A 0 j.succ = 0 := by
          intro j
          have := List.find?_eq_none.mp hf j (List.mem_finRange j)
          simpa using this
        obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
        obtain ⟨s, σ, r0, r1, x0, x1, hinj, h0, h1, hdet, hker, hoff, hx1, hx0⟩ :=
          struct P m _ v' (hT.2.1 hb hb0) hv'
        refine ⟨s, Fin.succ ∘ σ, r0.succ, r1.succ, x0, x1, (Fin.succ_injective _).comp hinj,
          fun i => by simpa using h0 i, fun i => by simpa using h1 i, hdet, ?_, ?_, hx1, hx0⟩
        · intro i
          rw [Function.comp_apply, mulVec_cons, mul_zero, zero_add]
          exact hker i
        · intro q hq
          cases q using Fin.cases with
          | zero => simp [(Fin.succ_ne_zero _).symm]
          | succ k =>
            simp only [Fin.cons_succ, Fin.succ_inj]
            exact hoff k (fun i hi => hq i (by simp [hi]))
      · rw [hf] at hv
        have hj := List.find?_some hf
        simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
          decide_eq_false_iff_not] at hj
        obtain rfl := (Option.some_inj.mp hv).symm
        refine ⟨0, Fin.elim0, 0, j.succ, _, 1, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, by rw [det_isEmpty]; exact one_ne_zero, fun i => i.elim0, ?_,
          Or.inr rfl, Or.inr ⟨A j.succ j.succ, A 0 j.succ, hT.1 _ _, hT.1 _ _, hj, rfl⟩⟩
        intro q _
        cases q using Fin.cases with
        | zero => simp [(Fin.succ_ne_zero _).symm]
        | succ k => simp [Pi.single_apply]
    · have hpos : 0 < A 0 0 := lt_of_le_of_ne (not_lt.mp ha) (Ne.symm hb)
      obtain ⟨v', hv', rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨s, σ, r0, r1, x0, x1, hinj, h0, h1, hdet, hker, hoff, hx1, hx0⟩ :=
        struct P m _ v' (hT.2.2 hpos) hv'
      refine ⟨s+1, Fin.cons 0 (Fin.succ ∘ σ), r0.succ, r1.succ, x0, x1,
        Fin.cons_injective_iff.mpr ⟨?_, (Fin.succ_injective _).comp hinj⟩, ?_, ?_, ?_, ?_, ?_,
        hx1, hx0⟩
      · rintro ⟨i, hi⟩; exact Fin.succ_ne_zero _ hi
      · intro i
        cases i using Fin.cases with
        | zero => exact (Fin.succ_ne_zero _).symm
        | succ i => simpa using h0 i
      · intro i
        cases i using Fin.cases with
        | zero => exact (Fin.succ_ne_zero _).symm
        | succ i => simpa using h1 i
      · rw [det_schur _ (by simpa using hb)]
        refine mul_ne_zero (by simpa using hb) ?_
        convert hdet using 2
        ext i j
        simp only [of_apply, submatrix_apply, Fin.cons_succ, Fin.cons_zero, Function.comp_apply]
        rfl
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          rw [mulVec_cons]; field_simp; ring
        | succ i =>
          simp only [Fin.cons_succ, Function.comp_apply]
          rw [schur_mulVec A hb]
          exact hker i
      · intro q hq
        cases q using Fin.cases with
        | zero => exact absurd rfl (hq 0)
        | succ k =>
          simp only [Fin.cons_succ, Fin.succ_inj]
          exact hoff k (fun i hi => hq i.succ (by simp [hi]))

theorem cramer_step {m s : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (σ : Fin s → Fin m)
    (hσ : Function.Injective σ) (r0 r1 : Fin m) (h0 : ∀ i, σ i ≠ r0) (h1 : ∀ i, σ i ≠ r1)
    (x0 x1 : ℚ) (v : Fin m → ℚ) (hv : ∀ i, (A *ᵥ v) (σ i) = 0)
    (hoff : ∀ q, (∀ i, σ i ≠ q) → v q = (if q = r0 then x0 else 0) + (if q = r1 then x1 else 0))
    (p : Fin s) :
    (A.submatrix σ σ).det * v (σ p) = -(x0 * (A.submatrix σ (Function.update σ p r0)).det +
      x1 * (A.submatrix σ (Function.update σ p r1)).det) := by
  set M := A.submatrix σ σ with hM
  set c : Fin s → ℚ := (-x0) • (fun i => A (σ i) r0) + (-x1) • (fun i => A (σ i) r1) with hcdef
  have hr0 : r0 ∈ (Finset.univ.image σ)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact h0
  have hr1 : r1 ∈ (Finset.univ.image σ)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact h1
  have hMx : M *ᵥ (v ∘ σ) = c := by
    ext i
    have := hv i
    simp only [mulVec, dotProduct] at this ⊢
    rw [← Finset.sum_add_sum_compl (Finset.univ.image σ),
      Finset.sum_image (fun a _ b _ h => hσ h)] at this
    have hc : ∑ q ∈ (Finset.univ.image σ)ᶜ, A (σ i) q * v q =
        x0 * A (σ i) r0 + x1 * A (σ i) r1 := by
      rw [Finset.sum_congr rfl (fun q hq => by
        rw [hoff q (by
          simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
            not_exists] at hq
          exact hq)])]
      simp only [mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', hr0, hr1,
        if_true]
      ring
    rw [hc] at this
    simp only [hM, submatrix_apply, Function.comp_apply, hcdef, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    linear_combination this
  have h2 : M.det • (v ∘ σ) = M.cramer c := by
    rw [cramer_eq_adjugate_mulVec, ← hMx, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h3 := congrFun h2 p
  rw [cramer_apply] at h3
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at h3
  rw [h3, hcdef, det_updateCol_add, det_updateCol_smul, det_updateCol_smul]
  have hu : ∀ r, M.updateCol p (fun i => A (σ i) r) = A.submatrix σ (Function.update σ p r) := by
    intro r
    ext i j
    by_cases hj : j = p
    · subst hj; simp [hM]
    · simp [hM, hj]
  rw [hu, hu]
  ring

theorem ht_x0 {K : ℕ} {x0 : ℚ} (hK : 1 ≤ K)
    (hx0 : x0 = 1 ∨ ∃ e1 e2, Ht K e1 ∧ Ht K e2 ∧ e2 ≠ 0 ∧ x0 = -(e1 + 1) / (2 * e2)) :
    Ht (2 * K ^ 2) x0 := by
  have hK2 : (1 : ℤ) ≤ ((2 * K ^ 2 : ℕ) : ℤ) := by
    have : 1 ≤ 2 * K ^ 2 := by nlinarith
    exact_mod_cast this
  rcases hx0 with rfl | ⟨e1, e2, ⟨n1, d1, hd1, he1, hn1b, hd1b⟩, ⟨n2, d2, hd2, he2, hn2b, hd2b⟩,
    he2ne, rfl⟩
  · exact ⟨1, 1, one_ne_zero, by simp, by simpa using hK2, by simpa using hK2⟩
  have hn2 : n2 ≠ 0 := by
    rintro rfl
    have : (d2 : ℚ) ≠ 0 := by exact_mod_cast hd2
    simp at he2
    tauto
  refine ⟨-(n1 + d1) * d2, 2 * n2 * d1, by positivity, ?_, ?_, ?_⟩
  · have hd1q : (d1 : ℚ) ≠ 0 := by exact_mod_cast hd1
    have hd2q : (d2 : ℚ) ≠ 0 := by exact_mod_cast hd2
    have hn2q : (n2 : ℚ) ≠ 0 := by exact_mod_cast hn2
    have he1' : e1 = n1 / d1 := by rw [← he1]; field_simp
    have he2' : e2 = n2 / d2 := by rw [← he2]; field_simp
    rw [he1', he2']
    push_cast
    field_simp
  · rw [abs_mul, abs_neg]
    have h1 : |n1 + d1| ≤ 2 * K := (abs_add_le _ _).trans (by linarith)
    have : |n1 + d1| * |d2| ≤ (2 * K) * K :=
      mul_le_mul h1 hd2b (abs_nonneg _) (by positivity)
    push_cast; nlinarith
  · rw [abs_mul, abs_mul]
    have : |n2| * |d1| ≤ K * K := mul_le_mul hn2b hd1b (abs_nonneg _) (by positivity)
    push_cast; simp only [abs_two]; nlinarith

theorem ht_zero {K : ℕ} (hK : 1 ≤ K) : Ht K 0 :=
  ⟨0, 1, one_ne_zero, by simp, by simp, by simpa using (by exact_mod_cast hK : (1 : ℤ) ≤ K)⟩

theorem ht_add_one {K : ℕ} {x : ℚ} (hx : Ht K x) : Ht (2 * K) (x + 1) := by
  obtain ⟨n, d, hd, hxd, hn, hdb⟩ := hx
  refine ⟨n + d, d, hd, by push_cast; rw [← hxd]; ring, ?_, ?_⟩
  · push_cast; exact (abs_add_le _ _).trans (by linarith)
  · push_cast; linarith [abs_nonneg d]

theorem ht_cramer {K : ℕ} (hK : 1 ≤ K) {v x0 x1 F0 F1 F2 Ls : ℚ} {z0 z1 z2 : ℤ}
    (hz0 : z0 ≠ 0) (h : F0 * v = -(x0 * F1 + x1 * F2)) (h0 : F0 * Ls = z0) (h1 : F1 * Ls = z1)
    (h2 : F2 * Ls = z2) (hb0 : |z0| ≤ K) (hb1 : |z1| ≤ K) (hb2 : |z2| ≤ K)
    (hx : Ht (2 * K ^ 2) x0) (hx1 : x1 = 0 ∨ x1 = 1) : Ht (4 * K ^ 3) v := by
  obtain ⟨n, d, hd, hxd, hn, hdb⟩ := hx
  push_cast at hn hdb
  have hK0 : (0 : ℤ) ≤ K := by positivity
  have hnz1 : |n * z1| ≤ 2 * K ^ 2 * K := by
    rw [abs_mul]; exact mul_le_mul hn hb1 (abs_nonneg _) (by positivity)
  have hdz2 : |d * z2| ≤ 2 * K ^ 2 * K := by
    rw [abs_mul]; exact mul_le_mul hdb hb2 (abs_nonneg _) (by positivity)
  have hz0d : |z0 * d| ≤ K * (2 * K ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hb0 hdb (abs_nonneg _) hK0
  have hK3 : (K : ℤ) * (2 * K ^ 2) ≤ 4 * K ^ 3 := by nlinarith [pow_nonneg hK0 3]
  rcases hx1 with rfl | rfl
  · refine ⟨-(n * z1), z0 * d, mul_ne_zero hz0 hd, ?_, ?_, ?_⟩
    · push_cast
      rw [← hxd, ← h0, ← h1]
      linear_combination (Ls * d) * h
    · push_cast; rw [abs_neg]; nlinarith [pow_nonneg hK0 3]
    · push_cast; linarith
  · refine ⟨-(n * z1 + d * z2), z0 * d, mul_ne_zero hz0 hd, ?_, ?_, ?_⟩
    · push_cast
      rw [← hxd, ← h0, ← h1, ← h2]
      linear_combination (Ls * d) * h
    · push_cast; rw [abs_neg]
      exact (abs_add_le _ _).trans (by nlinarith [pow_nonneg hK0 3])
    · push_cast; linarith

theorem arith (m L H : ℕ) (hL : 1 ≤ L) :
    4 * ((L*H+1) * m.factorial * (H+1)^m) ^ 3 ≤ (m + 2) ^ (4 * m + 8) * (L * H + 1) ^ (8 * m + 16) := by
  have hHX : H + 1 ≤ L * H + 1 := by nlinarith
  have hf : m.factorial ≤ (m+2)^m := (Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (by omega) m)
  have hK : (L*H+1) * m.factorial * (H+1)^m ≤ (L*H+1)^(m+1) * (m+2)^m := by
    calc (L*H+1) * m.factorial * (H+1)^m ≤ (L*H+1) * (m+2)^m * (L*H+1)^m :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hf) (Nat.pow_le_pow_left hHX m)
      _ = _ := by ring
  calc 4 * ((L*H+1) * m.factorial * (H+1)^m) ^ 3 ≤ (m+2)^2 * ((L*H+1)^(m+1) * (m+2)^m) ^ 3 :=
        Nat.mul_le_mul (show 4 ≤ (m+2)^2 from (show 4 = 2^2 by norm_num) ▸
          Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left hK 3)
    _ = (m+2)^(3*m+2) * (L*H+1)^(3*m+3) := by ring
    _ ≤ (m + 2) ^ (4 * m + 8) * (L * H + 1) ^ (8 * m + 16) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))

end SPT.Edm

namespace SPT

open Matrix

/-- Edmonds-type bound: for an integer-scaled matrix, all matrices met by the pivoting recursion
and its output have height at most `2^b`. -/
theorem psd_small (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ) (L H b : ℕ) (hL : 1 ≤ L)
    (hA : ∀ i j, ∃ z : ℤ, A i j * L = z ∧ |z| ≤ H)
    (hb : (m + 2) ^ (4 * m + 8) * (L * H + 1) ^ (8 * m + 16) ≤ 2 ^ b) :
    TraceAll (small b) m A ∧ ∀ v, psdWitness m A = some v → ∀ i, small b (v i) := by
  set K := (L*H+1) * m.factorial * (H+1)^m with hKdef
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hK3 : K ≤ K^3 := Nat.le_self_pow (by norm_num) K
  have hK23 : K^2 ≤ K^3 := Nat.pow_le_pow_right hK1 (by norm_num)
  have hKK : K ≤ 4 * K^3 := by omega
  have hbig : 4 * K^3 ≤ 2^b := (Edm.arith m L H hL).trans hb
  have htr : TraceAll (Edm.Ht K) m A :=
    Edm.trace_ht A K (fun h hs i j => Edm.inv_entry A L H hL hA h hs i j) m A 0 Fin.elim0 id 1
      (Edm.inv_init A) (by simp)
  refine ⟨Edm.trace_mono (fun q hq => (hq.mono hKK).small hbig) m A htr, ?_⟩
  intro v hv i
  refine Edm.Ht.small hbig ?_
  obtain ⟨s, σ, r0, r1, x0, x1, hinj, h0, h1, hdet, hker, hoff, hx1, hx0⟩ :=
    Edm.struct _ m A v htr hv
  have hx0' := Edm.ht_x0 hK1 hx0
  have hK2 : 2 * K^2 ≤ 4 * K^3 := by omega
  by_cases hi : ∃ p, σ p = i
  · obtain ⟨p, rfl⟩ := hi
    have hcr := Edm.cramer_step A σ hinj r0 r1 h0 h1 x0 x1 v hker hoff p
    have hsm : s ≤ m := Fin.le_of_injective σ hinj
    obtain ⟨z0, hz0, hb0⟩ := Edm.minor_int A L H hA σ σ
    obtain ⟨z1, hz1, hb1⟩ := Edm.minor_int A L H hA σ (Function.update σ p r0)
    obtain ⟨z2, hz2, hb2⟩ := Edm.minor_int A L H hA σ (Function.update σ p r1)
    simp only [Fintype.card_fin] at hz0 hb0 hz1 hb1 hz2 hb2
    have hsK : s.factorial * H^s ≤ K := by
      calc s.factorial * H^s ≤ m.factorial * (H+1)^m :=
            Nat.mul_le_mul (Nat.factorial_le hsm)
              ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hsm))
        _ = 1 * m.factorial * (H+1)^m := by ring
        _ ≤ K := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) le_rfl
    have hsK' : ((s.factorial * H^s : ℕ) : ℤ) ≤ K := by exact_mod_cast hsK
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
    have hz0ne : z0 ≠ 0 := by
      intro hc; rw [hc] at hz0; push_cast at hz0
      exact (mul_ne_zero hdet (pow_ne_zero _ hLq)) hz0
    exact Edm.ht_cramer hK1 hz0ne hcr hz0 hz1 hz2 (hb0.trans hsK') (hb1.trans hsK')
      (hb2.trans hsK') hx0' hx1
  · push Not at hi
    rw [hoff i hi]
    have hx0'' := hx0'.mono hK2
    have hz := Edm.ht_zero (K := 4 * K^3) (by omega)
    have h1' : Edm.Ht (4 * K^3) 1 := ⟨1, 1, one_ne_zero, by simp, by simpa using
      (by exact_mod_cast (show 1 ≤ 4 * K^3 by omega) : (1 : ℤ) ≤ ((4 * K^3 : ℕ) : ℤ)),
      by simpa using
      (by exact_mod_cast (show 1 ≤ 4 * K^3 by omega) : (1 : ℤ) ≤ ((4 * K^3 : ℕ) : ℤ))⟩
    have hx01 : Edm.Ht (4 * K^3) (x0 + 1) :=
      (Edm.ht_add_one hx0').mono (by omega)
    rcases hx1 with rfl | rfl <;> split_ifs <;> (try simp only [add_zero, zero_add]) <;> assumption

end SPT

end

-- ===== Solutions/Sol_sdppt_Bnd.lean =====
section

open Turing.MultiTapeTM
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver

namespace SPT.Bnd

open Matrix

/-! ## Generic linear algebra (copied from the correctness proof) -/

section Gen
variable {σ : Type} [Fintype σ]

def castV (v : σ → ℚ) : σ → ℝ := fun i => (v i : ℝ)
def castM (Q : Matrix σ σ ℚ) : Matrix σ σ ℝ := Q.map (fun q => (q : ℝ))

lemma castM_mulVec (Q : Matrix σ σ ℚ) (a : σ → ℚ) : castM Q *ᵥ castV a = castV (Q *ᵥ a) := by
  ext i; simp [castM, castV, mulVec, dotProduct]

lemma castV_dot (a b : σ → ℚ) : castV a ⬝ᵥ castV b = ((a ⬝ᵥ b : ℚ) : ℝ) := by
  simp [castV, dotProduct]

theorem dot_mulVec_comm {K : Type} [CommRing K] {Q : Matrix σ σ K} (hQ : Qᵀ = Q) (x a : σ → K) :
    a ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ a := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hQ, dotProduct_comm]

theorem quad_add_smul {K : Type} [CommRing K] {Q : Matrix σ σ K} (hQ : Qᵀ = Q) (x a : σ → K) (s : K) :
    (x + s • a) ⬝ᵥ Q *ᵥ (x + s • a) =
      x ⬝ᵥ Q *ᵥ x + 2 * s * (x ⬝ᵥ Q *ᵥ a) + s ^ 2 * (a ⬝ᵥ Q *ᵥ a) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [dot_mulVec_comm hQ x a]; ring

lemma cs_psd {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {Q : Matrix σ σ K} (hQ : Qᵀ = Q) (hpsd : ∀ x, 0 ≤ x ⬝ᵥ Q *ᵥ x) (x a : σ → K) :
    (x ⬝ᵥ Q *ᵥ a) ^ 2 ≤ (x ⬝ᵥ Q *ᵥ x) * (a ⬝ᵥ Q *ᵥ a) := by
  have h := discrim_le_zero (a := a ⬝ᵥ Q *ᵥ a) (b := 2 * (x ⬝ᵥ Q *ᵥ a)) (c := x ⬝ᵥ Q *ᵥ x) (by
    intro s
    have := hpsd (x + s • a)
    rw [quad_add_smul hQ] at this
    linarith)
  unfold discrim at h
  nlinarith

theorem quad_rank_one_update (Q : Matrix σ σ ℝ) (u x : σ → ℝ) (κ ρ n : ℝ) :
    x ⬝ᵥ (Matrix.of fun i j => κ * (Q i j - ρ * (u i * u j) / n)) *ᵥ x =
      κ * (x ⬝ᵥ Q *ᵥ x - ρ * (x ⬝ᵥ u) ^ 2 / n) := by
  have e : (x ⬝ᵥ u) ^ 2 = ∑ i, ∑ j, x i * (u i * u j) * x j := by
    rw [sq, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; ring
  rw [e]
  simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma l1_sq_le (x : σ → ℝ) : (∑ i, |x i|) ^ 2 ≤ Fintype.card σ * (x ⬝ᵥ x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => |x i|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have e : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
  rw [e]; exact h

lemma quad_err (x : σ → ℝ) (R : Matrix σ σ ℝ) {e : ℝ} (he : 0 ≤ e) (h : ∀ i j, |R i j| ≤ e) :
    |x ⬝ᵥ R *ᵥ x| ≤ e * (Fintype.card σ * (x ⬝ᵥ x)) := by
  have e1 : x ⬝ᵥ R *ᵥ x = ∑ i, ∑ j, x i * R i j * x j := by
    simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have e2 : (∑ i, |x i|) ^ 2 = ∑ i, ∑ j, |x i| * |x j| := by rw [sq, Finset.sum_mul_sum]
  have h1 : |x ⬝ᵥ R *ᵥ x| ≤ e * (∑ i, |x i|) ^ 2 := by
    rw [e1, e2, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_mul]
    have := h i j
    have h0 : 0 ≤ |x i| * |x j| := by positivity
    nlinarith [abs_nonneg (x i), abs_nonneg (x j)]
  calc |x ⬝ᵥ R *ᵥ x| ≤ e * (∑ i, |x i|) ^ 2 := h1
    _ ≤ e * (Fintype.card σ * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left (l1_sq_le x) he

theorem dyRound_le (p : ℕ) (x : ℚ) : dyRound p x ≤ x := by
  unfold dyRound
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

theorem lt_dyRound (p : ℕ) (x : ℚ) : x - 1 / 2 ^ p < dyRound p x := by
  unfold dyRound
  rw [lt_div_iff₀ (by positivity)]
  have := Int.lt_floor_add_one (x * 2 ^ p)
  have e : (x - 1 / 2 ^ p) * 2 ^ p = x * 2 ^ p - 1 := by field_simp
  rw [e]; linarith

theorem abs_dyRound_sub (p : ℕ) (x : ℚ) : |((dyRound p x : ℚ) : ℝ) - (x : ℝ)| ≤ 1 / 2 ^ p := by
  have h1 := dyRound_le p x
  have h2 := lt_dyRound p x
  rw [abs_le]
  constructor
  · have : ((x - 1 / 2 ^ p : ℚ) : ℝ) ≤ (dyRound p x : ℝ) := by exact_mod_cast h2.le
    push_cast at this; linarith
  · have : ((dyRound p x : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h1
    have : (0 : ℝ) ≤ 1 / 2 ^ p := by positivity
    linarith

lemma cutUpdate_eq (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ) (hn : 0 < a ⬝ᵥ Q *ᵥ a) :
    cutUpdate p c Q a =
      (fun i => dyRound p (c i + (Q *ᵥ a) i /
          (((Fintype.card σ : ℚ) + 1) * sqrtLow p (a ⬝ᵥ Q *ᵥ a))),
        Matrix.of fun i j => dyRound p ((1 + 2 * slack (Fintype.card σ)) * qStar Q a i j)) := by
  simp only [cutUpdate]
  rw [if_neg (not_le.mpr hn)]

lemma cutUpdate_triv (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ) (hn : a ⬝ᵥ Q *ᵥ a ≤ 0) :
    cutUpdate p c Q a = (c, Q) := by
  simp only [cutUpdate]
  rw [if_pos hn]

lemma castM_qStar (Q : Matrix σ σ ℚ) (a : σ → ℚ) :
    castM (qStar Q a) = Matrix.of fun i j => (Fintype.card σ : ℝ) ^ 2 / ((Fintype.card σ : ℝ) ^ 2 - 1) *
      (castM Q i j - 2 / ((Fintype.card σ : ℝ) + 1) * ((castM Q *ᵥ castV a) i * (castM Q *ᵥ castV a) j) /
        (castV a ⬝ᵥ castM Q *ᵥ castV a)) := by
  ext i j
  simp only [castM_mulVec, castV_dot]
  simp [castM, qStar, castV]

lemma qStar_symm {Q : Matrix σ σ ℚ} (hQ : Qᵀ = Q) (a : σ → ℚ) (i j : σ) :
    qStar Q a j i = qStar Q a i j := by
  have : Q j i = Q i j := by
    have := congrFun (congrFun hQ i) j; simpa [Matrix.transpose_apply] using this
  simp only [qStar, Matrix.of_apply, this, mul_comm ((Q *ᵥ a) j)]

end Gen

section Gen2
variable {σ : Type} [Fintype σ]

/-- The lower-eigenvalue part of one rounded central cut (any cut vector). -/
theorem cut_lower (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ)
    (hd : 2 ≤ Fintype.card σ) (hQs : Qᵀ = Q) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hQℓ : ∀ x : σ → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM Q *ᵥ x)
    (hA : (Fintype.card σ : ℝ) * (1 / 2 ^ p) ≤ (slack (Fintype.card σ) : ℝ) * (ℓ / 4)) :
    (cutUpdate p c Q a).2ᵀ = (cutUpdate p c Q a).2 ∧
    (∀ x, ℓ / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM (cutUpdate p c Q a).2 *ᵥ x) := by
  by_cases hn0 : a ⬝ᵥ Q *ᵥ a ≤ 0
  · rw [cutUpdate_triv p c Q a hn0]
    refine ⟨hQs, fun x => ?_⟩
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have := hQℓ x
    nlinarith
  have hn : 0 < a ⬝ᵥ Q *ᵥ a := lt_of_not_ge hn0
  set N := Fintype.card σ with hN
  set d : ℝ := (N : ℝ) with hd_def
  have hd2 : (2 : ℝ) ≤ d := by rw [hd_def]; exact_mod_cast hd
  set β : ℝ := (slack N : ℝ) with hβ
  have hβv : β = 1 / (12 * d ^ 2) := by rw [hβ]; simp [slack, hd_def]
  have hβ0 : 0 < β := by rw [hβv]; positivity
  set Qr := castM Q with hQr
  set ar := castV a with har
  have hQrs : Qrᵀ = Qr := by
    rw [hQr]; ext i j; simp [castM, Matrix.transpose_apply]
    have := congrFun (congrFun hQs i) j; simpa [Matrix.transpose_apply] using this
  have hQpsd : ∀ x, 0 ≤ x ⬝ᵥ Qr *ᵥ x := fun x =>
    le_trans (mul_nonneg hℓ.le (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hQℓ x)
  set nr := ar ⬝ᵥ Qr *ᵥ ar with hnr
  have hnq : nr = ((a ⬝ᵥ Q *ᵥ a : ℚ) : ℝ) := by rw [hnr, hQr, har, castM_mulVec, castV_dot]
  have hnr0 : 0 < nr := by rw [hnq]; exact_mod_cast hn
  rw [cutUpdate_eq p c Q a hn]
  simp only
  set ur := Qr *ᵥ ar with hur
  set Qs := castM (qStar Q a) with hQs_def
  have hQs_eq : Qs = Matrix.of fun i j => d ^ 2 / (d ^ 2 - 1) *
      (Qr i j - 2 / (d + 1) * (ur i * ur j) / nr) := castM_qStar Q a
  have hqs : ∀ x, x ⬝ᵥ Qs *ᵥ x = d ^ 2 / (d ^ 2 - 1) * (x ⬝ᵥ Qr *ᵥ x - 2 / (d + 1) * (x ⬝ᵥ ur) ^ 2 / nr) := by
    intro x; rw [hQs_eq]
    have := quad_rank_one_update Qr ur x (d ^ 2 / (d ^ 2 - 1)) (2 / (d + 1)) nr
    simpa [mul_div_assoc] using this
  have hcs : ∀ x, (x ⬝ᵥ ur) ^ 2 ≤ (x ⬝ᵥ Qr *ᵥ x) * nr := fun x => cs_psd hQrs hQpsd x ar
  have hD1 : 0 < d ^ 2 - 1 := by nlinarith
  have hqs_lo : ∀ x, (d / (d + 1)) ^ 2 * (x ⬝ᵥ Qr *ᵥ x) ≤ x ⬝ᵥ Qs *ᵥ x := by
    intro x
    rw [hqs]
    have h1 : (x ⬝ᵥ ur) ^ 2 / nr ≤ x ⬝ᵥ Qr *ᵥ x := by rw [div_le_iff₀ hnr0]; exact hcs x
    have e : (d / (d + 1)) ^ 2 = d ^ 2 / (d ^ 2 - 1) * (1 - 2 / (d + 1)) := by
      field_simp; ring
    rw [e]
    have h2 : 0 ≤ d ^ 2 / (d ^ 2 - 1) := by positivity
    have h3 : 0 ≤ 2 / (d + 1) := by positivity
    have : 2 / (d + 1) * (x ⬝ᵥ ur) ^ 2 / nr ≤ 2 / (d + 1) * (x ⬝ᵥ Qr *ᵥ x) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 h3
    nlinarith
  have hquarter : (1 : ℝ) / 4 ≤ (d / (d + 1)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
  have hqs_ℓ : ∀ x, ℓ / 4 * (x ⬝ᵥ x) ≤ x ⬝ᵥ Qs *ᵥ x := by
    intro x
    have h1 := hqs_lo x
    have h2 := hQℓ x
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have h3 : 0 ≤ x ⬝ᵥ Qr *ᵥ x := hQpsd x
    nlinarith
  set Q2 : Matrix σ σ ℚ := Matrix.of fun i j => dyRound p ((1 + 2 * slack N) * qStar Q a i j) with hQ2
  set R : Matrix σ σ ℝ := castM Q2 - (1 + 2 * β) • Qs with hR
  have hRb : ∀ i j, |R i j| ≤ 1 / 2 ^ p := by
    intro i j
    have := abs_dyRound_sub p ((1 + 2 * slack N) * qStar Q a i j)
    simpa [hR, castM, hQ2, hQs_def, hβ] using this
  have hRq : ∀ x, |x ⬝ᵥ R *ᵥ x| ≤ β * (x ⬝ᵥ Qs *ᵥ x) := by
    intro x
    have h1 : |x ⬝ᵥ R *ᵥ x| ≤ 1 / 2 ^ p * (d * (x ⬝ᵥ x)) := quad_err x R (by positivity) hRb
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have h2 : 1 / 2 ^ p * (d * (x ⬝ᵥ x)) ≤ β * (ℓ / 4) * (x ⬝ᵥ x) := by
      have := mul_le_mul_of_nonneg_right hA hxx
      nlinarith
    have h3 := mul_le_mul_of_nonneg_left (hqs_ℓ x) hβ0.le
    nlinarith
  have hQ2q : ∀ x, x ⬝ᵥ castM Q2 *ᵥ x = (1 + 2 * β) * (x ⬝ᵥ Qs *ᵥ x) + x ⬝ᵥ R *ᵥ x := by
    intro x
    have : castM Q2 = (1 + 2 * β) • Qs + R := by rw [hR]; abel
    rw [this, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hQ2lo : ∀ x, (1 + β) * (x ⬝ᵥ Qs *ᵥ x) ≤ x ⬝ᵥ castM Q2 *ᵥ x := by
    intro x; rw [hQ2q]; have := (abs_le.mp (hRq x)).1; linarith
  have hQs_nonneg : ∀ x, 0 ≤ x ⬝ᵥ Qs *ᵥ x := fun x =>
    le_trans (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))) (hqs_ℓ x)
  have hQ2s : Q2ᵀ = Q2 := by
    ext i j
    simp only [hQ2, Matrix.transpose_apply, Matrix.of_apply, qStar_symm hQs]
  refine ⟨hQ2s, ?_⟩
  intro x
  have := hQ2lo x; have := hqs_ℓ x; have := hQs_nonneg x
  nlinarith

end Gen2

section Gen3
variable {σ : Type} [Fintype σ]

theorem sqrtLow_spec (p : ℕ) {x : ℚ} (hx : 0 < x) :
    0 < sqrtLow p x ∧ sqrtLow p x ^ 2 ≤ x ∧ x ≤ (sqrtLow p x * (1 + 1 / 2 ^ p)) ^ 2 := by
  unfold sqrtLow
  set N := x.num.toNat * x.den * 4 ^ p with hN
  set r := Nat.sqrt N
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  have hnumN : ((x.num.toNat : ℕ) : ℤ) = x.num := Int.toNat_of_nonneg hnum.le
  have hnum1 : 1 ≤ x.num.toNat := by omega
  have hden : 1 ≤ x.den := x.den_pos
  have hN4 : 4 ^ p ≤ N := by
    rw [hN]
    calc 4 ^ p = 1 * 1 * 4 ^ p := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hnum1 hden)
  have hr : 2 ^ p ≤ r := by
    rw [Nat.le_sqrt]
    calc 2 ^ p * 2 ^ p = 4 ^ p := by rw [← mul_pow]; norm_num
      _ ≤ N := hN4
  have hr2 : r * r ≤ N := Nat.sqrt_le N
  have hr3 : N < (r + 1) * (r + 1) := Nat.lt_succ_sqrt N
  have hxq : x = (x.num.toNat : ℚ) / x.den := by
    rw [show ((x.num.toNat : ℕ) : ℚ) = (x.num : ℚ) by exact_mod_cast hnumN]
    exact (Rat.num_div_den x).symm
  have hrQ : (2 : ℚ) ^ p ≤ r := by exact_mod_cast hr
  have hr2Q : (r : ℚ) * r ≤ (x.num.toNat : ℚ) * x.den * 4 ^ p := by exact_mod_cast hr2
  have hr3Q : (x.num.toNat : ℚ) * x.den * 4 ^ p < ((r : ℚ) + 1) * ((r : ℚ) + 1) := by
    exact_mod_cast hr3
  have hd0 : (0 : ℚ) < x.den := by exact_mod_cast hden
  have h2p : (0 : ℚ) < 2 ^ p := by positivity
  have h4p : (4 : ℚ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
  rw [h4p] at hr2Q hr3Q
  set Dd : ℚ := (x.den : ℚ) with hDd
  set A : ℚ := (x.num.toNat : ℚ) with hA
  clear_value Dd A
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hxq, div_pow, div_le_div_iff₀ (by positivity) hd0]
    have e : A * (2 ^ p * Dd) ^ 2 =
        ((A : ℚ) * Dd * (2 ^ p * 2 ^ p)) * Dd := by ring
    rw [e, sq]
    exact mul_le_mul_of_nonneg_right hr2Q hd0.le
  · rw [hxq, div_le_iff₀ hd0]
    have e : ((r : ℚ) / (2 ^ p * Dd) * (1 + 1 / 2 ^ p)) ^ 2 * Dd =
        ((r : ℚ) * (1 + 1 / 2 ^ p)) ^ 2 / (2 ^ p * 2 ^ p * Dd) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have h1 : (r : ℚ) + 1 ≤ r * (1 + 1 / 2 ^ p) := by
      have : (1 : ℚ) ≤ r * (1 / 2 ^ p) := by rw [mul_one_div, le_div_iff₀ h2p]; linarith
      linarith
    have h2 : ((r : ℚ) + 1) * ((r : ℚ) + 1) ≤ ((r : ℚ) * (1 + 1 / 2 ^ p)) ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h1 (by positivity) (by positivity)
    have h3 : A * Dd * (2 ^ p * 2 ^ p) * Dd ≤
        ((r : ℚ) + 1) * ((r : ℚ) + 1) * Dd := mul_le_mul_of_nonneg_right hr3Q.le hd0.le
    calc A * (2 ^ p * 2 ^ p * Dd)
        = A * Dd * (2 ^ p * 2 ^ p) * Dd / Dd := by field_simp
      _ ≤ ((r : ℚ) + 1) * ((r : ℚ) + 1) * Dd / Dd := by
          exact div_le_div_of_nonneg_right h3 hd0.le
      _ = ((r : ℚ) + 1) * ((r : ℚ) + 1) := by field_simp
      _ ≤ _ := h2

lemma abs_dyRound_le (p : ℕ) (x : ℚ) : |dyRound p x| ≤ |x| + 1 := by
  have h1 := dyRound_le p x
  have h2 := lt_dyRound p x
  have h3 : (1 : ℚ) / 2 ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  rw [abs_le]; constructor <;> [skip; skip] <;>
    cases abs_cases x <;> linarith

lemma quad_single [DecidableEq σ] (Q : Matrix σ σ ℚ) (i j : σ) :
    Pi.single i 1 ⬝ᵥ Q *ᵥ Pi.single j 1 = Q i j := by
  simp [mulVec_single, single_dotProduct]

lemma single_dot_mulVec [DecidableEq σ] (Q : Matrix σ σ ℚ) (i : σ) (a : σ → ℚ) :
    Pi.single i 1 ⬝ᵥ Q *ᵥ a = (Q *ᵥ a) i := by
  simp [single_dotProduct]

/-- Magnitude growth in one rounded central cut. -/
theorem cut_mag [DecidableEq σ] (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ)
    (hd : 2 ≤ Fintype.card σ) (hQs : Qᵀ = Q) (hpsd : ∀ x : σ → ℚ, 0 ≤ x ⬝ᵥ Q *ᵥ x)
    {B : ℚ} (hB : 1 ≤ B) (hc : ∀ i, |c i| ≤ B) (hQd : ∀ i, Q i i ≤ B) :
    (∀ i, |(cutUpdate p c Q a).1 i| ≤ 4 * B) ∧ (∀ i, (cutUpdate p c Q a).2 i i ≤ 4 * B) := by
  by_cases hn0 : a ⬝ᵥ Q *ᵥ a ≤ 0
  · rw [cutUpdate_triv p c Q a hn0]
    exact ⟨fun i => by linarith [hc i], fun i => by linarith [hQd i]⟩
  have hn : 0 < a ⬝ᵥ Q *ᵥ a := lt_of_not_ge hn0
  rw [cutUpdate_eq p c Q a hn]
  set n := a ⬝ᵥ Q *ᵥ a with hn_def
  set d : ℚ := (Fintype.card σ : ℚ) with hd_def
  have hd2 : (2 : ℚ) ≤ d := by rw [hd_def]; exact_mod_cast hd
  have hQii : ∀ i, 0 ≤ Q i i := fun i => by
    have := hpsd (Pi.single i 1); rwa [quad_single] at this
  have hcs : ∀ i, (Q *ᵥ a) i ^ 2 ≤ Q i i * n := fun i => by
    have := cs_psd hQs hpsd (Pi.single i 1) a
    rwa [single_dot_mulVec, quad_single] at this
  obtain ⟨hs0, -, hs2⟩ := sqrtLow_spec p hn
  set s := sqrtLow p n with hs
  have h2p : (1 : ℚ) / 2 ^ p ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hn4 : n ≤ 4 * s ^ 2 := by
    have h0 : 0 ≤ 1 / (2 : ℚ) ^ p := by positivity
    have : (s * (1 + 1 / 2 ^ p)) ^ 2 ≤ (s * 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hs0.le) 2
    nlinarith
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp only
    set w := (Q *ᵥ a) i / ((d + 1) * s) with hw
    have hw2 : w ^ 2 ≤ Q i i := by
      rw [hw, div_pow, div_le_iff₀ (by positivity)]
      have h1 := hcs i
      have h3 : (9 : ℚ) ≤ (d + 1) ^ 2 := by nlinarith
      have h4 := hQii i
      have : Q i i * n ≤ Q i i * (4 * s ^ 2) := mul_le_mul_of_nonneg_left hn4 h4
      have : Q i i * (4 * s ^ 2) ≤ Q i i * ((d + 1) ^ 2 * s ^ 2) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg s]) h4
      nlinarith
    have hw3 : |w| ≤ 1 + Q i i := by
      have h1 : w ^ 2 ≤ (1 + Q i i) ^ 2 := by nlinarith [hQii i]
      have h2 := abs_le_of_sq_le_sq' h1 (by linarith [hQii i])
      exact abs_le.mpr h2
    have := abs_dyRound_le p (c i + w)
    have := abs_add_le (c i) w
    linarith [hc i, hQd i]
  · simp only [Matrix.of_apply]
    refine (dyRound_le p _).trans ?_
    have hβ : slack (Fintype.card σ) = 1 / (12 * d ^ 2) := by simp [slack, hd_def]
    rw [hβ]
    have hq : qStar Q a i i ≤ d ^ 2 / (d ^ 2 - 1) * Q i i := by
      simp only [qStar, Matrix.of_apply]
      rw [← hd_def, ← hn_def]
      have hD1 : 0 < d ^ 2 - 1 := by nlinarith
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : 0 ≤ 2 / (d + 1) * ((Q *ᵥ a) i * (Q *ᵥ a) i) / n := by
        apply div_nonneg _ hn.le
        apply mul_nonneg (by positivity) (mul_self_nonneg _)
      linarith
    have hk : (1 + 2 * (1 / (12 * d ^ 2))) * (d ^ 2 / (d ^ 2 - 1)) ≤ 2 := by
      have hD1 : 0 < d ^ 2 - 1 := by nlinarith
      rw [show (1 + 2 * (1 / (12 * d ^ 2))) * (d ^ 2 / (d ^ 2 - 1)) =
        (6 * d ^ 2 + 1) / (6 * (d ^ 2 - 1)) by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have h0 : 0 ≤ 1 + 2 * (1 / (12 * d ^ 2)) := by positivity
    calc (1 + 2 * (1 / (12 * d ^ 2))) * qStar Q a i i
        ≤ (1 + 2 * (1 / (12 * d ^ 2))) * (d ^ 2 / (d ^ 2 - 1) * Q i i) :=
          mul_le_mul_of_nonneg_left hq h0
      _ = ((1 + 2 * (1 / (12 * d ^ 2))) * (d ^ 2 / (d ^ 2 - 1))) * Q i i := by ring
      _ ≤ 2 * Q i i := mul_le_mul_of_nonneg_right hk (hQii i)
      _ ≤ 4 * B := by linarith [hQd i, hQii i]

/-- Integers as a subring. -/
abbrev ZR : Subring ℚ := ⊥

lemma dyRound_int (p : ℕ) (x : ℚ) : dyRound p x * 2 ^ p ∈ ZR := by
  rw [Subring.mem_bot]
  exact ⟨⌊x * 2 ^ p⌋, by unfold dyRound; field_simp⟩

theorem cut_int (p : ℕ) (c : σ → ℚ) (Q : Matrix σ σ ℚ) (a : σ → ℚ)
    (hc : ∀ i, c i * 2 ^ p ∈ ZR) (hQ : ∀ i j, Q i j * 2 ^ p ∈ ZR) :
    (∀ i, (cutUpdate p c Q a).1 i * 2 ^ p ∈ ZR) ∧
    (∀ i j, (cutUpdate p c Q a).2 i j * 2 ^ p ∈ ZR) := by
  by_cases hn0 : a ⬝ᵥ Q *ᵥ a ≤ 0
  · rw [cutUpdate_triv p c Q a hn0]; exact ⟨hc, hQ⟩
  rw [cutUpdate_eq p c Q a (lt_of_not_ge hn0)]
  exact ⟨fun i => dyRound_int p _, fun i j => dyRound_int p _⟩

end Gen3

theorem prec_ok (N T t : ℕ) (hNpos : 1 ≤ N) (ht : t < T) {R2 : ℝ} (hR : 1 ≤ R2) :
    (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) ≤ (1 / (12 * (N : ℝ) ^ 2)) * (R2 / 4 ^ t / 4) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  have hN2 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h4T : (4 : ℝ) ^ (t + 1) ≤ 4 ^ T := pow_le_pow_right₀ (by norm_num) ht
  have hℓ : 1 / (4 : ℝ) ^ T ≤ R2 / 4 ^ t / 4 := by
    rw [div_div, ← pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 4) (t + 1)]
  have h22 : (2 : ℝ) ^ (2 * T + 16 + 5 * N) = 4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    ring_nf
  have hpow : ∀ m : ℕ, (N : ℝ) ^ m ≤ (2 ^ N) ^ m := fun m => pow_le_pow_left₀ (by positivity) hN2 m
  have h2N : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hT : (0 : ℝ) < 4 ^ T := by positivity
  calc (N : ℝ) * (1 / 2 ^ (2 * T + 16 + 5 * N)) = N / (4 ^ T * (2 ^ 16 * (2 ^ N) ^ 5)) := by
        rw [h22]; ring
    _ ≤ (1 / (12 * (N : ℝ) ^ 2)) * (1 / 4 ^ T) := by
        rw [div_le_iff₀ (by positivity)]
        have h3 := hpow 3
        have : (12 : ℝ) * N ^ 3 ≤ 2 ^ 16 * (2 ^ N) ^ 5 := by
          have : ((2 : ℝ) ^ N) ^ 3 ≤ (2 ^ N) ^ 5 := pow_le_pow_right₀ h2N (by norm_num)
          nlinarith
        field_simp
        nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hℓ (by positivity)

/-! ## Arithmetic -/

lemma sq_le_two_pow (D : ℕ) : D ^ 2 ≤ 2 ^ (2 * D) := by
  have h : D ≤ 2 ^ D := Nat.lt_two_pow_self.le
  calc D ^ 2 ≤ (2 ^ D) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * D) := by rw [← pow_mul, mul_comm]

lemma big_bound (D N k T : ℕ) :
    k * 4 ^ T * (4 * D ^ 2 * N) ≤ 2 ^ (k + 2 * T + 2 + 2 * D + N) := by
  have hD := sq_le_two_pow D
  have hN : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  have hk : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  rw [show 2 ^ (k + 2 * T + 2 + 2 * D + N) = 2 ^ k * 4 ^ T * (4 * 2 ^ (2 * D) * 2 ^ N) by
    rw [pow_add, pow_add, pow_add, pow_add, pow_mul]; norm_num; ring]
  gcongr

lemma final_arith (D N k T p : ℕ) (hp : p = 2 * T + 16 + 5 * N) :
    (D + 2) ^ (4 * D + 8) *
      (4 * (k + 1) ^ 2 * 2 ^ p * (4 * (k + 1) ^ 2 * 2 ^ p * (1 + k * 4 ^ T * (4 * D ^ 2 * N))) + 1)
        ^ (8 * D + 16) ≤ 2 ^ (64 * (D + 2) * (p + k + D + 10)) := by
  set L := 4 * (k + 1) ^ 2 * 2 ^ p with hL
  set X := 1 + k * 4 ^ T * (4 * D ^ 2 * N) with hX
  have hk1 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
    have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left h 2
      _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hLb : L ≤ 2 ^ (2 * k + p + 2) := by
    rw [hL, show 2 ^ (2 * k + p + 2) = 4 * 2 ^ (2 * k) * 2 ^ p by
      rw [pow_add, pow_add]; norm_num; ring]
    gcongr
  have hXb : X ≤ 2 ^ (k + 2 * T + 3 + 2 * D + N) := by
    have h := big_bound D N k T
    have h1 : 1 ≤ 2 ^ (k + 2 * T + 2 + 2 * D + N) := Nat.one_le_two_pow
    rw [show k + 2 * T + 3 + 2 * D + N = (k + 2 * T + 2 + 2 * D + N) + 1 by ring, pow_succ]
    omega
  have hL1 : 1 ≤ L := by rw [hL]; have := Nat.one_le_two_pow (n := p); exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX1 : 1 ≤ X := by omega
  set E := 5 * k + 3 * p + 2 * D + 8 with hE
  have hLH : L * (L * X) + 1 ≤ 2 ^ E := by
    have h1 : L * (L * X) + 1 ≤ 2 * (L * (L * X)) := by
      have : 1 ≤ L * (L * X) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    have h2 : 2 * (L * (L * X)) ≤ 2 * (2 ^ (2 * k + p + 2) * (2 ^ (2 * k + p + 2) *
        2 ^ (k + 2 * T + 3 + 2 * D + N))) := by gcongr
    have h3 : 2 * (2 ^ (2 * k + p + 2) * (2 ^ (2 * k + p + 2) *
        2 ^ (k + 2 * T + 3 + 2 * D + N))) = 2 ^ (1 + (2 * k + p + 2) + (2 * k + p + 2) +
          (k + 2 * T + 3 + 2 * D + N)) := by
      rw [pow_add, pow_add, pow_add]; ring
    have h4 : 2 ^ (1 + (2 * k + p + 2) + (2 * k + p + 2) + (k + 2 * T + 3 + 2 * D + N)) ≤ 2 ^ E :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hD2 : D + 2 ≤ 2 ^ (D + 2) := Nat.lt_two_pow_self.le
  calc (D + 2) ^ (4 * D + 8) * (L * (L * X) + 1) ^ (8 * D + 16)
      ≤ (2 ^ (D + 2)) ^ (4 * D + 8) * (2 ^ E) ^ (8 * D + 16) := by gcongr
    _ = 2 ^ ((D + 2) * (4 * D + 8) + E * (8 * D + 16)) := by rw [← pow_mul, ← pow_mul, ← pow_add]
    _ ≤ 2 ^ (64 * (D + 2) * (p + k + D + 10)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        rw [hE]; nlinarith

lemma small_arith (D N k T p : ℕ) (hp : p = 2 * T + 16 + 5 * N) :
    4 ^ T * (4 * D ^ 2 * N) ≤ 2 ^ (64 * (D + 2) * (p + k + D + 10)) ∧
    2 ^ p ≤ 2 ^ (64 * (D + 2) * (p + k + D + 10)) := by
  constructor
  · have h := big_bound D N 1 T
    rw [one_mul] at h
    refine h.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  · exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)


lemma small_of {b p : ℕ} {q B : ℚ} (hB : |q| ≤ B) (hBb : B ≤ 2 ^ b) (hq : q * 2 ^ p ∈ ZR)
    (hpb : 2 ^ p ≤ 2 ^ b) : small b q := by
  refine ⟨hB.trans hBb, ?_⟩
  rw [Subring.mem_bot] at hq
  obtain ⟨z, hz⟩ := hq
  have hq' : q = Rat.divInt z (2 ^ p) := by
    rw [Rat.divInt_eq_div]; push_cast; rw [hz]; field_simp
  have hd := Rat.den_dvd z (2 ^ p)
  rw [← hq'] at hd
  have hle : (q.den : ℤ) ≤ 2 ^ p := Int.le_of_dvd (by positivity) hd
  have hle' : (q.den : ℚ) ≤ 2 ^ p := by exact_mod_cast hle
  have hpb' : (2 : ℚ) ^ p ≤ 2 ^ b := by exact_mod_cast hpb
  linarith

lemma psd_of_lower {σ : Type} [Fintype σ] (Q : Matrix σ σ ℚ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (h : ∀ x : σ → ℝ, ℓ * (x ⬝ᵥ x) ≤ x ⬝ᵥ castM Q *ᵥ x) (x : σ → ℚ) : 0 ≤ x ⬝ᵥ Q *ᵥ x := by
  have := h (castV x)
  rw [castM_mulVec, castV_dot, castV_dot] at this
  have h0 : (0 : ℝ) ≤ ℓ * ((x ⬝ᵥ x : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    have : (0 : ℝ) ≤ ((x ⬝ᵥ x : ℚ) : ℝ) := by exact_mod_cast this
    positivity
  exact_mod_cast h0.trans this

lemma abs_offdiag {σ : Type} [Fintype σ] [DecidableEq σ] (Q : Matrix σ σ ℚ) (hQs : Qᵀ = Q)
    (hpsd : ∀ x : σ → ℚ, 0 ≤ x ⬝ᵥ Q *ᵥ x) {B : ℚ} (hd : ∀ i, Q i i ≤ B) (i j : σ) :
    |Q i j| ≤ B := by
  have h := cs_psd hQs hpsd (Pi.single i 1) (Pi.single j 1)
  rw [quad_single, quad_single, quad_single] at h
  have hi : 0 ≤ Q i i := by have := hpsd (Pi.single i 1); rwa [quad_single] at this
  have hj : 0 ≤ Q j j := by have := hpsd (Pi.single j 1); rwa [quad_single] at this
  have hB : 0 ≤ B := hi.trans (hd i)
  have h2 : Q i j ^ 2 ≤ B ^ 2 := by
    calc Q i j ^ 2 ≤ Q i i * Q j j := h
      _ ≤ B * B := mul_le_mul (hd i) (hd j) hj hB
      _ = B ^ 2 := by ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' h2 hB)

end SPT.Bnd

end


-- ===== Solutions/Sol_sdppt_PT.lean =====
section

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.Raw
open STOC2027BoolCSP.Approximation.SDPSolver
open Encoding (encRat)

namespace SPT.PT

theorem encRat_length (q : ℚ) : (encRat q).length = 2 * q.num.natAbs.size + q.den.size + 3 := by
  have h : ∀ n, (Encoding.encNat n).length = n.size := fun n => Nat.size_eq_bits_len n
  have h2 : ∀ z : ℤ, (Encoding.encInt z).length = z.natAbs.size + 1 := fun z => by
    show (decide (z < 0) :: Encoding.encNat z.natAbs).length = _
    simp [h]
  simp [Encoding.encRat, Encoding.encPair, Encoding.frame, h, h2]
  ring

theorem small_len {b : ℕ} {q : ℚ} (h : small b q) : (encRat q).length ≤ 5 * b + 6 := by
  obtain ⟨h1, h2⟩ := h
  have hden : q.den ≤ 2 ^ b := by exact_mod_cast h2
  have hnum : q.num.natAbs ≤ 2 ^ b * 2 ^ b := by
    have e : (q.num.natAbs : ℚ) = |q| * q.den := by
      rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.mul_den_eq_num, abs_mul]
      simp
    have : (q.num.natAbs : ℚ) ≤ 2 ^ b * 2 ^ b := by
      rw [e]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
    exact_mod_cast this
  have s1 : q.den.size ≤ b + 1 := by
    rw [Nat.size_le]; calc q.den ≤ 2 ^ b := hden
      _ < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have s2 : q.num.natAbs.size ≤ 2 * b + 1 := by
    rw [Nat.size_le]; calc q.num.natAbs ≤ 2 ^ b * 2 ^ b := hnum
      _ = 2 ^ (2 * b) := by rw [← pow_add]; ring_nf
      _ < 2 ^ (2 * b + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  rw [encRat_length]; omega

theorem small_zero (b : ℕ) : small b 0 := by
  refine ⟨by simp, ?_⟩
  simp; exact one_le_pow₀ (by norm_num)

theorem small_one (b : ℕ) : small b 1 := by
  refine ⟨by simp; exact one_le_pow₀ (by norm_num), ?_⟩
  simp; exact one_le_pow₀ (by norm_num)

theorem small_clip (b : ℕ) (q : ℚ) : small b (clip b q) := by
  unfold clip
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  · exact small_zero b

/-- list bounded in length and entries. -/
def SL (b N : ℕ) (l : List ℚ) : Prop := l.length ≤ N ∧ ∀ q ∈ l, small b q
def SM (b N : ℕ) (B : RawMat) : Prop := B.length ≤ N ∧ ∀ r ∈ B, SL b N r

theorem getV_small {b N : ℕ} {l : List ℚ} (h : SL b N l) (i : ℕ) : small b (getV l i) := by
  unfold getV
  rw [List.getD_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact small_zero b
  | some q => exact h.2 q (List.mem_of_getElem? hi)

theorem row_SL {b N : ℕ} {B : RawMat} (h : SM b N B) (i : ℕ) : SL b N (B.getD i []) := by
  rw [List.getD_eq_getElem?_getD]
  cases hi : B[i]? with
  | none => exact ⟨by simp, by simp⟩
  | some r => exact h.2 r (List.mem_of_getElem? hi)

theorem getE_small {b N : ℕ} {B : RawMat} (h : SM b N B) (i j : ℕ) : small b (getE B i j) :=
  getV_small (row_SL h i) j

theorem mkV_SL {b N n : ℕ} {g : ℕ → ℚ} (hn : n ≤ N) (hg : ∀ i, small b (g i)) :
    SL b N (mkV n g) := by
  refine ⟨by simp [mkV]; exact hn, fun q hq => ?_⟩
  simp only [mkV, List.mem_map] at hq
  obtain ⟨i, -, rfl⟩ := hq; exact hg i

theorem mk_SM {b N n : ℕ} {g : ℕ → ℕ → ℚ} (hn : n ≤ N) (hg : ∀ i j, small b (g i j)) :
    SM b N (mk n g) := by
  refine ⟨by simp [mk]; exact hn, fun r hr => ?_⟩
  simp only [mk, List.mem_map] at hr
  obtain ⟨i, -, rfl⟩ := hr
  exact mkV_SL hn (hg i)

def Inv (b N i : ℕ) (st : PState) : Prop :=
  st.1 ≤ N ∧ SM b N st.2.1 ∧ st.2.2.1.length ≤ i ∧
    (∀ e ∈ st.2.2.1, small b e.1 ∧ SL b N e.2) ∧ SL b N st.2.2.2.2

theorem fwd_inv {b N i : ℕ} {st : PState} (h : Inv b N i st) : Inv b N (i + 1) (fwd b st) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold fwd
  split_ifs
  · exact ⟨h1, h2, by omega, h4, h5⟩
  · refine ⟨h1, h2, by first | omega | (dsimp only; omega), h4, mkV_SL h1 fun i => ?_⟩
    split_ifs
    · exact small_one b
    · exact small_zero b
  · refine ⟨h1, h2, by first | omega | (dsimp only; omega), h4, mkV_SL h1 fun i => ?_⟩
    split_ifs
    · exact small_clip _ _
    · exact small_one b
    · exact small_zero b
  · refine ⟨by simp; omega, mk_SM (by omega) fun i j => getE_small h2 _ _, by simp; omega,
      ?_, ⟨by simp, by simp⟩⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨small_zero b, by simp [SL]⟩
    · exact h4 e he
  · refine ⟨by simp; omega, mk_SM (by omega) fun i j => small_clip _ _, by simp; omega,
      ?_, ⟨by simp, by simp⟩⟩
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨getE_small h2 _ _, mkV_SL (by omega) fun j => getE_small h2 _ _⟩
    · exact h4 e he


abbrev encM : RawMat ↪ List Bool := encList (encList encRat)

theorem clip_pt : ComputableInPolyTime (fun p : ℕ × ℚ => clip p.1 p.2) (encPair encUnary encRat) encRat := by
  unfold clip
  fun_prop

@[fun_prop] theorem clip_pt' {α : Type} {input : α ↪ List Bool} {f : α → ℕ} {g : α → ℚ}
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encRat) :
    ComputableInPolyTime (fun a => clip (f a) (g a)) input encRat :=
  clip_pt.comp (g := fun a => (f a, g a)) (hf.prod hg)

theorem getE_pt : ComputableInPolyTime (fun p : RawMat × ℕ × ℕ => getE p.1 p.2.1 p.2.2)
    (encPair encM (encPair encUnary encUnary)) encRat := by
  unfold getE
  fun_prop

@[fun_prop] theorem getE_pt' {α : Type} {input : α ↪ List Bool} {M : α → RawMat} {f g : α → ℕ}
    (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input encUnary) (hg : ComputableInPolyTime g input encUnary) :
    ComputableInPolyTime (fun a => getE (M a) (f a) (g a)) input encRat :=
  getE_pt.comp (g := fun a => (M a, f a, g a)) (hM.prod (hf.prod hg))

theorem getV_pt : ComputableInPolyTime (fun p : List ℚ × ℕ => getV p.1 p.2)
    (encPair (encList encRat) encUnary) encRat := by
  unfold getV
  fun_prop

@[fun_prop] theorem getV_pt' {α : Type} {input : α ↪ List Bool} {M : α → List ℚ} {f : α → ℕ}
    (hM : ComputableInPolyTime M input (encList encRat))
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => getV (M a) (f a)) input encRat :=
  getV_pt.comp (g := fun a => (M a, f a)) (hM.prod hf)

theorem pivIdx_pt : ComputableInPolyTime (fun p : RawMat × ℕ => pivIdx p.1 p.2)
    (encPair encM encUnary) encUnary := by
  unfold pivIdx
  fun_prop

@[fun_prop] theorem pivIdx_pt' {α : Type} {input : α ↪ List Bool} {M : α → RawMat} {f : α → ℕ}
    (hM : ComputableInPolyTime M input encM)
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun a => pivIdx (M a) (f a)) input encUnary :=
  pivIdx_pt.comp (g := fun a => (M a, f a)) (hM.prod hf)

abbrev encPS : PState ↪ List Bool :=
  encPair encUnary (encPair encM (encPair (encList (encPair encRat (encList encRat)))
    (encPair encBool (encList encRat))))

theorem fwd_pt : ComputableInPolyTime (fun p : ℕ × PState => fwd p.1 p.2)
    (encPair encUnary encPS) encPS := by
  unfold fwd mk mkV
  fun_prop


theorem inv_init (b : ℕ) (A : RawMat) : Inv b A.length 0 (psdInit b A) :=
  ⟨le_rfl, mk_SM le_rfl fun _ _ => small_clip _ _, by simp [psdInit], by simp [psdInit],
    ⟨by simp [psdInit], by simp [psdInit]⟩⟩

def sizeP (b N : ℕ) : ℕ :=
  2 * N + 1 + (2 * (N * (2 * (N * (2 * (5 * b + 6) + 1)) + 1)) + 1 +
    (2 * (N * (2 * (2 * (5 * b + 6) + 1 + N * (2 * (5 * b + 6) + 1)) + 1)) + 1 +
      (2 * 1 + 1 + N * (2 * (5 * b + 6) + 1))))

theorem SL_len {b N : ℕ} {l : List ℚ} (h : SL b N l) :
    (encList encRat l).length ≤ N * (2 * (5 * b + 6) + 1) :=
  (length_encList_le _ _ (fun q hq => small_len (h.2 q hq))).trans (Nat.mul_le_mul_right _ h.1)

theorem inv_size {b N i : ℕ} {st : PState} (h : Inv b N i st) (hi : i ≤ N) :
    (encPS st).length ≤ sizeP b N := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hB : (encM st.2.1).length ≤ N * (2 * (N * (2 * (5 * b + 6) + 1)) + 1) :=
    (length_encList_le _ _ (fun r hr => SL_len (h2.2 r hr))).trans (Nat.mul_le_mul_right _ h2.1)
  have hL : (encList (encPair encRat (encList encRat)) st.2.2.1).length ≤
      N * (2 * (2 * (5 * b + 6) + 1 + N * (2 * (5 * b + 6) + 1)) + 1) := by
    refine (length_encList_le _ _ (fun e he => ?_)).trans (Nat.mul_le_mul_right _ (by omega))
    rw [length_encPair]
    have := small_len (h4 e he).1
    have := SL_len (h4 e he).2
    omega
  have hv := SL_len h5
  simp only [encPS, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
    List.length_singleton, sizeP]
  omega

theorem sizeP_pb : PolyBounded (fun z : ℕ × RawMat => (encPair encUnary encM z).length)
    (fun z => sizeP z.1 z.2.length) := by
  have h : ComputableInPolyTime (fun z : ℕ × RawMat => sizeP z.1 z.2.length)
      (encPair encUnary encM) encUnary := by
    unfold sizeP; fun_prop
  exact h.polyBounded

theorem iterP_pt : ComputableInPolyTime (fun z : ℕ × RawMat => (fwd z.1)^[z.2.length] (psdInit z.1 z.2))
    (encPair encUnary encM) encPS := by
  have hinit : ComputableInPolyTime (fun z : ℕ × RawMat => psdInit z.1 z.2)
      (encPair encUnary encM) encPS := by
    unfold psdInit mk; fun_prop
  exact (iterateWith_spec (par := fun z : ℕ × RawMat => z.1) (fst _ _) (by fun_prop) hinit fwd_pt
    (fun z i st => Inv z.1 z.2.length i st) (fun z => inv_init z.1 z.2)
    (fun z i st _ h => fwd_inv h) sizeP_pb (fun z i st hi h => inv_size h hi)).1

theorem liftStep_pt : ComputableInPolyTime (fun p : (ℕ × List ℚ) × (ℚ × List ℚ) => liftStep p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList encRat)) (encPair encRat (encList encRat))) (encList encRat) := by
  unfold liftStep; fun_prop

def psdPost (b : ℕ) (st : PState) : Option (List ℚ) :=
  if st.2.2.2.1 = true then some (st.2.2.1.foldl (liftStep b) st.2.2.2.2) else none

theorem liftStep_growth (b : ℕ) (v : List ℚ) (e : ℚ × List ℚ) :
    (encList encRat (liftStep b v e)).length ≤ (encList encRat v).length + (2 * (5 * b + 6) + 1) := by
  unfold liftStep
  split_ifs
  · simp only [encList_cons, List.length_append, length_frame]
    have := small_len (small_zero b); omega
  · simp only [encList_cons, List.length_append, length_frame]
    have := small_len (small_clip b (-((List.range e.2.length).map fun j => getV e.2 j * getV v j).sum / e.1))
    omega

theorem psdPost_pt : ComputableInPolyTime (fun y : ℕ × PState => psdPost y.1 y.2)
    (encPair encUnary encPS) (encOption (encList encRat)) := by
  have hf : ComputableInPolyTime (fun y : ℕ × PState => y.2.2.2.1.foldl (liftStep y.1) y.2.2.2.2.2)
      (encPair encUnary encPS) (encList encRat) := by
    refine foldlWith_of_bounded_growth (par := fun y : ℕ × PState => y.1)
      (list := fun y => y.2.2.2.1) (init := fun y => y.2.2.2.2.2) (step := liftStep)
      (by fun_prop) (by fun_prop) (by fun_prop) liftStep_pt
      (growth := fun y => 2 * (5 * y.1 + 6) + 1) ?_ (fun y st v _ => liftStep_growth _ _ _)
    have h : ComputableInPolyTime (fun y : ℕ × PState => 2 * (5 * y.1 + 6) + 1)
        (encPair encUnary encPS) encUnary := by fun_prop
    exact h.polyBounded
  unfold psdPost
  exact ite' (by fun_prop) ((optionSome _).comp hf) (const none)

end SPT.PT

namespace SPT

theorem psdRaw_pt : ComputableInPolyTime (fun z : ℕ × RawMat => psdRaw z.1 z.2)
    (encPair encUnary encRawMat) (encOption (encList Encoding.encRat)) := by
  have h := PT.psdPost_pt.comp (g := fun z : ℕ × RawMat => (z.1, (fwd z.1)^[z.2.length] (psdInit z.1 z.2)))
    ((fst _ _).prod PT.iterP_pt)
  exact h

end SPT

end


