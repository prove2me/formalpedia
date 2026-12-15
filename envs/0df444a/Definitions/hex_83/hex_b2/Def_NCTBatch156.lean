-- Prove2me | Definitions.hex_83.hex_b2.Def_NCTBatch156
-- name    : NCTBatch156
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:32:50.569054+00:00
-- url     : https://prove2.me/theorems/83b2361e-b87e-5e9b-b235-d70e72a0f063
-- title:
--   Deterministic construction of binary extension fields
-- statement:
--   Power-of-two extensions and irreducible polynomial constructions give finite models of the required binary fields. Bounds on their degrees ensure that the verifier can compute the field data.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/ShoupCoefficients.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.BinaryComposedSumPolynomial, MIPRE.Foundations.LowDegree.BinaryOddPrimeExtension, MIPRE.Foundations.LowDegree.BinaryArtinSchreierLoop, MIPRE.Foundations.LowDegree.BinaryComposedSumProg, MIPRE.Foundations.LowDegree.BinaryPrimePowerTrace.

import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Definitions.hex_1c.hex_60.Def_NCTBatch139
import Definitions.hex_5e.hex_39.Def_NCTBatch039
import Definitions.hex_15.hex_2e.Def_NCTBatch080
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_38.hex_95.Def_NCTBatch091

/- MIPRE.Foundations.LowDegree.BinaryComposedSumPolynomial -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Binary composed-sum polynomials as products of Frobenius translates -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Polynomial

variable {R : Type*} [CommRing R] [Algebra (ZMod 2) R]

/-- Translate a binary polynomial by an element of the ambient binary algebra. -/
def translatedPolynomial (g : Polynomial (ZMod 2)) (x : R) : Polynomial R :=
  (g.map (algebraMap (ZMod 2) R)).comp (X + C x)

/-- Product of all specified Frobenius translates of a binary polynomial. -/
def composedSumPolynomial (g : Polynomial (ZMod 2)) (x : R) (n : ℕ) : Polynomial R :=
  (List.ofFn (fun i : Fin n => translatedPolynomial g (x ^ (2 ^ (i : ℕ))))).prod

@[simp] theorem composedSumPolynomial_zero (g : Polynomial (ZMod 2)) (x : R) :
    composedSumPolynomial g x 0 = 1 := rfl

theorem composedSumPolynomial_succ (g : Polynomial (ZMod 2)) (x : R) (n : ℕ) :
    composedSumPolynomial g x (n + 1) = translatedPolynomial g x * composedSumPolynomial g (x ^ 2) n := by
  rw [composedSumPolynomial, List.ofFn_succ, List.prod_cons]
  simp only [Fin.val_zero, pow_zero, pow_one, Fin.val_succ]
  congr 1
  congr 1
  congr 1
  funext i
  rw [pow_succ, Nat.mul_comm (2 ^ (i : ℕ)) 2, pow_mul]

theorem composedSumPolynomial_succ' (g : Polynomial (ZMod 2)) (x : R) (n : ℕ) :
    composedSumPolynomial g x (n + 1) =
      composedSumPolynomial g x n * translatedPolynomial g (x ^ (2 ^ n)) := by
  rw [composedSumPolynomial, List.ofFn_succ', List.prod_concat]
  rfl

/-- Translating a monic polynomial preserves monicity. -/
theorem translatedPolynomial_monic (g : Polynomial (ZMod 2)) (hg : g.Monic) (x : R) :
    (translatedPolynomial g x).Monic := by
  nontriviality R
  exact (hg.map _).comp (monic_X_add_C x) (by simp)

@[simp] theorem natDegree_translatedPolynomial [IsDomain R]
    (g : Polynomial (ZMod 2)) (x : R) : (translatedPolynomial g x).natDegree = g.natDegree := by
  rw [translatedPolynomial, natDegree_comp, natDegree_X_add_C, mul_one, natDegree_map]

/-- The product is monic even when its translates repeat. -/
theorem composedSumPolynomial_monic (g : Polynomial (ZMod 2)) (hg : g.Monic) (x : R) (n : ℕ) :
    (composedSumPolynomial g x n).Monic := by
  induction n generalizing x with
  | zero => exact monic_one
  | succ n ih =>
    rw [composedSumPolynomial_succ]
    exact (translatedPolynomial_monic g hg x).mul (ih _)

@[simp] theorem natDegree_composedSumPolynomial [IsDomain R]
    (g : Polynomial (ZMod 2)) (hg : g.Monic) (x : R) (n : ℕ) :
    (composedSumPolynomial g x n).natDegree = n * g.natDegree := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [composedSumPolynomial_succ,
      (translatedPolynomial_monic g hg x).natDegree_mul (composedSumPolynomial_monic g hg _ _),
      natDegree_translatedPolynomial, ih]
    ring

/-- Coefficient Frobenius commutes with translation of a binary polynomial. -/
theorem map_frobenius_translatedPolynomial [CharP R 2] (g : Polynomial (ZMod 2)) (x : R) :
    (translatedPolynomial g x).map (frobenius R 2) = translatedPolynomial g (x ^ 2) := by
  have hbase : (frobenius R 2).comp (algebraMap (ZMod 2) R) = algebraMap (ZMod 2) R := by
    ext z
    change (algebraMap (ZMod 2) R z) ^ 2 = algebraMap (ZMod 2) R z
    rw [← map_pow]
    have hz : z ^ 2 = z := by simp
    rw [hz]
  rw [translatedPolynomial, Polynomial.map_comp, Polynomial.map_map, hbase,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, frobenius_def]
  rfl

/-- Coefficient Frobenius shifts the translate orbit by one place. -/
theorem map_frobenius_composedSumPolynomial [CharP R 2]
    (g : Polynomial (ZMod 2)) (x : R) (n : ℕ) :
    (composedSumPolynomial g x n).map (frobenius R 2) = composedSumPolynomial g (x ^ 2) n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [composedSumPolynomial_succ, Polynomial.map_mul, map_frobenius_translatedPolynomial,
      ih, composedSumPolynomial_succ]

/-- Closing the translate orbit fixes every product coefficient under Frobenius. -/
theorem map_frobenius_composedSumPolynomial_of_closed [IsDomain R] [CharP R 2]
    (g : Polynomial (ZMod 2)) (hg : g.Monic) (x : R) (n : ℕ) (hx : x ^ (2 ^ n) = x) :
    (composedSumPolynomial g x n).map (frobenius R 2) = composedSumPolynomial g x n := by
  rw [map_frobenius_composedSumPolynomial]
  apply mul_left_cancel₀ (translatedPolynomial_monic g hg x).ne_zero
  rw [← composedSumPolynomial_succ, composedSumPolynomial_succ', hx, mul_comm]

/-- The coefficients of a closed product of binary translates are binary. -/
theorem composedSumPolynomial_coeff_zero_or_one [IsDomain R] [CharP R 2]
    (g : Polynomial (ZMod 2)) (hg : g.Monic) (x : R) (n : ℕ) (hx : x ^ (2 ^ n) = x) (i : ℕ) :
    (composedSumPolynomial g x n).coeff i = 0 ∨ (composedSumPolynomial g x n).coeff i = 1 := by
  have h := congrArg (fun p : Polynomial R => p.coeff i)
    (map_frobenius_composedSumPolynomial_of_closed g hg x n hx)
  rw [coeff_map, frobenius_def] at h
  have hz : (composedSumPolynomial g x n).coeff i * ((composedSumPolynomial g x n).coeff i - 1) = 0 := by
    rw [mul_sub, mul_one, ← pow_two, h, sub_self]
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- A nonempty translate product vanishes at the sum of the translating element and any root. -/
theorem eval_composedSumPolynomial [CharP R 2]
    (g : Polynomial (ZMod 2)) (x y : R) (n : ℕ) (hn : 0 < n) (hy : aeval y g = 0) :
    (composedSumPolynomial g x n).eval (x + y) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [composedSumPolynomial_succ, eval_mul]
  have h : (translatedPolynomial g x).eval (x + y) = 0 := by
    rw [translatedPolynomial, eval_comp, eval_add, eval_X, eval_C]
    have he : x + y + x = y := by
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    rw [he, eval_map, ← aeval_def]
    exact hy
  rw [h, zero_mul]


variable {S : Type*} [CommRing S] [Algebra (ZMod 2) S]

/-- Translation commutes with an algebra embedding of the coefficient field. -/
theorem map_translatedPolynomial (φ : R →ₐ[ZMod 2] S) (g : Polynomial (ZMod 2)) (x : R) :
    (translatedPolynomial g x).map φ.toRingHom = translatedPolynomial g (φ x) := by
  have hbase : φ.toRingHom.comp (algebraMap (ZMod 2) R) = algebraMap (ZMod 2) S := by
    ext z
    exact φ.commutes z
  rw [translatedPolynomial, Polynomial.map_comp, Polynomial.map_map, hbase,
    Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
  rfl

/-- The composed-sum product commutes with coefficient-field embeddings. -/
theorem map_composedSumPolynomial (φ : R →ₐ[ZMod 2] S) (g : Polynomial (ZMod 2)) (x : R) (n : ℕ) :
    (composedSumPolynomial g x n).map φ.toRingHom = composedSumPolynomial g (φ x) n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [composedSumPolynomial_succ, Polynomial.map_mul, map_translatedPolynomial, ih,
      map_pow, composedSumPolynomial_succ]

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryOddPrimeExtension -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact root degrees in the flat odd-prime-power extension -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Polynomial

/-- The flat extension root has the full specified minimal polynomial. -/
theorem flat_prime_power_minpoly {F : Type*} [Field F]
    (f : Polynomial F) (hf : f.Monic) (hi : Irreducible f)
    (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : ∀ b : AdjoinRoot f, b ^ q ≠ AdjoinRoot.root f) :
    minpoly F (AdjoinRoot.root (f.comp (X ^ (q ^ e)))) = f.comp (X ^ (q ^ e)) := by
  have hm : (f.comp (X ^ (q ^ e))).Monic :=
    hf.comp (monic_X.pow _) (by simp [hq.ne_zero])
  let : Fact (Irreducible (f.comp (X ^ (q ^ e)))) :=
    ⟨irreducible_comp_prime_pow_of_nonresidue f hf hi q e hq hq2 hn⟩
  rw [AdjoinRoot.minpoly_root hm.ne_zero, hm.leadingCoeff, inv_one, C_1, mul_one]

/-- Raising the flat extension generator to the base prime removes exactly one
prime-power level from its minimal polynomial. -/
theorem flat_prime_power_root_pow_minpoly {F : Type*} [Field F]
    (f : Polynomial F) (hf : f.Monic) (hi : Irreducible f)
    (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : ∀ b : AdjoinRoot f, b ^ q ≠ AdjoinRoot.root f) :
    minpoly F (AdjoinRoot.root (f.comp (X ^ (q ^ (e + 1)))) ^ q) =
      f.comp (X ^ (q ^ e)) := by
  let h := f.comp (X ^ (q ^ (e + 1)))
  let g := f.comp (X ^ (q ^ e))
  have hh : Irreducible h := irreducible_comp_prime_pow_of_nonresidue f hf hi q (e + 1) hq hq2 hn
  have hg : Irreducible g := irreducible_comp_prime_pow_of_nonresidue f hf hi q e hq hq2 hn
  let : Fact (Irreducible h) := ⟨hh⟩
  have hgm : g.Monic := hf.comp (monic_X.pow _) (by simp [hq.ne_zero])
  have hcomp : g.comp (X ^ q) = h := by
    simp only [g, h, comp_assoc, pow_comp, X_comp, ← pow_mul, pow_succ']
  have hz : aeval (AdjoinRoot.root h ^ q) g = 0 := by
    have hz' : aeval (AdjoinRoot.root h) (g.comp (X ^ q)) = 0 := by rw [hcomp]; simp
    simpa only [aeval_def, eval₂_comp, eval₂_pow, eval₂_X] using hz'
  exact (minpoly.eq_of_irreducible_of_monic hg hz hgm).symm

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryArtinSchreierLoop -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# The bounded power-of-two constructor

The input is the requested degree in unary. The loop caps all intermediate
moduli by this input degree, including on malformed states. The unbounded
mathematical stage sequence below is used only to state the induction proof.
-/

noncomputable section

namespace MIPRE.LowDegree.BinaryArtinSchreier

open Cost Cost.PolyTimeFun BinaryPolynomial Polynomial

/-- The mathematical sequence used to prove the bounded loop correct. -/
def stage : ℕ → BitStr
  | 0 => [true, true]
  | t + 1 => (towerStepBits (stage t)).dropLast

theorem stage_invariant (t : ℕ) : TowerInvariant (stage t) t := by
  induction t with
  | zero => exact initial_invariant
  | succ t ih => exact towerStep_invariant _ _ ih

/-- Target degree in unary and the current lower coefficients. -/
abbrev TowerState := Unary × BitStr

/-- Grow only below the target, and cap every replacement by the target width. -/
def cappedStep (s : TowerState) : TowerState :=
  if (s.1.drop s.2.length).isEmpty then s
  else (s.1, (towerStepBits s.2).dropLast.take s.1.length)

def isEmptyUnaryProg : PolyTimeFun Unary Bool :=
  congr ((casesList (const true) (const false)).comp ((const ()).pair (PolyTimeFun.id _)))
    List.isEmpty (by intro a; cases a <;> rfl)

/-- One uniform capped step, including its unary stopping test. -/
def cappedStepProg : PolyTimeFun TowerState TowerState :=
  congr (ite (isEmptyUnaryProg.comp (drop.comp (fst.pair (length.comp snd)))) (PolyTimeFun.id _)
    (fst.pair (take.comp ((dropLastBitsProg.comp (towerStepBitsProg.comp snd)).pair fst))))
    cappedStep (by
      intro s
      change (if (s.1.drop (unary s.2.length).length).isEmpty then s else
        (s.1, (towerStepBits s.2).dropLast.take s.1.length)) = _
      rw [length_unary]
      rfl)

@[simp] theorem cappedStepProg_apply (s : TowerState) : cappedStepProg s = cappedStep s := rfl

theorem cappedStep_width (s : TowerState) :
    (cappedStep s).1 = s.1 ∧ (cappedStep s).2.length ≤ max s.2.length s.1.length := by
  unfold cappedStep
  split
  · exact ⟨rfl, le_max_left _ _⟩
  · exact ⟨rfl, (List.length_take_le _ _).trans (le_max_right _ _)⟩

theorem fold_cappedStep_width (u : Unary) (s : TowerState) :
    (u.foldl (fun s _ => cappedStep s) s).1 = s.1 ∧
      (u.foldl (fun s _ => cappedStep s) s).2.length ≤ max s.2.length s.1.length := by
  induction u generalizing s with
  | nil => exact ⟨rfl, le_max_left _ _⟩
  | cons x u ih =>
    obtain ⟨hc, hw⟩ := cappedStep_width s
    obtain ⟨hci, hwi⟩ := ih (cappedStep s)
    refine ⟨hci.trans hc, ?_⟩
    rw [hc] at hwi
    exact hwi.trans (max_le hw (le_max_right _ _))

theorem cappedStep_bounded : FoldBounded (cappedStepProg.comp (fst : PolyTimeFun (TowerState × Unit) TowerState)) (6 * X + 6) := by
  intro u s pre post _
  change esize (pre.foldl (fun s _ => cappedStep s) s) ≤ _
  obtain ⟨hc, hw⟩ := fold_cappedStep_width pre s
  have he := esize_bitStr_le (pre.foldl (fun s _ => cappedStep s) s).2
  have hp := length_le_esize_bitStr s.2
  have hu := length_le_esize_list s.1
  have hs : esize s = esize s.1 + esize s.2 + 1 := rfl
  rw [esize_prod, hc]
  simp only [esize_prod, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- Run a polynomially bounded number of capped tower steps. -/
def towerLoopProg : PolyTimeFun (Unary × TowerState) TowerState :=
  foldl (cappedStepProg.comp fst) (6 * X + 6) cappedStep_bounded

@[simp] theorem towerLoopProg_apply (u : Unary) (s : TowerState) :
    towerLoopProg (u, s) = u.foldl (fun s _ => cappedStep s) s := rfl

theorem fold_cappedStep (u : Unary) (s : TowerState) :
    u.foldl (fun s _ => cappedStep s) s = cappedStep^[u.length] s := by
  induction u generalizing s with
  | nil => rfl
  | cons x u ih =>
    rw [List.foldl_cons, ih, List.length_cons, Function.iterate_succ_apply]

/-- Return the degree-one polynomial for unary zero or one, otherwise run the capped tower. -/
def powerTwoBits (u : Unary) : BitStr :=
  if u.tail.isEmpty then [false, true]
  else (u.foldl (fun s _ => cappedStep s) (u, [true, true])).2 ++ [true]

/-- A fixed ambient polynomial-time program on the requested degree, not its logarithm. -/
def powerTwoBitsProg : PolyTimeFun Unary BitStr :=
  ite (isEmptyUnaryProg.comp tail) (const [false, true])
    (append.comp ((snd.comp (towerLoopProg.comp
      ((PolyTimeFun.id _).pair ((PolyTimeFun.id _).pair (const [true, true]))))).pair (const [true])))

@[simp] theorem powerTwoBitsProg_apply (u : Unary) : powerTwoBitsProg u = powerTwoBits u := rfl

theorem cappedStep_stage (u : Unary) (t : ℕ) (h : 2 ^ (t + 1 + 1) ≤ u.length) :
    cappedStep (u, stage t) = (u, stage (t + 1)) := by
  have hw := (stage_invariant t).width
  have hn := Nat.two_pow_pos (t + 1)
  have hg : (stage t).length < u.length := by
    rw [pow_succ] at h
    omega
  have hb : (u.drop (stage t).length).isEmpty = false := by
    cases he : u.drop (stage t).length with
    | nil =>
      have hh := congrArg List.length he
      simp only [List.length_drop, List.length_nil] at hh
      omega
    | cons x xs => rfl
  simp only [cappedStep, hb, Bool.false_eq_true, ↓reduceIte]
  change (u, (stage (t + 1)).take u.length) = (u, stage (t + 1))
  rw [List.take_of_length_le (by rw [(stage_invariant (t + 1)).width]; exact h)]

theorem iterate_cappedStep_stage (u : Unary) (t : ℕ)
    (h : 2 ^ (t + 1) ≤ u.length) :
    cappedStep^[t] (u, [true, true]) = (u, stage t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hp : 2 ^ (t + 1) ≤ u.length := by
      rw [pow_succ] at h
      omega
    rw [Function.iterate_succ_apply', ih hp]
    exact cappedStep_stage u t h

theorem cappedStep_stage_fixed (u : Unary) (t : ℕ) (h : u.length = 2 ^ (t + 1)) :
    cappedStep (u, stage t) = (u, stage t) := by
  simp [cappedStep, (stage_invariant t).width, ← h]

theorem iterate_cappedStep_finished (u : Unary) (t : ℕ) (h : u.length = 2 ^ (t + 1)) :
    cappedStep^[u.length] (u, [true, true]) = (u, stage t) := by
  have ht : t ≤ u.length := by
    rw [h]
    have hn := (t + 1).lt_two_pow_self
    omega
  have hinit := iterate_cappedStep_stage u t h.ge
  have hfixed := cappedStep_stage_fixed u t h
  have hrepeat (k : ℕ) : cappedStep^[k] (u, stage t) = (u, stage t) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, hfixed, ih]
  rw [show u.length = (u.length - t) + t by omega, Function.iterate_add_apply, hinit]
  exact hrepeat _

/-- The complete constructor returns the chosen stage on every positive tower level. -/
theorem powerTwoBits_succ (t : ℕ) :
    powerTwoBits (unary (2 ^ (t + 1))) = stage t ++ [true] := by
  let u := unary (2 ^ (t + 1))
  have hu : u.length = 2 ^ (t + 1) := length_unary _
  have hpos : 1 < u.length := by rw [hu]; exact Nat.one_lt_pow (by omega) (by decide)
  have hb : u.tail.isEmpty = false := by
    cases he : u.tail with
    | nil =>
      have hh := congrArg List.length he
      simp only [List.length_tail, List.length_nil] at hh
      omega
    | cons x xs => rfl
  change (if u.tail.isEmpty then _ else _) = _
  rw [hb]
  change (u.foldl (fun s _ => cappedStep s) (u, [true, true])).2 ++ [true] = _
  rw [fold_cappedStep, iterate_cappedStep_finished u t hu]

/-- Every output is in canonical nonzero coefficient form. -/
theorem powerTwoBits_getLast (u : Unary) : (powerTwoBits u).getLastD false = true := by
  unfold powerTwoBits
  split <;> simp

/-- The globally polynomial-time program constructs a monic irreducible binary
polynomial of every requested power-of-two degree, including degree one. -/
theorem powerTwoBits_correct (e : ℕ) :
    (polyOfBits (powerTwoBits (unary (2 ^ e)))).Monic ∧
      Irreducible (polyOfBits (powerTwoBits (unary (2 ^ e)))) ∧
      (polyOfBits (powerTwoBits (unary (2 ^ e)))).natDegree = 2 ^ e := by
  cases e with
  | zero =>
    have hp : polyOfBits (powerTwoBits (unary (2 ^ 0))) = (X : (ZMod 2)[X]) := by
      change polyOfBits [false, true] = X
      simp only [polyOfBits_cons, show polyOfBits [] = 0 from rfl, ofBool,
        Bool.false_eq_true, ↓reduceIte, C_0, C_1, mul_zero, add_zero, mul_one, zero_add]
    rw [hp]
    exact ⟨monic_X, irreducible_X, by simp⟩
  | succ t =>
    rw [powerTwoBits_succ]
    exact ⟨monic_polyOfBits_append_true _, (stage_invariant t).irreducible,
      (natDegree_polyOfBits_append_true _).trans (stage_invariant t).width⟩

/-- The printed canonical coefficient list has the expected size. -/
theorem powerTwoBits_length (e : ℕ) :
    (powerTwoBits (unary (2 ^ e))).length = 2 ^ e + 1 := by
  rw [← natDegree_add_one_of_getLast _ (powerTwoBits_getLast _), (powerTwoBits_correct e).2.2]

end MIPRE.LowDegree.BinaryArtinSchreier

end

end

/- MIPRE.Foundations.LowDegree.BinaryComposedSumProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform polynomial-time products of Frobenius translates -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost Cost.PolyTimeFun BinaryPolynomial Polynomial

/-- Modulus, binary polynomial to translate, and accumulating coefficient list. -/
abbrev NormState := BitStr × BitStr × List BitStr

/-- Multiply the accumulator by one translated copy of the binary polynomial. -/
def normStep (s : NormState) (a : BitStr) : NormState :=
  (s.1, s.2.1, mulCoeffLists s.1 (translateBits s.1 a s.2.1) s.2.2)

theorem fold_normStep_shape (pre : List BitStr) (p g : BitStr) (cs : List BitStr) :
    (pre.foldl normStep (p, g, cs)).1 = p ∧ (pre.foldl normStep (p, g, cs)).2.1 = g ∧
      (pre.foldl normStep (p, g, cs)).2.2.length ≤ cs.length + pre.length * g.length := by
  induction pre generalizing cs with
  | nil => exact ⟨rfl, rfl, by simp⟩
  | cons a pre ih =>
    have h := ih (mulCoeffLists p (translateBits p a g) cs)
    have hl := length_mulCoeffLists_le p (translateBits p a g) cs
    rw [length_translateBits] at hl
    refine ⟨h.1, h.2.1, ?_⟩
    change (pre.foldl normStep (p, g, mulCoeffLists p (translateBits p a g) cs)).2.2.length ≤ _
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem fold_normStep_width_le (pre : List BitStr) (p g : BitStr) (cs : List BitStr) (N : ℕ)
    (hp : p.length ≤ N) (hc : ∀ c ∈ cs, c.length ≤ N) :
    ∀ c ∈ (pre.foldl normStep (p, g, cs)).2.2, c.length ≤ N := by
  induction pre generalizing cs with
  | nil => exact hc
  | cons a pre ih =>
    apply ih
    exact mulCoeffLists_width_le p _ cs N hp
      (fun c hc' => (translateBits_width_le p a g c hc').trans hp)

/-- Valid quotient widths are preserved by the translate-product loop. -/
theorem fold_normStep_width (pre : List BitStr) (p g : BitStr) (cs : List BitStr)
    (ha : ∀ a ∈ pre, a.length = p.length) (hc : ∀ c ∈ cs, c.length = p.length) :
    ∀ c ∈ (pre.foldl normStep (p, g, cs)).2.2, c.length = p.length := by
  induction pre generalizing cs with
  | nil => exact hc
  | cons a pre ih =>
    apply ih _ (fun d hd => ha d (by simp [hd]))
    exact mulCoeffLists_width p _ cs (translateBits_width p a g (ha a (by simp)))

variable {R : Type*} [CommRing R] [CharP R 2] [Algebra (ZMod 2) R]

/-- The loop computes precisely the product of the specified translated polynomials. -/
theorem coeffPolynomial_fold_normStep (z : R) (pre : List BitStr) (p g : BitStr) (cs : List BitStr)
    (hp : p ≠ []) (hz : z ^ p.length = evalBits z p) (ha : ∀ a ∈ pre, a.length = p.length) :
    coeffPolynomial z (pre.foldl normStep (p, g, cs)).2.2 =
      (pre.map (fun a => translatedPolynomial (polyOfBits g) (evalBits z a))).prod * coeffPolynomial z cs := by
  induction pre generalizing cs with
  | nil => simp
  | cons a pre ih =>
    have ha₀ := ha a (by simp)
    change coeffPolynomial z (pre.foldl normStep (p, g, mulCoeffLists p (translateBits p a g) cs)).2.2 = _
    rw [ih _ (fun d hd => ha d (by simp [hd])),
      coeffPolynomial_mulCoeffLists z p _ cs hz (translateBits_width p a g ha₀),
      coeffPolynomial_translateBits z p a g hp hz ha₀]
    simp only [List.map_cons, List.prod_cons, translatedPolynomial]
    ring

/-- Product of the translates specified by a list of quotient elements. -/
def normProductBits (p g : BitStr) (as : List BitStr) : List BitStr :=
  (as.foldl normStep (p, g, [oneBits p])).2.2

/-- The printed coefficient list represents the prescribed translate product. -/
theorem coeffPolynomial_normProductBits (z : R) (p g : BitStr) (as : List BitStr)
    (hp : p ≠ []) (hz : z ^ p.length = evalBits z p) (ha : ∀ a ∈ as, a.length = p.length) :
    coeffPolynomial z (normProductBits p g as) =
      (as.map (fun a => translatedPolynomial (polyOfBits g) (evalBits z a))).prod := by
  rw [normProductBits, coeffPolynomial_fold_normStep z as p g _ hp hz ha]
  simp [evalBits_oneBits z p hp]

def normStepProg : PolyTimeFun (NormState × BitStr) NormState :=
  let p := fst.comp fst
  let g := fst.comp (snd.comp fst)
  let cs := snd.comp (snd.comp fst)
  congr (p.pair (g.pair (mulCoeffListsProg.comp
    (p.pair ((translateBitsProg.comp (p.pair (snd.pair g))).pair cs)))))
    (fun q => normStep q.1 q.2) (by rintro ⟨⟨p, g, cs⟩, a⟩; rfl)

theorem normStep_bounded :
    FoldBounded normStepProg (30 * X ^ 3 + 30 * X ^ 2 + 30 * X + 30) := by
  intro as s pre post heq
  rcases s with ⟨p, g, cs⟩
  let N := esize (as, p, g, cs)
  have hs : N = esize as + esize p + esize g + esize cs + 3 := by simp [N, esize_prod]; omega
  have hp : p.length ≤ N := by have := length_le_esize_bitStr p; omega
  have hg : g.length ≤ N := by have := length_le_esize_bitStr g; omega
  have hc : cs.length ≤ N := by have := length_le_esize_list cs; omega
  have hpre : pre.length ≤ N := by
    have := length_le_esize_list as
    have he := congrArg List.length heq
    simp only [List.length_append] at he
    omega
  have hw : ∀ c ∈ cs, c.length ≤ N := by
    intro c hc'
    have h₁ := esize_mem_le hc'
    have h₂ := length_le_esize_bitStr c
    omega
  have hshape := fold_normStep_shape pre p g cs
  have hsize := esize_coefficients_le _ N (fold_normStep_width_le pre p g cs N hp hw)
  have hpg := Nat.mul_le_mul hpre hg
  have hn : (pre.foldl normStep (p, g, cs)).2.2.length ≤ N + N ^ 2 := by nlinarith
  have hm := Nat.mul_le_mul_right (4 * N + 2) hn
  change esize (pre.foldl normStep (p, g, cs)) ≤ _
  rw [esize_prod, esize_prod, hshape.1, hshape.2.1]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat]
  change esize p + (esize g + esize (pre.foldl normStep (p, g, cs)).2.2 + 1) + 1 ≤
    30 * N ^ 3 + 30 * N ^ 2 + 30 * N + 30
  nlinarith [Nat.zero_le (N ^ 3)]

/-- One globally polynomial-time program for a supplied list of polynomial translates. -/
def normProductBitsProg : PolyTimeFun (BitStr × BitStr × List BitStr) (List BitStr) :=
  (snd.comp snd).comp ((foldl normStepProg (30 * X ^ 3 + 30 * X ^ 2 + 30 * X + 30)
    normStep_bounded).comp ((snd.comp snd).pair
      (fst.pair ((fst.comp snd).pair (cons (oneBitsProg.comp fst) (const []))))))

@[simp] theorem normProductBitsProg_apply (p g : BitStr) (as : List BitStr) :
    normProductBitsProg (p, g, as) = normProductBits p g as := rfl

/-- A fixed-width encoding of the canonical quotient root, also valid in degree one. -/
def rootBits (p : BitStr) : BitStr := shiftReduce p (oneBits p)

@[simp] theorem length_rootBits (p : BitStr) : (rootBits p).length = p.length :=
  length_shiftReduce _ _ (length_oneBits p)

omit [Algebra (ZMod 2) R] in
theorem evalBits_rootBits (z : R) (p : BitStr) (hp : p ≠ []) (hz : z ^ p.length = evalBits z p) :
    evalBits z (rootBits p) = z := by
  rw [rootBits, evalBits_shiftReduce z p _ (length_oneBits p) hz, evalBits_oneBits z p hp, mul_one]

def rootBitsProg : PolyTimeFun BitStr BitStr := shiftReduceProg.comp ((PolyTimeFun.id _).pair oneBitsProg)

@[simp] theorem rootBitsProg_apply (p : BitStr) : rootBitsProg p = rootBits p := rfl

/-- Binary output of the composed-sum construction for the supplied monic modulus and polynomial. -/
def composedSumBits (p g : BitStr) : BitStr :=
  descendBits (normProductBits p g (orbitBits (unary p.length) p (rootBits p)))

/-- The composed-sum constructor is polynomial-time on every pair of raw lists. -/
def composedSumBitsProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  let roots := orbitBitsProg.comp ((length.comp fst).pair (fst.pair (rootBitsProg.comp fst)))
  descendBitsProg.comp (normProductBitsProg.comp (fst.pair (snd.pair roots)))

@[simp] theorem composedSumBitsProg_apply (p g : BitStr) :
    composedSumBitsProg (p, g) = composedSumBits p g := rfl

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryPrimePowerTrace -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Exact degree of the odd-prime Shoup trace -/

noncomputable section

namespace MIPRE.LowDegree.BinaryPrimePowerTrace

open Polynomial IntermediateField

/-- The Frobenius trace used by Shoup's prime-power construction. -/
def traceElement {E : Type*} [CommRing E] (β : E) (m r : ℕ) : E :=
  ∑ i : Fin m, β ^ (2 ^ (r * (i : ℕ)))

/-- Reducing the trace exponents modulo `q` yields a nonzero polynomial of degree
less than `q`; hence the trace cannot belong to the `q`-th-power root field. -/
theorem traceElement_not_mem_range {L E : Type*} [Field L] [Field E] [Algebra L E]
    (β : E) (w : L) (m r q : ℕ) (hm : 0 < m) (hq : 1 < q)
    (hw : algebraMap L E w = β ^ q)
    (hinj : Function.Injective (fun i : Fin m => 2 ^ (r * (i : ℕ)) % q))
    (hdeg : q ≤ (minpoly L β).natDegree) :
    traceElement β m r ∉ (algebraMap L E).range := by
  classical
  rintro ⟨c, hc⟩
  let A : (Fin m) → L[X] := fun i =>
    C (w ^ (2 ^ (r * (i : ℕ)) / q)) * X ^ (2 ^ (r * (i : ℕ)) % q)
  let P : L[X] := (∑ i : Fin m, A i) - C c
  let i₀ : Fin m := ⟨0, hm⟩
  have hres₀ : 2 ^ (r * (i₀ : ℕ)) % q = 1 := by
    simp only [i₀, Nat.mul_zero, pow_zero, Nat.mod_eq_of_lt hq]
  have hcoeff : P.coeff 1 = 1 := by
    change ((∑ i : Fin m, A i) - C c).coeff 1 = 1
    rw [coeff_sub, finsetSum_coeff, coeff_C]
    simp only [one_ne_zero, ↓reduceIte, sub_zero]
    rw [Finset.sum_eq_single i₀]
    · simp [A, i₀, Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq]
    · intro j _ hj
      have hr : 2 ^ (r * (j : ℕ)) % q ≠ 1 := by
        intro he
        exact hj (hinj (he.trans hres₀.symm))
      change (C (w ^ (2 ^ (r * (j : ℕ)) / q)) * X ^ (2 ^ (r * (j : ℕ)) % q)).coeff 1 = 0
      simp only [coeff_C_mul_X_pow, Ne.symm hr, if_false]
    · simp
  have hP : P ≠ 0 := by intro he; simp [he] at hcoeff
  have hPdeg : P.degree < (q : WithBot ℕ) := by
    change ((∑ i : Fin m, A i) - C c).degree < _
    apply (degree_sub_le _ _).trans_lt
    apply max_lt
    · apply (degree_sum_le _ _).trans_lt
      apply (Finset.sup_lt_iff (WithBot.bot_lt_coe q)).2
      intro i _
      exact (degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.mod_lt _ (by omega)))
    · exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (show 0 < q by omega))
  have heval (i : Fin m) : aeval β (A i) = β ^ (2 ^ (r * (i : ℕ))) := by
    simp only [A, map_mul, aeval_C, map_pow, aeval_X, hw, ← pow_mul, ← pow_add]
    congr 1
    exact Nat.div_add_mod _ _
  have hz : aeval β P = 0 := by
    change aeval β ((∑ i : Fin m, A i) - C c) = 0
    rw [map_sub, map_sum]
    simp only [heval, aeval_C, hc, traceElement, sub_self]
  have hle := natDegree_le_of_dvd (minpoly.dvd L β hz) hP
  have hlt : P.natDegree < q := (natDegree_lt_iff_degree_lt (by omega)).mpr hPdeg
  omega

/-- The trace's Frobenius orbit closes after `r` when the original orbit closes after `m*r`. -/
theorem traceElement_closed {E : Type*} [CommRing E] [CharP E 2]
    (β : E) (m r : ℕ) (hβ : β ^ (2 ^ (r * m)) = β) :
    traceElement β m r ^ (2 ^ r) = traceElement β m r := by
  have hshift (i : ℕ) : (β ^ (2 ^ (r * i))) ^ (2 ^ r) = β ^ (2 ^ (r * (i + 1))) := by
    rw [← pow_mul, ← pow_add, Nat.mul_add, Nat.mul_one]
  rw [traceElement, sum_pow_char_pow]
  simp only [hshift]
  rw [Fin.sum_univ_eq_sum_range (fun i => β ^ (2 ^ (r * (i + 1)))),
    Fin.sum_univ_eq_sum_range (fun i => β ^ (2 ^ (r * i)))]
  have h := Finset.sum_range_succ' (fun i => β ^ (2 ^ (r * i))) m
  have h' := Finset.sum_range_succ (fun i => β ^ (2 ^ (r * i))) m
  have hh := h.symm.trans h'
  simp only [Nat.mul_zero, pow_zero, pow_one, hβ] at hh
  exact add_right_cancel hh

/-- The seed's multiplicative-order specification makes the reduced trace exponents distinct. -/
theorem exponent_residues_injective (m r q : ℕ) (horder : orderOf (2 : ZMod q) = m)
    (hcop : r.Coprime m) :
    Function.Injective (fun i : Fin m => 2 ^ (r * (i : ℕ)) % q) := by
  have hp : IsPrimitiveRoot (2 : ZMod q) m := IsPrimitiveRoot.iff_orderOf.mpr horder
  have hr := hp.pow_of_coprime r hcop
  intro i j hij
  apply Fin.ext
  apply hr.pow_inj i.isLt j.isLt
  rw [← pow_mul, ← pow_mul]
  have he := (ZMod.natCast_eq_natCast_iff' (2 ^ (r * (i : ℕ)))
    (2 ^ (r * (j : ℕ))) q).2 hij
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using he

/-- The closed Shoup trace has the full requested prime-power degree. The smaller
root field is used only in this proof, never as an executable representation. -/
theorem traceElement_natDegree {L E : Type*} [Field L] [Field E] [Finite L]
    [Algebra L E] [Algebra (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (β : E) (w : L) (m q e : ℕ) (hm : 0 < m) (hq : q.Prime)
    (hw : algebraMap L E w = β ^ q)
    (horder : orderOf (2 : ZMod q) = m) (hcop : q.Coprime m)
    (hcard : Nat.card L = 2 ^ (m * q ^ e))
    (hdeg : q ≤ (minpoly L β).natDegree)
    (hβ : β ^ (2 ^ (q ^ (e + 1) * m)) = β) :
    (minpoly (ZMod 2) (traceElement β m (q ^ (e + 1)))).natDegree = q ^ (e + 1) := by
  let : CharP E 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) E).injective 2
  let γ := traceElement β m (q ^ (e + 1))
  have hi : IsIntegral (ZMod 2) γ := IsIntegral.of_finite (ZMod 2) γ
  have hclosed : γ ^ (2 ^ (q ^ (e + 1))) = γ := traceElement_closed β m _ hβ
  have hdiv := (BinaryFiniteField.minpoly_natDegree_dvd_iff_frobenius γ hi _).2 hclosed
  obtain ⟨j, hj, hd⟩ := (Nat.dvd_prime_pow hq).1 hdiv
  by_cases heq : j = e + 1
  · simpa [heq] using hd
  have hje : j ≤ e := by omega
  have hd' : (minpoly (ZMod 2) γ).natDegree ∣ q ^ e := by
    rw [hd]
    exact pow_dvd_pow q hje
  have hfix : iterateFrobenius E 2 (q ^ e) γ = γ :=
    (BinaryFiniteField.minpoly_natDegree_dvd_iff_frobenius γ hi _).1 hd'
  have hlarge : iterateFrobenius E 2 (q ^ e * m) γ = γ := by
    rw [iterateFrobenius_mul_apply]
    exact Function.IsFixedPt.iterate hfix m
  have hmem : γ ∈ (algebraMap L E).range := by
    apply (BinaryFiniteField.mem_range_iff_pow_card γ).2
    rw [hcard, Nat.mul_comm m]
    exact hlarge
  exact False.elim ((traceElement_not_mem_range β w m (q ^ (e + 1)) q hm hq.one_lt hw
    (exponent_residues_injective m _ q horder (hcop.pow_left _)) hdeg) hmem)

/-- The intermediate-field premises follow from the two exact root degrees.
This form applies directly to the flat Kummer quotient. -/
theorem traceElement_natDegree_of_root_degrees {E : Type*} [Field E] [Finite E]
    [Algebra (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (β : E) (m q e : ℕ) (hm : 0 < m) (hq : q.Prime)
    (horder : orderOf (2 : ZMod q) = m) (hcop : q.Coprime m)
    (hprim : IntermediateField.adjoin (ZMod 2) ({β} : Set E) = ⊤)
    (hβ : (minpoly (ZMod 2) β).natDegree = m * q ^ (e + 1))
    (hβq : (minpoly (ZMod 2) (β ^ q)).natDegree = m * q ^ e) :
    (minpoly (ZMod 2) (traceElement β m (q ^ (e + 1)))).natDegree = q ^ (e + 1) := by
  let L := IntermediateField.adjoin (ZMod 2) ({β ^ q} : Set E)
  let w : L := ⟨β ^ q, IntermediateField.subset_adjoin (ZMod 2) _ (by simp)⟩
  have hi : IsIntegral (ZMod 2) β := IsIntegral.of_finite (ZMod 2) β
  have hdim : Module.finrank (ZMod 2) E = m * q ^ (e + 1) := by
    rw [← hβ, ← IntermediateField.adjoin.finrank hi, hprim, finrank_top']
  have hL : Module.finrank (ZMod 2) L = m * q ^ e := by
    rw [IntermediateField.adjoin.finrank (hi.pow q), hβq]
  have hprimL : IntermediateField.adjoin L ({β} : Set E) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top (ZMod 2) hprim
  have hrdeg : (minpoly L β).natDegree = Module.finrank L E := by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite L β), hprimL, finrank_top']
  have hmul : (m * q ^ e) * Module.finrank L E = (m * q ^ e) * q := by
    have h := Module.finrank_mul_finrank (ZMod 2) L E
    rw [hL, hdim] at h
    simpa only [pow_succ, Nat.mul_assoc] using h
  have hrank : Module.finrank L E = q :=
    Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hm (pow_pos hq.pos e)) hmul
  have hcard : Nat.card L = 2 ^ (m * q ^ e) := by
    let : Fintype L := Fintype.ofFinite L
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hL]
  have hclosed : β ^ (2 ^ (q ^ (e + 1) * m)) = β :=
    (BinaryFiniteField.minpoly_natDegree_dvd_iff_frobenius β hi _).1
      (by rw [hβ, Nat.mul_comm])
  exact traceElement_natDegree β w m q e hm hq rfl horder hcop hcard
    (by rw [hrdeg, hrank]) hclosed

/-- The trace in the explicitly specified flat odd-prime-power quotient has exactly
the requested prime-power degree over the binary field. -/
theorem flat_trace_natDegree (f : (ZMod 2)[X]) (hf : f.Monic) (hi : Irreducible f)
    (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hn : ∀ b : AdjoinRoot f, b ^ q ≠ AdjoinRoot.root f)
    (horder : orderOf (2 : ZMod q) = f.natDegree) (hcop : q.Coprime f.natDegree) :
    (minpoly (ZMod 2) (traceElement (AdjoinRoot.root (f.comp (X ^ (q ^ (e + 1)))))
      f.natDegree (q ^ (e + 1)))).natDegree = q ^ (e + 1) := by
  let F := f.comp (X ^ (q ^ (e + 1)))
  have hm : F.Monic := hf.comp (monic_X.pow _) (by simp [hq.ne_zero])
  let : Fact (Irreducible F) :=
    ⟨BinaryPolynomial.irreducible_comp_prime_pow_of_nonresidue f hf hi q (e + 1) hq hq2 hn⟩
  let : Fintype (AdjoinRoot F) := Fintype.ofEquiv (Fin F.natDegree → ZMod 2)
    (BinaryQuotient.coordinateEquiv F hm).symm.toEquiv
  let : Module.Finite (ZMod 2) (AdjoinRoot F) := hm.finite_adjoinRoot
  apply traceElement_natDegree_of_root_degrees (AdjoinRoot.root F) f.natDegree q e
    hi.natDegree_pos hq horder hcop (IntermediateField.adjoin_root_eq_top F)
  · rw [BinaryPolynomial.flat_prime_power_minpoly f hf hi q (e + 1) hq hq2 hn,
      natDegree_comp, natDegree_X_pow]
  · rw [BinaryPolynomial.flat_prime_power_root_pow_minpoly f hf hi q e hq hq2 hn,
      natDegree_comp, natDegree_X_pow]

end MIPRE.LowDegree.BinaryPrimePowerTrace

end

end

/- MIPRE.Foundations.LowDegree.BinaryOddPrimeProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The explicit odd-prime-power construction program -/

noncomputable section

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial BinaryQuotient

/-- The full binary modulus for Shoup's flat auxiliary extension. -/
def oddExtensionBits (q r : Unary) : BitStr :=
  substitutePowerBits (nonresidueLiftBitsProg q) r.tail

/-- The lower coefficients used by quotient arithmetic. -/
def oddExtensionLowerBits (q r : Unary) : BitStr := (oddExtensionBits q r).dropLast

/-- The trace generator in the explicitly represented flat extension. -/
def oddTraceBits (q r : Unary) : BitStr :=
  let p := oddExtensionLowerBits q r
  traceBits (unary (nonresidueLiftBitsProg q).tail.length) r p (BinaryQuotient.rootBits p)

/-- Print the descended orbit polynomial of the trace generator. -/
def oddPrimePowerBits (q r : Unary) : BitStr :=
  normalizeBits (orbitPolynomialBits r (oddExtensionLowerBits q r) (oddTraceBits q r))

/-- One total polynomial-time program takes unary prime and requested prime-power degree. -/
def oddPrimePowerBitsProg : PolyTimeFun (Unary × Unary) BitStr :=
  let aux := nonresidueLiftBitsProg.comp fst
  let r := snd
  let p := dropLastBitsProg.comp (substitutePowerBitsProg.comp
    (aux.pair (PolyTimeFun.tail.comp r)))
  let m := length.comp (PolyTimeFun.tail.comp aux)
  let gamma := traceBitsProg.comp (m.pair (r.pair (p.pair (BinaryQuotient.rootBitsProg.comp p))))
  normalizeBitsProg.comp (orbitPolynomialBitsProg.comp (r.pair (p.pair gamma)))

@[simp] theorem oddPrimePowerBitsProg_apply (q r : Unary) :
    oddPrimePowerBitsProg (q, r) = oddPrimePowerBits q r := by
  simp only [oddPrimePowerBitsProg, comp_apply, pair_apply, fst_apply, snd_apply,
    dropLastBitsProg_apply, substitutePowerBitsProg_apply, tail_apply, length_apply,
    traceBitsProg_apply, BinaryQuotient.rootBitsProg_apply, orbitPolynomialBitsProg_apply, normalizeBitsProg_apply]
  rfl

/-- The flat printed modulus has the exact Kummer composition semantics. -/
theorem polyOfBits_oddExtensionBits (q r : ℕ) (hr : 0 < r) :
    polyOfBits (oddExtensionBits (unary q) (unary r)) =
      (polyOfBits (nonresidueLiftBitsProg (unary q))).comp (X ^ r) := by
  rw [oddExtensionBits, polyOfBits_substitutePowerBits, List.length_tail, length_unary,
    Nat.sub_add_cancel hr]

/-- Every requested odd-prime-power flat modulus is a canonical irreducible polynomial. -/
theorem oddExtensionBits_correct (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    let a := oddExtensionBits (unary q) (unary (q ^ e))
    a.getLastD false = true ∧ (polyOfBits a).Monic ∧ Irreducible (polyOfBits a) ∧
      (polyOfBits a).natDegree =
        (polyOfBits (cyclotomicSeedBits (unary q))).natDegree * q ^ e := by
  have haux := nonresidueLiftBitsProg_correct q hq hq2
  dsimp only at haux ⊢
  have he := polyOfBits_oddExtensionBits q (q ^ e) (pow_pos hq.pos e)
  have hm : (polyOfBits (oddExtensionBits (unary q) (unary (q ^ e)))).Monic := by
    rw [he]
    exact haux.2.1.comp (monic_X.pow _) (by simp [hq.ne_zero])
  refine ⟨?_, hm, ?_, ?_⟩
  · rcases normalizeBits_getLast ((nonresidueLiftBitsProg (unary q)).flatMap
      (fun b => b :: List.replicate (unary (q ^ e)).tail.length false)) with hn | hn
    · have hz : oddExtensionBits (unary q) (unary (q ^ e)) = [] := hn
      exact (hm.ne_zero (by rw [hz]; simp [polyOfBits])).elim
    · exact hn
  · rw [he]
    exact irreducible_comp_prime_pow_of_nonresidue _ haux.2.1 haux.2.2.1 q e hq hq2 haux.2.2.2.2
  · rw [he, natDegree_comp, natDegree_X_pow, haux.2.2.2.1]

/-- Every lower extension representation has the correct modulus width and equation. -/
theorem oddExtensionLowerBits_spec (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    let a := oddExtensionBits (unary q) (unary (q ^ e))
    let p := oddExtensionLowerBits (unary q) (unary (q ^ e))
    p.length = (polyOfBits a).natDegree ∧ polyOfBits a = polyOfBits (p ++ [true]) ∧ p ≠ [] := by
  let a := oddExtensionBits (unary q) (unary (q ^ e))
  have hc := oddExtensionBits_correct q e hq hq2
  have hl := natDegree_add_one_of_getLast a hc.1
  have hp := hc.2.2.1.natDegree_pos
  change a.dropLast.length = (polyOfBits a).natDegree ∧
    polyOfBits a = polyOfBits (a.dropLast ++ [true]) ∧ a.dropLast ≠ []
  have hlen : a.dropLast.length = (polyOfBits a).natDegree := by
    rw [List.length_dropLast]
    omega
  refine ⟨hlen, ?_, ?_⟩
  · rw [dropLast_append_true a hc.1]
  · intro he
    exact (Nat.ne_of_gt hp) (hlen.symm.trans (congrArg List.length he))

/-- The trace vector has exactly the flat extension width. -/
theorem oddTraceBits_width (q r : Unary) :
    (oddTraceBits q r).length = (oddExtensionLowerBits q r).length :=
  traceBits_width _ _ _ _ (BinaryQuotient.length_rootBits _)

/-- Interpreting the printed trace vector gives Shoup's precise Frobenius-stride sum. -/
theorem evalBits_oddTraceBits_of_root {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hz : z ^ (oddExtensionLowerBits (unary q) (unary (q ^ e))).length =
      evalBits z (oddExtensionLowerBits (unary q) (unary (q ^ e)))) :
    evalBits z (oddTraceBits (unary q) (unary (q ^ e))) =
      ∑ i ∈ Finset.range (polyOfBits (cyclotomicSeedBits (unary q))).natDegree,
        z ^ (2 ^ (q ^ e * i)) := by
  let p := oddExtensionLowerBits (unary q) (unary (q ^ e))
  have hp := oddExtensionLowerBits_spec q e hq hq2
  have ha := nonresidueLiftBitsProg_correct q hq hq2
  have hl := natDegree_add_one_of_getLast _ ha.1
  have hd : (nonresidueLiftBitsProg (unary q)).tail.length =
      (polyOfBits (cyclotomicSeedBits (unary q))).natDegree := by
    rw [List.length_tail, ← hl, ha.2.2.2.1]
    omega
  change evalBits z (traceBits (unary (nonresidueLiftBitsProg (unary q)).tail.length)
    (unary (q ^ e)) p (BinaryQuotient.rootBits p)) = _
  rw [evalBits_traceBits z _ _ p _ hz (BinaryQuotient.length_rootBits p),
    BinaryQuotient.evalBits_rootBits z p hp.2.2 hz, length_unary, length_unary, hd]

end MIPRE.LowDegree.BinaryPolynomial

end

end

/- MIPRE.Foundations.LowDegree.BinaryOddPrimeConstructor -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Certified polynomial-time irreducibles of every odd-prime-power degree -/

noncomputable section

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Polynomial BinaryQuotient

/-- The output width is bounded by the requested degree even on malformed inputs. -/
theorem oddPrimePowerBits_width_le (q r : Unary) :
    (oddPrimePowerBits q r).length ≤ r.length + 1 := by
  apply (length_normalizeBits_le _).trans
  simp only [orbitPolynomialBits, descendBits, List.length_map, length_orbitProductBits, le_refl]

/-- The trace generator in the explicit extension has exactly the requested odd-prime-power degree. -/
theorem oddTraceBits_natDegree (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    let f := polyOfBits (nonresidueLiftBitsProg (unary q))
    let F := f.comp (X ^ (q ^ (e + 1)))
    (minpoly (ZMod 2) (evalBits (AdjoinRoot.root F)
      (oddTraceBits (unary q) (unary (q ^ (e + 1)))))).natDegree = q ^ (e + 1) := by
  let f := polyOfBits (nonresidueLiftBitsProg (unary q))
  let F := f.comp (X ^ (q ^ (e + 1)))
  have ha := nonresidueLiftBitsProg_correct q hq hq2
  have hf : f.Monic := ha.2.1
  have hi : Irreducible f := ha.2.2.1
  let : Fact (Irreducible F) :=
    ⟨irreducible_comp_prime_pow_of_nonresidue f hf hi q (e + 1) hq hq2 ha.2.2.2.2⟩
  let : CharP (AdjoinRoot F) 2 := charP_of_injective_ringHom (AdjoinRoot.of F).injective 2
  let p := oddExtensionLowerBits (unary q) (unary (q ^ (e + 1)))
  have hp := oddExtensionLowerBits_spec q (e + 1) hq hq2
  have he := polyOfBits_oddExtensionBits q (q ^ (e + 1)) (pow_pos hq.pos _)
  have hpoly : F = polyOfBits (p ++ [true]) := he.symm.trans hp.2.1
  have htrace := evalBits_oddTraceBits_of_root (AdjoinRoot.root F) q (e + 1) hq hq2
    (root_eq F p hpoly)
  have hdegree := BinaryPrimePowerTrace.flat_trace_natDegree f hf hi q e hq hq2
    ha.2.2.2.2 (nonresidueLiftBits_order q hq hq2) (nonresidueLiftBits_degree_coprime q hq hq2)
  have htrace' : evalBits (AdjoinRoot.root F)
      (oddTraceBits (unary q) (unary (q ^ (e + 1)))) =
      BinaryPrimePowerTrace.traceElement (AdjoinRoot.root F) f.natDegree (q ^ (e + 1)) := by
    rw [htrace, BinaryPrimePowerTrace.traceElement,
      Fin.sum_univ_eq_sum_range (fun i => AdjoinRoot.root F ^ (2 ^ (q ^ (e + 1) * i)))]
    rw [ha.2.2.2.1]
  change (minpoly (ZMod 2) (evalBits (AdjoinRoot.root F)
    (oddTraceBits (unary q) (unary (q ^ (e + 1)))))).natDegree = _
  rw [htrace']
  exact hdegree

/-- The requested odd-prime-power constructor is correct, including canonical coefficient output. -/
theorem oddPrimePowerBits_correct (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    let a := oddPrimePowerBits (unary q) (unary (q ^ (e + 1)))
    a.getLastD false = true ∧ (polyOfBits a).Monic ∧ Irreducible (polyOfBits a) ∧
      (polyOfBits a).natDegree = q ^ (e + 1) := by
  let f := polyOfBits (nonresidueLiftBitsProg (unary q))
  let F := f.comp (X ^ (q ^ (e + 1)))
  let p := oddExtensionLowerBits (unary q) (unary (q ^ (e + 1)))
  let gamma := oddTraceBits (unary q) (unary (q ^ (e + 1)))
  have ha := nonresidueLiftBitsProg_correct q hq hq2
  have hf : F.Monic := ha.2.1.comp (monic_X.pow _) (by simp [hq.ne_zero])
  let : Fact (Irreducible F) :=
    ⟨irreducible_comp_prime_pow_of_nonresidue f ha.2.1 ha.2.2.1 q (e + 1) hq hq2 ha.2.2.2.2⟩
  let : Module.Finite (ZMod 2) (AdjoinRoot F) := hf.finite_adjoinRoot
  have hs := oddExtensionLowerBits_spec q (e + 1) hq hq2
  have he := polyOfBits_oddExtensionBits q (q ^ (e + 1)) (pow_pos hq.pos _)
  have hpoly : F = polyOfBits (p ++ [true]) := he.symm.trans hs.2.1
  have hp : p.length = F.natDegree := hs.1.trans (congrArg Polynomial.natDegree he)
  have hwidth : gamma.length = p.length := oddTraceBits_width _ _
  have hdegree : (minpoly (ZMod 2) (evalBits (AdjoinRoot.root F) gamma)).natDegree = q ^ (e + 1) :=
    oddTraceBits_natDegree q e hq hq2
  have hclosed : evalBits (AdjoinRoot.root F) gamma ^ (2 ^ (q ^ (e + 1))) =
      evalBits (AdjoinRoot.root F) gamma :=
    (BinaryFiniteField.minpoly_natDegree_dvd_iff_frobenius _
      (IsIntegral.of_finite (ZMod 2) _) _).mp (by rw [hdegree])
  have hm := orbitPolynomialBits_monic_natDegree F hf (unary (q ^ (e + 1))) p gamma hp hpoly
    hs.2.2 hwidth (by simpa only [length_unary] using hclosed)
  have hi := orbitPolynomialBits_irreducible F hf (unary (q ^ (e + 1))) p gamma hp hpoly
    hs.2.2 hwidth (by simpa only [length_unary] using hclosed)
    (by simpa only [length_unary] using pow_pos hq.pos (e + 1))
    (by simpa only [length_unary] using hdegree)
  let b := orbitPolynomialBits (unary (q ^ (e + 1))) p gamma
  change (normalizeBits b).getLastD false = true ∧ (polyOfBits (normalizeBits b)).Monic ∧
    Irreducible (polyOfBits (normalizeBits b)) ∧
    (polyOfBits (normalizeBits b)).natDegree = q ^ (e + 1)
  rw [polyOfBits_normalizeBits]
  refine ⟨?_, hm.1, hi, by simpa only [length_unary] using hm.2⟩
  rcases normalizeBits_getLast b with hn | hn
  · exact (hm.1.ne_zero ((normalizeBits_eq_nil_iff b).mp hn)).elim
  · exact hn

/-- The printed coefficient list has exactly degree plus one entries. -/
theorem oddPrimePowerBits_length (q e : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    (oddPrimePowerBits (unary q) (unary (q ^ (e + 1)))).length = q ^ (e + 1) + 1 := by
  have h := oddPrimePowerBits_correct q e hq hq2
  rw [← natDegree_add_one_of_getLast _ h.1, h.2.2.2]

end MIPRE.LowDegree.BinaryPolynomial

end

end

/- MIPRE.Foundations.LowDegree.BinaryComposedSum -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Correctness of the effective coprime-degree composed-sum construction -/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost BinaryPolynomial Polynomial BinaryFiniteField

variable (f : Polynomial (ZMod 2)) (hf : f.Monic) [Fact (Irreducible f)]

include hf in
/-- The canonical root's Frobenius orbit closes at the degree of its modulus. -/
theorem root_frobenius_period : AdjoinRoot.root f ^ (2 ^ f.natDegree) = AdjoinRoot.root f := by
  have hi := AdjoinRoot.isIntegral_root hf.ne_zero
  have hm : minpoly (ZMod 2) (AdjoinRoot.root f) = f := by
    simpa only [hf.leadingCoeff, inv_one, map_one, mul_one] using AdjoinRoot.minpoly_root hf.ne_zero
  apply (minpoly_natDegree_dvd_iff_frobenius _ hi _).mp
  rw [hm]

include hf in
/-- The executable composed-sum output has the specified product interpretation. -/
theorem map_composedSumBits (p g : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hg : (polyOfBits g).Monic) :
    (polyOfBits (composedSumBits p g)).map (algebraMap (ZMod 2) (AdjoinRoot f)) =
      composedSumPolynomial (polyOfBits g) (AdjoinRoot.root f) f.natDegree := by
  let : CharP (AdjoinRoot f) 2 := charP_of_injective_ringHom (AdjoinRoot.of f).injective 2
  have hp0 : p ≠ [] := by
    intro h
    have hpos := (Fact.out : Irreducible f).natDegree_pos
    simp [h] at hp
    omega
  let bs := orbitBits (unary p.length) p (rootBits p)
  let cs := normProductBits p g bs
  have hb : ∀ a ∈ bs, a.length = p.length := orbitBits_width _ p _ (length_rootBits p)
  have hc : ∀ c ∈ cs, c.length = p.length := by
    apply fold_normStep_width bs p g [oneBits p] hb
    intro c h
    obtain rfl := List.mem_singleton.mp h
    exact length_oneBits p
  have hroot := root_eq f p hpoly
  have he := map_evalBits_orbitBits (AdjoinRoot.root f) (unary p.length) p (rootBits p)
    hroot (length_rootBits p)
  rw [evalBits_rootBits _ p hp0 hroot, length_unary, hp] at he
  have hprod : coeffPolynomial (AdjoinRoot.root f) cs =
      composedSumPolynomial (polyOfBits g) (AdjoinRoot.root f) f.natDegree := by
    dsimp only [cs]
    rw [coeffPolynomial_normProductBits _ p g bs hp0 hroot hb]
    have h := congrArg (fun l : List (AdjoinRoot f) =>
      (l.map (translatedPolynomial (polyOfBits g))).prod) he
    simpa only [List.map_map, List.map_ofFn, Function.comp_def, bs, hp, composedSumPolynomial] using h
  change (polyOfBits (descendBits cs)).map _ = _
  rw [map_polyOfBits_descendBits _ cs ?_, hprod]
  intro c hmem
  apply evalBits_eq_head_of_zero_or_one f hf p c hp ((hc c hmem).trans hp) hp0
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hmem
  have hcoeff : (coeffPolynomial (AdjoinRoot.root f) cs).coeff i = evalBits (AdjoinRoot.root f) c := by
    simp only [coeff_coeffPolynomial, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some, he]
  rw [← hcoeff, hprod]
  exact composedSumPolynomial_coeff_zero_or_one _ hg _ _ (root_frobenius_period f hf) i

include hf in
/-- The descended composed sum is monic, of the product degree. -/
theorem composedSumBits_monic_natDegree (p g : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hg : (polyOfBits g).Monic) :
    (polyOfBits (composedSumBits p g)).Monic ∧
      (polyOfBits (composedSumBits p g)).natDegree = f.natDegree * (polyOfBits g).natDegree := by
  have h := map_composedSumBits f hf p g hp hpoly hg
  constructor
  · have hm := composedSumPolynomial_monic (polyOfBits g) hg (AdjoinRoot.root f) f.natDegree
    rw [← h] at hm
    exact Polynomial.monic_map_iff.mp hm
  · rw [← natDegree_map_eq_of_injective (algebraMap (ZMod 2) (AdjoinRoot f)).injective, h,
      natDegree_composedSumPolynomial _ hg]

include hf in
/-- The uniform composed-sum program combines irreducible polynomials of coprime degrees. -/
theorem composedSumBits_correct (p g : BitStr) (hp : p.length = f.natDegree)
    (hpoly : f = polyOfBits (p ++ [true])) (hg : (polyOfBits g).Monic)
    (hgi : Irreducible (polyOfBits g)) (hcop : f.natDegree.Coprime (polyOfBits g).natDegree) :
    (polyOfBits (composedSumBits p g)).Monic ∧ Irreducible (polyOfBits (composedSumBits p g)) ∧
      (polyOfBits (composedSumBits p g)).natDegree = f.natDegree * (polyOfBits g).natDegree := by
  let L := AlgebraicClosure (ZMod 2)
  let : CharP L 2 := charP_of_injective_ringHom (algebraMap (ZMod 2) L).injective 2
  have hfi : Irreducible f := Fact.out
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero L f hfi.degree_pos.ne'
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero L (polyOfBits g) hgi.degree_pos.ne'
  let φ : AdjoinRoot f →ₐ[ZMod 2] L := AdjoinRoot.liftAlgHom f (Algebra.ofId _ _) x hx
  have hφ : φ (AdjoinRoot.root f) = x := AdjoinRoot.liftAlgHom_root ..
  have hbase : φ.toRingHom.comp (algebraMap (ZMod 2) (AdjoinRoot f)) = algebraMap (ZMod 2) L := by
    ext z
    exact φ.commutes z
  have hmap := congrArg (Polynomial.map φ.toRingHom) (map_composedSumBits f hf p g hp hpoly hg)
  rw [Polynomial.map_map, hbase, map_composedSumPolynomial, hφ] at hmap
  have hz : aeval (x + y) (polyOfBits (composedSumBits p g)) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hmap]
    exact eval_composedSumPolynomial _ x y _ hfi.natDegree_pos hy
  have hmd := composedSumBits_monic_natDegree f hf p g hp hpoly hg
  have hix : IsIntegral (ZMod 2) x := ⟨f, hf, hx⟩
  have hiy : IsIntegral (ZMod 2) y := ⟨_, hg, hy⟩
  have hmx : minpoly (ZMod 2) x = f := (minpoly.eq_of_irreducible_of_monic hfi hx hf).symm
  have hmy : minpoly (ZMod 2) y = polyOfBits g := (minpoly.eq_of_irreducible_of_monic hgi hy hg).symm
  have hdeg : (minpoly (ZMod 2) (x + y)).natDegree = f.natDegree * (polyOfBits g).natDegree := by
    rw [minpoly_natDegree_add_of_coprime x y hix hiy (by simpa only [hmx, hmy] using hcop), hmx, hmy]
  have heq : polyOfBits (composedSumBits p g) = minpoly (ZMod 2) (x + y) :=
    eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (hix.add hiy)) hmd.1
      (minpoly.dvd _ _ hz) (by rw [hmd.2, hdeg])
  refine ⟨hmd.1, ?_, hmd.2⟩
  rw [heq]
  exact minpoly.irreducible (hix.add hiy)

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryPrimePowerDispatch -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Uniform dispatch and prime-power polynomial decomposition -/

noncomputable section

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial DegreeArithmetic

/-- Degree one has the fixed irreducible polynomial `X`. -/
theorem polyOfBits_X : polyOfBits [false, true] = (X : (ZMod 2)[X]) := by
  simp only [polyOfBits_cons, show polyOfBits [] = 0 from rfl, ofBool,
    Bool.false_eq_true, ↓reduceIte, C_0, C_1, mul_zero, add_zero, mul_one, zero_add]

/-- Dispatch degree one, powers of two, and odd-prime powers by raw unary inputs. -/
def primePowerBits (q r : Unary) : BitStr :=
  if r.length = 1 then [false, true]
  else if q.length = 2 then BinaryArtinSchreier.powerTwoBits r
  else oddPrimePowerBits q r

/-- The dispatch is one fixed total polynomial-time program. -/
def primePowerBitsProg : PolyTimeFun (Unary × Unary) BitStr :=
  congr (ite (eqUnaryProg.comp (snd.pair (const (unary 1)))) (const [false, true])
    (ite (eqUnaryProg.comp (fst.pair (const (unary 2))))
      (BinaryArtinSchreier.powerTwoBitsProg.comp snd) oddPrimePowerBitsProg))
    (fun s => primePowerBits s.1 s.2) (by
      rintro ⟨q, r⟩
      change (if decide (r.length = (unary 1).length) then [false, true]
        else if decide (q.length = (unary 2).length) then BinaryArtinSchreier.powerTwoBitsProg r
        else oddPrimePowerBitsProg (q, r)) = _
      simp only [length_unary, decide_eq_true_eq,
        BinaryArtinSchreier.powerTwoBitsProg_apply, oddPrimePowerBitsProg_apply, primePowerBits])

@[simp] theorem primePowerBitsProg_apply (q r : Unary) :
    primePowerBitsProg (q, r) = primePowerBits q r := rfl

/-- Every prime-power contribution is printed as a canonical monic irreducible polynomial. -/
theorem primePowerBits_correct (q e : ℕ) (he : e = 0 ∨ q.Prime) :
    let a := primePowerBits (unary q) (unary (q ^ e))
    a.getLastD false = true ∧ (polyOfBits a).Monic ∧ Irreducible (polyOfBits a) ∧
      (polyOfBits a).natDegree = q ^ e := by
  cases e with
  | zero =>
    simp only [primePowerBits, length_unary, pow_zero, ↓reduceIte, polyOfBits_X,
      List.getLastD_cons]
    exact ⟨rfl, monic_X, irreducible_X, natDegree_X⟩
  | succ e =>
    have hq : q.Prime := he.resolve_left (by omega)
    have hr : q ^ (e + 1) ≠ 1 := ne_of_gt (one_lt_pow₀ hq.one_lt (by omega))
    by_cases hq2 : q = 2
    · subst q
      simp only [primePowerBits, length_unary, hr, ↓reduceIte]
      exact ⟨BinaryArtinSchreier.powerTwoBits_getLast _,
        BinaryArtinSchreier.powerTwoBits_correct (e + 1)⟩
    · simpa only [primePowerBits, length_unary, hr, hq2, ↓reduceIte] using
        oddPrimePowerBits_correct q e hq hq2

/-- Dispatch correctness includes neutral entries outside the prime factorization support. -/
theorem primePowerBits_factorization_correct (n q : ℕ) :
    let a := primePowerBits (unary q) (unary (q ^ n.factorization q))
    a.getLastD false = true ∧ (polyOfBits a).Monic ∧ Irreducible (polyOfBits a) ∧
      (polyOfBits a).natDegree = q ^ n.factorization q := by
  apply primePowerBits_correct
  by_cases hq : q.Prime
  · exact Or.inr hq
  · exact Or.inl (Nat.factorization_eq_zero_of_not_prime n hq)

/-- The supplied degree is decomposed into a fixed ordered list of irreducible polynomials. -/
def degreePolynomials (u : Unary) : List BitStr :=
  (primePowerPairs u).map (fun s => primePowerBits s.1 s.2)

/-- One polynomial-time program prints the entire prime-power polynomial list. -/
def degreePolynomialsProg : PolyTimeFun Unary (List BitStr) :=
  (map primePowerBitsProg).comp primePowerPairsProg

@[simp] theorem degreePolynomialsProg_apply (u : Unary) :
    degreePolynomialsProg u = degreePolynomials u := rfl

/-- Every printed component polynomial is monic and irreducible. -/
theorem degreePolynomials_correct (n : ℕ) :
    ∀ a ∈ degreePolynomials (unary n), (polyOfBits a).Monic ∧ Irreducible (polyOfBits a) := by
  intro a ha
  simp only [degreePolynomials, primePowerPairs_eq, List.map_ofFn] at ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact (primePowerBits_factorization_correct n i).2.1 |> fun hm =>
    ⟨hm, (primePowerBits_factorization_correct n i).2.2.1⟩

/-- The polynomial degrees are exactly the mathematical prime-power contribution list. -/
theorem degreePolynomials_degrees (n : ℕ) :
    (degreePolynomials (unary n)).map (fun a => (polyOfBits a).natDegree) =
      BinaryDegreeFactors.degreeFactors n := by
  simp only [degreePolynomials, primePowerPairs_eq, List.map_ofFn, BinaryDegreeFactors.degreeFactors]
  congr 1
  funext i
  exact (primePowerBits_factorization_correct n i).2.2.2

end MIPRE.LowDegree.BinaryPolynomial

end

end

/- MIPRE.Foundations.LowDegree.BinaryIrreducibleAssembly -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # A globally bounded assembly of coprime prime-power irreducibles -/

noncomputable section

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial BinaryQuotient DegreeArithmetic

/-- Lower coefficients of the normalized composed-sum polynomial. -/
def composedLowerBits (p g : BitStr) : BitStr :=
  (normalizeBits (composedSumBits p g)).dropLast

/-- The composed-sum lower coefficients preserve irreducibility and multiply degrees. -/
theorem composedLowerBits_correct (p g : BitStr)
    (hp : Irreducible (polyOfBits (p ++ [true])))
    (hg : (polyOfBits g).Monic) (hgi : Irreducible (polyOfBits g))
    (hcop : p.length.Coprime (polyOfBits g).natDegree) :
    Irreducible (polyOfBits (composedLowerBits p g ++ [true])) ∧
      (composedLowerBits p g).length = p.length * (polyOfBits g).natDegree := by
  let f := polyOfBits (p ++ [true])
  let : Fact (Irreducible f) := ⟨hp⟩
  have hf := monic_polyOfBits_append_true p
  have h := composedSumBits_correct f hf p g (natDegree_polyOfBits_append_true p).symm rfl
    hg hgi (by simpa only [f, natDegree_polyOfBits_append_true] using hcop)
  have hn := length_normalizeBits (composedSumBits p g) h.1.ne_zero
  have hc : (normalizeBits (composedSumBits p g)).getLastD false = true := by
    rcases normalizeBits_getLast (composedSumBits p g) with hz | hz
    · exact (h.1.ne_zero ((normalizeBits_eq_nil_iff _).mp hz)).elim
    · exact hz
  constructor
  · rw [composedLowerBits, dropLast_append_true _ hc, polyOfBits_normalizeBits]
    exact h.2.1
  · rw [composedLowerBits, List.length_dropLast, hn, h.2.2]
    simp only [f, natDegree_polyOfBits_append_true, Nat.add_sub_cancel]

/-- The unary target-degree cap and the current monic lower coefficients. -/
abbrev AssemblyState := Unary × BitStr

/-- Every step clips its new modulus to the original unary target-degree cap. -/
def assemblyStep (s : AssemblyState) (g : BitStr) : AssemblyState :=
  (s.1, (composedLowerBits s.2 g).take s.1.length)

/-- The cap is inert whenever the intended next degree is within the target. -/
theorem assemblyStep_correct (u : Unary) (p g : BitStr)
    (hp : Irreducible (polyOfBits (p ++ [true])))
    (hg : (polyOfBits g).Monic) (hgi : Irreducible (polyOfBits g))
    (hcop : p.length.Coprime (polyOfBits g).natDegree)
    (hcap : p.length * (polyOfBits g).natDegree ≤ u.length) :
    Irreducible (polyOfBits ((assemblyStep (u, p) g).2 ++ [true])) ∧
      (assemblyStep (u, p) g).2.length = p.length * (polyOfBits g).natDegree := by
  have h := composedLowerBits_correct p g hp hg hgi hcop
  have ht : (composedLowerBits p g).take u.length = composedLowerBits p g :=
    List.take_of_length_le (h.2.trans_le hcap)
  simpa only [assemblyStep, ht] using h

/-- No raw fold state can exceed its initial width or the supplied cap. -/
theorem fold_assemblyStep_shape (l : List BitStr) (s : AssemblyState) :
    (l.foldl assemblyStep s).1 = s.1 ∧
    (l.foldl assemblyStep s).2.length ≤ max s.2.length s.1.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, le_max_left _ _⟩
  | cons g l ih =>
    have h := ih (assemblyStep s g)
    refine ⟨h.1, h.2.trans ?_⟩
    change max ((composedLowerBits s.2 g).take s.1.length).length s.1.length ≤ _
    exact max_le ((List.length_take_le _ _).trans (le_max_right _ _)) (le_max_right _ _)

theorem degree_prod_pos (l : List BitStr)
    (h : ∀ g ∈ l, Irreducible (polyOfBits g)) :
    0 < (l.map (fun g => (polyOfBits g).natDegree)).prod := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (h g (by simp)).natDegree_pos (ih (fun a ha => h a (by simp [ha])))

/-- The bounded fold multiplies any pairwise coprime list of certified degrees. -/
theorem fold_assemblyStep_correct (l : List BitStr) (u : Unary) (p : BitStr)
    (hp : Irreducible (polyOfBits (p ++ [true])))
    (hl : ∀ g ∈ l, (polyOfBits g).Monic ∧ Irreducible (polyOfBits g))
    (hpair : l.Pairwise (fun g h => (polyOfBits g).natDegree.Coprime (polyOfBits h).natDegree))
    (hcop : ∀ g ∈ l, p.length.Coprime (polyOfBits g).natDegree)
    (hcap : p.length * (l.map (fun g => (polyOfBits g).natDegree)).prod ≤ u.length) :
    Irreducible (polyOfBits ((l.foldl assemblyStep (u, p)).2 ++ [true])) ∧
      (l.foldl assemblyStep (u, p)).2.length =
        p.length * (l.map (fun g => (polyOfBits g).natDegree)).prod := by
  induction l generalizing p with
  | nil => simpa using hp
  | cons g l ih =>
    have hg := hl g (by simp)
    have htail : ∀ a ∈ l, (polyOfBits a).Monic ∧ Irreducible (polyOfBits a) :=
      fun a ha => hl a (by simp [ha])
    obtain ⟨hhead, hpairs⟩ := List.pairwise_cons.mp hpair
    have hpos := degree_prod_pos l (fun a ha => (htail a ha).2)
    have hbound : p.length * (polyOfBits g).natDegree ≤ u.length := by
      simp only [List.map_cons, List.prod_cons, ← Nat.mul_assoc] at hcap
      have hmul := Nat.le_mul_of_pos_right (p.length * (polyOfBits g).natDegree) hpos
      exact hmul.trans hcap
    have hs := assemblyStep_correct u p g hp hg.1 hg.2 (hcop g (by simp)) hbound
    let p' := (assemblyStep (u, p) g).2
    have hcop' : ∀ a ∈ l, p'.length.Coprime (polyOfBits a).natDegree := by
      intro a ha
      change (assemblyStep (u, p) g).2.length.Coprime _
      rw [hs.2]
      exact (hcop a (by simp [ha])).mul_left (hhead a ha)
    have hcap' : p'.length * (l.map (fun a => (polyOfBits a).natDegree)).prod ≤ u.length := by
      change (assemblyStep (u, p) g).2.length * _ ≤ _
      rw [hs.2]
      simpa only [List.map_cons, List.prod_cons, Nat.mul_assoc] using hcap
    have hout := ih p' hs.1 htail hpairs hcop' hcap'
    change Irreducible (polyOfBits ((l.foldl assemblyStep (u, p')).2 ++ [true])) ∧ _
    refine ⟨hout.1, ?_⟩
    change (l.foldl assemblyStep (u, p')).2.length = _
    rw [hout.2]
    change (assemblyStep (u, p) g).2.length * _ = _
    rw [hs.2]
    simp only [List.map_cons, List.prod_cons, Nat.mul_assoc]

def assemblyStepProg : PolyTimeFun (AssemblyState × BitStr) AssemblyState :=
  let cap := fst.comp fst
  let p := snd.comp fst
  cap.pair (take.comp ((dropLastBitsProg.comp (normalizeBitsProg.comp
    (composedSumBitsProg.comp (p.pair snd)))).pair cap))

theorem assemblyStepProg_apply (s : AssemblyState) (g : BitStr) :
    assemblyStepProg (s, g) = assemblyStep s g := by
  simp only [assemblyStepProg, comp_apply, pair_apply, fst_apply, snd_apply, take_apply,
    dropLastBitsProg_apply, normalizeBitsProg_apply, composedSumBitsProg_apply]
  rfl

theorem assemblyStep_bounded : FoldBounded assemblyStepProg (5 * X + 5) := by
  intro l s pre post _
  have hstep : assemblyStepProg.step = assemblyStep := by
    funext a g
    exact assemblyStepProg_apply a g
  change esize (pre.foldl assemblyStepProg.step s) ≤ _
  rw [hstep]
  obtain ⟨hu, hp⟩ := fold_assemblyStep_shape pre s
  have he := esize_bitStr_le (pre.foldl assemblyStep s).2
  have hp0 := length_le_esize_bitStr s.2
  have hu0 := length_le_esize_list s.1
  have hs : esize s = esize s.1 + esize s.2 + 1 := rfl
  rw [esize_prod, hu]
  simp only [esize_prod, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

/-- One uniform program assembles the supplied polynomial list with a global width cap. -/
def assembleBitsProg : PolyTimeFun (List BitStr × Unary × BitStr) BitStr :=
  snd.comp (foldl assemblyStepProg (5 * X + 5) assemblyStep_bounded)

/-- The bounded assembly program executes the specified fold. -/
theorem assembleBitsProg_apply (l : List BitStr) (u : Unary) (p : BitStr) :
    assembleBitsProg (l, u, p) = (l.foldl assemblyStep (u, p)).2 := by
  have hstep : assemblyStepProg.step = assemblyStep := by
    funext a g
    exact assemblyStepProg_apply a g
  change (l.foldl assemblyStepProg.step (u, p)).2 = _
  rw [hstep]

end MIPRE.LowDegree.BinaryPolynomial

end

end

/- MIPRE.Foundations.LowDegree.BinaryIrreducibleConstructor -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # A specified polynomial-time irreducible polynomial of every positive binary degree -/

noncomputable section

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial DegreeArithmetic

/-- The complete constructor, with a fixed constant output at degree zero. -/
def irreducibleBits (u : Unary) : BitStr :=
  if u.isEmpty then [true]
  else ((degreePolynomials u).foldl assemblyStep (u, [false])).2 ++ [true]

/-- One globally polynomial-time program constructs every positive binary degree. -/
def irreducibleBitsProg : PolyTimeFun Unary BitStr :=
  congr (ite isEmptyProg (const [true])
    (append.comp ((assembleBitsProg.comp
      (degreePolynomialsProg.pair ((PolyTimeFun.id _).pair (const [false])))).pair (const [true]))))
    irreducibleBits (by
      intro u
      change (if u.isEmpty then [true]
        else assembleBitsProg (degreePolynomialsProg u, u, [false]) ++ [true]) = _
      rw [degreePolynomialsProg_apply, assembleBitsProg_apply]
      rfl)

@[simp] theorem irreducibleBitsProg_apply (u : Unary) : irreducibleBitsProg u = irreducibleBits u := rfl

/-- Degree zero is handled directly without invoking the construction loops. -/
@[simp] theorem irreducibleBits_zero : irreducibleBits (unary 0) = [true] := rfl

/-- Every output is in nonzero canonical coefficient form. -/
theorem irreducibleBits_getLast (u : Unary) : (irreducibleBits u).getLastD false = true := by
  unfold irreducibleBits
  split <;> simp

/-- The complete deterministic constructor is monic, irreducible, and has exactly
its requested degree for every positive unary input. -/
theorem irreducibleBits_correct (n : ℕ) (hn : 1 ≤ n) :
    (polyOfBits (irreducibleBits (unary n))).Monic ∧
      Irreducible (polyOfBits (irreducibleBits (unary n))) ∧
      (polyOfBits (irreducibleBits (unary n))).natDegree = n := by
  have hpos : 0 < n := hn
  let l := degreePolynomials (unary n)
  have hl : ∀ a ∈ l, (polyOfBits a).Monic ∧ Irreducible (polyOfBits a) := degreePolynomials_correct n
  have hprod : (l.map (fun a => (polyOfBits a).natDegree)).prod = n := by
    rw [degreePolynomials_degrees]
    exact BinaryDegreeFactors.degreeFactors_prod n hpos
  have hpair : l.Pairwise (fun a b => (polyOfBits a).natDegree.Coprime (polyOfBits b).natDegree) := by
    have hp := BinaryDegreeFactors.degreeFactors_pairwise n
    rw [← degreePolynomials_degrees n] at hp
    simpa only [List.pairwise_map] using hp
  have hfold := fold_assemblyStep_correct l (unary n) [false]
    (by simpa only [List.cons_append, List.nil_append, polyOfBits_X] using irreducible_X (R := ZMod 2))
    hl hpair (by intro a _; simp) (by simp only [List.length_singleton, one_mul, hprod, length_unary, le_refl])
  have hempty : (unary n).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    have hz := List.isEmpty_iff_length_eq_zero.mp he
    rw [length_unary] at hz
    omega
  simp only [irreducibleBits, hempty, Bool.false_eq_true, if_false]
  refine ⟨monic_polyOfBits_append_true _, hfold.1, ?_⟩
  rw [natDegree_polyOfBits_append_true, hfold.2, List.length_singleton, one_mul, hprod]

/-- The program prints the leading coefficient as well as all lower coefficients. -/
theorem irreducibleBits_length (n : ℕ) (hn : 1 ≤ n) :
    (irreducibleBits (unary n)).length = n + 1 := by
  rw [← natDegree_add_one_of_getLast _ (irreducibleBits_getLast _), (irreducibleBits_correct n hn).2.2]

/-- A concrete polynomial bounds the actual ambient run time as a function of degree,
including degree zero and output printing. -/
theorem irreducibleBitsProg_time_le :
    ∃ R : Polynomial ℕ, ∀ n : ℕ, ∃ t : ℕ,
      t ≤ R.eval n ∧ irreducibleBitsProg.code.Runs (encode (unary n))
        (encode (irreducibleBits (unary n))) t := by
  refine ⟨irreducibleBitsProg.timeBound.comp (2 * X + 1), ?_⟩
  intro n
  obtain ⟨t, ht, hr⟩ := irreducibleBitsProg.computes (unary n)
  refine ⟨t, ?_, hr⟩
  simpa only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one, esize_unary] using ht

end MIPRE.LowDegree.BinaryPolynomial

end

end

/- MIPRE.Foundations.LowDegree.Shoup -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Deterministic irreducible polynomials over the binary field

This file exposes the proved fixed-characteristic construction of Shoup 1990,
Theorem 3.2. The specified program factors squarefree binary polynomials, constructs
odd-prime auxiliary nonresidues and trace generators, builds the characteristic-two
Artin–Schreier tower, and combines coprime prime-power degrees by composed sums.

The input is the unary requested degree. Every arithmetic operation and bounded loop
is compiled into the ambient cost model, including coefficient printing and a fixed
constant output at degree zero. `BinaryPolynomial.irreducibleBitsProg_time_le` gives
the resulting polynomial runtime bound in the degree. The public names below retain
the interfaces used by the quotient-field and self-dual-normal-basis consumers.
-/

noncomputable section

namespace MIPRE.LowDegree

open Cost

/-- The specified deterministic polynomial-time irreducible-polynomial constructor. -/
def shoupIrreducible : PolyTimeFun Unary (List Bool) :=
  BinaryPolynomial.irreducibleBitsProg

/-- Shoup's deterministic irreducible-polynomial construction over `𝔽₂`
(Shoup 1990, Theorem 3.2; ledger node `1.1.6.1.1`), proved by the explicit program. -/
theorem exists_shoup_irreducible :
    ∃ F : PolyTimeFun Unary (List Bool), ∀ k : ℕ, 1 ≤ k →
      (polyOfBits (F (unary k))).Monic ∧
        Irreducible (polyOfBits (F (unary k))) ∧
        (polyOfBits (F (unary k))).natDegree = k :=
  ⟨shoupIrreducible, fun k hk => BinaryPolynomial.irreducibleBits_correct k hk⟩





/-- The constructed polynomial is monic at every positive degree. -/
theorem shoupIrreducible_monic (k : ℕ) (hk : 1 ≤ k) :
    (polyOfBits (shoupIrreducible (unary k))).Monic :=
  (BinaryPolynomial.irreducibleBits_correct k hk).1

/-- The constructed polynomial is irreducible at every positive degree. -/
theorem shoupIrreducible_irreducible (k : ℕ) (hk : 1 ≤ k) :
    Irreducible (polyOfBits (shoupIrreducible (unary k))) :=
  (BinaryPolynomial.irreducibleBits_correct k hk).2.1

/-- The constructed polynomial has exactly the requested positive degree. -/
theorem shoupIrreducible_natDegree (k : ℕ) (hk : 1 ≤ k) :
    (polyOfBits (shoupIrreducible (unary k))).natDegree = k :=
  (BinaryPolynomial.irreducibleBits_correct k hk).2.2

end MIPRE.LowDegree

end

end

/- MIPRE.Foundations.LowDegree.ShoupCoefficients -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Coefficient interface to Shoup's construction

The field consumers use the lower coefficients of the monic polynomial.
Keeping this adapter separate lets generic arithmetic and the future constructor
use the same coefficient algorithms without importing the Shoup interface.
-/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost

/-- Shoup's output normalized to the `k` lower coefficients; the leading monic
coefficient is implicit. This construction retains Shoup's unary input bound. -/
noncomputable def shoupLowerCoeffs : PolyTimeFun Unary BitStr :=
  takeBitsProg.comp ((PolyTimeFun.id _).pair shoupIrreducible)

theorem shoupLowerCoeffs_length (k : ℕ) (hk : 1 ≤ k) :
    (shoupLowerCoeffs (unary k)).length = k := by
  have h := natDegree_lt_length (shoupIrreducible (unary k)) (shoupIrreducible_monic k hk)
  rw [shoupIrreducible_natDegree k hk] at h
  simp [shoupLowerCoeffs, min_eq_left (by omega : k ≤ (shoupIrreducible (unary k)).length)]

theorem shoupLowerCoeffs_poly (k : ℕ) (hk : 1 ≤ k) :
    polyOfBits (shoupLowerCoeffs (unary k) ++ [true]) = polyOfBits (shoupIrreducible (unary k)) := by
  have h := normalize_monic (shoupIrreducible (unary k)) (shoupIrreducible_monic k hk)
  rw [shoupIrreducible_natDegree k hk] at h
  simpa [shoupLowerCoeffs] using h

end MIPRE.LowDegree.BinaryPolynomial

end


