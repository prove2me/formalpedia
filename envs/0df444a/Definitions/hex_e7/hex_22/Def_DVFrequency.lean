-- Prove2me | Definitions.hex_e7.hex_22.Def_DVFrequency
-- name    : DVFrequency
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:56:36.90007+00:00
-- url     : https://prove2.me/theorems/e722bc3f-b62f-5a17-bfbd-ba0db419bfc1
-- title:
--   Moments and frequencies of random alternating forms
-- statement:
--   A radial operator expands into words weighted by their phases and supports. The estimates for the null space of a restriction, together with a finite net of weights, bound the frequency of exceptional forms.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include CapacityGap.CatalogueCharacteristic, CapacityGap.RandomMoment, CapacityGap.NonadditiveMeanCore, CapacityGap.TrialBounds.

import Definitions.hex_52.hex_02.Def_DVTree
import Definitions.hex_c2.hex_7a.Def_ECBase03
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

section

/- CapacityGap.CatalogueCharacteristic -/
namespace Nonadditivity.DeterministicCatalogue

theorem odd_characteristic {p : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p : ℝ)) :
    (2 : ZMod p) ≠ 0 := by
  have hp := Real.log_le_sub_one_of_pos (show (0:ℝ) < p by exact_mod_cast (Fact.out : p.Prime).pos)
  have large : 2 < p := by exact_mod_cast (show (2:ℝ) < p by linarith)
  exact fun eq => (Nat.not_dvd_of_pos_of_lt (by decide) large)
    ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by simpa using! eq))

end Nonadditivity.DeterministicCatalogue

end

section

/- CapacityGap.RandomMoment -/
noncomputable section
namespace Nonadditivity.RandomMoment
open RandomForm
open scoped BigOperators
variable {p m : ℕ}

private abbrev V (p m : ℕ) := Fin m → ZMod p
private abbrev Form (p m : ℕ) := UpperPairs (Fin m) → ZMod p

private theorem alternating_add_right (J : Form p m) (x y z : V p m) :
    alternating J x (y + z) = alternating J x y + alternating J x z := by
  unfold alternating
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  ring

private theorem alternating_add_left (J : Form p m) (x y z : V p m) :
    alternating J (x + y) z = alternating J x z + alternating J y z := by
  unfold alternating
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Pi.add_apply]
  ring

private theorem alternating_sum (J : Form p m) (x : V p m) {I : Type*} (s : Finset I) (f : I → V p m) :
    alternating J x (∑ i ∈ s, f i) = ∑ i ∈ s, alternating J x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [alternating]
  | insert i s hi ih => simp [hi, alternating_add_right, ih]

variable [NeZero p]

/-- Twisted left regular shift on the Hilbert space indexed by the displacement group. -/
def shift (J : Form p m) (v : V p m) : Matrix (V p m) (V p m) ℂ :=
  Matrix.of fun a b => if a = v + b then ZMod.stdAddChar (alternating J v b) else 0

private theorem shift_zero (J : Form p m) : shift J 0 = 1 := by
  ext a b
  simp [shift, alternating, Matrix.one_apply]

/-- The projective multiplication law in the ordinary matrix algebra. -/
theorem shift_mul (J : Form p m) (v w : V p m) :
    shift J v * shift J w = ZMod.stdAddChar (alternating J v w) • shift J (v + w) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (w + b)]
  · change (if a = v + (w + b) then _ else _) * (if w+b = w+b then _ else _) = _
    simp only [ite_true, Matrix.smul_apply, smul_eq_mul, shift, Matrix.of_apply]
    rw [add_assoc]
    split_ifs with h
    · rw [alternating_add_left, alternating_add_right, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    · simp
  · intro j _ hj
    simp [shift, hj]
  · simp

/-- The normalized regular trace is supported at the identity shift. -/
theorem trace_shift (J : Form p m) (v : V p m) :
    (shift J v).trace = if v = 0 then (Fintype.card (V p m) : ℂ) else 0 := by
  by_cases hv : v = 0
  · simp [hv, shift_zero]
  · have hn (i : V p m) : ¬ i = v + i := by
      intro h
      exact hv (add_right_cancel (b := i) (show v + i = 0 + i by simpa using! h.symm))
    simp [Matrix.trace, Matrix.diag, shift, hn, hv]

/-- The Hermitian Weyl polynomial written in the finite regular representation. -/
def radialOperator (J : Form p m) (z : ℝ) : Matrix (V p m) (V p m) ℂ :=
  ∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) • shift J v

private def wordPhase {n : ℕ} (J : Form p m) (W : Fin n → V p m) : ZMod p :=
  ∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0

omit [NeZero p] in
private theorem wordPhase_cons {n : ℕ} (J : Form p m) (v : V p m) (W : Fin n → V p m) :
    wordPhase J (Fin.cons v W) = alternating J v (∑ t, W t) + wordPhase J W := by
  unfold wordPhase
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (fun t : Fin (n+1) => if (0 : Fin (n+1)) < t then _ else _)]
  simp only [lt_self_iff_false, if_false, Fin.succ_pos, if_true, Fin.cons_zero,
    Fin.cons_succ, zero_add, alternating_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ]
  simp

private def wt {I : Type*} [Fintype I] {K : Type*} [Zero K] [DecidableEq K] (x : I → K) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

section Representation
variable {d : Type*} [Fintype d] [DecidableEq d]

private def wordTerm {n : ℕ} (J : Form p m) (U : V p m → Matrix d d ℂ) (z : ℂ) (W : Fin n → V p m) : Matrix d d ℂ :=
  ((∏ t, z ^ wt (W t)) * ZMod.stdAddChar (wordPhase J W)) • U (∑ t, W t)

omit [DecidableEq d] in
private theorem wordTerm_cons {n : ℕ} (J : Form p m) (U : V p m → Matrix d d ℂ)
    (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w)) (z : ℂ) (v : V p m) (W : Fin n → V p m) :
    wordTerm J U z (Fin.cons v W) = (z ^ wt v • U v) * wordTerm J U z W := by
  simp only [wordTerm, wordPhase_cons, Fin.sum_univ_succ (Fin.cons v W), Fin.cons_zero,
    Fin.cons_succ,
    AddChar.map_add_eq_mul, Matrix.smul_mul, Matrix.mul_smul, hU, smul_smul]
  congr 1
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private theorem power_expansion (J : Form p m) (U : V p m → Matrix d d ℂ)
    (hzero : U 0 = 1) (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w))
    (z : ℝ) (n : ℕ) :
    (∑ v, (z : ℂ) ^ wt v • U v) ^ n = ∑ W : Fin n → V p m, wordTerm J U z W := by
  induction n with
  | zero =>
    simp [wordTerm, wordPhase, hzero]
  | succ n ih =>
    rw [pow_succ', ih]
    calc
      _ = ∑ v : V p m, ∑ W : Fin n → V p m, wordTerm J U z (Fin.cons v W) := by
        simp only [Matrix.sum_mul, Matrix.mul_sum, wordTerm_cons J U hU, wt]
        exact Finset.sum_comm
      _ = _ := by
        rw [← Fintype.sum_prod_type']
        exact (Fin.consEquiv (fun _ : Fin (n+1) => V p m)).sum_comp (wordTerm J U (z : ℂ))

private theorem trace_formula (J : Form p m) (U : V p m → Matrix d d ℂ) [Nonempty d]
    (hzero : U 0 = 1) (hU : ∀ v w, U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w))
    (htr : ∀ v, (U v).trace = if v = 0 then (Fintype.card d : ℂ) else 0) (z : ℝ) (n : ℕ) :
    ((∑ v, (z : ℂ) ^ wt v • U v) ^ n).trace / (Fintype.card d : ℂ) =
      ∑ W : Fin n → V p m, if ∑ t, W t = 0 then
        (∏ t, (z : ℂ) ^ wt (W t)) * ZMod.stdAddChar (wordPhase J W) else 0 := by
  rw [power_expansion J U hzero hU, Matrix.trace_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro W _
  by_cases h : ∑ t, W t = 0 <;>
    simp [wordTerm, Matrix.trace_smul, htr, h, smul_eq_mul]

end Representation

/-- Closed words contribute their ordered phases to the normalized trace;
open words contribute zero. -/
theorem normalized_trace_expansion (J : Form p m) (z : ℝ) (n : ℕ) :
    (radialOperator J z ^ n).trace / (Fintype.card (V p m) : ℂ) =
      ∑ W : Fin n → V p m, if ∑ t, W t = 0 then
        (∏ t, (z : ℂ) ^ (Finset.univ.filter (fun i => W t i ≠ 0)).card) *
          ZMod.stdAddChar (∑ s, ∑ t, if s < t then alternating J (W s) (W t) else 0) else 0 :=
  trace_formula J _ (shift_zero J) (shift_mul J) (trace_shift J) z n

private def wordWeight {n : ℕ} (z : ℝ) (W : Fin n → V p m) : ℝ := ∏ t, z ^ wt (W t)

private theorem mean_trace {n : ℕ} (z : ℝ) :
    ((∑ J : Form p m, (radialOperator J z ^ n).trace / (Fintype.card (V p m) : ℂ)) /
      (Fintype.card (Form p m) : ℂ)).re =
      ∑ W : Fin n → V p m, if (∑ s, W s = 0) ∧ (∀ e, rowPairing W e = 0)
        then wordWeight z W else 0 := by
  classical
  simp_rw [normalized_trace_expansion]
  rw [Finset.sum_comm, Finset.sum_div, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro W _
  by_cases h : ∑ s, W s = 0
  · simp only [h, if_true, true_and]
    rw [← Finset.mul_sum, mul_div_assoc, average_alternating_word_phase]
    split_ifs <;> simp [wordWeight, wt, ← Complex.ofReal_pow, ← Complex.ofReal_prod]
  · simp [h]

omit [NeZero p] in
private theorem weight_transpose {n : ℕ} (z : ℝ) (W : Fin n → V p m) :
    wordWeight z W = ∏ i, z ^ wt (fun s => W s i) := by
  classical
  have he {I : Type} [Fintype I] (v : I → ZMod p) :
      z ^ wt v = ∏ i, if v i = 0 then 1 else z := by
    rw [wt, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    simp
  simp_rw [wordWeight, he]
  exact Finset.prod_comm

private def pairing {n : ℕ} (x y : Fin n → ZMod p) : ZMod p :=
  ∑ s, ∑ t, if s < t then x s * y t - x t * y s else 0

omit [NeZero p] in
private theorem row_conditions {n : ℕ} (W : Fin n → V p m) :
    (∀ e, rowPairing W e = 0) ↔ ∀ i j, pairing (fun s => W s i) (fun s => W s j) = 0 := by
  constructor
  · intro h i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact h ⟨(i,j), hij⟩
    · simp [pairing, mul_comm]
    · have hji := h ⟨(j,i), hij⟩
      change pairing (fun s => W s j) (fun s => W s i) = 0 at hji
      have hneg : pairing (fun s => W s i) (fun s => W s j) =
          -pairing (fun s => W s j) (fun s => W s i) := by
        simp only [pairing, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        split_ifs <;> ring
      rw [hneg, hji, neg_zero]
  · intro h e
    exact h e.val.1 e.val.2

/-- The expected normalized trace of the even power in the twisted regular
representation, for a uniform alternating form over `𝔽_p`. -/
theorem mean_regular_trace_bound {p : ℕ} [Fact p.Prime] (m b : ℕ) (z : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ((∑ J : UpperPairs (Fin m) → ZMod p,
      (radialOperator J z ^ (2*b)).trace / (Fintype.card (Fin m → ZMod p) : ℂ)) /
      (Fintype.card (UpperPairs (Fin m) → ZMod p) : ℂ)).re ≤
      (p : ℝ) ^ ((2*b)*(2*b)) * (1 + ((p : ℝ) - 1) * z^2) ^ (b*m) := by
  rw [mean_trace]
  rw [← (Equiv.piComm (fun (_ : Fin m) (_ : Fin (2*b)) => ZMod p)).sum_comp]
  have same (X : Fin m → Fin (2*b) → ZMod p) :
      (if (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ∧
        (∀ e, rowPairing (fun s i => X i s) e = 0) then wordWeight z (fun s i => X i s) else 0) =
      (if (∀ i, ∑ s, X i s = 0) ∧ (∀ i j, pairing (X i) (X j) = 0) then
        ∏ i, z ^ wt (X i) else 0) := by
    have closed : (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ↔ ∀ i, ∑ s, X i s = 0 := by
      simp [funext_iff, Finset.sum_apply]
    simp only [closed, row_conditions, weight_transpose]
  change (∑ X : Fin m → Fin (2*b) → ZMod p,
    if (∑ s, (fun i => X i s) = (0 : Fin m → ZMod p)) ∧ (∀ e, rowPairing (fun s i => X i s) e = 0)
    then wordWeight z (fun s i => X i s) else 0) ≤ _
  simp_rw [same]
  simpa only [ZMod.card, wt, pairing] using! RandomForm.surviving_array_weight (K := ZMod p) m b z hz0 hz1

private theorem shift_star (J : Form p m) (v : V p m) :
    (shift J v).conjTranspose = shift J (-v) := by
  ext a b
  change star (if b = v + a then _ else _) = _
  simp only [shift, Matrix.of_apply]
  by_cases h : b = v + a
  · subst b
    have hneg : alternating J (-v) (v + a) = -alternating J v a := by
      unfold alternating
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      simp only [Pi.neg_apply, Pi.add_apply]
      ring
    simp only [ite_true, neg_add_cancel_left, hneg]
    rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  · have h' : ¬ a = -v + b := by
      intro ha
      apply h
      rw [ha, add_neg_cancel_left]
    simp [h, h']

/-- The radial operator is Hermitian at every real value of its parameter. -/
theorem radialOperator_hermitian (J : Form p m) (z : ℝ) : (radialOperator J z).IsHermitian := by
  unfold Matrix.IsHermitian radialOperator
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, star_pow, Complex.star_def,
    Complex.conj_ofReal, shift_star]
  have hwt (v : V p m) : wt (-v) = wt v := by simp [wt]
  change (∑ v : V p m, (z : ℂ)^wt v • shift J (-v)) = ∑ v, (z : ℂ)^wt v • shift J v
  have he := Equiv.sum_comp (Equiv.neg (V p m)) (fun v => (z : ℂ)^wt v • shift J v)
  simpa only [Equiv.neg_apply, hwt] using! he

open scoped Matrix.Norms.L2Operator

/-- Finite-cardinality Markov estimate for the fraction of forms with a large
operator norm. The dimension cost `p^m` refers to the regular representation. -/
theorem fraction_large_regular_norm {p : ℕ} [Fact p.Prime] (m b : ℕ) (z T : ℝ)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (hT : 0 < T) :
    (((Finset.univ.filter (fun J : Form p m => T ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (Form p m)) ≤
      (p : ℝ)^m * ((p : ℝ)^((2*b)*(2*b)) * (1 + ((p : ℝ)-1)*z^2)^(b*m)) / T^(2*b) := by
  classical
  let q := 2*b
  let D := (Fintype.card (V p m) : ℝ)
  let F := (Fintype.card (Form p m) : ℝ)
  let bad := Finset.univ.filter (fun J : Form p m => T ≤ ‖radialOperator J z‖)
  have hF : 0 < F := by dsimp [F]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hd : D = (p : ℝ)^m := by simp [D, V, ZMod.card]
  have hMarkov : (bad.card : ℝ) * T^q ≤ ∑ J : Form p m, ((radialOperator J z)^q).trace.re := by
    calc
      _ = ∑ J ∈ bad, T^q := by simp
      _ ≤ ∑ J ∈ bad, ‖radialOperator J z‖^q := Finset.sum_le_sum
        (fun J hj => pow_le_pow_left₀ hT.le (Finset.mem_filter.mp hj).2 q)
      _ ≤ ∑ J : Form p m, ‖radialOperator J z‖^q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := Finset.sum_le_sum (fun J _ =>
        HaarMomentTail.norm_pow_le_trace_even _ (radialOperator_hermitian J z) b)
  have hMean := mean_regular_trace_bound (p := p) m b z hz0 hz1
  simp only [Complex.div_natCast_re, Complex.re_sum, ← Finset.sum_div] at hMean
  change (∑ J : Form p m, ((radialOperator J z)^q).trace.re) / D / F ≤ _ at hMean
  change (bad.card : ℝ) / F ≤ _
  apply (le_div_iff₀ (pow_pos hT q)).mpr
  rw [div_mul_eq_mul_div, div_le_iff₀ hF]
  have hbound := (div_le_iff₀ hD).mp ((div_le_iff₀ hF).mp hMean)
  rw [hd] at hbound
  linarith [hMarkov]

/-- A single alternating form controls the operator norms at every parameter in
an arbitrary finite grid, except for the stated fraction of forms. -/
theorem fraction_large_regular_norm_grid {p : ℕ} [Fact p.Prime] (d b : ℕ)
    (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ 1) (R : ℝ) (hR : 0 < R) :
    (((Finset.univ.filter (fun J : Form p (2*d) => ∃ z ∈ Z,
      R * (1 + ((p : ℝ)-1)*z^2)^d ≤ ‖radialOperator J z‖)).card : ℝ) /
      Fintype.card (Form p (2*d))) ≤
      Z.card * ((p : ℝ)^(2*d + (2*b)*(2*b)) / R^(2*b)) := by
  classical
  let base (z : ℝ) := 1 + ((p : ℝ)-1)*z^2
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : Nat.Prime p).one_le
  have hpos (z : ℝ) : 0 < base z := by
    dsimp [base]
    linarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg z)]
  let bad (z : ℝ) := Finset.univ.filter (fun J : Form p (2*d) => R * (base z)^d ≤ ‖radialOperator J z‖)
  let F := (Fintype.card (Form p (2*d)) : ℝ)
  have hF : 0 < F := by dsimp [F]; positivity
  let B := (p : ℝ)^(2*d + (2*b)*(2*b)) / R^(2*b)
  have oneBound (z : ℝ) (hz : z ∈ Z) : ((bad z).card : ℝ) / F ≤ B := by
    have h := fraction_large_regular_norm (p := p) (2*d) b z (R*(base z)^d)
      (hZ z hz).1 (hZ z hz).2 (mul_pos hR (pow_pos (hpos z) d))
    apply h.trans_eq
    change (p : ℝ)^(2*d) * ((p : ℝ)^((2*b)*(2*b)) * base z ^ (b * (2*d))) /
      (R * base z ^ d) ^ (2*b) = _
    rw [mul_pow, ← pow_mul, show b*(2*d)=d*(2*b) by ring, div_mul_eq_div_div]
    dsimp [B]
    rw [pow_add]
    field_simp [ne_of_gt (hpos z), ne_of_gt hR]
  have hunion : Finset.univ.filter (fun J : Form p (2*d) => ∃ z ∈ Z,
      R * (1 + ((p : ℝ)-1)*z^2)^d ≤ ‖radialOperator J z‖) = Z.biUnion bad := by
    ext J
    simp [bad, base]
  rw [hunion]
  change ((Z.biUnion bad).card : ℝ) / F ≤ (Z.card : ℝ) * B
  apply (div_le_iff₀ hF).mpr
  calc
    _ ≤ ∑ z ∈ Z, ((bad z).card : ℝ) := by exact_mod_cast (Finset.card_biUnion_le (s:=Z) (t:=bad))
    _ ≤ ∑ _z ∈ Z, B*F := Finset.sum_le_sum (fun z hz => (div_le_iff₀ hF).mp (oneBound z hz))
    _ = _ := by simp [mul_assoc]

section Physical
variable {p m : ℕ} [Fact p.Prime]
open scoped Matrix Kronecker Matrix.Norms.L2Operator
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

/-- The physical doubled Weyl polynomial has the same normalized moments as
the twisted regular polynomial, at every order. The hypotheses are the usual
finite-dimensional Weyl multiplication, adjoint, and trace identities. -/
theorem doubled_trace_eq_regular (J : Form p m) (W : V p m → Matrix d d ℂ)
    (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
    (hmul : ∀ v w, W v * W w = ZMod.stdAddChar (alternating J v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v) = (W v)ᴴ)
    (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
    (z : ℝ) (n : ℕ) :
    ((∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
      ((W v) ⊗ₖ (W v)ᴴ)) ^ n).trace / (Fintype.card (d × d) : ℂ) =
      (radialOperator J z ^ n).trace / (Fintype.card (V p m) : ℂ) := by
  let U (v : V p m) := (W v) ⊗ₖ (W (-v))
  have hU0 : U 0 = 1 := by simp [U, hzero]
  have hU (v w : V p m) : U v * U w = ZMod.stdAddChar (alternating J v w) • U (v+w) := by
    have hJ : alternating J (-v) (-w) = alternating J v w := by simp [alternating]
    simp only [U, ← Matrix.mul_kronecker_mul, hmul, hJ, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul, neg_add_rev, add_comm (-w) (-v)]
    rw [← AddChar.map_add_eq_mul, show alternating J v w / 2 + alternating J v w / 2 = alternating J v w by
      field_simp [h2]; ring]
  have htr (v : V p m) : (U v).trace = if v = 0 then (Fintype.card (d × d) : ℂ) else 0 := by
    by_cases h : v=0 <;> simp [U, Matrix.trace_kronecker, htrace, h]
  simp_rw [← hadj]
  rw [normalized_trace_expansion]
  exact trace_formula J U hU0 hU htr z n

private theorem trace_even_le_dim_norm {a : Type*} [Fintype a] [DecidableEq a] [Nonempty a]
    (A : Matrix a a ℂ) (h : A.IsHermitian) (b : ℕ) :
    (A^(2*b)).trace.re ≤ (Fintype.card a : ℝ) * ‖A‖^(2*b) := by
  letI : CStarAlgebra (Matrix a a ℂ) := { }
  let f : a → ℂ := fun i => (h.eigenvalues i : ℂ)
  have hn : ‖A‖ = ‖f‖ := by
    conv_lhs => rw [h.spectral_theorem]
    rw [StarAlgEquiv.norm_map, Matrix.l2_opNorm_diagonal]
    rfl
  rw [HaarMomentTail.trace_pow_re_eq_sum A h]
  calc
    _ ≤ ∑ _i : a, ‖A‖ ^ (2*b) := Finset.sum_le_sum (fun i _ => by
      have he : h.eigenvalues i ^ (2*b) = ‖f i‖^(2*b) := by simp [f, pow_mul, sq_abs]
      rw [he, hn]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm f i) _)
    _ = _ := by simp

private theorem norm_le_of_normalized_even_moments {a c : Type*}
    [Fintype a] [DecidableEq a] [Nonempty a] [Fintype c] [DecidableEq c] [Nonempty c]
    (A : Matrix a a ℂ) (B : Matrix c c ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hmom : ∀ b : ℕ, (A^(2*b)).trace / (Fintype.card a : ℂ) = (B^(2*b)).trace / (Fintype.card c : ℂ)) :
    ‖A‖ ≤ ‖B‖ := by
  have ha : (0 : ℝ) < Fintype.card a := by positivity
  have hc : (0 : ℝ) < Fintype.card c := by positivity
  have bound (b : ℕ) : ‖A‖^(2*b) ≤ (Fintype.card a : ℝ) * ‖B‖^(2*b) := by
    have he := congrArg Complex.re (hmom b)
    simp only [Complex.div_natCast_re] at he
    have hu : (A^(2*b)).trace.re / Fintype.card a ≤ ‖B‖^(2*b) := by
      rw [he]
      exact (div_le_iff₀ hc).mpr (by simpa only [mul_comm] using! trace_even_le_dim_norm B hB b)
    exact (HaarMomentTail.norm_pow_le_trace_even A hA b).trans
      (by simpa only [mul_comm] using! (div_le_iff₀ ha).mp hu)
  by_contra! hlt
  obtain ⟨x, hBx, hxA⟩ := exists_between hlt
  have hx : 0 < x := (norm_nonneg B).trans_lt hBx
  have hdiv : 1 < ‖A‖ / x := (one_lt_div hx).mpr hxA
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Fintype.card a : ℝ)
    (show 1 < (‖A‖ / x)^2 by nlinarith [sq_nonneg (‖A‖ / x - 1)])
  rw [← pow_mul, div_pow, lt_div_iff₀ (pow_pos hx _)] at hk
  exact (not_lt_of_ge ((bound k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hBx.le _) ha.le))) hk

/-- For the physical doubled Weyl operators the comparison with the regular
representation is equality of operator norms. No intertwiner is postulated. -/
theorem doubled_norm_eq_regular (J : Form p m) (W : V p m → Matrix d d ℂ)
    (h2 : (2 : ZMod p) ≠ 0) (hzero : W 0 = 1)
    (hmul : ∀ v w, W v * W w = ZMod.stdAddChar (alternating J v w / 2) • W (v+w))
    (hadj : ∀ v, W (-v) = (W v)ᴴ)
    (htrace : ∀ v, (W v).trace = if v = 0 then (Fintype.card d : ℂ) else 0)
    (z : ℝ) :
    ‖∑ v, ((z : ℂ) ^ (Finset.univ.filter (fun i => v i ≠ 0)).card) •
      ((W v) ⊗ₖ (W v)ᴴ)‖ = ‖radialOperator J z‖ := by
  let w (v : V p m) : ℝ := z ^ wt v
  have hw (v : V p m) : w (-v) = w v := by simp [w, wt]
  have hA := Moment.doubled_isHermitian w W hw hadj
  simp only [w, wt, Complex.ofReal_pow] at hA
  have hB := radialOperator_hermitian J z
  have ht := doubled_trace_eq_regular J W h2 hzero hmul hadj htrace z
  exact le_antisymm (norm_le_of_normalized_even_moments _ _ hA hB (fun b => ht (2*b)))
    (norm_le_of_normalized_even_moments _ _ hB hA (fun b => (ht (2*b)).symm))

end Physical

end Nonadditivity.RandomMoment

end
end

section

/- CapacityGap.NonadditiveMeanCore -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanCore
open Finset MaskDerivative
open scoped Classical MatrixOrder ComplexOrder

/-- Number of coordinates added to a mask. -/
def added {m : ℕ} (C : (Fin m → Bool) → Finset (Fin m)) (b : Fin m → Bool) : ℝ :=
  ((C b).card - (Collision.trueSites b).card : ℕ)

/-- Expected completion cost is exactly additive over copies, with no
pointwise upper bound on the costs. -/
theorem block_mean {m : ℕ} (C : (Fin m → Bool) → Finset (Fin m))
    (inc : ∀ b, Collision.trueSites b ⊆ C b) (n : ℕ) (l : ℝ) :
    mean (added (LocalChart.complete (n := n) C)) l = n * mean (added C) l := by
  have point (b : Fin (n*m) → Bool) :
      added (LocalChart.complete C) b = ∑ j, added C (LocalChart.sectionMask b j) := by
    have card : (Collision.trueSites b).card =
        ∑ j, (Collision.trueSites (LocalChart.sectionMask b j)).card :=
      LocalChart.count_blocks (fun i => b i = true)
    unfold added
    rw [Nat.cast_sub (card_le_card (LocalChart.contains inc b)), LocalChart.complete_card, card]
    simp_rw [Nat.cast_sub (card_le_card (inc _))]
    push_cast
    rw [sum_sub_distrib]
  have commute (f : Fin n → (Fin (n*m) → Bool) → ℝ) :
      mean (fun b => ∑ j, f j b) l = ∑ j, mean (f j) l := by
    simp only [mean, mul_sum]
    rw [sum_comm]
  rw [show added (LocalChart.complete (n := n) C) =
      (fun b => ∑ j, added C (LocalChart.sectionMask b j)) from funext point, commute]
  change (∑ j, mean (fun b => added C (BlockAveraging.rows n m b j)) l) = _
  simp only [BlockAveraging.marginal, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem mean_mono {m : ℕ} {l : ℝ} (hl : l ∈ Set.Icc 0 1)
    {f g : (Fin m → Bool) → ℝ} (h : ∀ b, f b ≤ g b) : mean f l ≤ mean g l :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h b) (prod_nonneg fun i _ => by
    cases b i <;> simp [bit, hl.1, sub_nonneg.mpr hl.2])

/-- Under the manuscript's one-use mean-radical hypothesis, a single rule
gives nonsingular coordinate cores and expected total cost at most
`n * √m` for every blocklength `n`. -/
theorem complete_of_mean {m : ℕ} {K : Type*} [Field K]
    (B : LinearMap.BilinForm K (Fin m → K)) (hB : B.IsRefl) (hn : B.SeparatingLeft)
    {l : ℝ} (hl : l ∈ Set.Icc 0 1)
    (hmean : mean (fun b => (Module.finrank K (CoreCompletion.radical B
      (CoreCompletion.maskSpan (Pi.basisFun K (Fin m)) (Collision.trueSites b))) : ℝ)) l ≤
        Real.sqrt m) :
    ∃ C : (Fin m → Bool) → Finset (Fin m), (∀ b, Collision.trueSites b ⊆ C b) ∧
      (∀ b, CoreCompletion.radical B (CoreCompletion.maskSpan (Pi.basisFun K (Fin m)) (C b)) = ⊥) ∧
      (∀ n : ℕ, mean (added (LocalChart.complete (n := n) C)) l ≤ n * Real.sqrt m) := by
  choose C inc hreg size using fun b => CoreCompletion.completeMask (Pi.basisFun K (Fin m)) B hB hn
    (Collision.trueSites b)
  refine ⟨C, inc, hreg, fun n => ?_⟩
  rw [block_mean C inc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine le_trans (mean_mono hl fun b => ?_) hmean
  unfold added
  exact_mod_cast (Nat.sub_le_of_le_add (by simpa only [Nat.add_comm] using! size b))

end Nonadditivity.NonadditiveMeanCore

end
end

section

/- CapacityGap.TrialBounds -/
noncomputable section
namespace Nonadditivity.TrialBounds
open PhysicalSprinkling SprinkledMask MaskDerivative RegularMasks Finset
open scoped Classical
variable {N : ℕ}
local notation "Mask" => Fin N → Bool

theorem mean_const (l a : ℝ) : mean (fun _ : Mask => a) l = a := by
  change (∑ b : Mask,(∏ i,bit l (b i))*a)=a
  rw [←sum_mul,MaskCounts.normalized,one_mul]

theorem mean_scale (l a : ℝ) (f : Mask → ℝ) : mean (fun b => a*f b) l=a*mean f l := by
  simp only [mean, Finset.mul_sum, mul_left_comm]

theorem mean_zero (f : Mask → ℝ) : mean f 0=f (fun _ => false) := by
  unfold mean
  rw [sum_eq_single (fun _ => false)]
  · simp [bit]
  · intro b _ hb
    obtain ⟨i,h⟩ := Function.ne_iff.mp hb
    have h' : b i=true := Bool.eq_true_of_not_eq_false h
    rw [prod_eq_zero (mem_univ i) (by simp [h',bit]),zero_mul]
  · simp

theorem gain_eq (f : Mask → ℝ) (C : Mask → Finset (Fin N)) (l t : ℝ) :
    joint l t (fun b c => f (joinMask (bits (C b)) c)-f (bits (C b))) =
      sprinkled f (fun b => bits (C b)) l t-sprinkled f (fun b => bits (C b)) l 0 := by
  have off (b : Mask) : mean (fun c => f (joinMask (bits (C b)) c)) 0=f (bits (C b)) := by
    rw [mean_zero]
    congr 1
    funext i
    simp [joinMask]
  have sub (v : ℝ) (a b : Mask → ℝ) : mean (fun i => a i-b i) v=mean a v-mean b v := by
    simp only [mean,mul_sub,Finset.sum_sub_distrib]
  unfold joint sprinkled
  simp_rw [off]
  simp_rw [sub,mean_const]

def gain (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (l t : ℝ) :=
  joint l t (fun b c => f (joinMask (bits (C b)) c)-f (bits (C b)))/(N:ℝ)
def memory (C : Mask → Finset (Fin N)) (f : Mask → ℝ) (L l : ℝ) :=
  mean (fun b => (C b).card*L-2*f (bits (C b))) l/(N:ℝ)

end Nonadditivity.TrialBounds

end
end

section

/- CapacityGap.NonadditiveMeanRadicalProbability -/
noncomputable section
namespace Nonadditivity.NonadditiveMeanRadicalProbability
open Finset Filter RandomForm
open scoped Classical Topology

abbrev Forms (p m : ℕ) := UpperPairs (Fin m) → ZMod p

/-- The Bernoulli mean of the radical dimension in its supported vector space. -/
def meanRadical {p m : ℕ} [Fact p.Prime] (J : Forms p m) (l : ℝ) : ℝ :=
  MaskDerivative.mean (fun b => (Module.finrank (ZMod p) (CoreCompletion.radical
    (ChartCore.matrix J).toBilin' (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m))
      (Collision.trueSites b))) : ℝ)) l

/-- All forms satisfying the manuscript's expected-radical bound. -/
def good (p m : ℕ) [Fact p.Prime] (l : ℝ) : Finset (Forms p m) :=
  univ.filter fun J => meanRadical J l ≤ Real.sqrt m

/-- Probability, in the uniform law on all alternating forms, that the
mean-radical predicate fails. -/
def exceptionalFraction (p m : ℕ) [Fact p.Prime] (l : ℝ) : ℝ :=
  ((good p m l)ᶜ.card:ℝ)/Fintype.card (Forms p m)

theorem mem_good {p m : ℕ} [Fact p.Prime] {J : Forms p m} {l : ℝ} :
    J ∈ good p m l ↔ meanRadical J l ≤ Real.sqrt m := by simp [good]

set_option maxHeartbeats 1200000 in
/-- All principal radicals are small outside an exceptional event. This
suffices for the Bernoulli mean at any chosen density. -/
theorem finite_bound (p m : ℕ) [Fact p.Prime] (h₂ : (2:ZMod p) ≠ 0)
    {l : ℝ} (hl : l ∈ Set.Icc 0 1) :
    exceptionalFraction p m l ≤ (8:ℝ)^m/(p:ℝ)^((m.sqrt/2)^2) := by
  classical
  obtain ⟨G,hG,size⟩ := PrincipalMinor.simultaneous_nullity (ι:=Fin m) (m.sqrt/2) h₂
  have natroot : (m.sqrt:ℝ) ≤ Real.sqrt m := by
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    exact_mod_cast Nat.le_sqrt'.mp (le_refl m.sqrt)
  have size' : 2*(m.sqrt/2) ≤ m.sqrt := by omega
  have good_of (J : Forms p m) (hJ : J ∈ G) : J ∈ good p m l := by
    apply mem_good.mpr
    unfold meanRadical
    rw [←TrialBounds.mean_const (N := m) l (Real.sqrt m)]
    apply NonadditiveMeanCore.mean_mono hl
    intro b
    have h := (CommonForm.ambient_nullity_le J (Collision.trueSites b)).trans
      ((size J hJ (Collision.trueSites b)).le.trans size')
    exact (Nat.cast_le.mpr h : (_ : ℝ) ≤ _).trans natroot
  have sub : (good p m l)ᶜ ⊆ Gᶜ := fun _ h => Finset.mem_compl.mpr (fun a => (Finset.mem_compl.mp h) (good_of _ a))
  have frac := div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card sub) : (((good p m l)ᶜ.card:ℝ)) ≤ _)
    (Nat.cast_nonneg (Fintype.card (Forms p m)) : (0:ℝ) ≤ _)
  apply frac.trans
  simp only [Fintype.card_fin,ZMod.card] at hG
  simpa only [card_compl,pow_two] using! hG

private theorem dimension_le {m : ℕ} (hm : 400 ≤ m) : m ≤ 5*(m.sqrt/2)^2 := by
  let k := m.sqrt/2
  have hs : 20 ≤ m.sqrt := Nat.le_sqrt'.2 hm
  have hk : 10 ≤ k := by dsimp only [k]; omega
  have hroot : m.sqrt+1 ≤ 2*k+2 := by dsimp only [k]; omega
  have hpow := Nat.pow_le_pow_left hroot 2
  apply (Nat.lt_succ_sqrt' m).le.trans (hpow.trans ?_)
  change (2*k+2)^2 ≤ 5*k^2
  nlinarith only [Nat.mul_le_mul_right k hk,hk]

/-- A geometric upper bound using the same constants at every dimension. -/
theorem geometric_bound (p m : ℕ) [Fact p.Prime] (h₂ : (2:ZMod p) ≠ 0)
    (hm : 400 ≤ m) {l : ℝ} (hl : l ∈ Set.Icc 0 1) :
    exceptionalFraction p m l ≤ (32768/(p:ℝ))^((m.sqrt/2)^2) := by
  let k := m.sqrt/2
  have hpow : (8:ℝ)^m ≤ (8:ℝ)^(5*k^2) := pow_le_pow_right₀ (by norm_num) (dimension_le hm)
  apply (finite_bound p m h₂ hl).trans
  calc
    _ ≤ (8:ℝ)^(5*k^2)/(p:ℝ)^(k^2) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    _ = _ := by rw [pow_mul,div_pow]; norm_num [k]

end Nonadditivity.NonadditiveMeanRadicalProbability

end
end

section

/- CapacityGap.DeterministicFrequency -/
namespace Nonadditivity.DeterministicFrequency

abbrev Forms (p b : ℕ) := RandomForm.UpperPairs (Fin b) → ZMod p

end Nonadditivity.DeterministicFrequency

end

section

/- CapacityGap.CatalogueSharpForm -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open DeterministicFrequency
open scoped Matrix.Norms.L2Operator

def sharpNormThreshold (p b : ℕ) (α : ℝ) : ℝ :=
  (p:ℝ)^(4*Real.sqrt b) * (Real.sqrt (1+((p:ℝ)-1)*α^2))^b

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.CatalogueSharpFrequency -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

/-- The finite trace moment with a freely chosen multiplier. -/
theorem scaled_norm_tail {p : ℕ} [Fact p.Prime] (h κ : ℕ) {α u : ℝ}
    (ha : α ∈ Set.Icc 0 1) (hu : 0 < u) :
    (((univ.filter (fun J : Forms p (2*h) => u * (Real.sqrt (1+((p:ℝ)-1)*α^2))^(2*h)
      ≤ ‖RandomMoment.radialOperator J α‖)).card : ℝ) / Fintype.card (Forms p (2*h))) ≤
      (p:ℝ)^(2*h+4*κ^2) / u^(2*κ) := by
  have hp : (1:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have base : 0 ≤ 1+((p:ℝ)-1)*α^2 := by positivity
  have bound := RandomMoment.fraction_large_regular_norm_grid (p:=p) h κ {α}
    (fun z hz => by obtain rfl := mem_singleton.mp hz; exact ha) u hu
  simpa only [pow_mul (Real.sqrt _) 2 h, Real.sq_sqrt base, mem_singleton, exists_eq_left,
    card_singleton, Nat.cast_one, one_mul, show (2*κ)*(2*κ)=4*κ^2 by ring] using bound

/-- With κ=floor(sqrt b), the norm test fails on at most p^(-2b) of all forms. -/
theorem sharp_norm_failure {p b : ℕ} [Fact p.Prime] (even : Even b) (hb : 16 ≤ b)
    {α : ℝ} (ha : α ∈ Set.Icc 0 1) :
    (((univ.filter (fun J : Forms p b =>
      sharpNormThreshold p b α ≤ ‖RandomMoment.radialOperator J α‖)).card : ℝ) /
      Fintype.card (Forms p b)) ≤ ((p:ℝ)^(2*b))⁻¹ := by
  obtain ⟨h,rfl⟩ := even.two_dvd
  let b := 2*h
  let κ := b.sqrt
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  have pp : 0 < (p:ℝ) := by linarith only [hp]
  have sqrtSq := Real.sq_sqrt (Nat.cast_nonneg b)
  have sqLo : (κ:ℝ)^2 ≤ b := by exact_mod_cast Nat.sqrt_le' b
  have sqHi : (b:ℝ) < ((κ:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' b
  have lo : (κ:ℝ) ≤ Real.sqrt b := Real.le_sqrt_of_sq_le sqLo
  have hi : Real.sqrt b < (κ:ℝ)+1 :=
    (Real.sqrt_lt (Nat.cast_nonneg b) (by positivity)).mpr sqHi
  have four : 4 ≤ Real.sqrt b := Real.le_sqrt_of_sq_le (by exact_mod_cast hb)
  have cut : 3*Real.sqrt b ≤ 4*κ := by linarith only [hi,four]
  have expBound : (b:ℝ)+4*κ^2 - 4*Real.sqrt b*(2*κ) ≤ -(2*b) := by
    nlinarith only [sqrtSq, mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg κ : (0:ℝ) ≤ κ),
      mul_le_mul_of_nonneg_right cut (Real.sqrt_nonneg (b:ℝ))]
  refine (scaled_norm_tail (p:=p) h κ (u:=(p:ℝ)^(4*Real.sqrt b)) ha
    (Real.rpow_pos_of_pos pp _)).trans ?_
  change (p:ℝ)^(b+4*κ^2) / ((p:ℝ)^(4*Real.sqrt b))^(2*κ) ≤ ((p:ℝ)^(2*b))⁻¹
  rw [←Real.rpow_natCast, ←Real.rpow_mul_natCast pp.le, ←Real.rpow_sub pp,
    ←Real.rpow_natCast (p:ℝ) (2*b), ←Real.rpow_neg pp.le]
  apply Real.rpow_le_rpow_of_exponent_le hp
  push_cast
  exact expBound

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.NonadditiveListForms -/
noncomputable section
namespace Nonadditivity.NonadditiveList

open Finset SchurRectangle RandomForm
open scoped Classical Matrix

variable {p m : ℕ} [Fact p.Prime]

private abbrev coordinates (T : Finset (Fin m)) : Fin T.card ↪ Fin m :=
  (T.orderEmbOfFin rfl).toEmbedding

/-- The residual query matrix for disjoint sets of queried, added and core coordinates. -/
def residual (J : UpperPairs (Fin m) → ZMod p) (Q A T : Finset (Fin m)) :
    Matrix (Fin Q.card) (Fin A.card) (ZMod p) :=
  schur (coordinates Q) (coordinates A) (coordinates T) J

/-- The determinant of the principal minor selected by a core. -/
def coreDet (J : UpperPairs (Fin m) → ZMod p) (T : Finset (Fin m)) : ZMod p :=
  ((ChartCore.matrix J).submatrix (coordinates T) (coordinates T)).det

end Nonadditivity.NonadditiveList

end
end

section

/- CapacityGap.CurrentWeightedForm -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm
open scoped Classical

/-- Uniform in all row laws, including laws conditioned on previous answers. -/
def WeightedRecovers {X Y : Type*} [Fintype X] [Fintype Y] {q : ℕ}
    (f : Fin q → X → Y) (p B : ℕ) : Prop :=
  ∀ ν : Fin q → Y → ℝ, (∀ i y, 0 ≤ ν i y) → (∀ i, ∑ y, ν i y = 1) →
    (univ.filter fun x => (2*(p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, ν i (f i x)).card ≤ B

def weightedRankCutoff (p : ℕ) : ℕ := ⌈200*(p:ℝ)/Real.log p⌉₊

def weightedWordCutoff (p : ℕ) : ℕ := p ^ weightedRankCutoff p

/-- A coloring records a core, added coordinates, and queried coordinates.
The matrix acts in the natural order on each of these sets. -/
def OnWeightedForm {p m : ℕ} [Fact p.Prime] (J : UpperPairs (Fin m) → ZMod p) (B : ℕ) : Prop :=
  ∀ a : Fin m → Fin 4,
    0.47 * (m : ℝ) ≤ (positions a 2).card →
    ((positions a 1).card : ℝ) * Real.log p ≤ 7.515 * m →
    IsUnit (coreDet J (positions a 0)) →
    WeightedRecovers (fun i x => ((residual J (positions a 2) (positions a 1)
      (positions a 0)).toLin' x) i) p B

def weightedExceptional (p m : ℕ) [Fact p.Prime] : Finset (UpperPairs (Fin m) → ZMod p) :=
  univ.filter fun J => ¬OnWeightedForm J (weightedWordCutoff p)

end Nonadditivity.NonadditiveList
namespace Nonadditivity.DeterministicCatalogue
open DeterministicFrequency
open scoped Matrix.Norms.L2Operator

/-- The simultaneous norm, mean nullity, and weighted row tests. -/
def CurrentPasses {p b : ℕ} [Fact p.Prime] (α l : ℝ) (J : Forms p b) : Prop :=
  ‖RandomMoment.radialOperator J α‖ ≤ sharpNormThreshold p b α ∧
  NonadditiveMeanRadicalProbability.meanRadical J l ≤ Real.sqrt b ∧
  NonadditiveList.OnWeightedForm J (NonadditiveList.weightedWordCutoff p)

end Nonadditivity.DeterministicCatalogue

end
end

section

/- CapacityGap.CurrentWeightedNet -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset
open scoped Classical
variable {p : ℕ} [Fact p.Prime]

abbrev RoundedRow (p : ℕ) := Sym (Option (ZMod p)) p

theorem rounded_card (p : ℕ) [Fact p.Prime] : Fintype.card (RoundedRow p) ≤ 2^(2*p) := by
  change Fintype.card (Sym (Option (ZMod p)) p) ≤ _
  rw [Sym.card_sym_eq_choose, Fintype.card_option, ZMod.card,
    show p+1+p-1 = 2*p by omega]
  exact Nat.choose_le_two_pow _ _

def roundedWeight (s : RoundedRow p) (y : ZMod p) : ℝ :=
  ((s.val.count (some y) : ℕ) + 1 : ℝ)/(2*p)

omit [Fact p.Prime] in
theorem roundedWeight_nonneg (s : RoundedRow p) (y : ZMod p) : 0 ≤ roundedWeight s y := by
  unfold roundedWeight
  positivity

theorem roundedWeight_sum (s : RoundedRow p) : ∑ y, roundedWeight s y ≤ 1 := by
  have all : ∑ z : Option (ZMod p), s.val.count z = p := by
    rw [Multiset.sum_count_eq_card (by simp), s.property]
  rw [Fintype.sum_option] at all
  have bound : ∑ y : ZMod p, s.val.count (some y) ≤ p := by omega
  have realBound : ∑ y : ZMod p, (s.val.count (some y):ℝ) ≤ (p:ℝ) := by exact_mod_cast bound
  simp only [roundedWeight, ← sum_div, sum_add_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, mul_one]
  apply (div_le_iff₀ (by exact mul_pos (by norm_num) (Nat.cast_pos.mpr (Fact.out : p.Prime).pos))).2
  linarith

/-- Round every coordinate simultaneously, with at most a factor of two
loss, including when some coordinates have zero probability. -/
theorem rounded_exists (ν : ZMod p → ℝ) (lo : ∀ y, 0 ≤ ν y) (mass : ∑ y, ν y = 1) :
    ∃ s : RoundedRow p, ∀ y, ν y ≤ 2*roundedWeight s y := by
  classical
  let n (y : ZMod p) := ⌊(p:ℝ)*ν y⌋₊
  let T : Multiset (Option (ZMod p)) := ∑ y, Multiset.replicate (n y) (some y)
  have cardT : T.card = ∑ y, n y := by simp [T,Multiset.card_sum]
  have total : T.card ≤ p := by
    have realBound := Finset.sum_le_sum (s:=univ) fun (y : ZMod p) _ =>
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg p) (lo y))
    rw [← mul_sum, mass, mul_one] at realBound
    rw [cardT]
    exact_mod_cast realBound
  let R : RoundedRow p := ⟨T + Multiset.replicate (p-T.card) none, by
    simp only [Multiset.card_add,Multiset.card_replicate]; omega⟩
  have counts (y : ZMod p) : R.val.count (some y) = n y := by
    simp [R,T,Multiset.count_sum',Multiset.count_replicate]
  refine ⟨R,fun y => ?_⟩
  unfold roundedWeight
  rw [counts]
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hi : (p:ℝ)*ν y < (n y : ℝ)+1 := Nat.lt_floor_add_one _
  field_simp
  linarith

def heavyAnswers {q : ℕ} (s : Fin q → RoundedRow p) : Finset (Fin q → ZMod p) :=
  univ.filter fun y => ((p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, roundedWeight (s i) (y i)

theorem heavy_contains {q : ℕ} {ν : Fin q → ZMod p → ℝ} {s : Fin q → RoundedRow p}
    (lo : ∀ i y, 0 ≤ ν i y) (dom : ∀ i y, ν i y ≤ 2*roundedWeight (s i) y)
    (y : Fin q → ZMod p) (hit : (2*(p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, ν i (y i)) :
    y ∈ heavyAnswers s := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have weights := Finset.prod_le_prod (s:=univ) (fun i _ => lo i (y i)) (fun i _ => dom i (y i))
  rw [Finset.prod_mul_distrib] at weights
  simp only [prod_const,card_univ,Fintype.card_fin] at weights
  rw [mul_pow] at hit
  exact (mul_le_mul_iff_of_pos_left (pow_pos (by norm_num : (0:ℝ)<2) q)).mp (hit.trans weights)

theorem heavy_fraction {q : ℕ} (s : Fin q → RoundedRow p) :
    ((heavyAnswers s).card:ℝ)/Fintype.card (Fin q → ZMod p) ≤
      (((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹ := by
  let a := (p:ℝ)^(-0.93:ℝ)
  let w (y : Fin q → ZMod p) := ∏ i, roundedWeight (s i) (y i)
  have all : ∑ y, w y ≤ 1 := by
    dsimp only [w]
    rw [← Fintype.prod_sum]
    calc
      _ ≤ ∏ _ : Fin q, (1:ℝ) := Finset.prod_le_prod
        (fun i _ => sum_nonneg fun y _ => roundedWeight_nonneg (s i) y)
        (fun i _ => roundedWeight_sum (s i))
      _ = _ := by simp
  have mass : ((heavyAnswers s).card:ℝ)*a^q ≤ 1 := calc
    _ = ∑ _ ∈ heavyAnswers s, a^q := by simp
    _ ≤ ∑ y ∈ heavyAnswers s, w y := sum_le_sum fun _ h => (mem_filter.mp h).2
    _ ≤ ∑ y, w y := sum_le_univ_sum_of_nonneg (fun y => prod_nonneg (fun i _ => roundedWeight_nonneg (s i) (y i)))
    _ ≤ _ := all
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]
  change _ / (p:ℝ)^q ≤ ((a*p)^q)⁻¹
  rw [mul_pow,mul_inv_rev,← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (by rw [←one_div]; exact (le_div_iff₀ (pow_pos ha q)).2 mass) (pow_nonneg hp.le _)

/-- Bit cost of the exceptional-word bound used in the record estimate. -/
theorem weighted_log_cutoff (p : ℕ) (big : 336 ≤ Real.log (p:ℝ)) :
    Real.logb 2 (weightedWordCutoff p:ℝ) ≤ 300*p := by
  have hl : 0 < Real.log (p:ℝ) := by linarith only [big]
  have pos : 0 < (p:ℝ) := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg p)).mp hl)
  have ceil := Nat.ceil_lt_add_one (by positivity : 0 ≤ 200*(p:ℝ)/Real.log p)
  have scale := mul_le_mul_of_nonneg_right ceil.le hl.le
  rw [add_mul,div_mul_cancel₀ _ hl.ne',one_mul] at scale
  rw [weightedWordCutoff,weightedRankCutoff,Nat.cast_pow,Real.logb,Real.log_pow,
    div_le_iff₀ (Real.log_pos one_lt_two)]
  nlinarith only [scale, Real.log_le_sub_one_of_pos pos,
    mul_nonneg pos.le (show 0 ≤ 300*Real.log 2-201 by linarith only [Real.log_two_gt_d9])]

end Nonadditivity.NonadditiveList

end
end

section

/- CapacityGap.CurrentWeightedProbability -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm Filter Topology
open scoped Classical

private def badMaps (p b q k : ℕ) [Fact p.Prime]
    [Fintype ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p))] :
    Finset ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p)) :=
  univ.filter fun A => ¬ WeightedRecovers (fun i x => A x i) p (p^k)

private theorem bad_maps_bound (p b q k : ℕ) [Fact p.Prime]
    [Fintype ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p))] :
    ((badMaps p b q k).card:ℝ) / Fintype.card ((Fin b → ZMod p) →ₗ[ZMod p] (Fin q → ZMod p))
      ≤ ((2:ℝ)^(2*p))^q * ((p:ℝ)^b)^k * ((((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹)^k := by
  classical
  let V := Fin b → ZMod p
  let M := V →ₗ[ZMod p] (Fin q → ZMod p)
  let P := (Fin q → RoundedRow p) × (Fin k → V)
  let U (z : P) : Finset M := if LinearIndependent (ZMod p) z.2 then
    univ.filter (fun A : M => ∀ j, A (z.2 j) ∈ heavyAnswers z.1) else ∅
  let T : ℝ := (((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹
  have cover : badMaps p b q k ⊆ univ.biUnion U := by
    intro A hA
    have fail := (mem_filter.mp hA).2
    unfold WeightedRecovers at fail
    push Not at fail
    obtain ⟨ν,lo,mass,many⟩ := fail
    choose s dom using fun i => rounded_exists (ν i) (lo i) (mass i)
    conv at many => lhs; rw [← ZMod.card p]
    obtain ⟨x,ind,heavy⟩ := ListRecovery.independent_words (K:=ZMod p) _ k many
    apply mem_biUnion.mpr
    refine ⟨(s,x),mem_univ _,?_⟩
    simp only [U,ind,↓reduceIte,mem_filter,mem_univ,true_and]
    exact fun j => heavy_contains lo dom (A (x j)) ((mem_filter.mp (heavy j)).2)
  have tail (z : P) : ((U z).card:ℝ) / Fintype.card M ≤ T^k := by
    dsimp only [U]
    split_ifs with ind
    · rw [ListRecovery.independent_images z.2 ind (heavyAnswers z.1)]
      exact pow_le_pow_left₀ (by positivity) (heavy_fraction z.1) _
    · simp only [card_empty,Nat.cast_zero,zero_div]
      dsimp [T]; positivity
  have choices : (Fintype.card P:ℝ) ≤ ((2:ℝ)^(2*p))^q*((p:ℝ)^b)^k := by
    simp only [P,V,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_mul,Nat.cast_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast rounded_card p
  calc
    _ ≤ ((∑ z : P, (U z).card : ℕ):ℝ) / Fintype.card M := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ = ∑ z : P, ((U z).card:ℝ) / Fintype.card M := by rw [Nat.cast_sum,sum_div]
    _ ≤ ∑ _z : P, T^k := sum_le_sum fun z _ => tail z
    _ = (Fintype.card P:ℝ)*T^k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right choices (by dsimp [T]; positivity)

private theorem weighted_exponent {p b q k m : ℕ}
    (hp : 0 < (p:ℝ)) (big : 336 ≤ Real.log (p:ℝ))
    (rows : 0.47*(m:ℝ) ≤ q) (cols : (b:ℝ)*Real.log p ≤ 7.515*m)
    (rank : 200*(p:ℝ) ≤ (k:ℝ)*Real.log p) :
    ((2:ℝ)^(2*p))^q * ((p:ℝ)^b)^k * ((((p:ℝ)^(-0.93:ℝ)*p)^q)⁻¹)^k ≤
      Real.exp (-(p:ℝ)*m/8) := by
  have colq : (b:ℝ)*Real.log p ≤ 16*q := by linarith only [rows,cols,Nat.cast_nonneg (α:=ℝ) m]
  have defect : 0.02*((q:ℝ)*Real.log p) ≤ 0.07*((q:ℝ)*Real.log p)-b*Real.log p := by
    linarith only [colq,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg (α:=ℝ) q),
      Nat.cast_nonneg (α:=ℝ) q]
  have final : (q:ℝ)*(2*p)*Real.log 2 + k*(b*Real.log (p:ℝ)) -
      k*(0.07*((q:ℝ)*Real.log p)) ≤ -(p:ℝ)*m/8 := by
    have G := mul_le_mul_of_nonneg_left defect (Nat.cast_nonneg (α:=ℝ) k)
    have H := mul_le_mul_of_nonneg_right rank (Nat.cast_nonneg (α:=ℝ) q)
    have V := mul_le_mul_of_nonneg_right rows hp.le
    have L := mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (show 0 ≤ (q:ℝ)*p by positivity)
    nlinarith only [G,H,V,L,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hp.le]
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_exp]
  repeat first | rw [Real.log_mul (by positivity) (by positivity)] | rw [Real.log_pow] |
    rw [Real.log_inv] | rw [Real.log_rpow hp]
  push_cast
  linarith only [final]

/-- The independent-image estimate transfers to the actual Schur correction,
including when the other entries of the form have been revealed. -/
theorem weighted_color_fraction {p m : ℕ} [Fact p.Prime] (a : Fin m → Fin 4)
    (big : 336 ≤ Real.log (p:ℝ)) (rows : 0.47*(m:ℝ) ≤ (positions a 2).card)
    (cols : ((positions a 1).card:ℝ)*Real.log p ≤ 7.515*m) :
    ((univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)).card:ℝ) /
      Fintype.card (UpperPairs (Fin m) → ZMod p) ≤ Real.exp (-(p:ℝ)*m/8) := by
  classical
  let K := ZMod p
  let X := scheme K a
  let V := Fin X.added → K
  letI : Fintype (V →ₗ[K] (Fin X.queries → K)) :=
    Fintype.ofEquiv (Matrix (Fin X.queries) (Fin X.added) K) Matrix.toLin'.toEquiv
  let E := badMaps p X.added X.queries (weightedRankCutoff p)
  have corrected (J : UpperPairs (Fin m) → ZMod p) :
      ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J =
        residual J (positions a 2) (positions a 1) (positions a 0) := scheme_correct a J
  have equal : (univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)) =
      univ.filter fun J => (ListRecovery.correctedRectangle X.row X.col X.disjoint X.correction J).toLin' ∈ E := by
    ext J
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [mem_filter,mem_univ,true_and,E,badMaps,corrected,weightedWordCutoff]
    try rfl
  rw [equal,ListRecovery.corrected_fraction]
  apply (bad_maps_bound p X.added X.queries (weightedRankCutoff p)).trans
  apply weighted_exponent (by exact_mod_cast (Fact.out : p.Prime).pos) big rows cols
  exact (div_le_iff₀ (by linarith : 0 < Real.log (p:ℝ))).mp (Nat.le_ceil _)

/-- The schedule can select the core and the two disjoint coordinate sets
after seeing the form. The bound holds simultaneously for all such choices. -/
theorem weighted_exceptional_fraction (p m : ℕ) [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ)) :
    ((weightedExceptional p m).card:ℝ) / Fintype.card (UpperPairs (Fin m) → ZMod p) ≤
      Real.exp (-10*(m:ℝ)) := by
  let P (a : Fin m → Fin 4) := 0.47*(m:ℝ) ≤ (positions a 2).card ∧
      ((positions a 1).card:ℝ)*Real.log p ≤ 7.515*m
  let goodSizes := univ.filter P
  let bad (a : Fin m → Fin 4) := univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)
  let total : ℝ := Fintype.card (UpperPairs (Fin m) → ZMod p)
  have cover : weightedExceptional p m ⊆ goodSizes.biUnion bad := by
    intro J hJ
    by_contra outside
    apply (mem_filter.mp hJ).2
    intro a hq hb _
    by_contra fail
    exact outside (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _, hq, hb⟩,
      mem_filter.mpr ⟨mem_univ _,fail⟩⟩)
  calc
    _ ≤ ((∑ a ∈ goodSizes, (bad a).card : ℕ):ℝ)/total := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (card_le_card cover).trans card_biUnion_le
    _ = ∑ a ∈ goodSizes, ((bad a).card:ℝ)/total := by rw [Nat.cast_sum,sum_div]
    _ ≤ ∑ _a ∈ goodSizes, Real.exp (-(p:ℝ)*m/8) := by
      apply sum_le_sum
      intro a h
      obtain ⟨rows,cols⟩ := (mem_filter.mp h).2
      exact weighted_color_fraction a big rows cols
    _ ≤ (4:ℝ)^m*Real.exp (-(p:ℝ)*m/8) := by
      simp only [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact_mod_cast goodSizes.card_le_univ.trans (by simp : Fintype.card (Fin m → Fin 4) ≤ 4^m)
    _ ≤ _ := by
      have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      have p100 : 100 ≤ (p:ℝ) := by linarith only [big,Real.log_le_sub_one_of_pos hp]
      rw [←Real.exp_log (by norm_num : (0:ℝ)<4),←Real.exp_nat_mul,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have budget : Real.log 4 - (p:ℝ)/8 ≤ -10 := by
        rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
        linarith only [p100,Real.log_two_lt_d9]
      linarith only [mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α:=ℝ) m)]

end Nonadditivity.NonadditiveList

end
end

section

/- CapacityGap.CatalogueCurrentFrequency -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

private theorem inv_two_pow_le_width {b : ℕ} (hb : 0 < b) :
    ((2 : ℝ)^b)⁻¹ ≤ (b : ℝ)⁻¹ := by
  have bound := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) b
  norm_num at bound
  exact inv_anti₀ (by exact_mod_cast hb) (by linarith)

/-- Any of the three physical tests can fail on at most 3/b of all alternating
forms. Nonsingularity is accounted for separately. -/
theorem current_unconditioned_failure {p b : ℕ} [Fact p.Prime]
    (big : 336 ≤ Real.log (p:ℝ)) (large : 400 ≤ b) (even : Even b)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    (((univ.filter (fun J : Forms p b => ¬CurrentPasses α l J)).card:ℝ) /
      Fintype.card (Forms p b)) ≤ 3*(b:ℝ)⁻¹ := by
  classical
  let A := univ.filter (fun J : Forms p b => sharpNormThreshold p b α ≤ ‖RandomMoment.radialOperator J α‖)
  let B := (NonadditiveMeanRadicalProbability.good p b l)ᶜ
  let C := NonadditiveList.weightedExceptional p b
  let total : ℝ := Fintype.card (Forms p b)
  have totalpos : 0 < total := by dsimp [total]; positivity
  have ppos : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have huge : 10^8 ≤ (p:ℝ) := by
    have expo := Real.pow_div_factorial_le_exp (Real.log (p:ℝ)) (by linarith only [big]) 5
    rw [Real.exp_log ppos] at expo
    norm_num [Nat.factorial] at expo
    nlinarith only [expo, pow_le_pow_left₀ (by norm_num : 0 ≤ (336:ℝ)) big 5]
  have bpos : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have invb := inv_two_pow_le_width (show 0 < b by omega)
  have aFrac : (A.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    apply (sharp_norm_failure even (by omega) ha).trans
    apply le_trans _ invb
    exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : (2:ℝ) ≤ p) b).trans (pow_le_pow_right₀ (by linarith) (by omega)))
  have two := odd_characteristic big
  have bFrac : (B.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    let k := b.sqrt/2
    have hlarge : 20 ≤ b.sqrt := Nat.le_sqrt'.2 large
    have hk : 10 ≤ k := by dsimp [k]; omega
    have hroot : b.sqrt+1 ≤ 2*k+2 := by dsimp [k]; omega
    have bound : b ≤ 5*(k^2) := by
      apply (Nat.lt_succ_sqrt' b).le.trans ((Nat.pow_le_pow_left hroot 2).trans ?_)
      nlinarith only [Nat.mul_le_mul_right k hk, hk]
    apply (NonadditiveMeanRadicalProbability.geometric_bound p b two large hl).trans
    apply le_trans _ invb
    have base : 32768/(p:ℝ) ≤ ((2:ℝ)^5)⁻¹ := by
      apply (div_le_iff₀ ppos).2
      norm_num
      linarith only [huge]
    calc
      _ ≤ (((2:ℝ)^5)⁻¹)^(k^2) := pow_le_pow_left₀ (by positivity) base _
      _ = ((2:ℝ)^(5*(k^2)))⁻¹ := by rw [inv_pow, pow_mul]
      _ ≤ _ := inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) bound)
  have cFrac : (C.card:ℝ)/total ≤ (b:ℝ)⁻¹ := by
    apply (NonadditiveList.weighted_exceptional_fraction p b big).trans
    apply le_trans _ invb
    rw [show -10*(b:ℝ) = -((b:ℝ)*10) by ring, Real.exp_neg, Real.exp_nat_mul]
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (10:ℝ)] : (2:ℝ) ≤ Real.exp 10) b
  let bad := univ.filter (fun J : Forms p b => ¬CurrentPasses α l J)
  have sub : bad ⊆ (A ∪ B) ∪ C := by
    intro J h
    have no := (mem_filter.mp h).2
    by_contra miss
    simp only [mem_union,not_or] at miss
    apply no
    change _ ∧ _ ∧ _
    refine ⟨le_of_not_ge (fun hn => miss.1.1 (mem_filter.mpr ⟨mem_univ _,hn⟩)), ?_, ?_⟩
    · exact NonadditiveMeanRadicalProbability.mem_good.mp (not_not.mp (fun ng => miss.1.2 (mem_compl.mpr ng)))
    · by_contra fail
      exact miss.2 (mem_filter.mpr ⟨mem_univ _,fail⟩)
  have bound : bad.card ≤ A.card + B.card + C.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le A B) _))
  have sumFrac : (bad.card:ℝ)/total ≤ 3*(b:ℝ)⁻¹ := by
    have H := div_le_div_of_nonneg_right (Nat.cast_le.mpr bound : (bad.card:ℝ) ≤ _) totalpos.le
    push_cast at H
    rw [add_div,add_div] at H
    linarith only [H,aFrac,bFrac,cFrac]
  exact sumFrac

end Nonadditivity.DeterministicCatalogue

end
end


