-- Prove2me | Definitions.hex_ce.hex_b0.Def_RNotes_P2M_PartI_entry_7_4_1_formal_factors
-- name    : RNotes_P2M_PartI_entry_7_4_1_formal_factors
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T08:30:51.021714+00:00
-- url     : https://prove2.me/theorems/ceb0ea0c-8c38-5964-b20f-9b041f392614
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_7_4_1_formal_factors
-- statement:
--   Support module `RNotes.P2M.PartI.entry_7_4_1_formal_factors` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 246 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_7_4_1_formal_factors of the rnote repository at d8d674d3.

import Definitions.hex_81.hex_94.Def_RamanujanLostNotebook_PartI_ch07_ch07ExpNegX
import Definitions.hex_ba.hex_44.Def_RamanujanLostNotebook_PartI_ch07_ch07FormalLogCoeff
import Definitions.hex_d2.hex_4d.Def_RamanujanLostNotebook_PartI_ch07_ch07RatSubst
import Definitions.hex_b4.hex_ee.Def_RamanujanLostNotebook_PartI_ch07_ch07SeriesSubst
import Definitions.hex_ae.hex_f6.Def_RNotes_PartI_Chapter07_Entry_7_4_1
import Definitions.hex_22.hex_c7.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Components
import Definitions.hex_9e.hex_56.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Lemmas
import Definitions.hex_d6.hex_d6.Def_RNotes_PartI_Chapter02_Entry_2_2_1
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_4_1_formal_factors`

Title: Formal R coefficient factors.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.4.1, p. 193, qualitative assertion after the display.
Follows from: nothing in rnote. rnote has no formal power series version of Entry 7.4.1 (no power series over RatFunc ℚ in Chapter 7); its only proved statement is the analytic cubic expansion `RNotes.PartI.Chapter07.Entry_7_4_1_Proof.entry_7_4_1_cubic` (a > 0).
Difference: rnote does not prove this node; it is a purely formal statement in ℚ(s)⟦X⟧ with a = (s^2 - 1)/4 (s playing √(1+4a)) and `ch07ExpNegX` playing e^(-x), independent of rnote's analytic R.
Difference: the node asserts explicit log coefficients of degrees 4, 5, 6; rnote's source audit (docstring of `RNotes.PartI.Chapter07.Entry_7_4_1.candidateTranscriptionStatus`) records that the printed (7.4.1) shows only degrees 1 to 3, so the degree 4 to 6 values have no rnote counterpart.
Difference: the degree 1 to 3 formal coefficients a/s^2, -a(1-a)/(2s^5), a(1-a)(1-14a)/(6s^8) match rnote's `RNotes.PartI.Chapter07.Entry_7_4_1.exponentPrefix` after s = √(1+4a) (hand comparison).
Difference: the all-orders factor claim carries an extra condition that the cofactor denominator r is nonzero at s = 1 and s = √5 (a = 0 and a = 1), so the a(1-a) factor is not cancelled; rnote has no such statement.
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

/-! Coefficient-recursion infrastructure for Entry 7.4.1. -/
namespace FormalFactorsAux

open PowerSeries
open scoped BigOperators

noncomputable section

abbrev K := RatFunc ℚ
abbrev PS := PowerSeries K

def Below (n : ℕ) (F G : PS) : Prop :=
  ∀ j < n, coeff j F = coeff j G

lemma coeff_mul_leading {n : ℕ} {D U : PS}
    (h : ∀ j < n, coeff j D = 0) :
    coeff n (D * U) = coeff n D * coeff 0 U := by
  classical
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_single (n, 0)
  · intro p hp hpne
    have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hj : p.1 < n := by
      by_contra! hh
      have h1 : p.1 = n := by omega
      have h2 : p.2 = 0 := by omega
      exact hpne (Prod.ext h1 h2)
    rw [h _ hj, zero_mul]
  · intro hbad
    exact False.elim (hbad (Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_zero n)))

lemma coeff_mul_delta {n : ℕ} {F G U V : PS}
    (hFG : Below n F G) (hUV : Below n U V) :
    coeff n (F * U) - coeff n (G * V) =
      (coeff n F - coeff n G) * coeff 0 U +
        coeff 0 G * (coeff n U - coeff n V) := by
  have h1 : ∀ j < n, coeff j (F - G) = 0 := by
    intro j hj
    rw [map_sub, hFG j hj, sub_self]
  have h2 : ∀ j < n, coeff j (U - V) = 0 := by
    intro j hj
    rw [map_sub, hUV j hj, sub_self]
  have he : F * U - G * V = (F - G) * U + (U - V) * G := by ring
  calc
    _ = coeff n (F * U - G * V) := (map_sub (coeff n) _ _).symm
    _ = coeff n ((F - G) * U + (U - V) * G) := by rw [he]
    _ = _ := by
      simp only [map_add, coeff_mul_leading h1, coeff_mul_leading h2, map_sub]
      ring

lemma below_mul {n : ℕ} {F G U V : PS}
    (hFG : Below n F G) (hUV : Below n U V) :
    Below n (F * U) (G * V) := by
  intro j hj
  have h := coeff_mul_delta (n := j)
    (fun k hk => hFG k (lt_trans hk hj))
    (fun k hk => hUV k (lt_trans hk hj))
  simp only [hFG j hj, hUV j hj, sub_self, zero_mul, mul_zero, add_zero] at h
  exact sub_eq_zero.mp h

/-- A triangular coefficient equation can be solved by adding one
monomial at a time, without an analytic completeness argument. -/
theorem triangular (T : PS → PS) (c d : K) (W : PS)
    (hd : d ≠ 0)
    (h0 : ∀ F, constantCoeff F = c → coeff 0 (T F) = coeff 0 W)
    (hstep : ∀ n F G, 0 < n → constantCoeff F = c →
      constantCoeff G = c → Below n F G →
      coeff n (T F) - coeff n (T G) = d * (coeff n F - coeff n G)) :
    ∃! F : PS, constantCoeff F = c ∧ T F = W := by
  let A : ℕ → PS := Nat.rec (C c)
    (fun n G => G + monomial (n + 1)
      ((coeff (n + 1) W - coeff (n + 1) (T G)) / d))
  have hA0 : A 0 = C c := rfl
  have hAs (n : ℕ) : A (n + 1) = A n + monomial (n + 1)
      ((coeff (n + 1) W - coeff (n + 1) (T (A n))) / d) := rfl
  have hstable1 (n j : ℕ) (hj : j ≤ n) :
      coeff j (A (n + 1)) = coeff j (A n) := by
    rw [hAs, map_add, coeff_monomial, if_neg (by omega), add_zero]
  have hstable (j k : ℕ) (hjk : j ≤ k) :
      coeff j (A k) = coeff j (A j) := by
    induction k with
    | zero =>
      have h : j = 0 := by omega
      subst j
      rfl
    | succ k ih =>
      by_cases h : j ≤ k
      · exact (hstable1 k j h).trans (ih h)
      · have h' : j = k + 1 := by omega
        subst j
        rfl
  have hconst (n : ℕ) : constantCoeff (A n) = c := by
    rw [← coeff_zero_eq_constantCoeff_apply, hstable 0 n (Nat.zero_le _),
      hA0, coeff_zero_C]
  have hcorrect (n : ℕ) : coeff n (T (A n)) = coeff n W := by
    cases n with
    | zero => exact h0 (A 0) (hconst 0)
    | succ n =>
      have hb : Below (n + 1) (A (n + 1)) (A n) :=
        fun j hj => hstable1 n j (by omega)
      have hh := hstep (n + 1) (A (n + 1)) (A n) (by omega)
        (hconst (n + 1)) (hconst n) hb
      have he : coeff (n + 1) (A (n + 1)) - coeff (n + 1) (A n) =
          (coeff (n + 1) W - coeff (n + 1) (T (A n))) / d := by
        rw [hAs, map_add, coeff_monomial_same]
        ring
      rw [he] at hh
      have hd' (x : K) : d * (x / d) = x := by
        field_simp [hd]
      rw [hd'] at hh
      linear_combination hh
  let F : PS := mk (fun n => coeff n (A n))
  have hF (j n : ℕ) (hj : j ≤ n) : coeff j F = coeff j (A n) := by
    change coeff j (mk (fun k => coeff k (A k))) = _
    rw [coeff_mk]
    exact (hstable j n hj).symm
  have hcF : constantCoeff F = c := by
    rw [← coeff_zero_eq_constantCoeff_apply, hF 0 0 (by omega),
      coeff_zero_eq_constantCoeff_apply, hconst]
  have hTF : T F = W := by
    apply PowerSeries.ext
    intro n
    by_cases hn : n = 0
    · subst n
      exact h0 _ hcF
    · have hb : Below n F (A n) := fun j hj => hF j n hj.le
      have hh := hstep n F (A n) (Nat.pos_of_ne_zero hn) hcF (hconst n) hb
      rw [hF n n le_rfl, sub_self, mul_zero] at hh
      exact (sub_eq_zero.mp hh).trans (hcorrect n)
  refine ⟨F, ⟨hcF, hTF⟩, ?_⟩
  intro G hG
  apply PowerSeries.ext
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simpa only [coeff_zero_eq_constantCoeff_apply] using hG.1.trans hcF.symm
    · have hh := hstep n G F (Nat.pos_of_ne_zero hn) hG.1 hcF ih
      rw [hG.2, hTF, sub_self] at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left hd)

abbrev gen : K := RatFunc.X

def alpha : K := (gen ^ 2 - 1) / 4
def c0 : K := 2 / (1 + gen)

lemma gen_ne : gen ≠ 0 := RatFunc.X_ne_zero

lemma one_add_gen_ne : 1 + gen ≠ 0 := by
  simpa [gen, add_comm] using
    (RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero (1 : ℚ)))

lemma c0_ne : c0 ≠ 0 :=
  div_ne_zero (by norm_num) one_add_gen_ne

lemma constant_equation : c0 + alpha * c0 * c0 = 1 := by
  unfold alpha c0
  field_simp [one_add_gen_ne] <;> ring

lemma diagonal_value : 1 + 2 * alpha * c0 = gen := by
  unfold alpha c0
  field_simp [one_add_gen_ne] <;> ring

lemma exp_const : constantCoeff ch07ExpNegX = 1 := by
  rw [ch07ExpNegX, constantCoeff_mk]
  norm_num

lemma exp_one : coeff 1 ch07ExpNegX = -1 := by
  rw [ch07ExpNegX, coeff_mk]
  norm_num

/-- First conjunct of the original entry. -/
theorem square_exists_unique :
    ∃! S : PS, constantCoeff S = gen ∧
      S ^ 2 = 1 + C (4 * alpha) * ch07ExpNegX := by
  refine triangular (fun S => S ^ 2) gen (2 * gen)
    (1 + C (4 * alpha) * ch07ExpNegX)
    (mul_ne_zero (by norm_num) gen_ne) ?_ ?_
  · intro F hF
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow, map_add, map_mul,
      hF, constantCoeff_one, constantCoeff_C, exp_const]
    unfold alpha
    ring
  · intro n F G hn hF hG hb
    change coeff n (F ^ 2) - coeff n (G ^ 2) = _
    rw [pow_two, pow_two, coeff_mul_delta hb hb]
    simp only [coeff_zero_eq_constantCoeff_apply, hF, hG]
    ring

def polyEval (S : PS) (p : Polynomial ℚ) : PS :=
  p.eval₂ ((C : K →+* PS).comp (algebraMap ℚ K)) S

lemma polyEval_const (S : PS) (hS : constantCoeff S = gen)
    (p : Polynomial ℚ) :
    constantCoeff (polyEval S p) = algebraMap (Polynomial ℚ) K p := by
  unfold polyEval
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n r =>
    simp [Polynomial.eval₂_monomial, hS, RatFunc.algebraMap_monomial]

lemma rat_const (S : PS) (hS : constantCoeff S = gen) (f : K) :
    constantCoeff (ch07RatSubst S f) = f := by
  change constantCoeff (polyEval S f.num * (polyEval S f.denom)⁻¹) = _
  rw [map_mul, PowerSeries.constantCoeff_inv,
    polyEval_const S hS, polyEval_const S hS]
  simpa only [div_eq_mul_inv] using RatFunc.num_div_denom f

/-- Evaluation of the reduced RatFunc numerator/denominator agrees with
any nonzero polynomial denominator presentation, after multiplication
by the evaluated denominator. -/
lemma rat_mul (S : PS) (hS : constantCoeff S = gen)
    {f : K} {p q : Polynomial ℚ} (hq : q ≠ 0)
    (hf : f = algebraMap (Polynomial ℚ) K p / algebraMap (Polynomial ℚ) K q) :
    ch07RatSubst S f * polyEval S q = polyEval S p := by
  have hcross := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr hf
  have he := congrArg (polyEval S) hcross
  simp only [polyEval, Polynomial.eval₂_mul] at he
  change polyEval S f.num * polyEval S q =
    polyEval S p * polyEval S f.denom at he
  have hd : constantCoeff (polyEval S f.denom) ≠ 0 := by
    rw [polyEval_const S hS]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
  change polyEval S f.num * (polyEval S f.denom)⁻¹ * polyEval S q = _
  calc
    _ = (polyEval S f.num * polyEval S q) * (polyEval S f.denom)⁻¹ := by ring
    _ = (polyEval S p * polyEval S f.denom) * (polyEval S f.denom)⁻¹ := by rw [he]
    _ = polyEval S p := by
      rw [mul_assoc, PowerSeries.mul_inv_cancel _ hd, mul_one]

lemma subst_const (S : PS) (hS : constantCoeff S = gen) (F : PS) :
    constantCoeff (ch07SeriesSubst S F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply (ch07SeriesSubst S F),
    ch07SeriesSubst, coeff_mk]
  simp [Finset.sum_range_succ, coeff_zero_eq_constantCoeff_apply, rat_const S hS]

/-- The diagonal of the coefficient substitution is the identity. -/
lemma subst_delta {S F G : PS} (hS : constantCoeff S = gen)
    {n : ℕ} (hb : Below n F G) :
    coeff n (ch07SeriesSubst S F) - coeff n (ch07SeriesSubst S G) =
      coeff n F - coeff n G := by
  have hs :
      (∑ j ∈ Finset.range n, coeff (n - j) (ch07RatSubst S (coeff j F))) =
      (∑ j ∈ Finset.range n, coeff (n - j) (ch07RatSubst S (coeff j G))) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hb j (Finset.mem_range.mp hj)]
  simp only [ch07SeriesSubst, coeff_mk, Finset.sum_range_succ, Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply, rat_const S hS]
  by_cases hn : n = 0
  · subst n
    simp [rat_const S hS]
  · rw [hs]
    ring

lemma subst_below {S F G : PS} (hS : constantCoeff S = gen)
    {n : ℕ} (hb : Below n F G) :
    Below n (ch07SeriesSubst S F) (ch07SeriesSubst S G) := by
  intro j hj
  have hh := subst_delta hS (n := j) (F := F) (G := G)
    (fun k hk => hb k (lt_trans hk hj))
  rw [hb j hj, sub_self] at hh
  exact sub_eq_zero.mp hh

/-- The existence/uniqueness part of the second conjunct.  In fact, it
uses only the constant coefficient of S, not its square equation. -/
theorem fraction_exists_unique (S : PS) (hS : constantCoeff S = gen) :
    ∃! F : PS, constantCoeff F = c0 ∧
      F + C alpha * ch07ExpNegX * F * ch07SeriesSubst S F = 1 := by
  let B : PS := C alpha * ch07ExpNegX
  have hB0 : constantCoeff B = alpha := by simp [B, exp_const]
  refine triangular (fun F => F + B * F * ch07SeriesSubst S F)
    c0 gen 1 gen_ne ?_ ?_
  · intro F hF
    change coeff 0 (F + B * F * ch07SeriesSubst S F) = coeff 0 (1 : PS)
    simpa only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul,
      hF, hB0, subst_const S hS, constantCoeff_one] using constant_equation
  · intro n F G hn hF hG hb
    have hBB : Below n B B := fun _ _ => rfl
    have hBF := below_mul hBB hb
    have hSF := subst_below hS hb
    have hdBF : coeff n (B * F) - coeff n (B * G) =
        alpha * (coeff n F - coeff n G) := by
      simpa [coeff_zero_eq_constantCoeff_apply, hB0] using
        (coeff_mul_delta hBB hb)
    have h := coeff_mul_delta hBF hSF
    have h0BG : coeff 0 (B * G) = alpha * c0 := by
      simp [coeff_zero_eq_constantCoeff_apply, hB0, hG]
    have h0SF : coeff 0 (ch07SeriesSubst S F) = c0 := by
      rw [coeff_zero_eq_constantCoeff_apply, subst_const S hS, hF]
    rw [hdBF, h0SF, h0BG, subst_delta hS hb] at h
    change coeff n (F + B * F * ch07SeriesSubst S F) -
      coeff n (G + B * G * ch07SeriesSubst S G) = _
    simp only [map_add]
    calc
      _ = (coeff n F - coeff n G) +
          (coeff n (B * F * ch07SeriesSubst S F) -
            coeff n (B * G * ch07SeriesSubst S G)) := by ring
      _ = (1 + 2 * alpha * c0) * (coeff n F - coeff n G) := by
        rw [h]
        ring
      _ = _ := by rw [diagonal_value]

/-- First explicit logarithmic coefficient. -/
theorem log_one (S F : PS) (hS : constantCoeff S = gen)
    (hSq : S ^ 2 = 1 + C (4 * alpha) * ch07ExpNegX)
    (hF : constantCoeff F = c0)
    (hEq : F + C alpha * ch07ExpNegX * F * ch07SeriesSubst S F = 1) :
    ch07FormalLogCoeff F 1 = alpha / gen ^ 2 := by
  have hS1 : coeff 1 S = -(4 * alpha) / (2 * gen) := by
    have h := congrArg (coeff (R := K) 1) hSq
    simp only [pow_two, coeff_one_mul, hS, map_add, PowerSeries.coeff_one,
      Nat.one_ne_zero, if_false, coeff_C_mul, exp_one] at h
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2 : K) ≠ 0) gen_ne)).2
    linear_combination h
  have hP : ch07RatSubst S c0 * (1 + S) = C (2 : K) := by
    let p : Polynomial ℚ := Polynomial.C 2
    let q : Polynomial ℚ := 1 + Polynomial.X
    have hq : q ≠ 0 := by
      dsimp [q]
      rw [add_comm]
      simpa using Polynomial.X_add_C_ne_zero (1 : ℚ)
    have hf : c0 = algebraMap (Polynomial ℚ) K p /
        algebraMap (Polynomial ℚ) K q := by
      simp [c0, p, q, ← RatFunc.algebraMap_eq_C]
    have h := rat_mul S hS hq hf
    simpa [polyEval, p, q, ← RatFunc.algebraMap_eq_C] using h
  have ht : coeff 1 (ch07RatSubst S c0) = -coeff 1 S * c0 / (1 + gen) := by
    have h := congrArg (coeff (R := K) 1) hP
    simp only [coeff_one_mul, map_add, map_one, hS, rat_const S hS,
      coeff_one, coeff_C, Nat.one_ne_zero, if_false, zero_add] at h
    apply (eq_div_iff one_add_gen_ne).2
    linear_combination h
  have hSub1 : coeff 1 (ch07SeriesSubst S F) =
      coeff 1 (ch07RatSubst S c0) + coeff 1 F := by
    rw [ch07SeriesSubst, coeff_mk]
    simp [Finset.sum_range_succ, coeff_zero_eq_constantCoeff_apply,
      hF, rat_const S hS]
  let B : PS := C alpha * ch07ExpNegX
  have hB0 : constantCoeff B = alpha := by simp [B, exp_const]
  have hB1 : coeff 1 B = -alpha := by simp [B, exp_one]
  have he := congrArg (coeff (R := K) 1) hEq
  change coeff 1 (F + B * F * ch07SeriesSubst S F) = coeff 1 (1 : PS) at he
  simp only [map_add, coeff_one_mul, map_mul, hB0, hB1, hF,
    subst_const S hS, hSub1, coeff_one, Nat.one_ne_zero, if_false] at he
  have hlin : gen * coeff 1 F =
      alpha * c0 * (c0 - coeff 1 (ch07RatSubst S c0)) := by
    calc
      _ = (1 + 2 * alpha * c0) * coeff 1 F := by rw [diagonal_value]
      _ = _ := by linear_combination he
  have hf : coeff 1 F = c0 * alpha / gen ^ 2 := by
    apply mul_left_cancel₀ gen_ne
    rw [hlin, ht, hS1]
    unfold alpha c0
    field_simp [gen_ne, one_add_gen_ne] <;> ring
  have hlog : ch07FormalLogCoeff F 1 = coeff 1 F * c0⁻¹ := by
    unfold ch07FormalLogCoeff
    norm_num only [Nat.sub_self, Nat.cast_one, div_one]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul,
      ← coeff_zero_eq_constantCoeff_apply (PowerSeries.derivative K F),
      coeff_derivative, constantCoeff_inv, hF]
    norm_num
  rw [hlog, hf]
  field_simp [c0_ne, gen_ne] <;> ring

/-- Polynomial identity used for the quintic modular flatness argument.
This is an algebraic identity, independent of the analytic jet bridge. -/
theorem quintic_identity (r z : ℝ) (hr : r ^ 2 + r = 1) :
    z * (1 - 2 * z + 4 * z ^ 2 - 3 * z ^ 3 + z ^ 4) -
      r ^ 5 * (1 + 3 * z + 4 * z ^ 2 + 2 * z ^ 3 + z ^ 4) =
        (z - r) ^ 5 := by
  have hr3 : r ^ 3 = 2 * r - 1 := by
    linear_combination (r - 1) * hr
  have hr4 : r ^ 4 = 2 - 3 * r := by
    linear_combination r * hr3 + 2 * hr
  have hr5 : r ^ 5 = 5 * r - 3 := by
    linear_combination r * hr4 - 3 * hr
  linear_combination (-10 * z ^ 3) * hr + (10 * z ^ 2) * hr3 -
    (5 * z) * hr4 - (z ^ 4 + 2 * z ^ 3 + 4 * z ^ 2 + 3 * z) * hr5

end

end FormalFactorsAux


/-! ## Regularity and specialization of rational series

The relation below carries denominator nonvanishing, not just the value
of the totalized rational evaluation. -/
namespace FormalFactorsAux

open PowerSeries
open scoped BigOperators
open Filter Topology Asymptotics Set

noncomputable section

abbrev ev (t : ℝ) : K → ℝ := RatFunc.eval (algebraMap ℚ ℝ) t
abbrev pe (t : ℝ) : Polynomial ℚ →+* ℝ :=
  (Polynomial.aeval t : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom

private theorem pe_apply (t : ℝ) (p : Polynomial ℚ) :
    pe t p = p.eval₂ (algebraMap ℚ ℝ) t := rfl

def Regular (t : ℝ) (f : K) : Prop := pe t f.denom ≠ 0

def V (t : ℝ) (f : K) (v : ℝ) : Prop := Regular t f ∧ ev t f = v

private theorem reg_of_dvd {t : ℝ} {f : K} {p : Polynomial ℚ}
    (h : f.denom ∣ p) (hp : pe t p ≠ 0) : Regular t f := by
  obtain ⟨q,hq⟩ := h
  intro hz
  rw [hq,map_mul,hz,zero_mul] at hp
  exact hp rfl

private theorem v_frac (t : ℝ) (p q : Polynomial ℚ) (hq : pe t q ≠ 0) :
    V t (algebraMap (Polynomial ℚ) K p / algebraMap (Polynomial ℚ) K q)
      (pe t p / pe t q) := by
  let f : K := algebraMap (Polynomial ℚ) K p / algebraMap (Polynomial ℚ) K q
  have hq' : q ≠ 0 := by intro h; simp [h] at hq
  have hr : Regular t f := reg_of_dvd (RatFunc.denom_div_dvd p q) hq
  refine ⟨hr,?_⟩
  have he := (RatFunc.num_mul_eq_mul_denom_iff (x := f) (p := p) (q := q) hq').2 rfl
  have h := congrArg (pe t) he
  simp only [map_mul] at h
  change pe t f.num / pe t f.denom = _
  exact (div_eq_div_iff hr hq).2 h

theorem v_zero (t : ℝ) : V t 0 0 := by simp [V,Regular]
theorem v_one (t : ℝ) : V t 1 1 := by simp [V,Regular]
theorem v_rat (t : ℝ) (r : ℚ) : V t (r:K) (r:ℝ) := by
  have hv : V t (RatFunc.C r) (algebraMap ℚ ℝ r) := by
    constructor
    · change pe t (RatFunc.denom (RatFunc.C r)) ≠ 0
      rw [RatFunc.denom_C, map_one]
      exact one_ne_zero
    · change RatFunc.eval (algebraMap ℚ ℝ) t (RatFunc.C r) = algebraMap ℚ ℝ r
      exact RatFunc.eval_C (f := algebraMap ℚ ℝ) (a := t) (c := r)
  simpa only [← RatFunc.algebraMap_eq_C, eq_ratCast] using hv
theorem v_gen (t : ℝ) : V t gen t := by simp [V,Regular,gen]

theorem V.add {t : ℝ} {f g : K} {a b : ℝ}
    (hf : V t f a) (hg : V t g b) : V t (f+g) (a+b) := by
  refine ⟨reg_of_dvd (RatFunc.denom_add_dvd f g) ?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hf.1 hg.1
  · calc
      ev t (f+g) = ev t f + ev t g :=
        RatFunc.eval_add (f := algebraMap ℚ ℝ) (a := t) hf.1 hg.1
      _ = a+b := congrArg₂ (fun x y : ℝ => x+y) hf.2 hg.2

theorem V.mul {t : ℝ} {f g : K} {a b : ℝ}
    (hf : V t f a) (hg : V t g b) : V t (f*g) (a*b) := by
  refine ⟨reg_of_dvd (RatFunc.denom_mul_dvd f g) ?_,?_⟩
  · rw [map_mul]; exact mul_ne_zero hf.1 hg.1
  · calc
      ev t (f*g) = ev t f * ev t g :=
        RatFunc.eval_mul (f := algebraMap ℚ ℝ) (a := t) hf.1 hg.1
      _ = a*b := congrArg₂ (fun x y : ℝ => x*y) hf.2 hg.2

theorem V.neg {t : ℝ} {f : K} {a : ℝ} (hf : V t f a) :
    V t (-f) (-a) := by
  have h := v_frac t (-f.num) f.denom hf.1
  simp only [map_neg,neg_div,RatFunc.num_div_denom] at h
  change V t (-f) (-(pe t f.num / pe t f.denom)) at h
  rw [show pe t f.num / pe t f.denom=a from hf.2] at h
  exact h

theorem V.sub {t : ℝ} {f g : K} {a b : ℝ}
    (hf : V t f a) (hg : V t g b) : V t (f-g) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem V.inv {t : ℝ} {f : K} {a : ℝ} (hf : V t f a) (ha : a≠0) :
    V t f⁻¹ a⁻¹ := by
  have hn : pe t f.num≠0 := by
    intro h
    have he := hf.2
    change pe t f.num / pe t f.denom=a at he
    rw [h,zero_div] at he
    exact ha he.symm
  have h := v_frac t f.denom f.num hn
  have hK : algebraMap (Polynomial ℚ) K f.denom / algebraMap (Polynomial ℚ) K f.num=f⁻¹ := by
    rw [← inv_div,RatFunc.num_div_denom]
  have hR : pe t f.denom / pe t f.num=a⁻¹ := by
    rw [← inv_div,show pe t f.num / pe t f.denom=a from hf.2]
  rwa [hK,hR] at h

theorem V.div {t : ℝ} {f g : K} {a b : ℝ}
    (hf : V t f a) (hg : V t g b) (hb : b≠0) : V t (f/g) (a/b) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hb)

theorem V.pow {t : ℝ} {f : K} {a : ℝ} (hf : V t f a) (n : ℕ) :
    V t (f^n) (a^n) := by
  induction n with
  | zero => simpa only [pow_zero] using v_one t
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem v_nat (t : ℝ) (n : ℕ) : V t (n:K) (n:ℝ) := by
  induction n with
  | zero => simpa only [Nat.cast_zero] using v_zero t
  | succ n ih => simpa only [Nat.cast_succ] using ih.add (v_one t)

theorem v_sum {ι : Type*} {t : ℝ} {f : ι → K} {g : ι → ℝ}
    (I : Finset ι) (h : ∀ i ∈ I, V t (f i) (g i)) :
    V t (∑ i ∈ I,f i) (∑ i ∈ I,g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using v_zero t
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem v_alpha (t : ℝ) : V t alpha ((t^2-1)/4) := by
  unfold alpha
  simpa only [Nat.cast_ofNat] using
    (((v_gen t).pow 2).sub (v_one t)).div (v_nat t 4) (by norm_num)

theorem v_c0 (t : ℝ) (ht : 0<t) : V t c0 (2/(1+t)) := by
  unfold c0
  simpa only [Nat.cast_ofNat] using
    (v_nat t 2).div ((v_one t).add (v_gen t)) (by positivity)

theorem v_unique {t : ℝ} {f : K} {v w : ℝ} (h : V t f v) (h' : V t f w) :
    v=w := h.2.symm.trans h'.2

abbrev RPS := PowerSeries ℝ

def Rel (t : ℝ) (F : PS) (G : RPS) : Prop :=
  ∀ n, V t (coeff n F) (coeff n G)

def RegularPS (t : ℝ) (F : PS) : Prop := ∀ n, Regular t (coeff n F)

def sp (t : ℝ) (F : PS) : RPS := mk fun n => ev t (coeff n F)

theorem rel_sp {t : ℝ} {F : PS} (h : RegularPS t F) : Rel t F (sp t F) := by
  intro n
  exact ⟨h n,by simp [sp]⟩

private theorem Rel.regular {t : ℝ} {F : PS} {G : RPS} (h : Rel t F G) :
    RegularPS t F := fun n => (h n).1

private theorem Rel.eq_sp {t : ℝ} {F : PS} {G : RPS} (h : Rel t F G) :
    sp t F=G := by
  ext n
  rw [sp,coeff_mk]
  exact (h n).2

private theorem Rel.C {t a b} (h : V t a b) : Rel t (C a) (C b) := by
  intro n
  rw [coeff_C,coeff_C]
  split_ifs
  · exact h
  · exact v_zero t

private theorem rel_one (t : ℝ) : Rel t 1 1 := by
  simpa only [map_one] using (Rel.C (v_one t))

private theorem rel_zero (t : ℝ) : Rel t 0 0 := by
  simpa only [map_zero] using (Rel.C (v_zero t))

private theorem Rel.add {t F G P Q} (h : Rel t F P) (h' : Rel t G Q) :
    Rel t (F+G) (P+Q) := by
  intro n
  simpa only [map_add] using (h n).add (h' n)

private theorem Rel.neg {t F P} (h : Rel t F P) : Rel t (-F) (-P) := by
  intro n
  simpa only [map_neg] using (h n).neg

private theorem Rel.sub {t F G P Q} (h : Rel t F P) (h' : Rel t G Q) :
    Rel t (F-G) (P-Q) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem Rel.mul {t F G P Q} (h : Rel t F P) (h' : Rel t G Q) :
    Rel t (F*G) (P*Q) := by
  intro n
  rw [coeff_mul,coeff_mul]
  exact v_sum _ fun ij _ => (h ij.1).mul (h' ij.2)

private theorem Rel.pow {t F P} (h : Rel t F P) (n : ℕ) : Rel t (F^n) (P^n) := by
  induction n with
  | zero => simpa only [pow_zero] using rel_one t
  | succ n ih => simpa only [pow_succ] using ih.mul h

private theorem Rel.inv {t F P} (h : Rel t F P) (hP : constantCoeff P≠0) :
    Rel t F⁻¹ P⁻¹ := by
  have hc : V t (constantCoeff F) (constantCoeff P) := by
    simpa only [coeff_zero_eq_constantCoeff_apply] using h 0
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [PowerSeries.coeff_inv n F,PowerSeries.coeff_inv n P]
    by_cases hn : n=0
    · simpa only [hn,if_pos] using hc.inv hP
    · rw [if_neg hn,if_neg hn]
      apply (hc.inv hP).neg.mul
      apply v_sum
      intro ij hij
      by_cases hj : ij.2<n
      · rw [if_pos hj,if_pos hj]
        exact (h ij.1).mul (ih _ hj)
      · rw [if_neg hj,if_neg hj]
        exact v_zero t

theorem Rel.derivative {t F P} (h : Rel t F P) :
    Rel t (PowerSeries.derivative K F) (PowerSeries.derivative ℝ P) := by
  intro n
  rw [coeff_derivative,coeff_derivative]
  simpa only [Nat.cast_add,Nat.cast_one] using (h (n+1)).mul (v_nat t (n+1))

private theorem Rel.sum {ι : Type*} {t : ℝ} {F : ι→PS} {P : ι→RPS}
    (I : Finset ι) (h : ∀ i∈I, Rel t (F i) (P i)) :
    Rel t (∑ i∈I,F i) (∑ i∈I,P i) := by
  intro n
  simp only [map_sum]
  exact v_sum _ fun i hi => h i hi n

private theorem rel_exp (t : ℝ) :
    Rel t ch07ExpNegX (mk fun n => (-1:ℝ)^n/(n.factorial:ℝ)) := by
  intro n
  rw [ch07ExpNegX,coeff_mk,coeff_mk]
  exact ((v_one t).neg.pow n).div (v_nat t n.factorial) (by positivity)

private def polyR (G : RPS) (p : Polynomial ℚ) : RPS :=
  p.eval₂ ((C : ℝ→+* RPS).comp (algebraMap ℚ ℝ)) G

private theorem rel_poly {t S G} (h : Rel t S G) (p : Polynomial ℚ) :
    Rel t (polyEval S p) (polyR G p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [polyEval,polyR,Polynomial.eval₂_add] using hp.add hq
  | monomial n r =>
    simpa only [polyEval,polyR,Polynomial.eval₂_monomial,RingHom.comp_apply,eq_ratCast] using
      (Rel.C (v_rat t r)).mul (h.pow n)

private theorem v_poly (t : ℝ) (p : Polynomial ℚ) :
    V t (algebraMap (Polynomial ℚ) K p) (pe t p) := by
  have h := v_frac t p 1 (by
    simpa only [map_one] using (one_ne_zero : (1:ℝ) ≠ 0))
  simpa only [map_one, div_one] using h

private theorem rel_rat {t S G} (hS : constantCoeff S=gen) (h : Rel t S G)
    {f : K} (hf : Regular t f) :
    Rel t (ch07RatSubst S f) (polyR G f.num * (polyR G f.denom)⁻¹) := by
  have hd := rel_poly h f.denom
  have hc : constantCoeff (polyR G f.denom) = pe t f.denom := by
    have hh := hd 0
    rw [coeff_zero_eq_constantCoeff_apply,polyEval_const S hS,
      coeff_zero_eq_constantCoeff_apply] at hh
    exact v_unique hh (v_poly t f.denom)
  change Rel t (polyEval S f.num*(polyEval S f.denom)⁻¹) _
  exact (rel_poly h f.num).mul (hd.inv (by rw [hc]; exact hf))

private theorem reg_subst {t S F} (hS : constantCoeff S=gen)
    (hSr : RegularPS t S) (hFr : RegularPS t F) :
    RegularPS t (ch07SeriesSubst S F) := by
  intro n
  rw [ch07SeriesSubst,coeff_mk]
  exact (v_sum (Finset.range (n+1)) (fun i _ =>
    rel_rat hS (rel_sp hSr) (hFr i) (n-i))).1

private def cut (F : PS) (n : ℕ) : PS := mk fun j => if j<n then coeff j F else 0

private theorem cut_below (F : PS) (n : ℕ) : Below n F (cut F n) := by
  intro j hj
  simp [cut,hj]

private theorem cut_const (F : PS) {n : ℕ} (hn : 0<n) :
    constantCoeff (cut F n)=constantCoeff F := by
  simpa only [coeff_zero_eq_constantCoeff_apply] using (cut_below F n 0 hn).symm

private theorem cut_top (F : PS) (n : ℕ) : coeff n (cut F n)=0 := by
  simp [cut]

private theorem cut_regular {t F n} (h : ∀ j<n,Regular t (coeff j F)) :
    RegularPS t (cut F n) := by
  intro j
  rw [cut,coeff_mk]
  split_ifs with hj
  · exact h j hj
  · exact (v_zero t).1

private theorem fraction_delta (S F G : PS) (hS : constantCoeff S=gen)
    (hF : constantCoeff F=c0) (hG : constantCoeff G=c0)
    {n : ℕ} (hb : Below n F G) :
    coeff n (F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F)-
      coeff n (G+C alpha*ch07ExpNegX*G*ch07SeriesSubst S G)=
        gen*(coeff n F-coeff n G) := by
  let B : PS := C alpha*ch07ExpNegX
  have hB0 : constantCoeff B=alpha := by simp [B,exp_const]
  have hBB : Below n B B := fun _ _ => rfl
  have hBF := below_mul hBB hb
  have hSF := subst_below hS hb
  have hdBF : coeff n (B*F)-coeff n (B*G)=alpha*(coeff n F-coeff n G) := by
    simpa [coeff_zero_eq_constantCoeff_apply,hB0] using coeff_mul_delta hBB hb
  have h := coeff_mul_delta hBF hSF
  have h0BG : coeff 0 (B*G)=alpha*c0 := by simp [coeff_zero_eq_constantCoeff_apply,hB0,hG]
  have h0SF : coeff 0 (ch07SeriesSubst S F)=c0 := by
    rw [coeff_zero_eq_constantCoeff_apply,subst_const S hS,hF]
  rw [hdBF,h0SF,h0BG,subst_delta hS hb] at h
  change coeff n (F+B*F*ch07SeriesSubst S F)-
    coeff n (G+B*G*ch07SeriesSubst S G)=_
  simp only [map_add]
  rw [← diagonal_value]
  linear_combination h

theorem square_regular (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (t : ℝ) (ht : 0<t) :
    RegularPS t S := by
  have hW := (rel_one t).add ((Rel.C ((v_nat t 4).mul (v_alpha t))).mul (rel_exp t))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; rw [coeff_zero_eq_constantCoeff_apply,hS]; exact (v_gen t).1
    · let G := cut S n
      have hb : Below n S G := cut_below S n
      have hG : constantCoeff G=gen := (cut_const S (Nat.pos_of_ne_zero hn)).trans hS
      have hG0 : coeff n G=0 := cut_top S n
      have hrG := rel_sp (cut_regular ih)
      have hd := coeff_mul_delta hb hb
      rw [← pow_two,← pow_two,hSq,hG0,sub_zero,coeff_zero_eq_constantCoeff_apply,
        coeff_zero_eq_constantCoeff_apply,hS,hG] at hd
      have he : coeff n S =
          (coeff n (1+C (4*alpha)*ch07ExpNegX)-coeff n (G^2))/(2*gen) := by
        apply (eq_div_iff (mul_ne_zero (by norm_num) gen_ne)).2
        linear_combination -hd
      rw [he]
      exact (((hW n).sub (hrG.pow 2 n)).div ((v_nat t 2).mul (v_gen t))
        (by positivity : (2:ℝ)*t≠0)).1

theorem fraction_regular (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (t : ℝ) (ht : 0<t) : RegularPS t F := by
  have hrS := square_regular S hS hSq t ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; rw [coeff_zero_eq_constantCoeff_apply,hF]; exact (v_c0 t ht).1
    · let G := cut F n
      have hGr : RegularPS t G := cut_regular ih
      have hG : constantCoeff G=c0 := (cut_const F (Nat.pos_of_ne_zero hn)).trans hF
      have hδ := fraction_delta S F G hS hF hG (cut_below F n)
      rw [hEq,cut_top F n,sub_zero] at hδ
      have he : coeff n F =
          (coeff n (1:PS)-coeff n (G+C alpha*ch07ExpNegX*G*ch07SeriesSubst S G))/gen := by
        apply (eq_div_iff gen_ne).2
        linear_combination -hδ
      have hT := (rel_sp hGr).add
        (((Rel.C (v_alpha t)).mul (rel_exp t)).mul (rel_sp hGr) |>.mul
          (rel_sp (reg_subst hS hrS hGr)))
      rw [he]
      exact (((rel_one t n).sub (hT n)).div (v_gen t) ht.ne').1

private theorem rel_log (t : ℝ) (F : PS) (hF : constantCoeff F=c0)
    (hr : RegularPS t F) (ht : 0<t) (n : ℕ) (hn : n≠0) :
    V t (ch07FormalLogCoeff F n)
      (coeff (n-1) (PowerSeries.derivative ℝ (sp t F)*(sp t F)⁻¹)/(n:ℝ)) := by
  have hf := rel_sp hr
  have hc : constantCoeff (sp t F)=2/(1+t) := by
    have hh := hf 0
    rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hF] at hh
    exact v_unique hh (v_c0 t ht)
  unfold ch07FormalLogCoeff
  exact ((hf.derivative.mul (hf.inv (by rw [hc]; positivity))) (n-1)).div
    (v_nat t n) (by exact_mod_cast hn)

end
end FormalFactorsAux


/-! ## Taylor realization

The use of finite truncations here does not assert convergence of the
formal series in the small variable. -/
namespace FormalFactorsAux
open PowerSeries Filter Topology Asymptotics Set
open scoped BigOperators
open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes.PartI.Chapter07.Entry_7_4_1_Components

noncomputable section

private def tay (f : ℝ→ℝ) : RPS :=
  mk fun n => iteratedDeriv n f 0/(n.factorial:ℝ)

private theorem tay_coeff (f : ℝ→ℝ) (n : ℕ) :
    coeff n (tay f)=iteratedDeriv n f 0/(n.factorial:ℝ) := by simp [tay]

private theorem tay_const (a : ℝ) : tay (fun _ => a)=C a := by
  ext n
  rw [tay_coeff,coeff_C,iteratedDeriv_const]
  by_cases hn : n=0
  · subst n; simp
  · simp [hn]

private theorem tay_at_zero (f : ℝ→ℝ) : constantCoeff (tay f)=f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,tay_coeff]
  simp

private theorem tay_congr {f g : ℝ→ℝ} (h : f =ᶠ[nhds 0] g) : tay f=tay g := by
  ext n
  rw [tay_coeff,tay_coeff,h.iteratedDeriv_eq n]

private theorem tay_add {f g : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    tay (fun x => f x+g x)=tay f+tay g := by
  ext n
  rw [tay_coeff,map_add,tay_coeff,tay_coeff]
  change iteratedDeriv n (f+g) 0/(n.factorial:ℝ)=_
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt,add_div]

private theorem tay_neg (f : ℝ→ℝ) : tay (fun x => -f x)= -tay f := by
  ext n
  rw [tay_coeff,map_neg,tay_coeff,iteratedDeriv_fun_neg,neg_div]

private theorem tay_sub {f g : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    tay (fun x => f x-g x)=tay f-tay g := by
  simpa only [sub_eq_add_neg,tay_neg] using
    (tay_add (f := f) (g := fun x => -g x) hf hg.neg)

private theorem tay_mul {f g : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    tay (fun x => f x*g x)=tay f*tay g := by
  ext n
  rw [tay_coeff,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change iteratedDeriv n (f*g) 0/(n.factorial:ℝ)=_
  rw [iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [tay_coeff]
  have hi' : i≤n := by have := Finset.mem_range.mp hi; omega
  have he : (n.choose i:ℝ)*(i.factorial:ℝ)*((n-i).factorial:ℝ)=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hratio : (n.choose i:ℝ)/(n.factorial:ℝ)=
      1/((i.factorial:ℝ)*((n-i).factorial:ℝ)) := by
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    simpa only [one_mul,mul_assoc] using he
  calc
    _ = ((n.choose i:ℝ)/(n.factorial:ℝ))*
        iteratedDeriv i f 0*iteratedDeriv (n-i) g 0 := by ring
    _ = _ := by rw [hratio]; ring

private theorem tay_pow {f : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    tay (fun x => f x^n)=tay f^n := by
  induction n with
  | zero => simpa only [pow_zero,map_one] using tay_const 1
  | succ n ih =>
    simp only [pow_succ]
    rw [tay_mul (f := fun x => f x^n) (g := f) (hf.pow n) hf,ih]

private theorem tay_inv {f : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (hn : f 0≠0) :
    tay (fun x => (f x)⁻¹)=(tay f)⁻¹ := by
  have hc : constantCoeff (tay f)≠0 := by rw [tay_at_zero]; exact hn
  have ht : tay f*tay (fun x => (f x)⁻¹)=1 := by
    have h1 : (1:RPS)=tay (fun _ => (1:ℝ)) := by rw [tay_const,map_one]
    rw [← tay_mul (f := f) (g := fun x => (f x)⁻¹) hf (hf.inv hn),h1]
    apply tay_congr
    filter_upwards [hf.continuousAt.tendsto.eventually (eventually_ne_nhds hn)] with x hx
    exact mul_inv_cancel₀ hx
  have hn' : tay f≠0 := by intro h; rw [h,map_zero] at hc; exact hc rfl
  apply mul_left_cancel₀ hn'
  rw [ht,PowerSeries.mul_inv_cancel _ hc]

private theorem tay_div {f g : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hn : g 0≠0) : tay (fun x => f x/g x)=tay f*(tay g)⁻¹ := by
  simp only [div_eq_mul_inv]
  rw [tay_mul (f := f) (g := fun x => (g x)⁻¹) hf (hg.inv hn),tay_inv hg hn]

private theorem tay_xpow (i : ℕ) : tay (fun x => x^i)=(PowerSeries.X:RPS)^i := by
  ext n
  rw [tay_coeff,coeff_X_pow,iteratedDeriv_fun_pow_zero]
  by_cases h : n=i
  · subst n; simp [Nat.factorial_ne_zero]
  · simp [h]

private theorem tay_exp (c : ℝ) :
    tay (fun x => Real.exp (c*x))=mk (fun n => c^n/(n.factorial:ℝ)) := by
  ext n
  rw [tay_coeff,coeff_mk,_root_.iteratedDeriv_exp_const_mul]
  simp

private theorem tay_exp_neg :
    tay (fun x => Real.exp (-x))=mk (fun n => (-1:ℝ)^n/(n.factorial:ℝ)) := by
  simpa only [neg_one_mul] using tay_exp (-1)

private theorem tay_sum {ι : Type*} (I : Finset ι) (f : ι→ℝ→ℝ)
    (hf : ∀ i∈I,AnalyticAt ℝ (f i) 0) :
    tay (fun x => ∑ i∈I,f i x)=∑ i∈I,tay (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using tay_const 0
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [tay_add (hf i (Finset.mem_insert_self _ _))
      (I.analyticAt_fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))]

private theorem poly_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E→ℝ} {z : E} (hf : AnalyticAt ℝ f z) (p : Polynomial ℚ) :
    AnalyticAt ℝ (fun x => pe (f x) p) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    change AnalyticAt ℝ ((fun x => pe (f x) p) + (fun x => pe (f x) q)) z
    exact hp.add hq
  | monomial n r =>
    simpa only [pe_apply,Polynomial.eval₂_monomial] using!
      (analyticAt_const (v := algebraMap ℚ ℝ r)).mul (hf.pow n)

private theorem ev_analytic {t : ℝ} {f : K} (hf : Regular t f) :
    AnalyticAt ℝ (fun x : ℝ => ev x f) t := by
  change AnalyticAt ℝ (fun x : ℝ => pe x f.num / pe x f.denom) t
  exact (poly_analytic analyticAt_id f.num).div (poly_analytic analyticAt_id f.denom) hf

private theorem tay_poly {f : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (p : Polynomial ℚ) :
    tay (fun x => pe (f x) p)=polyR (tay f) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,polyR,Polynomial.eval₂_add] at hp hq ⊢
    rw [tay_add (poly_analytic hf p) (poly_analytic hf q),hp,hq]
  | monomial n r =>
    simp only [pe_apply,Polynomial.eval₂_monomial,polyR,RingHom.comp_apply]
    rw [tay_mul (f := fun _ : ℝ => algebraMap ℚ ℝ r)
      (g := fun x => f x^n) analyticAt_const (hf.pow n),tay_const,tay_pow hf]

def par (t : ℝ) : ℝ := (t^2-1)/4
def shift (t x : ℝ) : ℝ := Real.sqrt (1+(t^2-1)*Real.exp (-x))
def leadR (t : ℝ) : ℝ := 2/(1+t)

theorem shift_zero (t : ℝ) (ht : 0≤t) : shift t 0=t := by
  unfold shift
  rw [neg_zero,Real.exp_zero,mul_one,show 1+(t^2-1)=t^2 by ring,Real.sqrt_sq ht]

theorem shift_analytic (t x : ℝ) (h : 0<1+(t^2-1)*Real.exp (-x)) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => shift z.1 z.2) (t,x) := by
  let f : ℝ×ℝ→ℝ := fun z => 1+(z.1^2-1)*Real.exp (-z.2)
  have hf : AnalyticAt ℝ f (t,x) :=
    (analyticAt_const (v := (1:ℝ))).add
      (((analyticAt_fst.pow 2).sub analyticAt_const).mul (analyticAt_snd.neg.rexp'))
  have hl : AnalyticAt ℝ (fun z => Real.log (f z)) (t,x) :=
    AnalyticAt.comp (f := f) (x := (t,x)) (analyticAt_log h) hf
  have he := (hl.mul (analyticAt_const (v := (1/2:ℝ)))).rexp'
  apply he.congr
  filter_upwards [hf.continuousAt.tendsto.eventually (eventually_gt_nhds h)] with z hz
  change Real.exp (Real.log (f z)*(1/2:ℝ))=Real.sqrt (f z)
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hz]

private theorem shift_slice_analytic (t : ℝ) (ht : 0<t) :
    AnalyticAt ℝ (shift t) 0 := by
  have h : 0<1+(t^2-1)*Real.exp (-(0:ℝ)) := by
    rw [neg_zero,Real.exp_zero,mul_one,show 1+(t^2-1)=t^2 by ring]
    exact pow_pos ht 2
  exact (shift_analytic t 0 h).along_snd

private theorem shift_square (t : ℝ) (ht : 0<t) :
    (tay (shift t))^2=1+C (t^2-1)*tay (fun x => Real.exp (-x)) := by
  rw [← tay_pow (shift_slice_analytic t ht) 2]
  have h : (fun x => shift t x^2) =ᶠ[nhds 0]
      (fun x => 1+(t^2-1)*Real.exp (-x)) := by
    have hpos : 0<1+(t^2-1)*Real.exp (-(0:ℝ)) := by
      rw [neg_zero,Real.exp_zero,mul_one,show 1+(t^2-1)=t^2 by ring]
      exact pow_pos ht 2
    have hc : Continuous (fun x : ℝ => 1+(t^2-1)*Real.exp (-x)) := by fun_prop
    filter_upwards [hc.continuousAt.tendsto.eventually (eventually_gt_nhds hpos)] with x hx
    exact Real.sq_sqrt hx.le
  have hE : AnalyticAt ℝ (fun x : ℝ => Real.exp (-x)) 0 := analyticAt_id.neg.rexp'
  have hM : AnalyticAt ℝ (fun x : ℝ => (t^2-1)*Real.exp (-x)) 0 :=
    analyticAt_const.mul hE
  rw [tay_congr h,tay_add (f := fun _ : ℝ => (1:ℝ))
    (g := fun x => (t^2-1)*Real.exp (-x)) analyticAt_const hM,
    tay_mul (f := fun _ : ℝ => t^2-1) (g := fun x => Real.exp (-x)) analyticAt_const hE]
  simp only [tay_const,map_one]

private theorem rel_shift (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (t : ℝ) (ht : 0<t) : Rel t S (tay (shift t)) := by
  have h := rel_sp (square_regular S hS hSq t ht)
  have hc : constantCoeff (sp t S)=t := by
    have hh := h 0
    rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hS] at hh
    exact v_unique hh (v_gen t)
  have hA : V t (4*alpha) (t^2-1) := by
    convert (v_nat t 4).mul (v_alpha t) using 1 <;> ring
  have hW := (rel_one t).add ((Rel.C hA).mul (rel_exp t))
  rw [← tay_exp_neg] at hW
  have hS' := h.pow 2
  rw [hSq] at hS'
  have he : (sp t S)^2=(tay (shift t))^2 := by
    rw [← hS'.eq_sp, hW.eq_sp,shift_square t ht]
  have hprod : (sp t S-tay (shift t))*(sp t S+tay (shift t))=0 := by
    linear_combination he
  have hplus : sp t S+tay (shift t)≠0 := by
    intro hz
    have hh := congrArg (constantCoeff (R:=ℝ)) hz
    rw [map_add,hc,tay_at_zero,shift_zero t ht.le,map_zero] at hh
    linarith
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hplus)
  rwa [heq] at h

private theorem rel_rat_tay (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (t : ℝ) (ht : 0<t) (f : K) (hf : Regular t f) :
    Rel t (ch07RatSubst S f) (tay (fun x => ev (shift t x) f)) := by
  have h := rel_rat hS (rel_shift S hS hSq t ht) hf
  have hsh := shift_slice_analytic t ht
  have hn : pe (shift t 0) f.denom≠0 := by rwa [shift_zero t ht.le]
  change Rel t (ch07RatSubst S f)
    (tay (fun x => pe (shift t x) f.num/pe (shift t x) f.denom))
  rw [tay_div (poly_analytic hsh f.num) (poly_analytic hsh f.denom) hn,
    tay_poly hsh,tay_poly hsh]
  exact h

def app (F : PS) (N : ℕ) (t x : ℝ) : ℝ :=
  ∑ i∈Finset.range (N+1),ev t (coeff i F)*x^i

theorem app_analytic (F : PS) (N : ℕ)
    (hr : ∀ t>0,RegularPS t F) (t x : ℝ) (ht : 0<t) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => app F N z.1 z.2) (t,x) := by
  unfold app
  apply Finset.analyticAt_fun_sum
  intro i hi
  have hE : AnalyticAt ℝ (fun z : ℝ×ℝ => ev z.1 (coeff i F)) (t,x) :=
    AnalyticAt.comp (f := fun z : ℝ×ℝ => z.1) (x := (t,x))
      (ev_analytic (hr t ht i)) analyticAt_fst
  exact hE.mul (analyticAt_snd.pow i)

def defectR (F : PS) (N : ℕ) (z : ℝ×ℝ) : ℝ :=
  app F N z.1 z.2*(1+par z.1*Real.exp (-z.2)*app F N (shift z.1 z.2) z.2)-1

theorem defect_analytic (F : PS) (N : ℕ)
    (hr : ∀ t>0,RegularPS t F) (t x : ℝ) (ht : 0<t)
    (hs : 0<1+(t^2-1)*Real.exp (-x)) :
    AnalyticAt ℝ (defectR F N) (t,x) := by
  have hA := app_analytic F N hr t x ht
  have hS := shift_analytic t x hs
  have hB := AnalyticAt.comp₂ (h := fun z : ℝ×ℝ => app F N z.1 z.2)
    (app_analytic F N hr (shift t x) x (Real.sqrt_pos.2 hs)) hS analyticAt_snd
  have hp : AnalyticAt ℝ (fun z : ℝ×ℝ => par z.1) (t,x) := by
    unfold par
    exact ((analyticAt_fst.pow 2).sub analyticAt_const).div analyticAt_const (by norm_num)
  exact (hA.mul (analyticAt_const.add ((hp.mul analyticAt_snd.neg.rexp').mul hB))).sub
    analyticAt_const

private def RelBelow (t : ℝ) (N : ℕ) (F : PS) (G : RPS) : Prop :=
  ∀ n<N,V t (coeff n F) (coeff n G)

private theorem Rel.below {t F G} (h : Rel t F G) (N : ℕ) :
    RelBelow t N F G := fun n _ => h n

private theorem RelBelow.add {t N F G P Q} (h : RelBelow t N F P)
    (h' : RelBelow t N G Q) : RelBelow t N (F+G) (P+Q) := by
  intro n hn
  simpa only [map_add] using (h n hn).add (h' n hn)

private theorem RelBelow.sub {t N F G P Q} (h : RelBelow t N F P)
    (h' : RelBelow t N G Q) : RelBelow t N (F-G) (P-Q) := by
  intro n hn
  simpa only [map_sub] using (h n hn).sub (h' n hn)

private theorem RelBelow.mul {t N F G P Q} (h : RelBelow t N F P)
    (h' : RelBelow t N G Q) : RelBelow t N (F*G) (P*Q) := by
  intro n hn
  rw [coeff_mul,coeff_mul]
  apply v_sum
  intro ij hij
  have he : ij.1+ij.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  exact (h ij.1 (by omega)).mul (h' ij.2 (by omega))

private theorem app_tay (F : PS) (N : ℕ) (t : ℝ) (hr : RegularPS t F) :
    RelBelow t (N+1) F (tay (app F N t)) := by
  have he : tay (app F N t)=
      ∑ i∈Finset.range (N+1), C (ev t (coeff i F))*(PowerSeries.X:RPS)^i := by
    unfold app
    rw [tay_sum (Finset.range (N+1)) (fun i x => ev t (coeff i F)*x^i)
      (fun i _ => analyticAt_const.mul (analyticAt_id.pow i))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [tay_mul (f := fun _ : ℝ => ev t (coeff i F)) (g := fun x : ℝ => x^i)
      analyticAt_const (analyticAt_id.pow i),tay_const,tay_xpow]
  intro n hn
  rw [he,map_sum]
  simp only [coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single n]
  · rw [if_pos rfl,mul_one]
    exact ⟨hr n,rfl⟩
  · intro i hi hne
    rw [if_neg (Ne.symm hne),mul_zero]
  · intro hbad
    exact (hbad (Finset.mem_range.mpr hn)).elim

private theorem shifted_app_tay (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (N : ℕ) (t : ℝ) (ht : 0<t) (hr : RegularPS t F) :
    RelBelow t (N+1) (ch07SeriesSubst S F)
      (tay (fun x => app F N (shift t x) x)) := by
  have ha (i : ℕ) : AnalyticAt ℝ (fun x => ev (shift t x) (coeff i F)) 0 := by
    have h := ev_analytic (hr i)
    have h' : AnalyticAt ℝ (fun y => ev y (coeff i F)) (shift t 0) := by
      rwa [shift_zero t ht.le]
    exact h'.comp (shift_slice_analytic t ht)
  have he : tay (fun x => app F N (shift t x) x)=
      ∑ i∈Finset.range (N+1),
        tay (fun x => ev (shift t x) (coeff i F))*(PowerSeries.X:RPS)^i := by
    unfold app
    rw [tay_sum (Finset.range (N+1)) (fun i x => ev (shift t x) (coeff i F)*x^i)
      (fun i _ => (ha i).mul (analyticAt_id.pow i))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [tay_mul (f := fun x => ev (shift t x) (coeff i F)) (g := fun x : ℝ => x^i)
      (ha i) (analyticAt_id.pow i),tay_xpow]
  intro n hn
  rw [he,map_sum,ch07SeriesSubst,coeff_mk]
  simp only [coeff_mul_X_pow']
  have hs : (∑ i∈Finset.range (N+1),
      if i≤n then coeff (n-i) (tay (fun x => ev (shift t x) (coeff i F))) else 0)=
      ∑ i∈Finset.range (n+1),coeff (n-i) (tay (fun x => ev (shift t x) (coeff i F))) := by
    calc
      _ = ∑ i∈Finset.range (n+1),
          if i≤n then coeff (n-i) (tay (fun x => ev (shift t x) (coeff i F))) else 0 := by
        symm
        apply Finset.sum_subset
        · exact Finset.range_mono (by omega)
        · intro i hi hni
          rw [if_neg (by
            intro h; exact hni (Finset.mem_range.mpr (by omega)))]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [if_pos (by have := Finset.mem_range.mp hi; omega)]
  rw [hs]
  exact v_sum _ fun i _ => rel_rat_tay S hS hSq t ht (coeff i F) (hr i) (n-i)

theorem defect_jet_zero (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (N j : ℕ) (hj : j≤N) (t : ℝ) (ht : 0<t) :
    iteratedDeriv j (fun x => defectR F N (t,x)) 0=0 := by
  have hr := fraction_regular S F hS hSq hF hEq t ht
  have hP := app_tay F N t hr
  have hT := shifted_app_tay S F hS hSq N t ht hr
  have hE := (rel_exp t).below (N+1)
  rw [← tay_exp_neg] at hE
  have hA := (Rel.C (v_alpha t)).below (N+1)
  have hone := (rel_one t).below (N+1)
  have h := (hP.mul (hone.add ((hA.mul hE).mul hT))).sub hone
  have hAlg : F*(1+C alpha*ch07ExpNegX*ch07SeriesSubst S F)-1=0 := by
    linear_combination hEq
  rw [hAlg] at h
  have hPana : AnalyticAt ℝ (app F N t) 0 :=
    (app_analytic F N (fun u hu => fraction_regular S F hS hSq hF hEq u hu) t 0 ht).along_snd
  have hTana : AnalyticAt ℝ (fun x => app F N (shift t x) x) 0 := by
    exact AnalyticAt.comp₂ (h := fun z : ℝ×ℝ => app F N z.1 z.2)
      (app_analytic F N (fun u hu => fraction_regular S F hS hSq hF hEq u hu)
        (shift t 0) 0 (by rw [shift_zero t ht.le]; exact ht))
      (shift_slice_analytic t ht) analyticAt_id
  have hQana : AnalyticAt ℝ (fun x : ℝ => par t*Real.exp (-x)) 0 :=
    analyticAt_const.mul (analyticAt_id.neg.rexp')
  have hEana : AnalyticAt ℝ (fun x : ℝ => Real.exp (-x)) 0 :=
    analyticAt_id.neg.rexp'
  have hQTana : AnalyticAt ℝ (fun x : ℝ => par t*Real.exp (-x)*app F N (shift t x) x) 0 :=
    hQana.mul hTana
  have hSumana : AnalyticAt ℝ
      (fun x : ℝ => 1+par t*Real.exp (-x)*app F N (shift t x) x) 0 :=
    analyticAt_const.add hQTana
  have hProdana : AnalyticAt ℝ
      (fun x : ℝ => app F N t x*(1+par t*Real.exp (-x)*app F N (shift t x) x)) 0 :=
    hPana.mul hSumana
  have hD : tay (fun x => defectR F N (t,x))=
      tay (app F N t)*(1+C (par t)*tay (fun x => Real.exp (-x))*
        tay (fun x => app F N (shift t x) x))-1 := by
    unfold defectR
    change tay (fun x => app F N t x*(1+par t*Real.exp (-x)*app F N (shift t x) x)-1)=_
    rw [tay_sub (f := fun x => app F N t x*(1+par t*Real.exp (-x)*app F N (shift t x) x))
      (g := fun _ : ℝ => (1:ℝ)) hProdana analyticAt_const,
      tay_mul (f := app F N t)
        (g := fun x => 1+par t*Real.exp (-x)*app F N (shift t x) x) hPana hSumana,
      tay_add (f := fun _ : ℝ => (1:ℝ))
        (g := fun x => par t*Real.exp (-x)*app F N (shift t x) x) analyticAt_const hQTana,
      tay_mul (f := fun x => par t*Real.exp (-x))
        (g := fun x => app F N (shift t x) x) hQana hTana,
      tay_mul (f := fun _ : ℝ => par t) (g := fun x => Real.exp (-x))
        analyticAt_const hEana]
    simp only [tay_const,map_one]
  have hv := h j (by omega)
  change V t (coeff j (0:PS)) (coeff j
    (tay (app F N t)*(1+C (par t)*tay (fun x => Real.exp (-x))*
        tay (fun x => app F N (shift t x) x))-1)) at hv
  rw [map_zero,← hD,tay_coeff] at hv
  have he := v_unique hv (v_zero t)
  exact (div_eq_zero_iff.mp he).resolve_right (by positivity)

end
end FormalFactorsAux


/-! ## Uniform error on the positive-parameter orbit -/
namespace FormalFactorsAux
open PowerSeries Filter Topology Asymptotics Set
open scoped BigOperators
open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes.PartI.Chapter07.Entry_7_4_1_Components

noncomputable section

private abbrev g5 : ℝ := Real.sqrt 5
private theorem g5_sq : g5^2=5 := Real.sq_sqrt (by norm_num)
private theorem g5_pos : 0<g5 := Real.sqrt_pos.2 (by norm_num)
private theorem g5_bounds : 1<g5 ∧ g5<5/2 := by
  constructor
  · calc
      (1:ℝ)=Real.sqrt 1 := Real.sqrt_one.symm
      _ < g5 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc
      g5 < Real.sqrt ((5/2:ℝ)^2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = _ := Real.sqrt_sq (by norm_num)

private theorem par_mem {t : ℝ} (ht : t∈Icc 1 g5) :
    par t∈Icc 0 1 := by
  have ht0 : 0≤t := by linarith [ht.1]
  have h1 : (1:ℝ) ≤ t^2 := by
    simpa only [one_pow] using (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) ht.1 2)
  have h2 := pow_le_pow_left₀ ht0 ht.2 2
  rw [g5_sq] at h2
  unfold par
  exact ⟨by linarith,by linarith⟩

private theorem shift_mem {t x : ℝ} (ht : t∈Icc 1 g5) (hx : 0≤x) :
    shift t x∈Icc 1 g5 := by
  have hp := par_mem ht
  have h : 0≤t^2-1 := by unfold par at hp; linarith [hp.1]
  have h' : t^2-1≤4 := by unfold par at hp; linarith [hp.2]
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have he0 := (Real.exp_pos (-x)).le
  have hh : 1≤1+(t^2-1)*Real.exp (-x) :=
    le_add_of_nonneg_right (mul_nonneg h he0)
  have hk : 1+(t^2-1)*Real.exp (-x)≤5 := by
    have hh := mul_le_mul h' he he0 (by norm_num : (0:ℝ)≤4)
    linarith
  refine ⟨?_,?_⟩
  · change 1 ≤ Real.sqrt (1+(t^2-1)*Real.exp (-x))
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  · change Real.sqrt (1+(t^2-1)*Real.exp (-x)) ≤ Real.sqrt 5
    exact Real.sqrt_le_sqrt hk

private theorem par_shift {t x : ℝ} (ht : t∈Icc 1 g5) :
    par (shift t x)=par t*Real.exp (-x) := by
  have hp := par_mem ht
  have h : 0≤t^2-1 := by unfold par at hp; linarith [hp.1]
  unfold par shift
  rw [Real.sq_sqrt (by positivity)]
  ring

theorem app_zero (F : PS) (N : ℕ) (hF : constantCoeff F=c0)
    (t : ℝ) (ht : 0<t) : app F N t 0=leadR t := by
  unfold app
  rw [Finset.sum_eq_single 0]
  · rw [pow_zero,mul_one,coeff_zero_eq_constantCoeff_apply,hF]
    exact (v_c0 t ht).2
  · intro i hi hne
    rw [zero_pow hne,mul_zero]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

theorem uniform_eventually {J : Set ℝ} (hJ : IsCompact J)
    {P : ℝ×ℝ→Prop} (h : ∀ b∈J,∀ᶠ z in nhds (b,(0:ℝ)),P z) :
    ∀ᶠ x in nhds (0:ℝ),∀ b∈J,P (b,x) := by
  have hp : ∀ᶠ z in (𝓝ˢ J) ×ˢ nhds (0:ℝ),P z := by
    change {z : ℝ×ℝ | P z} ∈ (𝓝ˢ J) ×ˢ nhds (0:ℝ)
    refine hJ.mem_nhdsSet_prod_of_forall ?_
    intro b hb
    rw [← nhds_prod_eq]
    change ∀ᶠ z in nhds (b,(0:ℝ)), P z
    exact h b hb
  obtain ⟨pa,ha,pb,hb,hp⟩ := Filter.eventually_prod_iff.mp hp
  exact hb.mono fun x hx b hb' =>
    hp ((eventually_nhdsSet_iff_forall.mp ha b hb').self_of_nhds) hx

private theorem app_uniform (F : PS) (N : ℕ) (hF : constantCoeff F=c0)
    (hr : ∀ t>0,RegularPS t F) :
    ∀ᶠ x in atZeroPos,∀ t∈Icc 1 g5,
      0≤app F N t x ∧ app F N t x≤2 ∧ par t*app F N t x≤3/4 := by
  apply (uniform_eventually (J := Icc 1 g5) isCompact_Icc
    (P := fun z => 0≤app F N z.1 z.2 ∧ app F N z.1 z.2≤2 ∧
      par z.1*app F N z.1 z.2≤3/4) ?_).filter_mono nhdsWithin_le_nhds
  intro t ht
  have ht0 : 0<t := by linarith [ht.1]
  have hlead : 0<leadR t := by unfold leadR; positivity
  have hlt : leadR t<2 := by
    unfold leadR
    apply (div_lt_iff₀ (by positivity : 0<1+t)).2
    linarith
  have hp : par t*leadR t<3/4 := by
    have he : par t*leadR t=(t-1)/2 := by
      unfold par leadR
      field_simp [show 1+t≠0 by positivity] <;> ring
    rw [he]
    linarith [ht.2,g5_bounds.2]
  have h := (app_analytic F N hr t 0 ht0).continuousAt.tendsto
  have hp' : ContinuousAt (fun z : ℝ×ℝ => par z.1) (t,0) := by unfold par; fun_prop
  have hmul := hp'.tendsto.mul h
  rw [app_zero F N hF t ht0] at h hmul
  filter_upwards [h.eventually (eventually_gt_nhds hlead),
    h.eventually (eventually_lt_nhds hlt),hmul.eventually (eventually_lt_nhds hp)] with z hz hw hv
  exact ⟨hz.le,hw.le,hv.le⟩

def xjet (f : ℝ×ℝ→ℝ) : ℕ→(ℝ×ℝ→ℝ)
  | 0 => f
  | n+1 => fun z => fderiv ℝ (xjet f n) z (0,1)

theorem xjet_analytic {f : ℝ×ℝ→ℝ} {z : ℝ×ℝ}
    (hf : AnalyticAt ℝ f z) (n : ℕ) : AnalyticAt ℝ (xjet f n) z := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    change AnalyticAt ℝ (fun w => fderiv ℝ (xjet f n) w (0,1)) z
    have he := (ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ×ℝ)).analyticAt
      (fderiv ℝ (xjet f n) z)
    exact AnalyticAt.comp (f := fderiv ℝ (xjet f n)) he ih.fderiv

theorem xjet_eq (n : ℕ) {f : ℝ×ℝ→ℝ} (b x : ℝ)
    (hf : AnalyticAt ℝ f (b,x)) :
    iteratedDeriv n (fun y : ℝ => f (b,y)) x=xjet f n (b,x) := by
  induction n generalizing x with
  | zero => simp [xjet]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hc : ContinuousAt (fun y : ℝ => (b,y)) x := by fun_prop
    have hev := hc.tendsto.eventually hf.eventually_analyticAt
    have he : iteratedDeriv n (fun y : ℝ => f (b,y)) =ᶠ[nhds x]
        (fun y : ℝ => xjet f n (b,y)) := hev.mono fun y hy => ih y hy
    rw [he.deriv_eq]
    have hp : HasDerivAt (fun y : ℝ => (b,y)) (0,1) x :=
      (hasDerivAt_const x b).prodMk (hasDerivAt_id x)
    exact (HasFDerivAt.comp_hasDerivAt x
      ((xjet_analytic hf n).differentiableAt.hasFDerivAt) hp).deriv

theorem defect_uniform (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1) (N : ℕ) :
    ∃ M : ℝ,0≤M ∧ ∀ t∈Icc 1 g5,∀ x∈Icc (0:ℝ) 1,
      |defectR F N (t,x)|≤M*x^(N+1) := by
  let J : Set (ℝ×ℝ) := Icc 1 g5 ×ˢ Icc (0:ℝ) 1
  have hJ : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hr (t : ℝ) (ht : 0<t) := fraction_regular S F hS hSq hF hEq t ht
  have ha : ∀ z∈J, AnalyticAt ℝ (defectR F N) z := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have hp := par_mem ht
    apply defect_analytic F N hr t x (by linarith [ht.1])
    have h : 0≤t^2-1 := by unfold par at hp; linarith [hp.1]
    positivity
  have hc : ContinuousOn (xjet (defectR F N) (N+1)) J :=
    fun z hz => (xjet_analytic (ha z hz) (N+1)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hJ.exists_bound_of_continuousOn hc
  refine ⟨max M 0/(N.factorial:ℝ),by positivity,?_⟩
  intro t ht x hx
  let f : ℝ→ℝ := fun y => defectR F N (t,y)
  have hf (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : ContDiffAt ℝ (N+1) f y :=
    (ha (t,y) ⟨ht,hy⟩).along_snd.contDiffAt
  have hfo : ContDiffOn ℝ (N+1) f (Icc (0:ℝ) 1) :=
    fun y hy => (hf y hy).contDiffWithinAt
  have h0 : (0:ℝ)∈Icc 0 1 := by norm_num
  have hu : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hzero (j : ℕ) (hj : j≤N) :
      iteratedDerivWithin j f (Icc (0:ℝ) 1) 0=0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf 0 h0).of_le (by exact_mod_cast Nat.le_succ_of_le hj)) h0]
    exact defect_jet_zero S F hS hSq hF hEq N j hj t (by linarith [ht.1])
  have hpoly : taylorWithinEval f N (Icc (0:ℝ) 1) 0 x=0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (by have := Finset.mem_range.mp hj; omega)]
    simp
  have hbound (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (N+1) f (Icc (0:ℝ) 1) y‖ ≤ max M 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf y hy) hy]
    rw [show iteratedDeriv (N+1) f y=xjet (defectR F N) (N+1) (t,y) from
      xjet_eq _ t y (ha (t,y) ⟨ht,hy⟩)]
    exact (hM (t,y) ⟨ht,hy⟩).trans (le_max_left _ _)
  have he := taylor_mean_remainder_bound (n := N) (by norm_num : (0:ℝ)≤1) hfo hx hbound
  simp only [hpoly,sub_zero,Real.norm_eq_abs] at he
  change |f x|≤_
  calc
    _ ≤ max M 0*x^(N+1)/(N.factorial:ℝ) := he
    _ = _ := by ring

private theorem R_zero (x : ℝ) : R 0 x=1 := by
  have ht (n k : ℕ) : tail 0 x n k=1 := by cases n <;> simp [tail]
  unfold R
  simp only [ht,div_one]
  exact tendsto_const_nhds.limUnder_eq

private theorem R_tendsto (a x : ℝ) (ha : 0<a) (hx : 0<x) :
    Tendsto (fun n => 1/tail a x n 0) atTop (nhds (R a x)) := by
  obtain ⟨v,hv⟩ := R_converges a x ha hx
  rw [R,hv.limUnder_eq]
  exact hv

private theorem R_bounds (a x : ℝ) (ha : 0≤a) (hx : 0<x) :
    0<R a x ∧ R a x≤1 := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,R_zero]; norm_num
  · have ht := R_tendsto a x h hx
    have hl : 1/(1+a*Real.exp (-x))≤R a x :=
      ge_of_tendsto' ht fun n =>
        (RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas.approx741_bounds a x h n).1
    exact ⟨lt_of_lt_of_le (by positivity) hl,le_of_tendsto' ht fun n =>
      (RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas.approx741_bounds a x h n).2⟩

private theorem R_product (a x : ℝ) (ha : 0≤a) (hx : 0<x) :
    R a x*(1+a*Real.exp (-x)*R (a*Real.exp (-x)) x)=1 := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,R_zero,zero_mul,zero_mul,add_zero,mul_one]
  · have hh := R_functional_equation a x h hx (R_converges a x h hx)
      (R_converges _ x (mul_pos h (Real.exp_pos _)) hx)
    have hp := (R_bounds (a*Real.exp (-x)) x (by positivity) hx).1
    exact (eq_div_iff (by positivity : 1+a*Real.exp (-x)*R (a*Real.exp (-x)) x≠0)).1 hh

private lemma p741orbit_bound (q D K : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hD : 0 ≤ D)
    (E : ℕ → ℝ) (hK : ∀ n, E n ≤ K)
    (hstep : ∀ n, E n ≤ q*E (n+1)+D) : E 0 ≤ D/(1-q) := by
  have hq : 0 < 1-q := by linarith
  have key : ∀ n m : ℕ, E m ≤ q^n*K + D/(1-q) := by
    intro n
    induction n with
    | zero =>
        intro m
        have := div_nonneg hD hq.le
        simp only [pow_zero, one_mul]
        linarith [hK m]
    | succ n ih =>
        intro m
        have h1 := hstep m
        have h2 := mul_le_mul_of_nonneg_left (ih (m+1)) hq0
        have h3 : q*(q^n*K+D/(1-q))+D = q^(n+1)*K+D/(1-q) := by
          field_simp [hq.ne'] <;> ring
        linarith
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const K).add_const (D/(1-q))
  exact ge_of_tendsto' (by simpa using ht) (fun n => key n 0)

private theorem approximation_error (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (N : ℕ) (t : ℝ) (ht : t∈Icc 1 g5) :
    (fun x => R (par t) x-app F N t x)=O[atZeroPos] (fun x : ℝ => x^(N+1)) := by
  obtain ⟨M,hM0,hM⟩ := defect_uniform S F hS hSq hF hEq N
  have hr (u : ℝ) (hu : 0<u) := fraction_regular S F hS hSq hF hEq u hu
  refine IsBigO.of_bound (4*M) ?_
  filter_upwards [app_uniform F N hF hr,
    (show Ioc (0:ℝ) 1∈atZeroPos from Ioc_mem_nhdsGT (by norm_num))] with x hA hx
  let b : ℕ→ℝ := Nat.rec t (fun _ u => shift u x)
  have hb0 : b 0=t := rfl
  have hbs (j : ℕ) : b (j+1)=shift (b j) x := rfl
  have hb (j : ℕ) : b j∈Icc 1 g5 := by
    induction j with
    | zero => exact ht
    | succ j ih => rw [hbs]; exact shift_mem ih hx.1.le
  have hp (j : ℕ) : par (b j)∈Icc 0 1 := par_mem (hb j)
  have he (j : ℕ) : par (b (j+1))=par (b j)*Real.exp (-x) := by
    rw [hbs,par_shift (hb j)]
  have hpmono (j : ℕ) : par (b (j+1))≤par (b j) := by
    rw [he]
    exact mul_le_of_le_one_right (hp j).1 (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le))
  have hR (j : ℕ) := R_bounds (par (b j)) x (hp j).1 hx.1
  have hP (j : ℕ) := hA (b j) (hb j)
  let e : ℕ→ℝ := fun j => |R (par (b j)) x-app F N (b j) x|
  have hK (j : ℕ) : e j≤3 := by
    dsimp [e]
    rw [abs_le]
    constructor <;> linarith [(hR j).1,(hR j).2,(hP j).1,(hP j).2.1]
  have hstep (j : ℕ) : e j≤(3/4)*e (j+1)+M*x^(N+1) := by
    let r := R (par (b j)) x
    let s := R (par (b (j+1))) x
    let p := app F N (b j) x
    let p' := app F N (b (j+1)) x
    let c := par (b (j+1))
    let D := defectR F N (b j,x)
    have hprod : r*(1+c*s)=1 := by
      have hh := R_product (par (b j)) x (hp j).1 hx.1
      rw [← he] at hh
      exact hh
    have hD : D=p*(1+c*p')-1 := by
      dsimp only [D,defectR,p,p',c]
      rw [← hbs,← he]
    have hrel : r-p=r*(-D)+(r*p*c)*(p'-s) := by
      rw [hD]
      linear_combination p*hprod
    have hr0 : 0≤r := (hR j).1.le
    have hr1 : r≤1 := (hR j).2
    have hp0 : 0≤p := (hP j).1
    have hc0 : 0≤c := (hp (j+1)).1
    have hpc : p*c≤3/4 := by
      calc
        _ ≤ p*par (b j) := mul_le_mul_of_nonneg_left (hpmono j) hp0
        _ = par (b j)*p := by ring
        _ ≤ _ := (hP j).2.2
    have hrpc : r*p*c≤3/4 := by
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (mul_nonneg hp0 hc0) hr1).trans hpc
    have hd := hM (b j) (hb j) x ⟨hx.1.le,hx.2⟩
    change |r-p|≤(3/4)*|s-p'|+M*x^(N+1)
    rw [hrel]
    calc
      _ ≤ |r*(-D)|+|(r*p*c)*(p'-s)| := abs_add_le _ _
      _ = r*|D|+(r*p*c)*|s-p'| := by
        rw [abs_mul,abs_neg,abs_of_nonneg hr0,abs_mul,
          abs_of_nonneg (mul_nonneg (mul_nonneg hr0 hp0) hc0),abs_sub_comm p' s]
      _ ≤ 1*(M*x^(N+1))+(3/4)*|s-p'| :=
        add_le_add (mul_le_mul hr1 hd (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right hrpc (abs_nonneg _))
      _ = _ := by ring
  have hh := p741orbit_bound (3/4) (M*x^(N+1)) 3
    (by norm_num) (by norm_num) (mul_nonneg hM0 (pow_nonneg hx.1.le _)) e hK hstep
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1.le _)]
  have he' : e 0≤4*M*x^(N+1) := by
    calc
      _ ≤ M*x^(N+1)/(1-3/4) := hh
      _ = _ := by ring
  simpa only [e,hb0] using he'

/-! ## Flat ordinary RR fraction at the special parameter -/

private abbrev ordinary (x : ℝ) : ℝ :=
  RNotes.PartI.Chapter02.R (Real.exp (-x))

private theorem ordinary_bridge (x : ℝ) (hx : 0<x) :
    ordinary x=Real.exp (-x/5)*R 1 x := by
  have htail : ∀ n k,RNotes.PartI.Chapter02.cfTail (Real.exp (-x)) n k=tail 1 x n k := by
    intro n
    induction n with
    | zero => intro k; rfl
    | succ n ih =>
      intro k
      rw [RNotes.PartI.Chapter02.cfTail,tail,ih]
      have he : (Real.exp (-x))^(k+1)=Real.exp (-((k+1:ℕ):ℝ)*x) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he,one_mul]
  have he : (Real.exp (-x))^((1:ℝ)/5)=Real.exp (-x/5) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1 <;> ring
  apply RNotes.PartI.Chapter02.R_eq_of_tendsto
  apply ((R_tendsto 1 x (by norm_num) hx).const_mul (Real.exp (-x/5))).congr
  intro n
  unfold RNotes.PartI.Chapter02.rrApprox
  rw [htail,he]
  ring

private theorem ordinary_bounds (x : ℝ) (hx : 0<x) :
    0<ordinary x ∧ ordinary x≤Real.exp (-x/5) := by
  have hr := R_bounds 1 x (by norm_num) hx
  rw [ordinary_bridge x hx]
  exact ⟨mul_pos (Real.exp_pos _) hr.1,
    by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 (Real.exp_pos _).le⟩

private def tau (x : ℝ) : ℂ := ((x/(2*Real.pi):ℝ):ℂ)*Complex.I

private theorem tau_im (x : ℝ) : (tau x).im=x/(2*Real.pi) := by
  simp only [tau,Complex.mul_I_im,Complex.ofReal_re]

private theorem tau_inv (x : ℝ) (hx : 0<x) :
    -1/tau x=tau (4*Real.pi^2/x) := by
  have ht : tau x≠0 := by
    intro h
    have he := congrArg Complex.im h
    rw [tau_im,Complex.zero_im] at he
    exact (div_pos hx (by positivity)).ne' he
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have hxC : (x:ℂ)≠0 := by exact_mod_cast hx.ne'
  apply (div_eq_iff ht).2
  calc
    (-1:ℂ)=Complex.I*Complex.I := Complex.I_mul_I.symm
    _ = tau (4*Real.pi^2/x)*tau x := by
      unfold tau
      push_cast
      field_simp [hp,hxC] <;> ring

private theorem rrMod_tau (x : ℝ) (hx : 0<x) :
    RNotes.PartI.Chapter02.Entry_2_2_1.rrMod (tau x)=(ordinary x:ℂ) := by
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2*(Real.pi:ℂ)*Complex.I*tau x=((-x:ℝ):ℂ) := by
    unfold tau
    push_cast
    calc
      _ = (x:ℂ)*(Complex.I*Complex.I) := by field_simp [hp] <;> ring
      _ = _ := by rw [Complex.I_mul_I]; ring
  have hq : RNotes.PartI.Chapter02.Entry_2_2_1.nome (tau x)=(Real.exp (-x):ℂ) := by
    unfold RNotes.PartI.Chapter02.Entry_2_2_1.nome
    rw [he,Complex.ofReal_exp]
  have hq0 : 0<Real.exp (-x) := Real.exp_pos _
  have hq1 : Real.exp (-x)<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  have habs : |Real.exp (-x)|<1 := by simpa [abs_of_pos hq0] using hq1
  have hcast := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast (Real.exp (-x)) habs
  have hr := RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit (Real.exp (-x)) hq0 hq1
  unfold RNotes.PartI.Chapter02.Entry_2_2_1.rrMod
  rw [he,hq,← hcast]
  change _=(RNotes.PartI.Chapter02.R (Real.exp (-x)):ℂ)
  rw [hr,Complex.ofReal_mul]
  congr 1
  rw [Real.rpow_def_of_pos hq0,Real.log_exp,Complex.ofReal_exp]
  push_cast
  congr 1 <;> ring

private abbrev phi : ℝ := RNotes.PartI.Chapter02.Entry_2_2_1.gold

private theorem phi_pos : 0<phi := by unfold phi RNotes.PartI.Chapter02.Entry_2_2_1.gold; positivity

private theorem phi_lead : phi*leadR g5=1 := by
  unfold phi RNotes.PartI.Chapter02.Entry_2_2_1.gold leadR
  field_simp [show 1+Real.sqrt 5≠0 by positivity] <;> ring

private theorem inversion_real (x : ℝ) (hx : 0<x) :
    ordinary (4*Real.pi^2/x)*(phi+ordinary x)=1-phi*ordinary x := by
  have hy : 0<4*Real.pi^2/x := by positivity
  have him : 0<(tau x).im := by rw [tau_im]; positivity
  have h := RNotes.PartI.Chapter02.Entry_2_2_1.RRModInversion_axiom (tau x) him
  rw [tau_inv x hx,rrMod_tau _ hy,rrMod_tau x hx] at h
  exact_mod_cast h

private theorem ordinary_error_bound (x : ℝ) (hx : 0<x) :
    |ordinary x-leadR g5|≤((phi+1)/phi)*Real.exp (-(4*Real.pi^2/x)/5) := by
  let y := 4*Real.pi^2/x
  have hy : 0<y := by dsimp [y]; positivity
  have hr := ordinary_bounds x hx
  have hv := ordinary_bounds y hy
  have hr1 : ordinary x≤1 := hr.2.trans (Real.exp_le_one_iff.mpr (by linarith))
  have he : ordinary x-leadR g5= -(ordinary y*(phi+ordinary x))/phi := by
    apply (eq_div_iff phi_pos.ne').2
    have h := inversion_real x hx
    change ordinary y*(phi+ordinary x)=1-phi*ordinary x at h
    linear_combination h-phi_lead
  rw [he,abs_div,abs_neg,abs_of_pos phi_pos,abs_of_pos (mul_pos hv.1 (add_pos phi_pos hr.1))]
  have hh := mul_le_mul hv.2 (show phi+ordinary x≤phi+1 by linarith)
    (add_pos phi_pos hr.1).le (Real.exp_pos _).le
  change ordinary y*(phi+ordinary x)/phi≤((phi+1)/phi)*Real.exp (-y/5)
  calc
    _ ≤ Real.exp (-y/5)*(phi+1)/phi := div_le_div_of_nonneg_right hh phi_pos.le
    _ = _ := by ring

private theorem exp_flat (n : ℕ) :
    (fun x : ℝ => Real.exp (-(4*Real.pi^2/x)/5))
      =o[atZeroPos] (fun x : ℝ => x^n) := by
  have hp : 0<4*Real.pi^2/5 := by positivity
  have h := (_root_.isLittleO_exp_neg_mul_rpow_atTop hp (-(n:ℝ))).comp_tendsto
    (show Tendsto (fun x : ℝ => x⁻¹) atZeroPos atTop from tendsto_inv_nhdsGT_zero)
  apply h.congr'
  · exact Eventually.of_forall fun x => by
      dsimp only [Function.comp_apply]
      congr 1
      ring
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0<x := hx
    dsimp only [Function.comp_apply]
    rw [Real.rpow_neg (inv_nonneg.mpr hx'.le),Real.rpow_natCast,inv_pow,inv_inv]

private theorem ordinary_flat (n : ℕ) :
    (fun x : ℝ => ordinary x-leadR g5)=o[atZeroPos] (fun x : ℝ => x^n) := by
  have hO : (fun x : ℝ => ordinary x-leadR g5)=O[atZeroPos]
      (fun x : ℝ => Real.exp (-(4*Real.pi^2/x)/5)) := by
    apply IsBigO.of_bound ((phi+1)/phi)
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using
      ordinary_error_bound x (show 0<x from hx)
  exact hO.trans_isLittleO (exp_flat n)

private theorem one_flat (n : ℕ) :
    (fun x => R 1 x-leadR g5*Real.exp ((1/5:ℝ)*x))=o[atZeroPos] (fun x : ℝ => x^n) := by
  have ht : Tendsto (fun x : ℝ => Real.exp ((1/5:ℝ)*x)) atZeroPos (nhds 1) := by
    have hc : ContinuousAt (fun x : ℝ => Real.exp ((1/5:ℝ)*x)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (show atZeroPos≤nhds 0 from nhdsWithin_le_nhds)
  have hO := isBigO_const_of_tendsto ht (one_ne_zero : (1:ℝ) ≠ 0)
  have h := (ordinary_flat n).mul_isBigO hO
  apply h.congr'
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [ordinary_bridge x (show 0<x from hx)]
    have he : Real.exp (-x/5)*Real.exp ((1/5:ℝ)*x)=1 := by
      rw [← Real.exp_add,show -x/5+(1/5:ℝ)*x=0 by ring,Real.exp_zero]
    linear_combination R 1 x*he
  · exact Eventually.of_forall fun x => by simp

private theorem tay_remainder {f : ℝ→ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    (fun x => f x-∑ i∈Finset.range n,coeff i (tay f)*x^i)
      =O[atZeroPos] (fun x : ℝ => x^n) := by
  have h := hf.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n
  apply (h.mono (show atZeroPos≤nhds (0:ℝ) from nhdsWithin_le_nhds)).congr'
  · exact Eventually.of_forall fun x => by
      simp only [zero_add,FormalMultilinearSeries.partialSum,FormalMultilinearSeries.ofScalars_apply_eq,
        smul_eq_mul,tay_coeff]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (show 0<x from hx)]

private theorem compare_jets (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (t : ℝ) (ht : t∈Icc 1 g5) (f : ℝ→ℝ) (hf : AnalyticAt ℝ f 0)
    (hflat : ∀ n : ℕ,(fun x => R (par t) x-f x)=o[atZeroPos] (fun x : ℝ => x^n)) :
    sp t F=tay f := by
  letI : NeBot atZeroPos := by
    unfold atZeroPos
    infer_instance
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsmall := (isLittleO_pow_pow (Nat.lt_succ_self n) :
      (fun x : ℝ => x^(n+1))=o[nhds 0] (fun x : ℝ => x^n)).mono
        (show atZeroPos≤nhds 0 from nhdsWithin_le_nhds)
    have hR := (approximation_error S F hS hSq hF hEq n t ht).trans_isLittleO hsmall
    have hA := (tay_remainder hf (n+1)).trans_isLittleO hsmall
    have h := (hR.neg_left.add (hflat n)).add hA
    have h' : (fun x => app F n t x-∑ i∈Finset.range (n+1),coeff i (tay f)*x^i)
        =o[atZeroPos] (fun x : ℝ => x^n) := by
      apply h.congr
      · intro x; ring
      · intro x; rfl
    have hsum (x : ℝ) : (∑ i∈Finset.range n,ev t (coeff i F)*x^i)=
        ∑ i∈Finset.range n,coeff i (tay f)*x^i := by
      apply Finset.sum_congr rfl
      intro i hi
      have he := ih i (Finset.mem_range.mp hi)
      rw [sp,coeff_mk] at he
      rw [he]
    have h'' : (fun x : ℝ => (ev t (coeff n F)-coeff n (tay f))*x^n)
        =o[atZeroPos] (fun x : ℝ => x^n) := by
      apply h'.congr
      · intro x
        unfold app
        rw [Finset.sum_range_succ,Finset.sum_range_succ,hsum]
        ring
      · intro x; rfl
    have ht' := h''.tendsto_div_nhds_zero
    have hc : Tendsto (fun _ : ℝ => ev t (coeff n F)-coeff n (tay f)) atZeroPos (nhds 0) := by
      apply ht'.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_div_cancel_right₀ _ (pow_ne_zero n (show 0<x from hx).ne')
    rw [sp,coeff_mk]
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc)

private theorem eval_special_log (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (t : ℝ) (ht : t∈Icc 1 g5) (k : ℝ)
    (hflat : ∀ n : ℕ,(fun x => R (par t) x-leadR t*Real.exp (k*x))=o[atZeroPos] (fun x : ℝ => x^n))
    (n : ℕ) (hn : 2≤n) : V t (ch07FormalLogCoeff F n) 0 := by
  let f : ℝ→ℝ := fun x => leadR t*Real.exp (k*x)
  have hf : AnalyticAt ℝ f 0 := analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp')
  have hs := compare_jets S F hS hSq hF hEq t ht f hf hflat
  have ht0 : 0<t := by linarith [ht.1]
  have hrel := rel_log t F hF (fraction_regular S F hS hSq hF hEq t ht0) ht0 n (by omega)
  have hc : constantCoeff (tay f)≠0 := by
    rw [tay_at_zero]
    simp [f,leadR] <;> positivity
  have he : tay f=C (leadR t)*mk (fun n => k^n/(n.factorial:ℝ)) := by
    unfold f
    have hE : AnalyticAt ℝ (fun x : ℝ => Real.exp (k*x)) 0 :=
      (analyticAt_const.mul analyticAt_id).rexp'
    rw [tay_mul (f := fun _ : ℝ => leadR t) (g := fun x => Real.exp (k*x))
      analyticAt_const hE,tay_const,tay_exp]
  have hd : PowerSeries.derivative ℝ (tay f)=C k*tay f := by
    ext j
    simp only [coeff_derivative,he,coeff_C_mul,coeff_mk,pow_succ,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [show (j.factorial:ℝ)≠0 by positivity,show (j:ℝ)+1≠0 by positivity] <;> ring
  rw [hs,hd,mul_assoc,PowerSeries.mul_inv_cancel _ hc,mul_one,coeff_C,if_neg (by omega),zero_div] at hrel
  exact hrel

private theorem pe_one (p : Polynomial ℚ) : pe 1 p=(↑(p.eval (1:ℚ)):ℝ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,Polynomial.eval_add,Rat.cast_add,hp,hq]
  | monomial n r =>
    rw [pe_apply,Polynomial.eval₂_monomial,Polynomial.eval_monomial]
    simp

private theorem sqrt5_dvd (p : Polynomial ℚ) (hp : pe g5 p=0) :
    Polynomial.X^2-Polynomial.C 5 ∣ p := by
  let d : Polynomial ℚ := Polynomial.X^2-Polynomial.C 5
  have hd : d.Monic := Polynomial.monic_X_pow_sub_C (5:ℚ) (by decide : (2:ℕ) ≠ 0)
  have hdeg : d.degree=2 :=
    Polynomial.degree_X_pow_sub_C (by decide : 0 < (2:ℕ)) (5:ℚ)
  have hz : pe g5 d=0 := by simp [d,pe,g5_sq]
  let r := p %ₘ d
  have hdeg' : r.degree≤1 := by
    have h := Polynomial.degree_modByMonic_lt p hd
    rw [hdeg] at h
    change r.degree<2 at h
    cases h' : r.degree with
    | bot => simp
    | coe v =>
      rw [h'] at h
      change (v : WithBot ℕ) < ((2:ℕ):WithBot ℕ) at h
      have hv : v < 2 := WithBot.coe_lt_coe.mp h
      exact WithBot.coe_le_coe.mpr (show v ≤ 1 by omega)
  have hr : pe g5 r=0 := by
    unfold r
    rw [Polynomial.modByMonic_eq_sub_mul_div,map_sub,map_mul,hp,hz,zero_mul,sub_zero]
  have hrep := Polynomial.eq_X_add_C_of_degree_le_one hdeg'
  let a := r.coeff 1
  let b := r.coeff 0
  have hab : (a:ℝ)*g5+(b:ℝ)=0 := by
    rw [hrep] at hr
    simpa [a,b,pe] using hr
  have ha : a=0 := by
    by_contra hne
    have hn : (a:ℝ)≠0 := by exact_mod_cast hne
    have he : g5=((-b/a:ℚ):ℝ) := by
      push_cast
      apply (eq_div_iff hn).2
      linarith only [hab,mul_comm g5 (a:ℝ)]
    have hi : Irrational g5 := by
      simpa using (show Nat.Prime 5 by decide).irrational_sqrt
    exact hi ⟨-b/a,he.symm⟩
  have hb : b=0 := by
    rw [ha] at hab
    norm_num at hab
    exact_mod_cast hab
  have hr0 : r=0 := by
    change r=Polynomial.C a*Polynomial.X+Polynomial.C b at hrep
    rw [hrep,ha,hb]
    simp
  exact (Polynomial.modByMonic_eq_zero_iff_dvd hd).1 hr0

theorem all_factors (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX)
    (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (n : ℕ) (hn : 2≤n) :
    ∃ p r : Polynomial ℚ,r.eval 1≠0 ∧ Polynomial.aeval g5 r≠0 ∧
      ch07FormalLogCoeff F n=alpha*(1-alpha)*
        (algebraMap (Polynomial ℚ) K p / algebraMap (Polynomial ℚ) K r) := by
  have hflat1 (j : ℕ) :
      (fun x => R (par 1) x-leadR 1*Real.exp ((0:ℝ)*x))
        =o[atZeroPos] (fun x : ℝ => x^j) := by
    have hz : (fun _ : ℝ => (0:ℝ))=o[atZeroPos] (fun x : ℝ => x^j) := isLittleO_zero _ _
    apply hz.congr
    · intro x; norm_num [par,leadR,R_zero]
    · intro x; rfl
  have hflat5 (j : ℕ) :
      (fun x => R (par g5) x-leadR g5*Real.exp ((1/5:ℝ)*x))
        =o[atZeroPos] (fun x : ℝ => x^j) := by
    have hpar : par g5=1 := by unfold par; rw [g5_sq]; norm_num
    rw [hpar]
    exact one_flat j
  have h1 := eval_special_log S F hS hSq hF hEq 1
    (show (1:ℝ)∈Icc 1 g5 from ⟨le_rfl,g5_bounds.1.le⟩) 0 hflat1 n hn
  have h5 := eval_special_log S F hS hSq hF hEq g5
    (show g5∈Icc 1 g5 from ⟨g5_bounds.1.le,le_rfl⟩) (1/5) hflat5 n hn
  let f := ch07FormalLogCoeff F n
  have hp1 : pe 1 f.num=0 := by
    have h := h1.2
    change pe 1 f.num / pe 1 f.denom=0 at h
    exact (div_eq_zero_iff.mp h).resolve_right h1.1
  have hp5 : pe g5 f.num=0 := by
    have h := h5.2
    change pe g5 f.num / pe g5 f.denom=0 at h
    exact (div_eq_zero_iff.mp h).resolve_right h5.1
  have hv : f.num.eval 1=0 := by rw [pe_one] at hp1; exact_mod_cast hp1
  obtain ⟨q,hq⟩ := (Polynomial.dvd_iff_isRoot.2 hv :
    Polynomial.X-Polynomial.C 1 ∣ f.num)
  have hq5 : pe g5 q=0 := by
    rw [hq,map_mul] at hp5
    have hne : pe g5 (Polynomial.X-Polynomial.C (1:ℚ))≠0 := by
      simp [pe] <;> linarith [g5_bounds.1]
    exact (mul_eq_zero.mp hp5).resolve_left hne
  obtain ⟨u,hu⟩ := sqrt5_dvd q hq5
  refine ⟨Polynomial.C (-16)*u,(Polynomial.X+Polynomial.C 1)*f.denom,?_,?_,?_⟩
  · have h := h1.1
    change pe 1 f.denom≠0 at h
    rw [pe_one] at h
    have hd : f.denom.eval 1≠0 := by exact_mod_cast h
    simp [hd]
  · have h := h5.1
    change pe g5 f.denom≠0 at h
    change pe g5 ((Polynomial.X+Polynomial.C 1)*f.denom)≠0
    rw [map_mul]
    exact mul_ne_zero (by simp [pe]; positivity) h
  · change f=_
    calc
      f = algebraMap (Polynomial ℚ) K f.num / algebraMap (Polynomial ℚ) K f.denom :=
        (RatFunc.num_div_denom f).symm
      _ = _ := by
        rw [hq,hu]
        simp only [map_mul,map_add,map_sub,map_pow,RatFunc.algebraMap_X,RatFunc.algebraMap_C,map_one]
        unfold alpha
        have hd := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)
        have h16 : RatFunc.C (-16:ℚ)=(-16:K) := by norm_num [← RatFunc.algebraMap_eq_C]
        have h5' : RatFunc.C (5:ℚ)=(5:K) := by norm_num [← RatFunc.algebraMap_eq_C]
        have hg : gen+1≠0 := by simpa only [add_comm] using one_add_gen_ne
        simp only [h16,h5',map_one]
        field_simp [hd,one_add_gen_ne,hg] <;> ring

end
end FormalFactorsAux


/-! ## Finite rational coefficient certificate -/
namespace FormalFactorsAux

open PowerSeries
open scoped BigOperators
noncomputable section

-- These finite certificates have large rational expressions.  This is
-- a resource bound only; all goals still have to be checked.
set_option maxRecDepth 4096

set_option maxHeartbeats 0 in
private def sqc : ℕ → K
  | 0 => ((1:K) * gen^1)
  | 1 => (((1:K) + (-1:K) * gen^2) / ((2:K) * gen^1))
  | 2 => (((-1:K) + (1:K) * gen^4) / ((8:K) * gen^3))
  | 3 => (((3:K) + (-3:K) * gen^2 + (1:K) * gen^4 + (-1:K) * gen^6) / ((48:K) * gen^5))
  | 4 => (((-15:K) + (24:K) * gen^2 + (-10:K) * gen^4 + (1:K) * gen^8) / ((384:K) * gen^7))
  | 5 => (((105:K) + (-225:K) * gen^2 + (150:K) * gen^4 + (-30:K) * gen^6 + (1:K) * gen^8 + (-1:K) * gen^10) / ((3840:K) * gen^9))
  | 6 => (((-945:K) + (2520:K) * gen^2 + (-2325:K) * gen^4 + (840:K) * gen^6 + (-91:K) * gen^8 + (1:K) * gen^12) / ((46080:K) * gen^11))
  | _ => 0

set_option maxHeartbeats 0 in
private def fc : ℕ → K
  | 0 => c0
  | 1 => (((-1:K) + (1:K) * gen^1) / ((2:K) * gen^2))
  | 2 => (((5:K) + (-4:K) * gen^1 + (-2:K) * gen^2 + (1:K) * gen^4) / ((16:K) * gen^5))
  | 3 => (((-90:K) + (75:K) * gen^1 + (102:K) * gen^2 + (-69:K) * gen^3 + (-30:K) * gen^4 + (9:K) * gen^5 + (2:K) * gen^6 + (1:K) * gen^7) / ((192:K) * gen^8))
  | 4 => (((3315:K) + (-2880:K) * gen^1 + (-6243:K) * gen^2 + (4992:K) * gen^3 + (3750:K) * gen^4 + (-2496:K) * gen^5 + (-814:K) * gen^6 + (320:K) * gen^7 + (55:K) * gen^8 + (1:K) * gen^10) / ((3072:K) * gen^11))
  | 5 => (((-203400:K) + (182325:K) * gen^1 + (538200:K) * gen^2 + (-461610:K) * gen^3 + (-514560:K) * gen^4 + (408135:K) * gen^5 + (215760:K) * gen^6 + (-146220:K) * gen^7 + (-38760:K) * gen^8 + (17955:K) * gen^9 + (2520:K) * gen^10 + (-330:K) * gen^11 + (-16:K) * gen^12 + (1:K) * gen^13) / ((61440:K) * gen^14))
  | 6 => (((18635625:K) + (-17085600:K) * gen^1 + (-63704700:K) * gen^2 + (56851200:K) * gen^3 + (84644460:K) * gen^4 + (-72404640:K) * gen^5 + (-55033140:K) * gen^6 + (43810560:K) * gen^7 + (18135150:K) * gen^8 + (-12611040:K) * gen^9 + (-2857380:K) * gen^10 + (1482240:K) * gen^11 + (183740:K) * gen^12 + (-43744:K) * gen^13 + (-2732:K) * gen^14 + (1:K) * gen^16) / ((1474560:K) * gen^17))
  | _ => 0

set_option maxHeartbeats 0 in
private def sfc : ℕ → K
  | 0 => (((2:K)) / ((1:K) * gen^0 * (1+gen)))
  | 1 => (((-1:K) + (-2:K) * gen^1 + (3:K) * gen^2) / ((2:K) * gen^2 * (1+gen)))
  | 2 => (((5:K) + (9:K) * gen^1 + (2:K) * gen^2 + (-10:K) * gen^3 + (-15:K) * gen^4 + (9:K) * gen^5) / ((16:K) * gen^5 * (1+gen)))
  | 3 => (((-90:K) + (-165:K) * gen^1 + (27:K) * gen^2 + (231:K) * gen^3 + (147:K) * gen^4 + (-15:K) * gen^5 + (-79:K) * gen^6 + (-83:K) * gen^7 + (27:K) * gen^8) / ((192:K) * gen^8 * (1+gen)))
  | 4 => (((3315:K) + (6195:K) * gen^1 + (-3363:K) * gen^2 + (-12675:K) * gen^3 + (-3882:K) * gen^4 + (6678:K) * gen^5 + (4898:K) * gen^6 + (354:K) * gen^7 + (-697:K) * gen^8 + (-505:K) * gen^9 + (-399:K) * gen^10 + (81:K) * gen^11) / ((3072:K) * gen^11 * (1+gen)))
  | 5 => (((-203400:K) + (-385725:K) * gen^1 + (355875:K) * gen^2 + (1066110:K) * gen^3 + (70950:K) * gen^4 + (-989955:K) * gen^5 + (-431475:K) * gen^6 + (310740:K) * gen^7 + (236700:K) * gen^8 + (7485:K) * gen^9 + (-26115:K) * gen^10 + (-7410:K) * gen^11 + (-2266:K) * gen^12 + (-1757:K) * gen^13 + (243:K) * gen^14) / ((61440:K) * gen^14 * (1+gen)))
  | 6 => (((18635625:K) + (35721225:K) * gen^1 + (-46619100:K) * gen^2 + (-125437500:K) * gen^3 + (18535860:K) * gen^4 + (165590100:K) * gen^5 + (42162540:K) * gen^6 + (-98627700:K) * gen^7 + (-48627210:K) * gen^8 + (23317590:K) * gen^9 + (17931900:K) * gen^10 + (-226980:K) * gen^11 + (-2017900:K) * gen^12 + (-330636:K) * gen^13 + (3572:K) * gen^14 + (-4780:K) * gen^15 + (-7335:K) * gen^16 + (729:K) * gen^17) / ((1474560:K) * gen^17 * (1+gen)))
  | _ => 0

set_option maxHeartbeats 0 in
private def pc : ℕ → ℕ → K
  | 0,0 => ((1:K))
  | 0,1 => (0)
  | 0,2 => (0)
  | 0,3 => (0)
  | 0,4 => (0)
  | 0,5 => (0)
  | 0,6 => (0)
  | 1,0 => ((1:K) * gen^1)
  | 1,1 => (((1:K) + (-1:K) * gen^2) / ((2:K) * gen^1))
  | 1,2 => (((-1:K) + (1:K) * gen^4) / ((8:K) * gen^3))
  | 1,3 => (((3:K) + (-3:K) * gen^2 + (1:K) * gen^4 + (-1:K) * gen^6) / ((48:K) * gen^5))
  | 1,4 => (((-15:K) + (24:K) * gen^2 + (-10:K) * gen^4 + (1:K) * gen^8) / ((384:K) * gen^7))
  | 1,5 => (((105:K) + (-225:K) * gen^2 + (150:K) * gen^4 + (-30:K) * gen^6 + (1:K) * gen^8 + (-1:K) * gen^10) / ((3840:K) * gen^9))
  | 1,6 => (((-945:K) + (2520:K) * gen^2 + (-2325:K) * gen^4 + (840:K) * gen^6 + (-91:K) * gen^8 + (1:K) * gen^12) / ((46080:K) * gen^11))
  | 2,0 => ((1:K) * gen^2)
  | 2,1 => ((1:K) + (-1:K) * gen^2)
  | 2,2 => (((-1:K) + (1:K) * gen^2) / ((2:K)))
  | 2,3 => (((1:K) + (-1:K) * gen^2) / ((6:K)))
  | 2,4 => (((-1:K) + (1:K) * gen^2) / ((24:K)))
  | 2,5 => (((1:K) + (-1:K) * gen^2) / ((120:K)))
  | 3,0 => ((1:K) * gen^3)
  | 3,1 => (((3:K) * gen^1 + (-3:K) * gen^3) / ((2:K)))
  | 3,2 => (((3:K) + (-12:K) * gen^2 + (9:K) * gen^4) / ((8:K) * gen^1))
  | 3,3 => (((-1:K) + (-3:K) * gen^2 + (13:K) * gen^4 + (-9:K) * gen^6) / ((16:K) * gen^3))
  | 3,4 => (((3:K) + (10:K) * gen^4 + (-40:K) * gen^6 + (27:K) * gen^8) / ((128:K) * gen^5))
  | 4,0 => ((1:K) * gen^4)
  | 4,1 => ((2:K) * gen^2 + (-2:K) * gen^4)
  | 4,2 => ((1:K) + (-3:K) * gen^2 + (2:K) * gen^4)
  | 4,3 => (((-3:K) + (7:K) * gen^2 + (-4:K) * gen^4) / ((3:K)))
  | 4,4 => (((7:K) + (-15:K) * gen^2 + (8:K) * gen^4) / ((12:K)))
  | 5,0 => ((1:K) * gen^5)
  | 5,1 => (((5:K) * gen^3 + (-5:K) * gen^5) / ((2:K)))
  | 5,2 => (((15:K) * gen^1 + (-40:K) * gen^3 + (25:K) * gen^5) / ((8:K)))
  | 5,3 => (((15:K) + (-135:K) * gen^2 + (245:K) * gen^4 + (-125:K) * gen^6) / ((48:K) * gen^1))
  | 5,4 => (((-15:K) + (-120:K) * gen^2 + (870:K) * gen^4 + (-1360:K) * gen^6 + (625:K) * gen^8) / ((384:K) * gen^3))
  | 6,0 => ((1:K) * gen^6)
  | 6,1 => ((3:K) * gen^4 + (-3:K) * gen^6)
  | 6,2 => (((6:K) * gen^2 + (-15:K) * gen^4 + (9:K) * gen^6) / ((2:K)))
  | 6,3 => (((2:K) + (-12:K) * gen^2 + (19:K) * gen^4 + (-9:K) * gen^6) / ((2:K)))
  | 7,0 => ((1:K) * gen^7)
  | 7,1 => (((7:K) * gen^5 + (-7:K) * gen^7) / ((2:K)))
  | 7,2 => (((35:K) * gen^3 + (-84:K) * gen^5 + (49:K) * gen^7) / ((8:K)))
  | 7,3 => (((105:K) * gen^1 + (-525:K) * gen^3 + (763:K) * gen^5 + (-343:K) * gen^7) / ((48:K)))
  | 8,0 => ((1:K) * gen^8)
  | 8,1 => ((4:K) * gen^6 + (-4:K) * gen^8)
  | 8,2 => ((6:K) * gen^4 + (-14:K) * gen^6 + (8:K) * gen^8)
  | 8,3 => (((12:K) * gen^2 + (-54:K) * gen^4 + (74:K) * gen^6 + (-32:K) * gen^8) / ((3:K)))
  | 9,0 => ((1:K) * gen^9)
  | 9,1 => (((9:K) * gen^7 + (-9:K) * gen^9) / ((2:K)))
  | 9,2 => (((63:K) * gen^5 + (-144:K) * gen^7 + (81:K) * gen^9) / ((8:K)))
  | 10,0 => ((1:K) * gen^10)
  | 10,1 => ((5:K) * gen^8 + (-5:K) * gen^10)
  | 10,2 => (((20:K) * gen^6 + (-45:K) * gen^8 + (25:K) * gen^10) / ((2:K)))
  | 11,0 => ((1:K) * gen^11)
  | 11,1 => (((11:K) * gen^9 + (-11:K) * gen^11) / ((2:K)))
  | 11,2 => (((99:K) * gen^7 + (-220:K) * gen^9 + (121:K) * gen^11) / ((8:K)))
  | 12,0 => ((1:K) * gen^12)
  | 12,1 => ((6:K) * gen^10 + (-6:K) * gen^12)
  | 13,0 => ((1:K) * gen^13)
  | 13,1 => (((13:K) * gen^11 + (-13:K) * gen^13) / ((2:K)))
  | 14,0 => ((1:K) * gen^14)
  | 14,1 => ((7:K) * gen^12 + (-7:K) * gen^14)
  | 15,0 => ((1:K) * gen^15)
  | 16,0 => ((1:K) * gen^16)
  | 17,0 => ((1:K) * gen^17)
  | _,_ => 0

set_option maxHeartbeats 0 in
private def rcRow0 : ℕ → K
  | 0 => (((2:K)) / ((1:K) * gen^0 * (1+gen)))
  | 1 => (((-1:K) + (1:K) * gen^1) / ((1:K) * gen^1 * (1+gen)))
  | 2 => (((1:K) + (1:K) * gen^1 + (-3:K) * gen^2 + (1:K) * gen^3) / ((4:K) * gen^3 * (1+gen)))
  | 3 => (((-3:K) + (-3:K) * gen^1 + (6:K) * gen^2 + (6:K) * gen^3 + (-7:K) * gen^4 + (1:K) * gen^5) / ((24:K) * gen^5 * (1+gen)))
  | 4 => (((15:K) + (15:K) * gen^1 + (-33:K) * gen^2 + (-33:K) * gen^3 + (25:K) * gen^4 + (25:K) * gen^5 + (-15:K) * gen^6 + (1:K) * gen^7) / ((192:K) * gen^7 * (1+gen)))
  | 5 => (((-105:K) + (-105:K) * gen^1 + (270:K) * gen^2 + (270:K) * gen^3 + (-240:K) * gen^4 + (-240:K) * gen^5 + (90:K) * gen^6 + (90:K) * gen^7 + (-31:K) * gen^8 + (1:K) * gen^9) / ((1920:K) * gen^9 * (1+gen)))
  | 6 => (((945:K) + (945:K) * gen^1 + (-2835:K) * gen^2 + (-2835:K) * gen^3 + (3090:K) * gen^4 + (3090:K) * gen^5 + (-1470:K) * gen^6 + (-1470:K) * gen^7 + (301:K) * gen^8 + (301:K) * gen^9 + (-63:K) * gen^10 + (1:K) * gen^11) / ((23040:K) * gen^11 * (1+gen)))
  | _ => 0

set_option maxHeartbeats 0 in
private def rcRow1 : ℕ → K
  | 0 => (((-1:K) + (1:K) * gen^1) / ((2:K) * gen^2))
  | 1 => (((2:K) + (-1:K) * gen^1 + (-2:K) * gen^2 + (1:K) * gen^3) / ((4:K) * gen^4))
  | 2 => (((-8:K) + (3:K) * gen^1 + (12:K) * gen^2 + (-4:K) * gen^3 + (-4:K) * gen^4 + (1:K) * gen^5) / ((16:K) * gen^6))
  | 3 => (((48:K) + (-15:K) * gen^1 + (-96:K) * gen^2 + (27:K) * gen^3 + (56:K) * gen^4 + (-13:K) * gen^5 + (-8:K) * gen^6 + (1:K) * gen^7) / ((96:K) * gen^8))
  | 4 => (((-384:K) + (105:K) * gen^1 + (960:K) * gen^2 + (-240:K) * gen^3 + (-800:K) * gen^4 + (174:K) * gen^5 + (240:K) * gen^6 + (-40:K) * gen^7 + (-16:K) * gen^8 + (1:K) * gen^9) / ((768:K) * gen^10))
  | 5 => (((3840:K) + (-945:K) * gen^1 + (-11520:K) * gen^2 + (2625:K) * gen^3 + (12480:K) * gen^4 + (-2550:K) * gen^5 + (-5760:K) * gen^6 + (990:K) * gen^7 + (992:K) * gen^8 + (-121:K) * gen^9 + (-32:K) * gen^10 + (1:K) * gen^11) / ((7680:K) * gen^12))
  | _ => 0

set_option maxHeartbeats 0 in
private def rcRow2 : ℕ → K
  | 0 => (((5:K) + (-4:K) * gen^1 + (-2:K) * gen^2 + (1:K) * gen^4) / ((16:K) * gen^5))
  | 1 => (((-25:K) + (16:K) * gen^1 + (31:K) * gen^2 + (-16:K) * gen^3 + (-7:K) * gen^4 + (1:K) * gen^6) / ((32:K) * gen^7))
  | 2 => (((175:K) + (-96:K) * gen^1 + (-330:K) * gen^2 + (160:K) * gen^3 + (176:K) * gen^4 + (-64:K) * gen^5 + (-22:K) * gen^6 + (1:K) * gen^8) / ((128:K) * gen^9))
  | 3 => (((-1575:K) + (768:K) * gen^1 + (3885:K) * gen^2 + (-1728:K) * gen^3 + (-3190:K) * gen^4 + (1216:K) * gen^5 + (946:K) * gen^6 + (-256:K) * gen^7 + (-67:K) * gen^8 + (1:K) * gen^10) / ((768:K) * gen^11))
  | 4 => (((17325:K) + (-7680:K) * gen^1 + (-52290:K) * gen^2 + (21504:K) * gen^3 + (57295:K) * gen^4 + (-21120:K) * gen^5 + (-27060:K) * gen^6 + (8320:K) * gen^7 + (4931:K) * gen^8 + (-1024:K) * gen^9 + (-202:K) * gen^10 + (1:K) * gen^12) / ((6144:K) * gen^13))
  | _ => 0

set_option maxHeartbeats 0 in
private def rcRow3 : ℕ → K
  | 0 => (((-90:K) + (75:K) * gen^1 + (102:K) * gen^2 + (-69:K) * gen^3 + (-30:K) * gen^4 + (9:K) * gen^5 + (2:K) * gen^6 + (1:K) * gen^7) / ((192:K) * gen^8))
  | 1 => (((720:K) + (-525:K) * gen^1 + (-1332:K) * gen^2 + (870:K) * gen^3 + (732:K) * gen^4 + (-372:K) * gen^5 + (-124:K) * gen^6 + (26:K) * gen^7 + (4:K) * gen^8 + (1:K) * gen^9) / ((384:K) * gen^10))
  | 2 => (((-7200:K) + (4725:K) * gen^1 + (17856:K) * gen^2 + (-10815:K) * gen^3 + (-15048:K) * gen^4 + (7950:K) * gen^5 + (4888:K) * gen^6 + (-1938:K) * gen^7 + (-504:K) * gen^8 + (77:K) * gen^9 + (8:K) * gen^10 + (1:K) * gen^11) / ((1536:K) * gen^12))
  | 3 => (((86400:K) + (-51975:K) * gen^1 + (-264960:K) * gen^2 + (149310:K) * gen^3 + (298944:K) * gen^4 + (-152985:K) * gen^5 + (-149712:K) * gen^6 + (65340:K) * gen^7 + (31344:K) * gen^8 + (-9921:K) * gen^9 + (-2032:K) * gen^10 + (230:K) * gen^11 + (16:K) * gen^12 + (1:K) * gen^13) / ((9216:K) * gen^14))
  | _ => 0

set_option maxHeartbeats 0 in
private def rcRow4 : ℕ → K
  | 0 => (((3315:K) + (-2880:K) * gen^1 + (-6243:K) * gen^2 + (4992:K) * gen^3 + (3750:K) * gen^4 + (-2496:K) * gen^5 + (-814:K) * gen^6 + (320:K) * gen^7 + (55:K) * gen^8 + (1:K) * gen^10) / ((3072:K) * gen^11))
  | 1 => (((-36465:K) + (28800:K) * gen^1 + (92652:K) * gen^2 + (-68736:K) * gen^3 + (-82437:K) * gen^4 + (54912:K) * gen^5 + (30320:K) * gen^6 + (-16256:K) * gen^7 + (-4235:K) * gen^8 + (1280:K) * gen^9 + (164:K) * gen^10 + (1:K) * gen^12) / ((6144:K) * gen^13))
  | 2 => (((474045:K) + (-345600:K) * gen^1 + (-1493217:K) * gen^2 + (1032960:K) * gen^3 + (1761105:K) * gen^4 + (-1126656:K) * gen^5 + (-954173:K) * gen^6 + (536832:K) * gen^7 + (233415:K) * gen^8 + (-102656:K) * gen^9 + (-21667:K) * gen^10 + (5120:K) * gen^11 + (491:K) * gen^12 + (1:K) * gen^14) / ((24576:K) * gen^15))
  | _ => 0

set_option maxHeartbeats 0 in
private def rcRow5 : ℕ → K
  | 0 => (((-203400:K) + (182325:K) * gen^1 + (538200:K) * gen^2 + (-461610:K) * gen^3 + (-514560:K) * gen^4 + (408135:K) * gen^5 + (215760:K) * gen^6 + (-146220:K) * gen^7 + (-38760:K) * gen^8 + (17955:K) * gen^9 + (2520:K) * gen^10 + (-330:K) * gen^11 + (-16:K) * gen^12 + (1:K) * gen^13) / ((61440:K) * gen^14))
  | 1 => (((2847600:K) + (-2370225:K) * gen^1 + (-9306000:K) * gen^2 + (7447935:K) * gen^3 + (11604000:K) * gen^4 + (-8750925:K) * gen^5 + (-6871680:K) * gen^6 + (4696755:K) * gen^7 + (1958640:K) * gen^8 + (-1113315:K) * gen^9 + (-242640:K) * gen^10 + (90765:K) * gen^11 + (10112:K) * gen^12 + (-991:K) * gen^13 + (-32:K) * gen^14 + (1:K) * gen^15) / ((122880:K) * gen^16))
  | _ => 0

set_option maxHeartbeats 0 in
private def rcRow6 : ℕ → K
  | 0 => (((18635625:K) + (-17085600:K) * gen^1 + (-63704700:K) * gen^2 + (56851200:K) * gen^3 + (84644460:K) * gen^4 + (-72404640:K) * gen^5 + (-55033140:K) * gen^6 + (43810560:K) * gen^7 + (18135150:K) * gen^8 + (-12611040:K) * gen^9 + (-2857380:K) * gen^10 + (1482240:K) * gen^11 + (183740:K) * gen^12 + (-43744:K) * gen^13 + (-2732:K) * gen^14 + (1:K) * gen^16) / ((1474560:K) * gen^17))
  | _ => 0

private def rc : ℕ → ℕ → K
  | 0 => rcRow0
  | 1 => rcRow1
  | 2 => rcRow2
  | 3 => rcRow3
  | 4 => rcRow4
  | 5 => rcRow5
  | 6 => rcRow6
  | _ => fun _ => 0

def lc : ℕ → K
  | 1 => alpha / gen^2
  | 2 => -(alpha*(1-alpha))/(2*gen^5)
  | 3 => alpha*(1-alpha)*(1-14*alpha)/(6*gen^8)
  | 4 => -(alpha*(1-alpha)*(1-66*alpha+378*alpha^2-20*alpha^3))/(24*gen^11)
  | 5 => alpha*(1-alpha)*(1-230*alpha+4860*alpha^2-17000*alpha^3+1984*alpha^4)/(120*gen^14)
  | 6 => -(alpha*(1-alpha)*(1-726*alpha+40530*alpha^2-455740*alpha^3+
      1155960*alpha^4-211776*alpha^5+976*alpha^6))/(720*gen^17)
  | _ => 0

private def Shat : PS := mk sqc
private def Fhat : PS := mk fc
def Lhat : PS := mk (fun n => ((n+1:ℕ):K)*lc (n+1))
private def Rhat (i : ℕ) : PS := mk (rc i)
private theorem coeff_Shat (n : ℕ) : coeff n Shat=sqc n := by simp [Shat]
private theorem coeff_Fhat (n : ℕ) : coeff n Fhat=fc n := by simp [Fhat]
theorem coeff_Lhat (n : ℕ) : coeff n Lhat=((n+1:ℕ):K)*lc (n+1) := by simp [Lhat]
private theorem coeff_Rhat (i j : ℕ) : coeff j (Rhat i)=rc i j := by
  exact coeff_mk j (rc i)

private theorem Rhat_const (i : ℕ) : constantCoeff (Rhat i)=rc i 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_Rhat]

private theorem Lhat_const : constantCoeff Lhat=lc 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_Lhat]
  norm_num
private theorem exp_coeff (n : ℕ) : coeff n ch07ExpNegX=(-1:K)^n/(n.factorial:K) := by simp [ch07ExpNegX]
private theorem Shat_const : constantCoeff Shat=gen := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_Shat]; norm_num [sqc]
private theorem Fhat_const : constantCoeff Fhat=c0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_Fhat]; rfl

set_option maxHeartbeats 0 in
private theorem square_check (n : ℕ) (hn : n≤6) :
    coeff n (Shat^2)=coeff n (1+C (4*alpha)*ch07ExpNegX) := by
  interval_cases n <;>
    norm_num [pow_two,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,coeff_Shat,sqc,exp_coeff,alpha,Shat_const,exp_const,
      -PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

private theorem square_coeff (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (n : ℕ) (hn : n≤6) :
    coeff n S=sqc n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hb : Below n S Shat := by
      intro j hj
      rw [coeff_Shat]
      exact ih j hj (hj.le.trans hn)
    have hh := coeff_mul_delta hb hb
    rw [← pow_two,← pow_two,hSq,square_check n hn,sub_self,
      coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,hS,Shat_const] at hh
    have he : 2*gen*(coeff n S-coeff n Shat)=0 := by linear_combination -hh
    rw [coeff_Shat] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) gen_ne))

private theorem power_zero_coeff (S : PS) (hS : constantCoeff S=gen) (k : ℕ) :
    coeff 0 (S^k)=gen^k := by rw [coeff_zero_eq_constantCoeff_apply,map_pow,hS]

set_option maxHeartbeats 0 in
private theorem power_coeff_1 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤6) :
    coeff j (S^1)=pc 1 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  interval_cases j <;> norm_num [pow_one,hs,sqc,pc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_2 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤5) :
    coeff j (S^2)=pc 2 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤6) := power_coeff_1 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^2=S^1*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_3 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤4) :
    coeff j (S^3)=pc 3 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤5) := power_coeff_2 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^3=S^2*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_4 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤4) :
    coeff j (S^4)=pc 4 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤4) := power_coeff_3 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^4=S^3*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_5 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤4) :
    coeff j (S^5)=pc 5 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤4) := power_coeff_4 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^5=S^4*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_6 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤3) :
    coeff j (S^6)=pc 6 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤4) := power_coeff_5 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^6=S^5*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_7 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤3) :
    coeff j (S^7)=pc 7 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤3) := power_coeff_6 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^7=S^6*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_8 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤3) :
    coeff j (S^8)=pc 8 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤3) := power_coeff_7 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^8=S^7*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_9 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤2) :
    coeff j (S^9)=pc 9 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤3) := power_coeff_8 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^9=S^8*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_10 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤2) :
    coeff j (S^10)=pc 10 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤2) := power_coeff_9 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^10=S^9*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_11 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤2) :
    coeff j (S^11)=pc 11 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤2) := power_coeff_10 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^11=S^10*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_12 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤1) :
    coeff j (S^12)=pc 12 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤2) := power_coeff_11 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^12=S^11*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_13 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤1) :
    coeff j (S^13)=pc 13 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤1) := power_coeff_12 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^13=S^12*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem power_coeff_14 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤1) :
    coeff j (S^14)=pc 14 j := by
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp (j : ℕ) (hj : j≤1) := power_coeff_13 S hS hSq j hj
  interval_cases j <;>
    rw [show (S:PS)^14=S^13*S by rw [← pow_succ]] <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,hp,hs,pc,sqc,hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

private def np0 : Polynomial ℚ := Polynomial.C (2:ℚ)
private def dp0 : Polynomial ℚ := Polynomial.C (1:ℚ) + Polynomial.C (1:ℚ) * Polynomial.X^1
private theorem dp0_ne : dp0≠0 := by
  unfold dp0
  simpa [add_comm] using Polynomial.X_add_C_ne_zero (1:ℚ)

set_option maxHeartbeats 0 in
private theorem fc0_fraction : fc 0=
    algebraMap (Polynomial ℚ) K np0/algebraMap (Polynomial ℚ) K dp0 := by
  norm_num [fc,np0,dp0,c0,← RatFunc.algebraMap_eq_C] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem rat_coeff_0 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤6) :
    coeff j (ch07RatSubst S (fc 0))=rc 0 j := by
  have hrat := rat_mul S hS dp0_ne fc0_fraction
  have hn : coeff 0 (polyEval S dp0)≠0 := by
    rw [coeff_zero_eq_constantCoeff_apply,polyEval_const S hS]
    exact RatFunc.algebraMap_ne_zero dp0_ne
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp0 (k : ℕ) := power_zero_coeff S hS k
  have hp1 (j : ℕ) (hj : j≤6) := power_coeff_1 S hS hSq j hj
  have hcheck (k : ℕ) (hk : k≤6) :
      coeff k (Rhat 0*polyEval S dp0)=coeff k (polyEval S np0) := by
    interval_cases k <;>
      norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ,coeff_Rhat,polyEval,np0,dp0,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_pow,
        RingHom.comp_apply,coeff_C_mul,← RatFunc.algebraMap_eq_C,
        hp0,hp1,hs,rc,pc,sqc,rcRow0,rcRow1,rcRow2,rcRow3,rcRow4,rcRow5,rcRow6,hS,Rhat_const,
        -PowerSeries.coeff_zero_eq_constantCoeff] <;>
      field_simp [gen_ne,one_add_gen_ne] <;> ring
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hb : Below j (ch07RatSubst S (fc 0)) (Rhat 0) := by
      intro k hk
      rw [coeff_Rhat]
      exact ih k hk (hk.le.trans hj)
    have hh := coeff_mul_delta hb (show Below j (polyEval S dp0) (polyEval S dp0) from fun _ _ => rfl)
    rw [hrat,hcheck j hj,sub_self,sub_self,mul_zero,add_zero] at hh
    rw [coeff_Rhat] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hn)

private def np1 : Polynomial ℚ := Polynomial.C (-1:ℚ) + Polynomial.C (1:ℚ) * Polynomial.X^1
private def dp1 : Polynomial ℚ := Polynomial.C (2:ℚ) * Polynomial.X^2
private theorem dp1_ne : dp1≠0 := by
  simp [dp1]

set_option maxHeartbeats 0 in
private theorem fc1_fraction : fc 1=
    algebraMap (Polynomial ℚ) K np1/algebraMap (Polynomial ℚ) K dp1 := by
  norm_num [fc,np1,dp1,c0,← RatFunc.algebraMap_eq_C] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem rat_coeff_1 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤5) :
    coeff j (ch07RatSubst S (fc 1))=rc 1 j := by
  have hrat := rat_mul S hS dp1_ne fc1_fraction
  have hn : coeff 0 (polyEval S dp1)≠0 := by
    rw [coeff_zero_eq_constantCoeff_apply,polyEval_const S hS]
    exact RatFunc.algebraMap_ne_zero dp1_ne
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp0 (k : ℕ) := power_zero_coeff S hS k
  have hp1 (j : ℕ) (hj : j≤6) := power_coeff_1 S hS hSq j hj
  have hp2 (j : ℕ) (hj : j≤5) := power_coeff_2 S hS hSq j hj
  have hcheck (k : ℕ) (hk : k≤5) :
      coeff k (Rhat 1*polyEval S dp1)=coeff k (polyEval S np1) := by
    interval_cases k <;>
      norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ,coeff_Rhat,polyEval,np1,dp1,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_pow,
        RingHom.comp_apply,coeff_C_mul,← RatFunc.algebraMap_eq_C,
        hp0,hp1,hp2,hs,rc,pc,sqc,rcRow0,rcRow1,rcRow2,rcRow3,rcRow4,rcRow5,rcRow6,hS,Rhat_const,
        -PowerSeries.coeff_zero_eq_constantCoeff] <;>
      field_simp [gen_ne,one_add_gen_ne] <;> ring
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hb : Below j (ch07RatSubst S (fc 1)) (Rhat 1) := by
      intro k hk
      rw [coeff_Rhat]
      exact ih k hk (hk.le.trans hj)
    have hh := coeff_mul_delta hb (show Below j (polyEval S dp1) (polyEval S dp1) from fun _ _ => rfl)
    rw [hrat,hcheck j hj,sub_self,sub_self,mul_zero,add_zero] at hh
    rw [coeff_Rhat] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hn)

private def np2 : Polynomial ℚ := Polynomial.C (5:ℚ) + Polynomial.C (-4:ℚ) * Polynomial.X^1 + Polynomial.C (-2:ℚ) * Polynomial.X^2 + Polynomial.C (1:ℚ) * Polynomial.X^4
private def dp2 : Polynomial ℚ := Polynomial.C (16:ℚ) * Polynomial.X^5
private theorem dp2_ne : dp2≠0 := by
  simp [dp2]

set_option maxHeartbeats 0 in
private theorem fc2_fraction : fc 2=
    algebraMap (Polynomial ℚ) K np2/algebraMap (Polynomial ℚ) K dp2 := by
  norm_num [fc,np2,dp2,c0,← RatFunc.algebraMap_eq_C] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem rat_coeff_2 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤4) :
    coeff j (ch07RatSubst S (fc 2))=rc 2 j := by
  have hrat := rat_mul S hS dp2_ne fc2_fraction
  have hn : coeff 0 (polyEval S dp2)≠0 := by
    rw [coeff_zero_eq_constantCoeff_apply,polyEval_const S hS]
    exact RatFunc.algebraMap_ne_zero dp2_ne
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp0 (k : ℕ) := power_zero_coeff S hS k
  have hp1 (j : ℕ) (hj : j≤6) := power_coeff_1 S hS hSq j hj
  have hp2 (j : ℕ) (hj : j≤5) := power_coeff_2 S hS hSq j hj
  have hp3 (j : ℕ) (hj : j≤4) := power_coeff_3 S hS hSq j hj
  have hp4 (j : ℕ) (hj : j≤4) := power_coeff_4 S hS hSq j hj
  have hp5 (j : ℕ) (hj : j≤4) := power_coeff_5 S hS hSq j hj
  have hcheck (k : ℕ) (hk : k≤4) :
      coeff k (Rhat 2*polyEval S dp2)=coeff k (polyEval S np2) := by
    interval_cases k <;>
      norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ,coeff_Rhat,polyEval,np2,dp2,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_pow,
        RingHom.comp_apply,coeff_C_mul,← RatFunc.algebraMap_eq_C,
        hp0,hp1,hp2,hp3,hp4,hp5,hs,rc,pc,sqc,rcRow0,rcRow1,rcRow2,rcRow3,rcRow4,rcRow5,rcRow6,hS,Rhat_const,
        -PowerSeries.coeff_zero_eq_constantCoeff] <;>
      field_simp [gen_ne,one_add_gen_ne] <;> ring
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hb : Below j (ch07RatSubst S (fc 2)) (Rhat 2) := by
      intro k hk
      rw [coeff_Rhat]
      exact ih k hk (hk.le.trans hj)
    have hh := coeff_mul_delta hb (show Below j (polyEval S dp2) (polyEval S dp2) from fun _ _ => rfl)
    rw [hrat,hcheck j hj,sub_self,sub_self,mul_zero,add_zero] at hh
    rw [coeff_Rhat] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hn)

private def np3 : Polynomial ℚ := Polynomial.C (-90:ℚ) + Polynomial.C (75:ℚ) * Polynomial.X^1 + Polynomial.C (102:ℚ) * Polynomial.X^2 + Polynomial.C (-69:ℚ) * Polynomial.X^3 + Polynomial.C (-30:ℚ) * Polynomial.X^4 + Polynomial.C (9:ℚ) * Polynomial.X^5 + Polynomial.C (2:ℚ) * Polynomial.X^6 + Polynomial.C (1:ℚ) * Polynomial.X^7
private def dp3 : Polynomial ℚ := Polynomial.C (192:ℚ) * Polynomial.X^8
private theorem dp3_ne : dp3≠0 := by
  simp [dp3]

set_option maxHeartbeats 0 in
private theorem fc3_fraction : fc 3=
    algebraMap (Polynomial ℚ) K np3/algebraMap (Polynomial ℚ) K dp3 := by
  norm_num [fc,np3,dp3,c0,← RatFunc.algebraMap_eq_C] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem rat_coeff_3 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤3) :
    coeff j (ch07RatSubst S (fc 3))=rc 3 j := by
  have hrat := rat_mul S hS dp3_ne fc3_fraction
  have hn : coeff 0 (polyEval S dp3)≠0 := by
    rw [coeff_zero_eq_constantCoeff_apply,polyEval_const S hS]
    exact RatFunc.algebraMap_ne_zero dp3_ne
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp0 (k : ℕ) := power_zero_coeff S hS k
  have hp1 (j : ℕ) (hj : j≤6) := power_coeff_1 S hS hSq j hj
  have hp2 (j : ℕ) (hj : j≤5) := power_coeff_2 S hS hSq j hj
  have hp3 (j : ℕ) (hj : j≤4) := power_coeff_3 S hS hSq j hj
  have hp4 (j : ℕ) (hj : j≤4) := power_coeff_4 S hS hSq j hj
  have hp5 (j : ℕ) (hj : j≤4) := power_coeff_5 S hS hSq j hj
  have hp6 (j : ℕ) (hj : j≤3) := power_coeff_6 S hS hSq j hj
  have hp7 (j : ℕ) (hj : j≤3) := power_coeff_7 S hS hSq j hj
  have hp8 (j : ℕ) (hj : j≤3) := power_coeff_8 S hS hSq j hj
  have hcheck (k : ℕ) (hk : k≤3) :
      coeff k (Rhat 3*polyEval S dp3)=coeff k (polyEval S np3) := by
    interval_cases k <;>
      norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ,coeff_Rhat,polyEval,np3,dp3,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_pow,
        RingHom.comp_apply,coeff_C_mul,← RatFunc.algebraMap_eq_C,
        hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hs,rc,pc,sqc,rcRow0,rcRow1,rcRow2,rcRow3,rcRow4,rcRow5,rcRow6,hS,Rhat_const,
        -PowerSeries.coeff_zero_eq_constantCoeff] <;>
      field_simp [gen_ne,one_add_gen_ne] <;> ring
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hb : Below j (ch07RatSubst S (fc 3)) (Rhat 3) := by
      intro k hk
      rw [coeff_Rhat]
      exact ih k hk (hk.le.trans hj)
    have hh := coeff_mul_delta hb (show Below j (polyEval S dp3) (polyEval S dp3) from fun _ _ => rfl)
    rw [hrat,hcheck j hj,sub_self,sub_self,mul_zero,add_zero] at hh
    rw [coeff_Rhat] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hn)

private def np4 : Polynomial ℚ := Polynomial.C (3315:ℚ) + Polynomial.C (-2880:ℚ) * Polynomial.X^1 + Polynomial.C (-6243:ℚ) * Polynomial.X^2 + Polynomial.C (4992:ℚ) * Polynomial.X^3 + Polynomial.C (3750:ℚ) * Polynomial.X^4 + Polynomial.C (-2496:ℚ) * Polynomial.X^5 + Polynomial.C (-814:ℚ) * Polynomial.X^6 + Polynomial.C (320:ℚ) * Polynomial.X^7 + Polynomial.C (55:ℚ) * Polynomial.X^8 + Polynomial.C (1:ℚ) * Polynomial.X^10
private def dp4 : Polynomial ℚ := Polynomial.C (3072:ℚ) * Polynomial.X^11
private theorem dp4_ne : dp4≠0 := by
  simp [dp4]

set_option maxHeartbeats 0 in
private theorem fc4_fraction : fc 4=
    algebraMap (Polynomial ℚ) K np4/algebraMap (Polynomial ℚ) K dp4 := by
  norm_num [fc,np4,dp4,c0,← RatFunc.algebraMap_eq_C] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem rat_coeff_4 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤2) :
    coeff j (ch07RatSubst S (fc 4))=rc 4 j := by
  have hrat := rat_mul S hS dp4_ne fc4_fraction
  have hn : coeff 0 (polyEval S dp4)≠0 := by
    rw [coeff_zero_eq_constantCoeff_apply,polyEval_const S hS]
    exact RatFunc.algebraMap_ne_zero dp4_ne
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp0 (k : ℕ) := power_zero_coeff S hS k
  have hp1 (j : ℕ) (hj : j≤6) := power_coeff_1 S hS hSq j hj
  have hp2 (j : ℕ) (hj : j≤5) := power_coeff_2 S hS hSq j hj
  have hp3 (j : ℕ) (hj : j≤4) := power_coeff_3 S hS hSq j hj
  have hp4 (j : ℕ) (hj : j≤4) := power_coeff_4 S hS hSq j hj
  have hp5 (j : ℕ) (hj : j≤4) := power_coeff_5 S hS hSq j hj
  have hp6 (j : ℕ) (hj : j≤3) := power_coeff_6 S hS hSq j hj
  have hp7 (j : ℕ) (hj : j≤3) := power_coeff_7 S hS hSq j hj
  have hp8 (j : ℕ) (hj : j≤3) := power_coeff_8 S hS hSq j hj
  have hp9 (j : ℕ) (hj : j≤2) := power_coeff_9 S hS hSq j hj
  have hp10 (j : ℕ) (hj : j≤2) := power_coeff_10 S hS hSq j hj
  have hp11 (j : ℕ) (hj : j≤2) := power_coeff_11 S hS hSq j hj
  have hcheck (k : ℕ) (hk : k≤2) :
      coeff k (Rhat 4*polyEval S dp4)=coeff k (polyEval S np4) := by
    interval_cases k <;>
      norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ,coeff_Rhat,polyEval,np4,dp4,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_pow,
        RingHom.comp_apply,coeff_C_mul,← RatFunc.algebraMap_eq_C,
        hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hs,rc,pc,sqc,rcRow0,rcRow1,rcRow2,rcRow3,rcRow4,rcRow5,rcRow6,hS,Rhat_const,
        -PowerSeries.coeff_zero_eq_constantCoeff] <;>
      field_simp [gen_ne,one_add_gen_ne] <;> ring
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hb : Below j (ch07RatSubst S (fc 4)) (Rhat 4) := by
      intro k hk
      rw [coeff_Rhat]
      exact ih k hk (hk.le.trans hj)
    have hh := coeff_mul_delta hb (show Below j (polyEval S dp4) (polyEval S dp4) from fun _ _ => rfl)
    rw [hrat,hcheck j hj,sub_self,sub_self,mul_zero,add_zero] at hh
    rw [coeff_Rhat] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hn)

private def np5 : Polynomial ℚ := Polynomial.C (-203400:ℚ) + Polynomial.C (182325:ℚ) * Polynomial.X^1 + Polynomial.C (538200:ℚ) * Polynomial.X^2 + Polynomial.C (-461610:ℚ) * Polynomial.X^3 + Polynomial.C (-514560:ℚ) * Polynomial.X^4 + Polynomial.C (408135:ℚ) * Polynomial.X^5 + Polynomial.C (215760:ℚ) * Polynomial.X^6 + Polynomial.C (-146220:ℚ) * Polynomial.X^7 + Polynomial.C (-38760:ℚ) * Polynomial.X^8 + Polynomial.C (17955:ℚ) * Polynomial.X^9 +
    Polynomial.C (2520:ℚ) * Polynomial.X^10 + Polynomial.C (-330:ℚ) * Polynomial.X^11 + Polynomial.C (-16:ℚ) * Polynomial.X^12 + Polynomial.C (1:ℚ) * Polynomial.X^13
private def dp5 : Polynomial ℚ := Polynomial.C (61440:ℚ) * Polynomial.X^14
private theorem dp5_ne : dp5≠0 := by
  simp [dp5]

set_option maxHeartbeats 0 in
private theorem fc5_fraction : fc 5=
    algebraMap (Polynomial ℚ) K np5/algebraMap (Polynomial ℚ) K dp5 := by
  norm_num [fc,np5,dp5,c0,← RatFunc.algebraMap_eq_C] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem rat_coeff_5 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤1) :
    coeff j (ch07RatSubst S (fc 5))=rc 5 j := by
  have hrat := rat_mul S hS dp5_ne fc5_fraction
  have hn : coeff 0 (polyEval S dp5)≠0 := by
    rw [coeff_zero_eq_constantCoeff_apply,polyEval_const S hS]
    exact RatFunc.algebraMap_ne_zero dp5_ne
  have hs (j : ℕ) (hj : j≤6) := square_coeff S hS hSq j hj
  have hp0 (k : ℕ) := power_zero_coeff S hS k
  have hp1 (j : ℕ) (hj : j≤6) := power_coeff_1 S hS hSq j hj
  have hp2 (j : ℕ) (hj : j≤5) := power_coeff_2 S hS hSq j hj
  have hp3 (j : ℕ) (hj : j≤4) := power_coeff_3 S hS hSq j hj
  have hp4 (j : ℕ) (hj : j≤4) := power_coeff_4 S hS hSq j hj
  have hp5 (j : ℕ) (hj : j≤4) := power_coeff_5 S hS hSq j hj
  have hp6 (j : ℕ) (hj : j≤3) := power_coeff_6 S hS hSq j hj
  have hp7 (j : ℕ) (hj : j≤3) := power_coeff_7 S hS hSq j hj
  have hp8 (j : ℕ) (hj : j≤3) := power_coeff_8 S hS hSq j hj
  have hp9 (j : ℕ) (hj : j≤2) := power_coeff_9 S hS hSq j hj
  have hp10 (j : ℕ) (hj : j≤2) := power_coeff_10 S hS hSq j hj
  have hp11 (j : ℕ) (hj : j≤2) := power_coeff_11 S hS hSq j hj
  have hp12 (j : ℕ) (hj : j≤1) := power_coeff_12 S hS hSq j hj
  have hp13 (j : ℕ) (hj : j≤1) := power_coeff_13 S hS hSq j hj
  have hp14 (j : ℕ) (hj : j≤1) := power_coeff_14 S hS hSq j hj
  have hcheck (k : ℕ) (hk : k≤1) :
      coeff k (Rhat 5*polyEval S dp5)=coeff k (polyEval S np5) := by
    interval_cases k <;>
      norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ,coeff_Rhat,polyEval,np5,dp5,Polynomial.eval₂_add,
        Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_X,Polynomial.eval₂_pow,
        RingHom.comp_apply,coeff_C_mul,← RatFunc.algebraMap_eq_C,
        hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hs,rc,pc,sqc,rcRow0,rcRow1,rcRow2,rcRow3,rcRow4,rcRow5,rcRow6,hS,Rhat_const,
        -PowerSeries.coeff_zero_eq_constantCoeff] <;>
      field_simp [gen_ne,one_add_gen_ne] <;> ring
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hb : Below j (ch07RatSubst S (fc 5)) (Rhat 5) := by
      intro k hk
      rw [coeff_Rhat]
      exact ih k hk (hk.le.trans hj)
    have hh := coeff_mul_delta hb (show Below j (polyEval S dp5) (polyEval S dp5) from fun _ _ => rfl)
    rw [hrat,hcheck j hj,sub_self,sub_self,mul_zero,add_zero] at hh
    rw [coeff_Rhat] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right hn)


private theorem rat_coeff_6 (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (j : ℕ) (hj : j≤0) :
    coeff j (ch07RatSubst S (fc 6))=rc 6 j := by
  have h : j=0 := by omega
  subst j
  rw [coeff_zero_eq_constantCoeff_apply,rat_const S hS]
  norm_num [fc,rc,rcRow0,rcRow1,rcRow2,rcRow3,rcRow4,rcRow5,rcRow6] <;> field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem subst_hat_coeff (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (n : ℕ) (hn : n≤6) :
    coeff n (ch07SeriesSubst S Fhat)=sfc n := by
  have hr0 (j : ℕ) (hj : j≤6) := rat_coeff_0 S hS hSq j hj
  have hr1 (j : ℕ) (hj : j≤5) := rat_coeff_1 S hS hSq j hj
  have hr2 (j : ℕ) (hj : j≤4) := rat_coeff_2 S hS hSq j hj
  have hr3 (j : ℕ) (hj : j≤3) := rat_coeff_3 S hS hSq j hj
  have hr4 (j : ℕ) (hj : j≤2) := rat_coeff_4 S hS hSq j hj
  have hr5 (j : ℕ) (hj : j≤1) := rat_coeff_5 S hS hSq j hj
  have hr6 (j : ℕ) (hj : j≤0) := rat_coeff_6 S hS hSq j hj
  rw [ch07SeriesSubst,coeff_mk]
  interval_cases n <;>
    norm_num [Finset.sum_range_succ,coeff_Fhat,hr0,hr1,hr2,hr3,hr4,hr5,hr6,rc,
      rcRow0,rcRow1,rcRow2,rcRow3,rcRow4,rcRow5,rcRow6,sfc,Fhat_const,rat_const S hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    norm_num [fc,c0] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

set_option maxHeartbeats 0 in
private theorem fraction_check (S : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (n : ℕ) (hn : n≤6) :
    coeff n (Fhat+C alpha*ch07ExpNegX*Fhat*ch07SeriesSubst S Fhat)=coeff n (1:PS) := by
  have hsub (j : ℕ) (hj : j≤6) := subst_hat_coeff S hS hSq j hj
  interval_cases n <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,coeff_Fhat,hsub,fc,sfc,exp_coeff,alpha,c0,
      Fhat_const,exp_const,subst_const S hS,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

theorem fraction_coeff (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (n : ℕ) (hn : n≤6) : coeff n F=fc n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hb : Below n F Fhat := by
      intro j hj
      rw [coeff_Fhat]
      exact ih j hj (hj.le.trans hn)
    have hh := fraction_delta S F Fhat hS hF Fhat_const hb
    rw [hEq,fraction_check S hS hSq n hn,sub_self,coeff_Fhat] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left gen_ne)

set_option maxHeartbeats 0 in
theorem log_check (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (j : ℕ) (hj : j≤5) : coeff j (Lhat*F)=coeff j (PowerSeries.derivative K F) := by
  have hf (i : ℕ) (hi : i≤6) := fraction_coeff S F hS hSq hF hEq i hi
  interval_cases j <;>
    norm_num [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ,coeff_Lhat,coeff_derivative,hf,fc,lc,alpha,c0,
      hF,Lhat_const,-PowerSeries.coeff_zero_eq_constantCoeff] <;>
    field_simp [gen_ne,one_add_gen_ne] <;> ring

private theorem log_derivative_coeff (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (j : ℕ) (hj : j≤5) :
    coeff j (PowerSeries.derivative K F*F⁻¹)=coeff j Lhat := by
  let W := PowerSeries.derivative K F*F⁻¹
  have hW : W*F=PowerSeries.derivative K F := by
    dsimp [W]
    rw [mul_assoc,PowerSeries.inv_mul_cancel F (hF.symm ▸ c0_ne),mul_one]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hb : Below j W Lhat := fun i hi => ih i hi (hi.le.trans hj)
    have hh := coeff_mul_delta hb (show Below j F F from fun _ _ => rfl)
    rw [hW,log_check S F hS hSq hF hEq j hj,sub_self,sub_self,mul_zero,add_zero,
      coeff_zero_eq_constantCoeff_apply,hF] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right c0_ne)

theorem finite_log (S F : PS) (hS : constantCoeff S=gen)
    (hSq : S^2=1+C (4*alpha)*ch07ExpNegX) (hF : constantCoeff F=c0)
    (hEq : F+C alpha*ch07ExpNegX*F*ch07SeriesSubst S F=1)
    (n : ℕ) (hn : 1≤n) (hn6 : n≤6) :
    ch07FormalLogCoeff F n=lc n := by
  unfold ch07FormalLogCoeff
  rw [log_derivative_coeff S F hS hSq hF hEq (n-1) (by omega),coeff_Lhat,
    show n-1+1=n by omega]
  have hne : (n:K)≠0 := by exact_mod_cast (show n≠0 by omega)
  field_simp [hne] <;> ring

end
end FormalFactorsAux

theorem entry_7_4_1_formal_factors :
    let s : RatFunc ℚ := RatFunc.X
    let a : RatFunc ℚ := (s ^ 2 - 1) / 4
    (∃! S : PowerSeries (RatFunc ℚ), PowerSeries.constantCoeff S = s ∧
        S ^ 2 = 1 + PowerSeries.C (4 * a) * ch07ExpNegX) ∧
    ∀ S : PowerSeries (RatFunc ℚ), PowerSeries.constantCoeff S = s →
      S ^ 2 = 1 + PowerSeries.C (4 * a) * ch07ExpNegX →
      (∃! F : PowerSeries (RatFunc ℚ), PowerSeries.constantCoeff F = 2 / (1 + s) ∧
          F + PowerSeries.C a * ch07ExpNegX * F * ch07SeriesSubst S F = 1) ∧
      ∀ F : PowerSeries (RatFunc ℚ), PowerSeries.constantCoeff F = 2 / (1 + s) →
        F + PowerSeries.C a * ch07ExpNegX * F * ch07SeriesSubst S F = 1 →
        ch07FormalLogCoeff F 1 = a / s ^ 2 ∧
        ch07FormalLogCoeff F 2 = -(a * (1 - a)) / (2 * s ^ 5) ∧
        ch07FormalLogCoeff F 3 = a * (1 - a) * (1 - 14 * a) / (6 * s ^ 8) ∧
        ch07FormalLogCoeff F 4 =
          -(a * (1 - a) * (1 - 66 * a + 378 * a ^ 2 - 20 * a ^ 3)) / (24 * s ^ 11) ∧
        ch07FormalLogCoeff F 5 =
          a * (1 - a) * (1 - 230 * a + 4860 * a ^ 2 - 17000 * a ^ 3 + 1984 * a ^ 4) /
            (120 * s ^ 14) ∧
        ch07FormalLogCoeff F 6 =
          -(a * (1 - a) * (1 - 726 * a + 40530 * a ^ 2 - 455740 * a ^ 3 +
              1155960 * a ^ 4 - 211776 * a ^ 5 + 976 * a ^ 6)) / (720 * s ^ 17) ∧
        ∀ n : ℕ, 2 ≤ n → ∃ p r : Polynomial ℚ,
          r.eval 1 ≠ 0 ∧ Polynomial.aeval (Real.sqrt 5) r ≠ 0 ∧
          ch07FormalLogCoeff F n = a * (1 - a) *
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
              algebraMap (Polynomial ℚ) (RatFunc ℚ) r) := by
  dsimp only
  refine ⟨FormalFactorsAux.square_exists_unique,?_⟩
  intro S hS hSq
  refine ⟨FormalFactorsAux.fraction_exists_unique S hS,?_⟩
  intro F hF hEq
  refine ⟨FormalFactorsAux.log_one S F hS hSq hF hEq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact FormalFactorsAux.finite_log S F hS hSq hF hEq 2 (by decide) (by decide)
  · exact FormalFactorsAux.finite_log S F hS hSq hF hEq 3 (by decide) (by decide)
  · exact FormalFactorsAux.finite_log S F hS hSq hF hEq 4 (by decide) (by decide)
  · exact FormalFactorsAux.finite_log S F hS hSq hF hEq 5 (by decide) (by decide)
  · exact FormalFactorsAux.finite_log S F hS hSq hF hEq 6 (by decide) (by decide)
  · intro n hn
    exact FormalFactorsAux.all_factors S F hS hSq hF hEq n hn
end RamanujanLostNotebook.PartI


