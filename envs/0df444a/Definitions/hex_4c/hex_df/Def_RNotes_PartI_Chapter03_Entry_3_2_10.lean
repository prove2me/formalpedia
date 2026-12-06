-- Prove2me | Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10
-- name    : RNotes_PartI_Chapter03_Entry_3_2_10
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:17:17.094381+00:00
-- url     : https://prove2.me/theorems/4cdffd0b-3b6f-5a95-91eb-306950562250
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.Entry_3_2_10
-- statement:
--   Support module `RNotes.PartI.Chapter03.Entry_3_2_10` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 37 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.Entry_3_2_10 of the rnote repository at 70aab5fc.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_a1.hex_f0.Def_RNotes_PartI_Chapter02_RRSmallBounds
import Definitions.hex_ee.hex_08.Def_RNotes_PartI_Chapter03_RRDegreeTwoLattice
import Definitions.hex_58.hex_85.Def_RNotes_PartI_Chapter03_RRDegreeTwoAnalytic
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 3.2.10

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 92
(one-based PDF page 102); lost notebook p. 365.
Candidate: `AB-LN-P1-C03-ENTRY-03.02.10-P01`.

Verbatim (rendered page read by eye):

    Entry 3.2.10 (p. 365). If
        u := U^{1/5} := q^{1/5}/(1 + q/(1 + q²/(1 + q³/(1 + ⋯))))
    and
        v := V^{1/5} := q^{2/5}/(1 + q²/(1 + q⁴/(1 + q⁶/(1 + ⋯)))),
    then
    (a) (v − u²)/(v + u²) = u v²,
    (b) U V²(U² + V) + U² − V + 10 U V (U V − U + V + 1) = 0,
    (c) U = t((1 − t)/(1 + t))²  and  V = t²(1 + t)/(1 − t),
    where t ≤ √5 − 2.

So `u = R(q)`, `v = R(q²)`, `U = u⁵`, `V = v⁵`.  Domain: real `0 < q < 1`
(fractional powers `q^{1/5}`, `q^{2/5}` taken positive); `R` is the real
Rogers--Ramanujan continued fraction of `RNotes.PartI.Chapter02.Basic`.
Part (c) is read existentially: there is a real `t ≤ √5 − 2` with both
equalities.

Numerical check (mpmath, 40 digits, cf depth 500), at `q = 0.3, 0.07, 0.6`:
(a) residual ≤ 2.3e-41, (b) ≤ 2.2e-42; (c) solving `V = t²(1+t)/(1−t)` gives
`t = 0.19818, 0.06480, 0.23560` (all `≤ √5 − 2 = 0.23607`) and then the `U`
equation holds to ≤ 5e-42.  Verdict: TRUE.

## Proof (Q16930)

The degree-two theta lattice reindexing gives the product certificate, which
algebraically reduces to the crossed RR relation (a). The parameterization (c)
follows from solving the rational equations, and (b) is a polynomial identity.
-/

namespace RNotes.PartI.Chapter03.RRDegreeTwoTheta

open RNotes.PartI.Chapter02
open RNotesQseries.PartII.Ch07
  (rrPoly rrPolyH rrPoly_eq_of_recurrence rrPolyH_eq_of_recurrence)

-- Keep the original real tail despite importing the complex Chapter03 tail.
local notation "cfTail" => RNotes.PartI.Chapter02.cfTail

/-! Finite continuants for the degree-two theta lattice. -/

noncomputable def d (q : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | n + 2, k =>
      d q (n + 1) (k + 1) + q ^ (k + 1) * d q n (k + 2)

@[simp] theorem d_zero (q : ℝ) (k : ℕ) : d q 0 k = 1 := rfl
@[simp] theorem d_one (q : ℝ) (k : ℕ) : d q 1 k = 1 := rfl

theorem d_left (q : ℝ) (n k : ℕ) :
    d q (n + 2) k =
      d q (n + 1) (k + 1) + q ^ (k + 1) * d q n (k + 2) := rfl

theorem d_right (q : ℝ) (n k : ℕ) :
    d q (n + 2) k = d q (n + 1) k + q ^ (k + n + 1) * d q n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ih =>
    match n with
    | 0 => simp [d]
    | 1 => simp [d] <;> ring
    | m + 2 =>
      rw [d_left q (m + 2) k, d_left q (m + 1) k, d_left q m k]
      rw [ih (m + 1) (by omega) (k + 1), ih m (by omega) (k + 2)]
      have h1 : k + 1 + (m + 1) + 1 = k + (m + 2) + 1 := by omega
      have h2 : k + 2 + m + 1 = k + (m + 2) + 1 := by omega
      rw [h1, h2]
      ring

theorem d_eq_rrPoly (q : ℝ) (n : ℕ) : d q n 0 = rrPoly q n := by
  change (d q n 0 : ℂ) = rrPoly (q : ℂ) n
  symm
  refine rrPoly_eq_of_recurrence (q : ℂ) (fun m => (d q m 0 : ℂ)) ?_ ?_ ?_ n
  · simp
  · simp
  · intro m
    have hm := congrArg Complex.ofReal (d_right q m 0)
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      Nat.zero_add] using hm

theorem d_eq_rrPolyH (q : ℝ) (n : ℕ) : d q n 1 = rrPolyH q n := by
  change (d q n 1 : ℂ) = rrPolyH (q : ℂ) n
  symm
  refine rrPolyH_eq_of_recurrence (q : ℂ) (fun m => (d q m 1 : ℂ)) ?_ ?_ ?_ n
  · simp
  · simp
  · intro m
    have hm := congrArg Complex.ofReal (d_right q m 1)
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
      show 1 + m + 1 = m + 2 by omega] using hm

/-! Cross determinant for two distinct terminal depths. -/

noncomputable def cross (q : ℝ) (n k s : ℕ) : ℝ :=
  d q (n + 1) k * d q (n + s + 1) (k + 1) -
    d q (n + s + 2) k * d q n (k + 1)

theorem cross_zero (q : ℝ) (k s : ℕ) :
    cross q 0 k s = -(q ^ (k + 1)) * d q s (k + 2) := by
  simp only [cross, Nat.zero_add, d_one, d_zero, one_mul, mul_one, d_left]
  ring

theorem cross_succ (q : ℝ) (n k s : ℕ) :
    cross q (n + 1) k s = -(q ^ (k + 1)) * cross q n (k + 1) s := by
  unfold cross
  rw [show n + 1 + s + 1 = n + s + 2 by omega,
      show n + 1 + s + 2 = (n + s + 1) + 2 by omega]
  rw [d_left q n k, d_left q (n + s + 1) k]
  ring

theorem cross_ne (q : ℝ) (hq0 : q ≠ 0) (n k s : ℕ)
    (h : d q s (k + n + 2) ≠ 0) : cross q n k s ≠ 0 := by
  induction n generalizing k with
  | zero =>
    rw [cross_zero]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq0))
      (by simpa using h)
  | succ n ih =>
    rw [cross_succ]
    apply mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hq0))
    apply ih (k + 1)
    rw [show k + 1 + n + 2 = k + (n + 1) + 2 by omega]
    exact h

/-! Regularity for the continued fraction. -/

def Good (q : ℝ) : ℕ → ℕ → Prop
  | 0, k => d q 1 k ≠ 0
  | n + 1, k => d q (n + 2) k ≠ 0 ∧ Good q n (k + 1)

theorem good_root (q : ℝ) (n k : ℕ) (h : Good q n k) :
    d q (n + 1) k ≠ 0 := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem good_inner (q : ℝ) (n k : ℕ) (h : Good q n k) :
    d q n (k + 1) ≠ 0 := by
  cases n with
  | zero => simp
  | succ n => exact good_root q n (k + 1) h.2

theorem cfTail_eq_d_div (q : ℝ) (n k : ℕ) (h : Good q n k) :
    cfTail q n k = d q (n + 1) k / d q n (k + 1) := by
  induction n generalizing k with
  | zero => simp [RNotes.PartI.Chapter02.cfTail]
  | succ n ih =>
    have hA := good_root q n (k + 1) h.2
    have hB := good_inner q n (k + 1) h.2
    rw [RNotes.PartI.Chapter02.cfTail, ih (k + 1) h.2, d_left q n k]
    field_simp [hA, hB] <;> ring

theorem Fapprox_eq_poly (q : ℝ) (n : ℕ) (h : Good q n 0) :
    Fapprox q n = rrPolyH q n / rrPoly q (n + 1) := by
  rw [Fapprox, ← RRConvergentBridge.cfTail_ofReal q n 0,
    cfTail_eq_d_div q n 0 h, Complex.ofReal_div,
    ← d_eq_rrPolyH q n, ← d_eq_rrPoly q (n + 1)]
  have hA : (d q (n + 1) 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (good_root q n 0 h)
  have hB : (d q n 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (good_inner q n 0 h)
  field_simp [hA, hB] <;> ring

/-! The degree-two crossed relation from the theta lattice. -/

/-- The division-free equation with both rational fifth-power formulas. -/
theorem parameters (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (ha : (v-u^2)/(v+u^2)=u*v^2) :
    let k := u*v^2
    0 < k ∧ k < 1 ∧
      u^5=k*((1-k)/(1+k))^2 ∧
      v^5=k^2*((1+k)/(1-k)) := by
  let k := u*v^2
  change 0 < k ∧ k < 1 ∧
    u^5=k*((1-k)/(1+k))^2 ∧
    v^5=k^2*((1+k)/(1-k))
  have hk0 : 0 < k := by dsimp [k]; positivity
  have hden : v+u^2 ≠ 0 := by positivity
  have h0 : v-u^2=k*(v+u^2) := (div_eq_iff hden).mp ha
  have hrel : v*(1-k)=u^2*(1+k) := by
    linear_combination h0
  have hp : 0 < 1+k := by linarith
  have hk1 : k < 1 := by
    by_contra! hn
    have hn' : v*(1-k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hv.le (sub_nonpos.mpr hn)
    have ht : 0 < u^2*(1+k) := by positivity
    linarith [hrel]
  have hm : 0 < 1-k := by linarith
  have hu2 : u^2=v*((1-k)/(1+k)) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hp.ne').2
    exact hrel.symm
  have hv1 : v=u^2*((1+k)/(1-k)) := by
    rw [← mul_div_assoc]
    exact (eq_div_iff hm.ne').2 hrel
  refine ⟨hk0,hk1,?_,?_⟩
  · calc
      u^5=u*(u^2)^2 := by ring
      _=u*(v*((1-k)/(1+k)))^2 := by rw [hu2]
      _=k*((1-k)/(1+k))^2 := by dsimp [k]; ring
  · calc
      v^5=v^4*v := by ring
      _=v^4*(u^2*((1+k)/(1-k))) :=
        congrArg (fun x : ℝ => v^4*x) hv1
      _=k^2*((1+k)/(1-k)) := by dsimp [k]; ring

/-- No analytic arguments are hidden in the elimination. -/
theorem polynomial_of_parameters (U V k : ℝ)
    (hk0 : 0 < k) (hk1 : k < 1)
    (hU : U=k*((1-k)/(1+k))^2)
    (hV : V=k^2*((1+k)/(1-k))) :
    U*V^2*(U^2+V)+U^2-V+10*U*V*(U*V-U+V+1)=0 := by
  have hp : 1+k ≠ 0 := by linarith
  have hm : 1-k ≠ 0 := by linarith
  rw [hU,hV]
  field_simp [hp,hm]
  <;> ring

end RNotes.PartI.Chapter03.RRDegreeTwoTheta

namespace RNotes.PartI.Chapter03.RRDegreeTwoAlgebra

noncomputable def a : ℝ := Real.sqrt 5 - 2
noncomputable def M : ℝ := (5*Real.sqrt 5-11)/2

theorem a_bounds : 0 < a ∧ a < 1 := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  unfold a
  constructor
  · by_contra! h
    nlinarith [mul_nonneg hn (sub_nonneg.mpr (show Real.sqrt 5 ≤ 2 by linarith))]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr (show 3 ≤ Real.sqrt 5 by linarith)) hn]

theorem M_pos : 0 < M := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  unfold M
  by_contra! h
  have hle : Real.sqrt 5 ≤ 11/5 := by linarith
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hle)]

theorem maximum_certificate (k : ℝ) :
    M*(1+k)^2-k*(1-k)^2 =
      (k-a)^2*((Real.sqrt 5+1)/2-k) := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  unfold M a
  linear_combination (2*k+(3-Real.sqrt 5)/2)*hs

theorem endpoint_certificate : a^2*(1+a)=M*(1-a) := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  unfold M a
  linear_combination (Real.sqrt 5-5/2)*hs

theorem U_le_M (k U : ℝ) (hk0 : 0 < k) (hk1 : k < 1)
    (hU : U=k*((1-k)/(1+k))^2) : U ≤ M := by
  have hp : 0 < 1+k := by linarith
  have hs : 2 < Real.sqrt 5 := by
    have h := a_bounds.1
    unfold a at h
    linarith
  have hfac : 0 ≤ (Real.sqrt 5+1)/2-k := by linarith
  have hcert := maximum_certificate k
  have hnn : 0 ≤ (k-a)^2*((Real.sqrt 5+1)/2-k) :=
    mul_nonneg (sq_nonneg _) hfac
  have hmul : k*(1-k)^2 ≤ M*(1+k)^2 := by linarith
  rw [hU, div_pow, ← mul_div_assoc]
  exact (div_le_iff₀ (pow_pos hp _)).2 hmul

/-- The bound needs V≤M, obtained at q² from the same parameterization. -/
theorem k_le_a (k V : ℝ) (hk0 : 0 < k) (hk1 : k < 1)
    (hV : V=k^2*((1+k)/(1-k))) (hVM : V ≤ M) :
    k ≤ a := by
  have hm : 0 < 1-k := by linarith
  have hineq : k^2*(1+k) ≤ M*(1-k) := by
    rw [hV,← mul_div_assoc] at hVM
    exact (div_le_iff₀ hm).mp hVM
  by_contra! hka
  have hapos := a_bounds.1
  have hneg : k^2*(1+k)-M*(1-k)>0 := by
    have h1 : k^2*(1+k)-M*(1-k) =
        (k-a)*(k^2+k*a+a^2+k+a+M) := by
      unfold M a
      have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
      linear_combination (Real.sqrt 5-5/2)*hs
    rw [h1]
    have hpos : 0 < k^2+k*a+a^2+k+a+M := by
      nlinarith [hapos, M_pos, hk0, hk1]
    nlinarith [hka]
  linarith

end RNotes.PartI.Chapter03.RRDegreeTwoAlgebra

namespace RNotes.PartI.Chapter03.Entry_3_2_10

open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter03.RRDegreeTwoTheta
open RNotes.PartI.Chapter03.RRDegreeTwoAlgebra
open RNotes.PartI.Chapter03.RRDegreeTwoLattice

/-! Entry 3.2.10 (a): the degree-two crossed relation.

The proof uses the theta lattice reindexing to establish the product certificate,
then applies degreeTwo_of_certificate to obtain the crossed RR relation.
-/

/-- The product expressions for the degree-two theta lattice. -/
noncomputable def E5 (q : ℝ) : ℝ := qPochR (q^5) (q^5)
noncomputable def P5_1 (q : ℝ) : ℝ := qPochR q (q^5) * qPochR (q^4) (q^5)
noncomputable def P5_2 (q : ℝ) : ℝ := qPochR (q^2) (q^5) * qPochR (q^3) (q^5)
noncomputable def P10_2 (q : ℝ) : ℝ := qPochR (q^2) (q^10) * qPochR (q^8) (q^10)
noncomputable def P10_4 (q : ℝ) : ℝ := qPochR (q^4) (q^10) * qPochR (q^6) (q^10)
noncomputable def P10_1 (q : ℝ) : ℝ := qPochR q (q^10) * qPochR (q^9) (q^10)
noncomputable def P10_3 (q : ℝ) : ℝ := qPochR (q^3) (q^10) * qPochR (q^7) (q^10)

open RNotes.PartI.Chapter03.RRDegreeTwoAnalytic

/-- Entry 3.2.10 (a) using the theta product bridge and lattice identity. -/
private theorem entry_3_2_10_a_candidate
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hTheta :
      R q = q^((1:ℝ)/5)*pairR q 1 5 1/pairR q 1 5 2 ∧
      R (q^2) = q^((2:ℝ)/5)*pairR q 1 10 2/pairR q 1 10 4) :
    (R (q^2)-R q^2)/(R (q^2)+R q^2) =
      R q * R (q^2)^2 := by
  let r : ℝ := q^((1:ℝ)/5)
  let A := pairR q 1 5 1
  let B := pairR q 1 5 2
  let C := pairR q 1 10 2
  let D := pairR q 1 10 4
  let E := pairR q 1 10 1
  let F := pairR q 1 10 3
  have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr : r^5=q := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr2 : r^2=q^((2:ℝ)/5) := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hA : 0 < A := pair_pos q hq0 hq1 5 1 (by decide) (by decide)
  have hB : 0 < B := pair_pos q hq0 hq1 5 2 (by decide) (by decide)
  have hC : 0 < C := pair_pos q hq0 hq1 10 2 (by decide) (by decide)
  have hD : 0 < D := pair_pos q hq0 hq1 10 4 (by decide) (by decide)
  have hF : 0 < F := pair_pos q hq0 hq1 10 3 (by decide) (by decide)
  have hAE : A=E*D := pair5_split1 q hq0 hq1
  have hBF : B=C*F := pair5_split2 q hq0 hq1
  have hc : (F*D-q*E*C)*B^2*C=(F*D+q*E*C)*A^2*D :=
    real_cleared_certificate q hq0 hq1
  have hu : R q = r*A/B := hTheta.1
  have hv : R (q^2)=r^2*C/D := by
    rw [hr2]
    exact hTheta.2
  have hcross := RRDegreeTwoLattice.degreeTwo_of_certificate
    q r A B C D E F hr hB.ne' hC.ne' hD.ne' hF.ne' hAE hBF hc
  change (r^2*C/D)*(1-(r*A/B)*(r^2*C/D)^2) =
    (r*A/B)^2*(1+(r*A/B)*(r^2*C/D)^2) at hcross
  rw [← hu, ← hv] at hcross
  have hu0 : 0 < R q := by
    rw [hu]
    exact div_pos (mul_pos hr0 hA) hB
  have hv0 : 0 < R (q^2) := by
    rw [hv]
    exact div_pos (mul_pos (pow_pos hr0 2) hC) hD
  have hden : R (q^2)+R q^2 ≠ 0 := by positivity
  apply (div_eq_iff hden).2
  linear_combination hcross

/-- Entry 3.2.10 (a). -/
theorem entry_3_2_10_a (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (R (q^2)-R q^2)/(R (q^2)+R q^2) =
      R q * R (q^2)^2 := by
  apply entry_3_2_10_a_candidate q hq0 hq1
  -- Use RRThetaBridge.RR_product_bridge for the theta product bridge.
  simpa only [pairR, one_mul, pow_one,
    show (5:ℕ)-1=4 by decide, show (5:ℕ)-2=3 by decide,
    show (10:ℕ)-2=8 by decide, show (10:ℕ)-4=6 by decide] using
    (RRThetaBridge.RR_product_bridge q hq0 hq1)

/-- Entry 3.2.10 (b), with `U = R(q)⁵`, `V = R(q²)⁵`. -/
theorem entry_3_2_10_b (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let U := R q ^ 5
    let V := R (q ^ 2) ^ 5
    U * V ^ 2 * (U ^ 2 + V) + U ^ 2 - V + 10 * U * V * (U * V - U + V + 1) = 0 := by
  let u : ℝ := R q
  let v : ℝ := R (q ^ 2)
  let k : ℝ := u * v ^ 2
  have hpos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
      0 < R x := by
    exact lt_of_lt_of_le
      (div_pos (Real.rpow_pos_of_pos hx0 ((1 : ℝ) / 5))
        (by linarith : 0 < 1 + x))
      (RRSmallBounds.R_lower x hx0 hx1)
  have hu : 0 < u := hpos q hq0 hq1
  have hv : 0 < v :=
    hpos (q ^ 2) (pow_pos hq0 _)
      (pow_lt_one₀ hq0.le hq1 (by norm_num))
  have ha : (v - u ^ 2) / (v + u ^ 2) = u * v ^ 2 :=
    entry_3_2_10_a q hq0 hq1
  have hparam :
      0 < k ∧ k < 1 ∧
      u ^ 5 = k * ((1 - k) / (1 + k)) ^ 2 ∧
      v ^ 5 = k ^ 2 * ((1 + k) / (1 - k)) :=
    RRDegreeTwoTheta.parameters u v hu hv ha
  rcases hparam with ⟨hk0, hk1, hU, hV⟩
  exact RRDegreeTwoTheta.polynomial_of_parameters
    (u ^ 5) (v ^ 5) k hk0 hk1 hU hV

/-- Entry 3.2.10 (c), with `U = R(q)⁵`, `V = R(q²)⁵`. -/
theorem entry_3_2_10_c (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ t : ℝ, t ≤ Real.sqrt 5 - 2 ∧
      R q ^ 5 = t * ((1 - t) / (1 + t)) ^ 2 ∧
      R (q ^ 2) ^ 5 = t ^ 2 * (1 + t) / (1 - t) := by
  let u : ℝ := R q
  let v : ℝ := R (q ^ 2)
  let w : ℝ := R ((q ^ 2) ^ 2)
  let k : ℝ := u * v ^ 2
  let k2 : ℝ := v * w ^ 2
  have hq20 : 0 < q ^ 2 := pow_pos hq0 _
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hq40 : 0 < (q ^ 2) ^ 2 := pow_pos hq20 _
  have hq41 : (q ^ 2) ^ 2 < 1 :=
    pow_lt_one₀ hq20.le hq21 (by norm_num)
  have hpos (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
      0 < R x := by
    have hl : 0 < x ^ ((1 : ℝ) / 5) / (1 + x) :=
      div_pos (Real.rpow_pos_of_pos hx0 _) (by linarith)
    exact lt_of_lt_of_le hl
      (RRSmallBounds.R_lower x hx0 hx1)
  have hu : 0 < u := hpos q hq0 hq1
  have hv : 0 < v := hpos (q ^ 2) hq20 hq21
  have hw : 0 < w := hpos ((q ^ 2) ^ 2) hq40 hq41

  -- First parameterization: at q.
  have ha : (v - u ^ 2) / (v + u ^ 2) = u * v ^ 2 :=
    entry_3_2_10_a q hq0 hq1
  have hpar :
      0 < k ∧ k < 1 ∧
        u ^ 5 = k * ((1 - k) / (1 + k)) ^ 2 ∧
        v ^ 5 = k ^ 2 * ((1 + k) / (1 - k)) :=
    RRDegreeTwoTheta.parameters u v hu hv ha
  rcases hpar with ⟨hk0, hk1, hU, hV⟩

  -- Second parameterization: at q², with k2 = v*w².
  have ha2 : (w - v ^ 2) / (w + v ^ 2) = v * w ^ 2 :=
    entry_3_2_10_a (q ^ 2) hq20 hq21
  have hpar2 :
      0 < k2 ∧ k2 < 1 ∧
        v ^ 5 = k2 * ((1 - k2) / (1 + k2)) ^ 2 ∧
        w ^ 5 = k2 ^ 2 * ((1 + k2) / (1 - k2)) :=
    RRDegreeTwoTheta.parameters v w hv hw ha2
  rcases hpar2 with ⟨hk20, hk21, hU2, _hV2⟩

  -- V at q is U at q². Bound the latter by the exact maximum.
  have hVM : v ^ 5 ≤ RRDegreeTwoAlgebra.M :=
    RRDegreeTwoAlgebra.U_le_M k2 (v ^ 5) hk20 hk21 hU2
  have hka : k ≤ RRDegreeTwoAlgebra.a :=
    RRDegreeTwoAlgebra.k_le_a k (v ^ 5) hk0 hk1 hV hVM

  -- Return the witness k from the first parameterization.
  refine ⟨k, ?_, ?_, ?_⟩
  · simpa only [RRDegreeTwoAlgebra.a] using hka
  · exact hU
  · calc
      R (q ^ 2) ^ 5 = k ^ 2 * ((1 + k) / (1 - k)) := hV
      _ = k ^ 2 * (1 + k) / (1 - k) := by ring

end RNotes.PartI.Chapter03.Entry_3_2_10


