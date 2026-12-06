-- Prove2me | Definitions.hex_59.hex_c6.Def_RNotes_PartI_Chapter02_Entry_2_4_2
-- name    : RNotes_PartI_Chapter02_Entry_2_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T05:09:00.661745+00:00
-- url     : https://prove2.me/theorems/59c66aba-1626-5443-8fbf-c894b6d16e39
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_4_2
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_4_2 of the rnote repository at 10f18208.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic
import Definitions.hex_0f.hex_47.Def_RNotes_PartI_Chapter02_CM24Core
import Definitions.hex_d9.hex_6c.Def_RNotes_PartI_Chapter02_CM24Values
import Definitions.hex_14.hex_3d.Def_RNotes_PartI_Chapter02_CM24KReduction
import Definitions.hex_9c.hex_b3.Def_RNotes_PartI_Chapter02_CM24New
import Definitions.hex_8d.hex_82.Def_RNotes_PartI_Chapter03_RRDegreeThreeTheta

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.4.2

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 73
(one-based PDF page 83).
Candidate: `AB-LN-P1-C02-ENTRY-02.04.02-P01`.

Verbatim (rendered page read by eye):

    Entry 2.4.2 (p. 210). Let a = 2√15 and b = 3√5 - 1. If
      2c = ((a + b)/(a - b)) 5√5 - 11,
    then
      S^5(e^{-π√(9/5)}) = √(c^2 + 1) - c.

Here `S(q) = -R(-q)` (2.1.2) with `R` the Rogers--Ramanujan continued fraction
(2.1.1); see `RNotes.PartI.Chapter02.Basic`.

Numerical check (mpmath, 40 digits; continued fraction to depth 400):
`S(q)^5 - RHS = 2.9e-41`.  Verdict: TRUE.

The statement asserts that the continued fraction converges and that the fifth
power of its value is the printed number; the equation for `S` follows
(`entry_2_4_2_value`).

Proof: Via the modular polynomial p3 for level 3. The K value at a = sqrt(9/5)
is K9 = (a+b)/(a-b) * 5√5 where a = 2√15, b = 3√5 - 1. This is proved by
showing both -K(sqrt(9/5)) and -K9 are roots of p3 in the interval (-74, -73),
and p3 has a unique root in this interval.
-/

namespace RNotes.PartI.Chapter02.Entry_2_4_2

open Filter RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.CM24Core
open RNotes.PartI.Chapter02.CM24KReduction
open RNotes.PartI.Chapter02.CM24New
local notation "K" => AlgebraicReciprocity.K

/-- The evaluation point. -/
noncomputable def q₀ : ℝ := Real.exp (-Real.pi * Real.sqrt (9 / 5))

/-- `c`, defined by `2c = ((a+b)/(a-b)) 5√5 - 11`. -/
noncomputable def c : ℝ := ((a + b) / (a - b) * (5 * Real.sqrt 5) - 11) / 2

/-- The printed value of `S^5`. -/
noncomputable def value : ℝ :=
  Real.sqrt (c ^ 2 + 1) - c

/-- Entry 2.4.2 conditional on the K value. -/
theorem entry_2_4_2_of_K (hK : K (Real.sqrt (9/5)) = K9) :
    ∃ s : ℝ, Tendsto (srApprox q₀) atTop (nhds s) ∧ s^5=value := by
  have hp : 0 < Real.sqrt (9/5 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  simpa only [AlgebraicReciprocity.q, q₀, value, c, CM24Core.radical, K9]
    using CM24Core.entry_of_K (Real.sqrt (9/5)) K9 hp hK

open RNotes.PartI.Chapter03.RRThetaBridge
  (S_eq_rrUnit rrUnitR_cast rrUnitC)

private theorem entry242_fifthPow (x : ℝ) (hx : 0 < x) :
    (x^((1:ℝ)/5))^5 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

private theorem entry242_fifthRoot (x : ℝ) (hx : 0 < x) :
    (x^5)^((1:ℝ)/5) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num

private theorem entry242_signed_cubic (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    ((S z)^3 - S (z^3)) * (1 + S z * (S (z^3))^3) =
      3 * (S z)^2 * (S (z^3))^2 := by
  let t : ℝ := z^((1:ℝ)/5)
  let u := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR (-z)
  let v := RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR (-(z^3))
  have ht0 : 0 < t := Real.rpow_pos_of_pos hz0 _
  have ht5 : t^5 = z := entry242_fifthPow z hz0
  have hz30 : 0 < z^3 := pow_pos hz0 3
  have hz31 : z^3 < 1 := pow_lt_one₀ hz0.le hz1 (by decide)
  have hzabs : |-z| < 1 := by simpa [abs_of_pos hz0] using hz1
  have hz3abs : |-(z^3)| < 1 := by simpa [abs_of_pos hz30] using hz31
  have hnorm : ‖((-z : ℝ) : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hzabs
  have hzero : ((-z : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (neg_ne_zero.mpr hz0.ne')
  have h := RNotes.PartI.Chapter03.RRDegreeThreeTheta.degreeThree_unitC
    ((-z : ℝ) : ℂ) hzero hnorm
  dsimp only at h
  have huc : (u : ℂ) = rrUnitC ((-z : ℝ) : ℂ) :=
    rrUnitR_cast (-z) hzabs
  have hcast : ((-(z^3) : ℝ) : ℂ) = (((-z : ℝ) : ℂ)^3) := by
    push_cast <;> ring
  have hvc : (v : ℂ) = rrUnitC (((-z : ℝ) : ℂ)^3) := by
    rw [← hcast]
    exact rrUnitR_cast (-(z^3)) hz3abs
  rw [← huc, ← hvc] at h
  have hreal : (v-u^3)*(1+(-z)^2*u*v^3)=3*(-z)*u^2*v^2 := by
    exact_mod_cast h
  have ht35 : (t^3)^5 = z^3 := by
    calc
      _ = (t^5)^3 := by ring
      _ = _ := by rw [ht5]
  have hroot : (z^3)^((1:ℝ)/5) = t^3 := by
    rw [← ht35]
    exact entry242_fifthRoot (t^3) (pow_pos ht0 3)
  have hu : S z = t*u := S_eq_rrUnit z hz0 hz1
  have hv : S (z^3) = t^3*v := by
    rw [S_eq_rrUnit (z^3) hz30 hz31, hroot]
  rw [neg_sq, ← ht5] at hreal
  rw [hu,hv]
  linear_combination -(t^3)*hreal

/-- Eliminate the auxiliary signed cubic variables when the first
quintic defect has square 125. -/
private theorem entry242_cubic_elimination (x y k l : ℝ)
    (hx : 0 < x) (hy : 0 < y)
    (hcub : (x^3-y)*(1+x*y^3)=3*x^2*y^2)
    (hk : k=11+1/x^5-x^5) (hl : l=11+1/y^5-y^5)
    (hk2 : k^2=125) :
    (l^2+(2250-208*k)*l+125)*(l^2+2*k*l+125)=0 := by
  let p := x^2*y
  let r := x/y^2
  have hp0 : p ≠ 0 := mul_ne_zero (pow_ne_zero 2 hx.ne') hy.ne'
  have hr0 : r ≠ 0 := div_ne_zero hx.ne' (pow_ne_zero 2 hy.ne')
  let A := p-1/p
  let B := r-1/r
  let C := p+1/p
  let D := r+1/r
  have hAB : A+B=3 := by
    calc
      _ = ((x^3-y)*(1+x*y^3))/(x^2*y^2) := by
        dsimp only [A,B,p,r]
        field_simp [hx.ne',hy.ne'] <;> ring
      _ = 3 := by
        rw [hcub]
        field_simp [hx.ne',hy.ne'] <;> ring
  have hx5 : x^5=p^2*r := by
    dsimp only [p,r]
    field_simp [hy.ne'] <;> ring
  have hy5 : y^5=p/r^2 := by
    dsimp only [p,r]
    field_simp [hx.ne',hy.ne'] <;> ring
  have hC2 : C^2=A^2+4 := by
    dsimp only [C,A]
    field_simp [hp0] <;> ring
  have hD2 : D^2=B^2+4 := by
    dsimp only [D,B]
    field_simp [hr0] <;> ring
  have hX : 2*(11-k)=A*C*D+(A^2+2)*B := by
    rw [hk,hx5]
    dsimp only [A,B,C,D]
    field_simp [hp0,hr0] <;> ring
  have hY : 2*(11-l)=A*(B^2+2)-C*B*D := by
    rw [hl,hy5]
    dsimp only [A,B,C,D]
    field_simp [hp0,hr0] <;> ring
  let t := A*B
  let d := A-B
  let v := C*D
  have hd2 : d^2=9-4*t := by
    dsimp only [d,t]
    linear_combination (A+B+3)*hAB
  have hv2 : v^2=t^2-8*t+52 := by
    dsimp only [v,t]
    rw [mul_pow,hC2,hD2]
    linear_combination 4*(A+B+3)*hAB
  have hsum : 2*(k+l)=38-3*t-d*v := by
    dsimp only [t,d,v]
    linear_combination -hX-hY-(A*B+2)*hAB
  have hdiff : 2*(l-k)=3*v+d*(t-2) := by
    dsimp only [t,d,v]
    linear_combination hX-hY+C*D*hAB
  have hscaled : (38-3*t-d*v)^2-(3*v+d*(t-2))^2=16*k*l := by
    rw [← hsum,← hdiff]
    ring
  have hdv : 4*d*v=t^2-24*t+88-k*l := by
    linear_combination (-1/16:ℝ)*hscaled +
      ((v^2-(t-2)^2)/16)*hd2 - (t/4)*hv2
  let u := k+l
  let w := (k-8)*(l-8)
  have hW : t^2-12*t=w := by
    dsimp only [w]
    linear_combination 4*hsum-hdv
  have hsquare : (38-3*t-2*u)^2=(9-4*t)*(t^2-8*t+52) := by
    calc
      _ = (d*v)^2 := by dsimp only [u]; rw [hsum]; ring
      _ = _ := by rw [mul_pow,hd2,hv2]
  let m := 61+w+3*u
  let n := u^2-38*u+244+4*w
  have hlin : m*t+n=0 := by
    dsimp only [m,n]
    linear_combination (1/4:ℝ)*hsquare-(t+4)*hW
  have hmt : m*t = -n := by linarith only [hlin]
  have hfinal : n^2+12*m*n-w*m^2=0 := by
    calc
      _ = (m*t)^2-12*m*(m*t)-w*m^2 := by rw [hmt]; ring
      _ = m^2*(t^2-12*t-w) := by ring
      _ = 0 := by rw [hW]; ring
  dsimp only [m,n,u,w] at hfinal
  linear_combination hfinal -
    (k^2-81*k*l+18*k*l^2-k*l^3+125+2250*l+2*l^2+18*l^3)*hk2

/-- The actual K value is a root of p3, derived from the cubic RR
identity at the self-reciprocal nome and the signed quintic defect. -/
private theorem entry242_actual_root : p3 (-k9) = 0 := by
  exact CM24New.k9_actual_root

/-- The K value equality via modular polynomial p3. -/
theorem K9_value : K (Real.sqrt (9/5)) = K9 :=
  CM24KReduction.K9_value_of_unique_root
    entry242_actual_root K9_candidate_root p3_unique
    k9_actual_interval K9_candidate_interval

/-- Entry 2.4.2: the approximants of `S(q₀)` converge, and the fifth power of the
limit is the printed value. -/
theorem entry_2_4_2 : ∃ s : ℝ, Tendsto (srApprox q₀) atTop (nhds s) ∧ s ^ 5 = value :=
  entry_2_4_2_of_K K9_value

/-- Entry 2.4.2 for the limit value `S(q₀)`. -/
theorem entry_2_4_2_value : S q₀ ^ 5 = value := by
  obtain ⟨s, hs, h5⟩ := entry_2_4_2
  rw [S_eq_of_tendsto hs, h5]

end RNotes.PartI.Chapter02.Entry_2_4_2


