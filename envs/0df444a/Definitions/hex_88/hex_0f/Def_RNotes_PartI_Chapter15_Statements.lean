-- Prove2me | Definitions.hex_88.hex_0f.Def_RNotes_PartI_Chapter15_Statements
-- name    : RNotes_PartI_Chapter15_Statements
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:34:26.132123+00:00
-- url     : https://prove2.me/theorems/880fbd84-c663-5ee4-a01d-1cbd99d1dd60
-- title:
--   Lost Notebook formalization support module PartI.Chapter15.Statements
-- statement:
--   Support module `RNotes.PartI.Chapter15.Statements` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 36 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter15.Statements of the rnote repository at 10f18208.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 15: incomplete elliptic-integral statements

Source: Andrews--Berndt, printed pp.330--365 (PDF pp.333--368).
The 19 declarations follow the Location Guide's part boundaries. Fractional
powers on `(0,1)` use `Real.rpow`; indefinite integrals retain an explicit
antiderivative instead of an invented constant.
-/
namespace RNotes.PartI.Chapter15
open RNotes MeasureTheory intervalIntegral
open scoped BigOperators

noncomputable def f (q : ℝ) : ℝ := (qPochhammerInfinity q q).re
noncomputable def psi (q : ℝ) : ℝ := (∑' n : ℕ, (q : ℂ) ^ (n*(n+1)/2)).re
noncomputable def u (q : ℝ) : ℝ :=
  Real.rpow q (1/5) * (qPochhammerInfinity q (q^5) * qPochhammerInfinity (q^4) (q^5) /
    (qPochhammerInfinity (q^2) (q^5) * qPochhammerInfinity (q^3) (q^5))).re
noncomputable def eisensteinQ (q : ℝ) : ℝ := 1 + 240 * ∑' n : ℕ,
  (n+1 : ℝ)^3 * q^(n+1) / (1-q^(n+1))
noncomputable def eisensteinR (q : ℝ) : ℝ := 1 - 504 * ∑' n : ℕ,
  (n+1 : ℝ)^5 * q^(n+1) / (1-q^(n+1))
def domain (q : ℝ) : Prop := 0 < q ∧ q < 1
noncomputable def E (k a b : ℝ) : ℝ :=
  ∫ x in a..b, 1 / Real.sqrt (1-k*Real.sin x^2)
noncomputable def eps : ℝ := (Real.sqrt 5 + 1)/2

/- Printed pp.330--333 / PDF pp.333--336. -/
/-- `AB-LN-P1-C15-ENTRY-15.03.01-P01`. -/
noncomputable def entry_15_3_1 (q : ℝ) : Prop := domain q →
  (∫ t in Real.exp (-2*Real.pi)..q, Real.sqrt (eisensteinQ t)/t) =
    Real.log ((Real.rpow (eisensteinQ q) (3/2)-eisensteinR q) /
      (Real.rpow (eisensteinQ q) (3/2)+eisensteinR q))

/-- `AB-LN-P1-C15-ENTRY-15.03.02-P01`; printed indefinite integral. -/
noncomputable def entry_15_3_2 (q : ℝ) : Prop := domain q →
  ∃ F : ℝ→ℝ, HasDerivAt F ((8/5)*psi q^5/(psi (q^5)*q)) q ∧
    F q = Real.log (u q^2*u (q^2)^3) + Real.sqrt 5 *
      Real.log ((1+(Real.sqrt 5-2)*u q*u (q^2)^2) /
        (1-(Real.sqrt 5+2)*u q*u (q^2)^2))

/- Printed pp.333--337 / PDF pp.336--340: the three equal expressions
(15.4.1)--(15.4.3) are separate Location-Guide parts. -/
noncomputable def common154 (q : ℝ) : ℝ :=
  Real.rpow 5 (3/4) * ∫ t in 0..q, f t^2*f (t^5)^2/Real.sqrt t
/-- `AB-LN-P1-C15-ENTRY-15.04.01-P01`, (15.4.1). -/
noncomputable def entry_15_4_1_p1 (q : ℝ) : Prop := domain q →
  common154 q = 2*E (Real.rpow eps (-5)*Real.rpow 5 (-3/2))
    (Real.arccos (Real.rpow (eps*u q) (5/2))) (Real.pi/2)
/-- `AB-LN-P1-C15-ENTRY-15.04.01-P02`, (15.4.2). -/
noncomputable def entry_15_4_1_p2 (q : ℝ) : Prop := domain q →
  common154 q = E (Real.rpow eps (-5)*Real.rpow 5 (-3/2)) 0
    (2*Real.arctan (Real.rpow 5 (3/4)*Real.sqrt q*f (q^5)^3/f q^3))
/-- `AB-LN-P1-C15-ENTRY-15.04.01-P03`, (15.4.3). -/
noncomputable def entry_15_4_1_p3 (q : ℝ) : Prop := domain q →
  common154 q = Real.sqrt 5 * E (Real.rpow eps 5*Real.rpow 5 (-1/2)) 0
    (2*Real.arctan (Real.rpow 5 (1/4)*Real.sqrt q*psi (q^5)/psi q))

/- Printed pp.339--340 / PDF pp.342--343. -/
noncomputable def common155 (q : ℝ) : ℝ :=
  Real.rpow 5 (-3/4) * ∫ t in 0..q,
    f t^5 / Real.sqrt (f (Real.rpow t (1/5))*f (t^5)) / Real.rpow t (9/10)
/-- `AB-LN-P1-C15-ENTRY-15.05.01-P01`, (15.5.1). -/
noncomputable def entry_15_5_1_p1 (q : ℝ) : Prop := domain q →
  common155 q = 2*E (Real.rpow eps (-1)*Real.rpow 5 (-1/2))
    (Real.arccos (Real.sqrt (eps*u q))) (Real.pi/2)
/-- `AB-LN-P1-C15-ENTRY-15.05.01-P02`, (15.5.2). -/
noncomputable def entry_15_5_1_p2 (q : ℝ) : Prop := domain q →
  common155 q = E (Real.rpow eps (-1)*Real.rpow 5 (-1/2)) 0
    (2*Real.arctan (Real.rpow 5 (1/4)*Real.rpow q (1/10)*
      Real.sqrt (f (q^5)/f (Real.rpow q (1/5)))))
/-- `AB-LN-P1-C15-ENTRY-15.05.01-P03`, (15.5.3). -/
noncomputable def entry_15_5_1_p3 (q : ℝ) : Prop := domain q →
  common155 q = (1/Real.sqrt 5)*E (Real.rpow eps 5*Real.rpow 5 (-3/2)) 0
    (2*Real.arctan (Real.rpow 5 (3/4)*Real.rpow q (1/10)*
      ((f (Real.rpow q (1/5))+Real.rpow q (1/5)*f (q^5)) /
       (f (Real.rpow q (1/5))+5*Real.rpow q (1/5)*f (q^5))) *
      Real.sqrt (f (q^5)/f (Real.rpow q (1/5)))))

/- Printed pp.342--348 / PDF pp.345--351. -/
/-- `AB-LN-P1-C15-ENTRY-15.06.01-P01`, (15.6.1). The same constant
works for every `q` in the printed domain. -/
noncomputable def entry_15_6_1 : Prop := ∃ C : ℝ, ∀ q : ℝ, domain q →
  (u q)^5 + ((u q)^5)⁻¹ = (1/(2*Real.sqrt q))*f q^3/f (q^5)^3 *
    (C + (∫ t in q..1, f t^8/f (t^5)^4/Real.rpow t (3/2)) +
      125*∫ t in 0..q, f (t^5)^8/f t^4*Real.sqrt t)

noncomputable def G (q : ℝ) : ℝ :=
  2 * Real.sqrt (125*(q*f (q^5)^6/f q^6) + 22 + 1/(q*f (q^5)^6/f q^6))
/-- `AB-LN-P1-C15-ENTRY-15.06.02-P01`, (i). -/
def entry_15_6_2_p1 : Prop := G (Real.exp (-2*Real.pi/Real.sqrt 5)) =
  4*Real.rpow ((Real.sqrt 5+1)/2) (5/2)
/-- `AB-LN-P1-C15-ENTRY-15.06.02-P02`, first equality in (ii). -/
def entry_15_6_2_p2 : Prop := G (Real.exp (-2*Real.pi)) = 6*Real.rpow 5 (1/4)*(3+Real.sqrt 5)
/-- `AB-LN-P1-C15-ENTRY-15.06.02-P03`, second equality in (ii). -/
def entry_15_6_2_p3 : Prop := G (Real.exp (-2*Real.pi/5)) = 6*Real.rpow 5 (1/4)*(3+Real.sqrt 5)

noncomputable def mu (q : ℝ) : ℝ := Real.rpow q (1/5)*f (q^5)/f (Real.rpow q (1/5))
/-- `AB-LN-P1-C15-ENTRY-15.06.03-P01`, (15.6.24). The same constant
works for every `q` in the printed domain. -/
noncomputable def entry_15_6_3 : Prop := ∃ C : ℝ, ∀ q : ℝ, domain q →
  u q + (u q)⁻¹ = 1/(10*Real.sqrt (mu q)) *
    (C + 5*(∫ t in 0..q, Real.rpow (mu t) (3/2)*f t^5/(t*f (t^5))) +
      ∫ t in q..1, Real.rpow (mu t) (-1/2)*f t^5/(t*f (t^5)))

/- Printed pp.351--356 / PDF pp.354--359. -/
noncomputable def v15 (q : ℝ) : ℝ := q*Real.rpow (f q*f (q^15)/(f (q^3)*f (q^5))) 3
noncomputable def base15 (q : ℝ) : ℝ := ∫ t in 0..q, f t*f (t^3)*f (t^5)*f (t^15)
/-- `AB-LN-P1-C15-ENTRY-15.07.01-P01`, (15.7.11). -/
noncomputable def entry_15_7_1_p1 (q : ℝ) : Prop := domain q →
  base15 q = (1/5)*E (9/25)
    (2*Real.arctan ((1/Real.sqrt 5)*Real.sqrt ((1-11*v15 q-v15 q^2)/(1+v15 q-v15 q^2))))
    (2*Real.arctan (1/Real.sqrt 5))
/-- `AB-LN-P1-C15-ENTRY-15.07.01-P02`, (15.7.12). -/
noncomputable def entry_15_7_1_p2 (q : ℝ) : Prop := domain q →
  base15 q = (1/9)*E (1/81)
    (2*Real.arctan ((1-v15 q*eps^(-3 : ℤ))/(1+v15 q*eps^3)*
      Real.sqrt ((1+v15 q*eps)*(1-v15 q*eps^5)/((1-v15 q/eps)*(1+v15 q*eps^(-5 : ℤ))))))
    (Real.pi/2)
/-- `AB-LN-P1-C15-ENTRY-15.07.01-P03`, (15.7.13). -/
noncomputable def entry_15_7_1_p3 (q : ℝ) : Prop := domain q →
  base15 q = (1/4)*E (15/16)
    (Real.arctan ((3-Real.sqrt 5)*Real.sqrt ((1-v15 q/eps)*(1-v15 q*eps^5)/
      ((1+v15 q*eps)*(1+v15 q*eps^(-5 : ℤ)))))) (Real.arctan (3-Real.sqrt 5))

noncomputable def v15b (q : ℝ) : ℝ := q*Real.rpow (f (q^3)*f (q^15)/(f q*f (q^5))) 2
/-- `AB-LN-P1-C15-ENTRY-15.07.02-P01`, (15.7.31). -/
noncomputable def entry_15_7_2 (q : ℝ) : Prop := domain q →
  base15 q = (1/5)*E (9/25) (2*Real.arctan ((1-3*v15b q)/(Real.sqrt 5*(1+3*v15b q))))
    (2*Real.arctan (1/Real.sqrt 5))

/- Printed p.360 / PDF p.363. -/
noncomputable def v14 (q : ℝ) : ℝ := q*Real.rpow (f q*f (q^14)/(f (q^2)*f (q^7))) 4
/-- `AB-LN-P1-C15-ENTRY-15.08.01-P01`, (15.8.14).
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 15.8.1, Andrews–Berndt (15.8.14), printed p. 360. The source defines c = sqrt(13+16*sqrt 
2)/7 on p. 359: the 7 is OUTSIDE the radical. Equation (15.8.15) in the proof confirms the lower 
endpoint acos(c*(1+v)/(1-v)); the indexed display of (15.8.14) drops c at that endpoint. The 
prefactor is 1/sqrt(8*sqrt 2), as confirmed by the differential calculation following (15.8.19). 
Restrict to the increasing branch of v14 up to its Fricke fixed nome; at this endpoint 
v14=(1-c)/(1+c), hence acos has argument 1. There is no zero denominator in E since its 
parameter is strictly between 0 and 1. Both endpoints and the prefactor are confirmed by the 
nonzero numerical test. -/
noncomputable def entry_15_8_1 (q : ℝ) : Prop :=
  domain q ∧ q ≤ Real.exp (-2*Real.pi / Real.sqrt 14) →
  (∫ t in 0..q, f t * f (t^2) * f (t^7) * f (t^14)) =
    (1 / Real.sqrt (8*Real.sqrt 2)) *
      E ((16*Real.sqrt 2-13)/(32*Real.sqrt 2))
        (Real.arccos ((Real.sqrt (13+16*Real.sqrt 2)/7) *
          (1+v14 q)/(1-v14 q)))
        (Real.arccos (Real.sqrt (13+16*Real.sqrt 2)/7))

/- Printed p.365 / PDF p.368. -/
noncomputable def v35 (q : ℝ) : ℝ := q*f q*f (q^35)/(f (q^5)*f (q^7))
/-- `AB-LN-P1-C15-ENTRY-15.09.01-P01`.
Corrected 2026-12-02 (Q18847, checked with mpmath at two points): Entry 15.9.1, Andrews–Berndt, printed p. 364 (the substitution v is defined in (15.9.1)). The 
displayed positive radical represents the increasing branch of v35, ending at the Fricke fixed 
nome exp(-2π/√35). On its open integration interval the radicand is positive. At the turning 
point the simple zero at the upper endpoint is an integrable square-root singularity; its 
totalized value at that one endpoint does not affect intervalIntegral. -/
noncomputable def entry_15_9_1 (q : ℝ) : Prop :=
  domain q ∧ q ≤ Real.exp (-2*Real.pi / Real.sqrt 35) →
  (∫ t in 0..q, t * f t * f (t^5) * f (t^7) * f (t^35)) =
    ∫ t in 0..v35 q,
      t / Real.sqrt ((1+t-t^2)*(1-5*t-9*t^3-5*t^5-t^6))

end RNotes.PartI.Chapter15


