-- Prove2me | Definitions.hex_a3.hex_32.Def_RNotes_PartI_Chapter17_Statements
-- name    : RNotes_PartI_Chapter17_Statements
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T21:40:41.20386+00:00
-- url     : https://prove2.me/theorems/a3327ffa-5fb1-5ee4-a53b-f83af8ba62af
-- title:
--   Lost Notebook formalization support module PartI.Chapter17.Statements
-- statement:
--   Support module `RNotes.PartI.Chapter17.Statements` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 89 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter17.Statements of the rnote repository at 163a232e.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 17: modular-equation statements

Source: Andrews--Berndt, printed pp.375--393 (PDF pp.377--395).
All 61 Location-Guide candidate parts are represented below: 14 eta-function
equations, 41 equations in the six groups on pp.350--352 of the lost
notebook, and six equations from the p.349 fragment.
-/
namespace RNotes.PartI.Chapter17
open RNotes MeasureTheory intervalIntegral
/-- Machine-readable provenance record connecting a declaration to the
candidate catalog and the modern edition's printed/PDF pages. -/
structure CandidateLocator where
  sourceId : String
  declarationName : String
  printedPage : Nat
  pdfPage : Nat
  deriving Repr, DecidableEq

/-- The complete 61-part Chapter 17 locator table, in catalog order. -/
def candidateLocators : List CandidateLocator := [
  ⟨"AB-LN-P1-C17-ENTRY-17.02.01-P01", "e17201", 375, 377⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.02-P01", "e17202", 375, 377⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.03-P01", "e17203", 375, 377⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.04-P01", "e17204", 377, 379⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.05-P01", "e17205", 378, 380⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.06-P01", "e17206", 379, 381⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.07-P01", "e17207", 379, 381⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.08-P01", "e17208", 381, 383⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.09-P01", "e17209", 382, 384⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.10-P01", "e17210", 382, 384⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.11-P01", "e17211", 383, 385⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.12-P01", "e17212", 383, 385⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.13-P01", "e17213", 384, 386⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.02.14-P01", "e17214", 384, 386⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.01-P01", "e17301", 385, 387⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.02-P01", "e17302", 385, 387⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.03-P01", "e17303", 385, 387⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.04-P01", "e17304", 385, 387⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.05-P01", "e17305", 385, 387⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.06-P01", "e17306", 385, 387⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.07-P01", "e17307p1", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.07-P02", "e17307p2", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.07-P03", "e17307p3", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.07-P04", "e17307p4", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.08-P01", "e17308p1", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.08-P02", "e17308p2", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.08-P03", "e17308p3", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.08-P04", "e17308p4", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.09-P01", "e17309p1", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.09-P02", "e17309p2", 386, 388⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.10-P01", "e17310", 387, 389⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.11-P01", "e17311", 387, 389⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.12-P01", "e17312", 387, 389⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.13-P01", "e17313", 387, 389⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.14-P01", "e17314", 388, 390⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.15-P01", "e17315", 388, 390⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.16-P01", "e17316", 389, 391⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.17-P01", "e17317", 390, 392⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.18-P01", "e17318", 390, 392⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.19-P01", "e17319", 390, 392⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.20-P01", "e17320", 390, 392⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.21-P01", "e17321p1", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.21-P02", "e17321p2", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.22-P01", "e17322p1", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.22-P02", "e17322p2", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.23-P01", "e17323p1", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.23-P02", "e17323p2", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.24-P01", "e17324p1", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.24-P02", "e17324p2", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.25-P01", "e17325p1", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.25-P02", "e17325p2", 391, 393⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.26-P01", "e17326p1", 392, 394⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.26-P02", "e17326p2", 392, 394⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.27-P01", "e17327p1", 392, 394⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.03.27-P02", "e17327p2", 392, 394⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.04.01-P01", "e17401", 392, 394⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.04.02-P01", "e17402", 392, 394⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.04.03-P01", "e17403", 393, 395⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.04.04-P01", "e17404", 393, 395⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.04.05-P01", "e17405", 393, 395⟩,
  ⟨"AB-LN-P1-C17-ENTRY-17.04.06-P01", "e17406", 393, 395⟩
]


noncomputable def f (q : ℝ) : ℝ := (qPochhammerInfinity q q).re
def domain (q : ℝ) : Prop := 0 < q ∧ q < 1
noncomputable def rp (x r : ℝ) : ℝ := Real.rpow x r

noncomputable def set1u (q : ℝ) : ℝ := f q/(rp q (1/6)*f (q^5))
noncomputable def set1v (q : ℝ) (n : ℕ) : ℝ := f (q^n)/(rp q (n/6)*f (q^(5*n)))
noncomputable def set2u (q : ℝ) : ℝ := Real.sqrt (f (rp q (1/5))/(rp q (1/5)*f (q^5)))
noncomputable def set2v (q : ℝ) (n : ℕ) : ℝ := Real.sqrt (f (rp q (n/5))/(rp q (n/5)*f (q^(5*n))))
noncomputable def set3u (q : ℝ) (n : ℕ) : ℝ := f q/(rp q ((n-1)/24)*f (q^n))
noncomputable def set3v (q : ℝ) (n : ℕ) : ℝ := f (q^5)/(rp q (5*(n-1)/24)*f (q^(5*n)))
noncomputable def set4u (q : ℝ) (n : ℕ) : ℝ := f (q^n)/(rp q ((5-n)/24)*f (q^5))
noncomputable def set4v (q : ℝ) (n : ℕ) : ℝ := f q/(rp q ((5*n-1)/24)*f (q^(5*n)))

/- Printed pp.375--384 / PDF pp.377--386. -/
noncomputable def e17201 (q : ℝ) : Prop := domain q → let u:=set1u q; let v:=set1v q 2; u*v+5/(u*v)=(u/v)^3+(v/u)^3
noncomputable def e17202 (q : ℝ) : Prop := domain q → let u:=set1u q; let v:=set1v q 3; (u*v)^3+(5/(u*v))^3 = -((u/v)^6-(v/u)^6)-9*((u/v)^3+(v/u)^3)
noncomputable def e17203 (q : ℝ) : Prop := domain q → let u:=set1u q; let v:=set1v q 4; (u*v)^3+(5/(u*v))^3=(u/v)^5+(v/u)^5-8*((u/v)^3+(v/u)^3)+4*(u/v+v/u)+4/(u/v+v/u)
noncomputable def e17204 (q : ℝ) : Prop := domain q → let u:=set1u q; let v:=set1v q 5; (u*v)^2+(5/(u*v))^2+5*(u*v+5/(u*v))+15=(v/u)^3
noncomputable def e17205 (q : ℝ) : Prop := domain q → let u:=set1u q; let v:=set1v q 7; (u*v)^3+(5/(u*v))^3=-((u/v)^4-(v/u)^4)-7*((u/v)^3+(v/u)^3)-7*((u/v)^2-(v/u)^2)+14*(u/v+v/u)
noncomputable def e17206 (q : ℝ) : Prop := domain q → let u:=set2u q; let v:=set2v q 2; u*v+5/(u*v)=(u/v)^3+(v/u)^3-2*(u/v+v/u)
noncomputable def e17207 (q : ℝ) : Prop := domain q → let u:=set2u q; let v:=set2v q 3; (u*v)^2+25/(u*v)^2+3*(u/v+v/u)*(u*v+5/(u*v))=(u/v)^4+(v/u)^4-6*((u/v)^2+(v/u)^2)-9
noncomputable def e17208 (q : ℝ) : Prop := domain q → let u:=set3u q 2; let v:=set3v q 2; (u*v)^2+(2/(u*v))^2=(v/u)^3-(u/v)^3
noncomputable def e17209 (q : ℝ) : Prop := domain q → let u:=set3u q 3; let v:=set3v q 3; (u*v)^2+(3/(u*v))^2+5=(v/u)^3-(u/v)^3
noncomputable def e17210 (q : ℝ) : Prop := domain q → let u:=set3u q 4; let v:=set3v q 4; (u*v)^2+(4/(u*v))^2=(v/u)^3+(u/v)^3-5*(v/u+u/v)
noncomputable def e17211 (q : ℝ) : Prop := domain q → let u:=set3u q 5; let v:=set3v q 5; (u*v)^2+(5/(u*v))^2+5*(u*v+5/(u*v))+15=(v/u)^3
noncomputable def e17212 (q : ℝ) : Prop := domain q → let u:=set3u q 7; let v:=set3v q 7; (u*v)^2+(7/(u*v))^2-5=(v/u)^3-(u/v)^3-5*((v/u)^2+(u/v)^2)
noncomputable def e17213 (q : ℝ) : Prop := domain q → let u:=set4u q 2; let v:=set4v q 2; u*v-5/(u*v)=(v/u)^2-(2*u/v)^2
noncomputable def e17214 (q : ℝ) : Prop := domain q → let u:=set4u q 3; let v:=set4v q 3; (u*v)^3-(5/(u*v))^3=(v/u)^4-(3*u/v)^4+(v/u)^2-(3*u/v)^2

/- The modular degree and multiplier conventions from §17.1. -/
noncomputable def K (a : ℝ) : ℝ := ∫ x in 0..Real.pi/2, 1/Real.sqrt (1-a*Real.sin x^2)
noncomputable def nome (a : ℝ) : ℝ := Real.exp (-Real.pi*K (1-a)/K a)
def Degree (n : ℕ) (a b : ℝ) : Prop := 0<a ∧ a<1 ∧ 0<b ∧ b<1 ∧ nome b=nome a^n
def Multiplier (a b m : ℝ) : Prop := m=K a/K b
noncomputable def A (a b : ℝ) := rp (a*b) (1/8)
noncomputable def B (a b : ℝ) := rp ((1-a)*(1-b)) (1/8)
noncomputable def C (a b : ℝ) := rp (a*b*(1-a)*(1-b)) (1/8)
noncomputable def S (a b : ℝ) := Real.sqrt ((1+Real.sqrt (a*b)+Real.sqrt ((1-a)*(1-b)))/2)

/- Printed pp.385--386 / PDF pp.387--388. -/
noncomputable def e17301 (a b : ℝ) : Prop := Degree 2 a b → (1-Real.sqrt (1-a))*(1-Real.sqrt b)=2*Real.sqrt (b*(1-a))
noncomputable def e17302 (a b : ℝ) : Prop := Degree 4 a b → (1-rp (1-a) (1/4))*(1-rp b (1/4))=2*rp (b*(1-a)) (1/4)
noncomputable def e17303 (a b : ℝ) : Prop := Degree 8 a b → (1-rp (1-a) (1/4))*(1-rp b (1/4))=2*rp (16*b*(1-a)) (1/8)
noncomputable def e17304 (a b m : ℝ) : Prop := Degree 2 a b ∧ Multiplier a b m → (1/2)*m^2=(1+Real.sqrt b)/(1+Real.sqrt (1-a)) ∧ (1/2)*m^2=(1+b)/(2-a)
noncomputable def e17305 (a b m : ℝ) : Prop := Degree 4 a b ∧ Multiplier a b m → (1/2)*m=(1+rp b (1/4))/(1+rp (1-a) (1/4)) ∧ (1/2)*m=(1+Real.sqrt b)/(1+Real.sqrt (1-a))
noncomputable def e17306 (a b m : ℝ) : Prop := Degree 16 a b ∧ Multiplier a b m → (1/2)*Real.sqrt m=(1+rp b (1/4))/(1+rp (1-a) (1/4))

/- `17.3.7` has four candidate parts. -/
noncomputable def e17307p1 (a b m : ℝ) : Prop := Degree 2 a b ∧ Multiplier a b m → m*Real.sqrt (1-a)+Real.sqrt b=1
noncomputable def e17307p2 (a b m : ℝ) : Prop := Degree 2 a b ∧ Multiplier a b m → (2/m)*Real.sqrt b+Real.sqrt (1-a)=1
noncomputable def e17307p3 (a b m : ℝ) : Prop := Degree 2 a b ∧ Multiplier a b m → m^2*Real.sqrt (1-a)+b=1
noncomputable def e17307p4 (a b m : ℝ) : Prop := Degree 2 a b ∧ Multiplier a b m → (4/m^2)*Real.sqrt b+(1-a)=1
/- `17.3.8` has four candidate parts. -/
noncomputable def e17308p1 (a b m : ℝ) : Prop := Degree 4 a b ∧ Multiplier a b m → Real.sqrt m*rp (1-a) (1/4)+rp b (1/4)=1
noncomputable def e17308p2 (a b m : ℝ) : Prop := Degree 4 a b ∧ Multiplier a b m → (2/Real.sqrt m)*rp b (1/4)+rp (1-a) (1/4)=1
noncomputable def e17308p3 (a b m : ℝ) : Prop := Degree 4 a b ∧ Multiplier a b m → m*rp (1-a) (1/4)+Real.sqrt b=1
noncomputable def e17308p4 (a b m : ℝ) : Prop := Degree 4 a b ∧ Multiplier a b m → (4/m)*rp b (1/4)+Real.sqrt (1-a)=1
/- `17.3.9` has two candidate parts. -/
noncomputable def e17309p1 (a b m : ℝ) : Prop := Degree 8 a b ∧ Multiplier a b m → Real.sqrt m*rp (1-a) (1/8)+rp b (1/4)=1
noncomputable def e17309p2 (a b m : ℝ) : Prop := Degree 8 a b ∧ Multiplier a b m → (2*Real.sqrt 2/Real.sqrt m)*rp b (1/8)+rp (1-a) (1/4)=1

/- Printed pp.387--390 / PDF pp.389--392. -/
noncomputable def e17310 (a b : ℝ) : Prop := Degree 3 a b → rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4)=1
noncomputable def e17311 (a b : ℝ) : Prop := Degree 7 a b → A a b+B a b=1
noncomputable def e17312 (a b : ℝ) : Prop := Degree 15 a b →
  rp (a*b) (1/16)*(rp ((1+Real.sqrt a)*(1+Real.sqrt b)) (1/4)+rp ((1-Real.sqrt a)*(1-Real.sqrt b)) (1/4))+
  rp ((1-a)*(1-b)) (1/16)*(rp ((1+Real.sqrt (1-a))*(1+Real.sqrt (1-b))) (1/4)+rp ((1-Real.sqrt (1-a))*(1-Real.sqrt (1-b))) (1/4))=Real.sqrt 2
noncomputable def e17313 (a b : ℝ) : Prop := Degree 31 a b →
  rp (a*b) (1/32)*(rp ((1+Real.sqrt a)*(1+Real.sqrt b)) (1/8)*Real.sqrt (1+rp (a*b) (1/4)+rp ((1-Real.sqrt a)*(1-Real.sqrt b)) (1/4)) + rp ((1-Real.sqrt a)*(1-Real.sqrt b)) (1/8)*Real.sqrt (1+rp (a*b) (1/4)+rp ((1+Real.sqrt a)*(1+Real.sqrt b)) (1/4))) +
  rp ((1-a)*(1-b)) (1/32)*(rp ((1+Real.sqrt (1-a))*(1+Real.sqrt (1-b))) (1/8)*Real.sqrt (1+rp ((1-a)*(1-b)) (1/4)+rp ((1-Real.sqrt (1-a))*(1-Real.sqrt (1-b))) (1/4)) + rp ((1-Real.sqrt (1-a))*(1-Real.sqrt (1-b))) (1/8)*Real.sqrt (1+rp ((1-a)*(1-b)) (1/4)+rp ((1+Real.sqrt (1-a))*(1+Real.sqrt (1-b))) (1/4))) = rp 2 (3/4)
noncomputable def e17314 (a b : ℝ) : Prop := Degree 7 a b → S a b=A a b+B a b-C a b
noncomputable def e17315 (a b : ℝ) : Prop := (∃ g, Degree 3 g a ∧ Degree 5 g b) → S a b=A a b+B a b-C a b
noncomputable def e17316 (a b : ℝ) : Prop := Degree 15 a b → S a b=A a b+B a b+C a b
/- The lost-notebook display on PDF p.392 has the editorially identified
wrong final term `2^(2/3) * product^(1/6)`.  Keep that literal reading
separate from the corrected modern formula used below. -/
noncomputable def e17317_sourcePrinted (a b : ℝ) : Prop :=
  Degree 23 a b →
    S a b = (1/2) * (1 + rp (a*b) (1/4) + rp ((1-a)*(1-b)) (1/4)) +
      rp 2 (2/3) * rp (a*b*(1-a)*(1-b)) (1/6)
/- Modern edited correction of the final term in (17.3.17). -/
noncomputable def e17317 (a b : ℝ) : Prop := Degree 23 a b →
  S a b=(1/2)*(1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4))+rp 2 (1/3)*rp (a*b*(1-a)*(1-b)) (1/12)
noncomputable def e17318 (a b : ℝ) : Prop := Degree 31 a b → S a b=1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4)-A a b-B a b-C a b
noncomputable def e17319 (a b : ℝ) : Prop := Degree 47 a b → S a b=(1/2)*(1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4))+rp (a*b*(1-a)*(1-b)/256) (1/24)*(1+A a b+B a b)
noncomputable def e17320 (a b : ℝ) : Prop := Degree 71 a b → S a b=1+rp (a*b) (1/4)+rp ((1-a)*(1-b)) (1/4)-A a b-B a b+C a b+rp 2 (2/3)*rp (a*b*(1-a)*(1-b)) (1/24)*(A a b+B a b-1)

/- Printed pp.391--392 / PDF pp.393--394: two parts per entry. -/
noncomputable def ratio (a b : ℝ) := b/a
noncomputable def T (a b r : ℝ) := rp (ratio a b) r + rp ((1-b)/(1-a)) r - rp (b*(1-b)/(a*(1-a))) r
noncomputable def e17321p1 (a b m:ℝ):Prop:=Degree 3 a b∧Multiplier a b m→m^2=Real.sqrt (b/a)+Real.sqrt ((1-b)/(1-a))-Real.sqrt (b*(1-b)/(a*(1-a)))
noncomputable def e17321p2 (a b m:ℝ):Prop:=Degree 3 a b∧Multiplier a b m→9/m^2=Real.sqrt (a/b)+Real.sqrt ((1-a)/(1-b))-Real.sqrt (a*(1-a)/(b*(1-b)))
noncomputable def e17322p1 (a b m:ℝ):Prop:=Degree 5 a b∧Multiplier a b m→m=T a b (1/4)
noncomputable def e17322p2 (a b m:ℝ):Prop:=Degree 5 a b∧Multiplier a b m→5/m=T b a (1/4)
noncomputable def e17323p1 (a b m:ℝ):Prop:=Degree 7 a b∧Multiplier a b m→m^2=T a b (1/2)-8*rp (b*(1-b)/(a*(1-a))) (1/3)
noncomputable def e17323p2 (a b m:ℝ):Prop:=Degree 7 a b∧Multiplier a b m→49/m^2=T b a (1/2)-8*rp (a*(1-a)/(b*(1-b))) (1/3)
noncomputable def e17324p1 (a b m:ℝ):Prop:=Degree 9 a b∧Multiplier a b m→Real.sqrt m=T a b (1/8)
noncomputable def e17324p2 (a b m:ℝ):Prop:=Degree 9 a b∧Multiplier a b m→3/Real.sqrt m=T b a (1/8)
noncomputable def e17325p1 (a b m:ℝ):Prop:=Degree 13 a b∧Multiplier a b m→m=T a b (1/4)-4*rp (b*(1-b)/(a*(1-a))) (1/6)
noncomputable def e17325p2 (a b m:ℝ):Prop:=Degree 13 a b∧Multiplier a b m→13/m=T b a (1/4)-4*rp (a*(1-a)/(b*(1-b))) (1/6)
noncomputable def U17 (a b:ℝ):=
  rp (b/a) (1/4)+rp ((1-b)/(1-a)) (1/4)+rp (b*(1-b)/(a*(1-a))) (1/4)-2*rp (b*(1-b)/(a*(1-a))) (1/8)*(1+rp (b/a) (1/8)+rp ((1-b)/(1-a)) (1/8))
noncomputable def e17326p1 (a b m:ℝ):Prop:=Degree 17 a b∧Multiplier a b m→m=U17 a b
noncomputable def e17326p2 (a b m:ℝ):Prop:=Degree 17 a b∧Multiplier a b m→17/m=U17 b a
noncomputable def e17327p1 (a b m:ℝ):Prop:=Degree 25 a b∧Multiplier a b m→Real.sqrt m=T a b (1/8)-2*rp (b*(1-b)/(a*(1-a))) (1/12)
noncomputable def e17327p2 (a b m:ℝ):Prop:=Degree 25 a b∧Multiplier a b m→5/Real.sqrt m=T b a (1/8)-2*rp (a*(1-a)/(b*(1-b))) (1/12)

/- Printed pp.392--393 / PDF pp.394--395. -/
noncomputable def P (a b:ℝ):=1-A a b-B a b
noncomputable def Q (a b:ℝ):=S a b-A a b-B a b+C a b
noncomputable def R (a b:ℝ):=4*C a b
noncomputable def e17401 (a b:ℝ):Prop:=Degree 7 a b→P a b^2=Q a b ∧ Q a b=0
noncomputable def e17402 (a b:ℝ):Prop:=Degree 23 a b→P a b^2=Q a b ∧ Q a b=rp (R a b) (2/3)
noncomputable def e17403 (a b:ℝ):Prop:=Degree 39 a b→Q a b*(P a b^2-Q a b)=P a b*R a b
noncomputable def e17404 (a b:ℝ):Prop:=Degree 55 a b→Q a b*(P a b^2-Q a b)^2=R a b*(P a b^3-R a b)
noncomputable def e17405 (a b:ℝ):Prop:=Degree 71 a b→P a b^2-Q a b=P a b*rp (R a b) (1/3)
noncomputable def e17406 (a b:ℝ):Prop:=Degree 119 a b→(P a b^2-Q a b)^2=Q a b*rp (R a b) (1/3)*(P a b-rp (R a b) (1/3))

end RNotes.PartI.Chapter17


