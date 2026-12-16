-- Prove2me | Definitions.hex_13.hex_d3.Def_P06BooleanLift
-- name    : P06BooleanLift
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T05:22:27.392527+00:00
-- url     : https://prove2.me/theorems/13d33f7e-6ee1-5371-a9af-c2798c8c4c5a
-- title:
--   Boolean-vanishing polynomials and certificate degree
-- statement:
--   Definitions for Boolean points over F₂, the source ring with paired x and z variables, semantic certificates, and the support-weight degree bound.
-- source:
--   P06-04 mathematical statement supplied for formalization; no novelty claim is made.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.ZMod.Basic

/-! Core mathematical definitions for P06-04. -/
open scoped BigOperators

namespace Definitions.Def_P06BooleanLift

abbrev K := ZMod 2
abbrev Vars (n : ℕ) := Fin n
abbrev SourceVars (n : ℕ) := Sum (Vars n) (Vars n)
abbrev Poly (α : Type*) := MvPolynomial α K

/-- A certificate vanishes at z=0 and recovers p at zᵢ=xᵢ²+xᵢ. -/
def IsCertificate {n : ℕ} (p : Poly (Vars n)) (S : Poly (SourceVars n)) : Prop :=
  MvPolynomial.aeval
    (Sum.elim (fun i : Vars n => (MvPolynomial.X i : Poly (Vars n))) (fun _ => 0)) S = 0 ∧
    MvPolynomial.aeval
      (Sum.elim (fun i : Vars n => (MvPolynomial.X i : Poly (Vars n)))
        (fun i => (MvPolynomial.X i : Poly (Vars n)) ^ 2 + MvPolynomial.X i)) S = p

def VanishesOnBooleanPoints {n : ℕ} (p : Poly (Vars n)) : Prop :=
  ∀ a : Vars n → K, MvPolynomial.aeval a p = 0

def supportCost {n : ℕ} (e : Vars n →₀ ℕ) : ℕ :=
  ∑ i : Vars n, (e i + 1) / 2

def BooleanDegree {n : ℕ} (p : Poly (Vars n)) : ℕ :=
  p.support.sup (fun e : Vars n →₀ ℕ => supportCost (n := n) e)

def MinimumCertificateDegree {n : ℕ} (p : Poly (Vars n)) : Prop :=
  (∃ S : Poly (SourceVars n), IsCertificate p S ∧ S.totalDegree = BooleanDegree p) ∧
  ∀ S : Poly (SourceVars n), IsCertificate p S → BooleanDegree p ≤ S.totalDegree

def MainStatement {n : ℕ} : Prop :=
  ∀ (p : Poly (Vars n)), p ≠ 0 → VanishesOnBooleanPoints p → MinimumCertificateDegree p

end Definitions.Def_P06BooleanLift


