-- Prove2me | Definitions.hex_bf.hex_59.Def_B66P0604
-- name    : B66P0604
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:19:05.691334+00:00
-- url     : https://prove2.me/theorems/bf59c9f1-3c48-5eb9-9914-ff41a09a0394
-- title:
--   Formal Boolean quotients of disjoint star polynomials
-- statement:
--   The four coordinates are actual total degrees of formal polynomials (the two leaf coordinates sum them), not evaluation degrees or the sizes of general IPS proofs. For each star every leaf subset is achievable by placing that subset before the center and the other leaves after it.
-- source:
--   Formalized research result, inventory entry P06-04.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
namespace StarQuotient
open MvPolynomial
abbrev P (k : ℕ) := MvPolynomial (Bool × Option (Fin k)) (ZMod 2)
noncomputable def x (k : ℕ) (b : Bool) : P k := X (b,none)
noncomputable def y {k : ℕ} (b : Bool) (i : Fin k) : P k := X (b,some i)
noncomputable def delta {k : ℕ} (p : P k) : P k := p^2-p
noncomputable def geom {k : ℕ} (p : P k) (m : ℕ) := ∑ t ∈ Finset.range m,p^t
def exponent {k : ℕ} (a : Finset (Fin k)) (i : Fin k) := if i∈a then 1 else i.val+2
noncomputable def star (k : ℕ) (b : Bool) : P k := delta (x k b) * ∑ i : Fin k,y b i^(i.val+2)
noncomputable def center {k : ℕ} (b : Bool) (a : Finset (Fin k)) : P k := ∑ i : Fin k,y b i^(exponent a i)
noncomputable def leaf {k : ℕ} (b : Bool) (a : Finset (Fin k)) (i : Fin k) : P k :=
  if i∈a then delta (x k b)*geom (y b i) (i.val+1) else 0
noncomputable def score {k : ℕ} (b : Bool) (a : Finset (Fin k)) : ℕ × ℕ :=
  ((center b a).totalDegree,∑ i : Fin k,(leaf b a i).totalDegree)
abbrev Orders (k : ℕ) := Finset (Fin k) × Finset (Fin k)
noncomputable def scores {k : ℕ} (ab : Orders k) := (score false ab.1,score true ab.2)
noncomputable def frontier (k : ℕ) := (Finset.univ.image (@scores k)).filter fun v => ∀ u : Orders k, scores u≤v → v≤scores u
def early {k : ℕ} (h : Fin (k+1)) : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => h.val + 1 < i.val + 2)
end StarQuotient


