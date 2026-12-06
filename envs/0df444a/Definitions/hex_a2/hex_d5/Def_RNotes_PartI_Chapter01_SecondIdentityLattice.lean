-- Prove2me | Definitions.hex_a2.hex_d5.Def_RNotes_PartI_Chapter01_SecondIdentityLattice
-- name    : RNotes_PartI_Chapter01_SecondIdentityLattice
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:32:35.997231+00:00
-- url     : https://prove2.me/theorems/a2d5d466-8f72-55ad-9e76-02d1c722ddd7
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.SecondIdentityLattice
-- statement:
--   Support module `RNotes.PartI.Chapter01.SecondIdentityLattice` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.SecondIdentityLattice of the rnote repository at 163a232e.

import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The determinant-five lattice behind Entry 1.2.2

Source: Andrews--Berndt, *Ramanujan's Lost Notebook*, Part I, printed
pp. 16--18, full-volume PDF pp. 27--29, equations (1.2.11)--(1.2.17).
Our first coordinate is the book's `v` and our second is its `u`; hence the
book's `2u+v` is `u+2v` in the coordinate order used here.

The orthogonal integer map `(m,n) ↦ (m+2n,2m-n)` has determinant -5.
Its five cosets separate the product of the two low-level theta series into
five products of fifth-level theta series. All termwise identities use
natural powers, so zero parameters are included without continuity arguments.
-/

namespace RNotes.SecondIdentity
open scoped BigOperators

private theorem negOnePow_two : Int.negOnePow 2 = 1 :=
  Int.negOnePow_two_mul 1

/-- Each signed monomial theta term separates into its parity sign and two
natural monomial exponents. This normalization permits polynomial, including
zero-parameter, comparison of the five lattice cosets. -/
theorem monomialTerm (l q : ℂ) (a b c d : ℕ) (n : ℤ) :
    ramanujanThetaTerm (-(l^a*q^b)) (-(l^c*q^d)) n =
      (n.negOnePow : ℂ) * l^(a*thetaForwardExponent n+c*thetaBackwardExponent n) *
        q^(b*thetaForwardExponent n+d*thetaBackwardExponent n) := by
  have hi : thetaForwardInteger n + thetaBackwardInteger n = n*n := by
    nlinarith [two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hs : (-1 : ℂ)^(thetaForwardExponent n+thetaBackwardExponent n) =
      (n.negOnePow : ℂ) := by
    rw [← Int.cast_negOnePow_natCast]
    push_cast
    rw [thetaForwardExponent_cast, thetaBackwardExponent_cast, hi,
      Int.negOnePow_mul_self]
  unfold ramanujanThetaTerm
  rw [neg_pow (l^a*q^b), neg_pow (l^c*q^d)]
  simp only [mul_pow, ← pow_mul]
  rw [show (-1 : ℂ)^thetaForwardExponent n *
        (l^(a*thetaForwardExponent n)*q^(b*thetaForwardExponent n)) *
        ((-1)^thetaBackwardExponent n *
        (l^(c*thetaBackwardExponent n)*q^(d*thetaBackwardExponent n))) =
      (-1)^(thetaForwardExponent n+thetaBackwardExponent n) *
        l^(a*thetaForwardExponent n+c*thetaBackwardExponent n) *
        q^(b*thetaForwardExponent n+d*thetaBackwardExponent n) by
      simp only [pow_add]; ring]
  rw [hs]

/-- The parity character is preserved by the determinant-five map, up to
the character of the chosen coset representative `(a,b)`. -/
theorem latticeSign (m n a b : ℤ) :
    ((m+2*n+a).negOnePow : ℂ) * ((2*m-n+b).negOnePow : ℂ) =
      ((a+b).negOnePow : ℂ) * (m.negOnePow : ℂ) * (n.negOnePow : ℂ) := by
  simp only [Int.negOnePow_add, Int.negOnePow_sub, Int.negOnePow_two_mul]
  push_cast
  ring

/-- Coset 0: the orthogonal lattice map separates the quadratic exponents
into the indicated two fifth-level theta terms. Natural powers retain all
zero-parameter cases. -/
theorem class0Term (l q : ℂ) (m n : ℤ) :
    ramanujanThetaTerm (-(l^1*q^0)) (-(l^4*q^3)) (m+2*n+(0)) *
      ramanujanThetaTerm (-(l^2*q^1)) (-(l^3*q^2)) (2*m-n+(0)) =
    (1 : ℂ)*l^0*q^0 *
      ramanujanThetaTerm (-(l^10*q^5)) (-(l^15*q^10)) (m) *
      ramanujanThetaTerm (-(l^10*q^5)) (-(l^15*q^10)) (n) := by
  have hl : thetaForwardExponent (m+2*n+(0))+4*thetaBackwardExponent (m+2*n+(0))+2*thetaForwardExponent (2*m-n+(0))+3*thetaBackwardExponent (2*m-n+(0)) = 0+10*thetaForwardExponent (m)+15*thetaBackwardExponent (m)+10*thetaForwardExponent (n)+15*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(0)),
      two_mul_thetaBackwardInteger (m+2*n+(0)),
      two_mul_thetaForwardInteger (2*m-n+(0)),
      two_mul_thetaBackwardInteger (2*m-n+(0)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hq : 0*thetaForwardExponent (m+2*n+(0))+3*thetaBackwardExponent (m+2*n+(0))+1*thetaForwardExponent (2*m-n+(0))+2*thetaBackwardExponent (2*m-n+(0)) = 0+5*thetaForwardExponent (m)+10*thetaBackwardExponent (m)+5*thetaForwardExponent (n)+10*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(0)),
      two_mul_thetaBackwardInteger (m+2*n+(0)),
      two_mul_thetaForwardInteger (2*m-n+(0)),
      two_mul_thetaBackwardInteger (2*m-n+(0)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  simp only [monomialTerm]
  calc
    _ = (((m+2*n+(0)).negOnePow : ℂ)*((2*m-n+(0)).negOnePow : ℂ)) *
        l^(thetaForwardExponent (m+2*n+(0))+4*thetaBackwardExponent (m+2*n+(0))+2*thetaForwardExponent (2*m-n+(0))+3*thetaBackwardExponent (2*m-n+(0))) * q^(0*thetaForwardExponent (m+2*n+(0))+3*thetaBackwardExponent (m+2*n+(0))+1*thetaForwardExponent (2*m-n+(0))+2*thetaBackwardExponent (2*m-n+(0))) := by
      simp only [pow_add, pow_mul]; ring
    _ = _ := by
      rw [latticeSign, hl, hq]
      norm_num [pow_add, pow_mul, Int.negOnePow_add, Int.negOnePow_neg, negOnePow_two]
      ring

/-- Coset 1: the orthogonal lattice map separates the quadratic exponents
into the indicated two fifth-level theta terms. Natural powers retain all
zero-parameter cases. -/
theorem class1Term (l q : ℂ) (m n : ℤ) :
    ramanujanThetaTerm (-(l^1*q^0)) (-(l^4*q^3)) (m+2*n+(1)) *
      ramanujanThetaTerm (-(l^2*q^1)) (-(l^3*q^2)) (2*m-n+(0)) =
    (-1 : ℂ)*l^1*q^0 *
      ramanujanThetaTerm (-(l^15*q^8)) (-(l^10*q^7)) (m) *
      ramanujanThetaTerm (-(l^20*q^11)) (-(l^5*q^4)) (n) := by
  have hl : thetaForwardExponent (m+2*n+(1))+4*thetaBackwardExponent (m+2*n+(1))+2*thetaForwardExponent (2*m-n+(0))+3*thetaBackwardExponent (2*m-n+(0)) = 1+15*thetaForwardExponent (m)+10*thetaBackwardExponent (m)+20*thetaForwardExponent (n)+5*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(1)),
      two_mul_thetaBackwardInteger (m+2*n+(1)),
      two_mul_thetaForwardInteger (2*m-n+(0)),
      two_mul_thetaBackwardInteger (2*m-n+(0)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hq : 0*thetaForwardExponent (m+2*n+(1))+3*thetaBackwardExponent (m+2*n+(1))+1*thetaForwardExponent (2*m-n+(0))+2*thetaBackwardExponent (2*m-n+(0)) = 0+8*thetaForwardExponent (m)+7*thetaBackwardExponent (m)+11*thetaForwardExponent (n)+4*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(1)),
      two_mul_thetaBackwardInteger (m+2*n+(1)),
      two_mul_thetaForwardInteger (2*m-n+(0)),
      two_mul_thetaBackwardInteger (2*m-n+(0)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  simp only [monomialTerm]
  calc
    _ = (((m+2*n+(1)).negOnePow : ℂ)*((2*m-n+(0)).negOnePow : ℂ)) *
        l^(thetaForwardExponent (m+2*n+(1))+4*thetaBackwardExponent (m+2*n+(1))+2*thetaForwardExponent (2*m-n+(0))+3*thetaBackwardExponent (2*m-n+(0))) * q^(0*thetaForwardExponent (m+2*n+(1))+3*thetaBackwardExponent (m+2*n+(1))+1*thetaForwardExponent (2*m-n+(0))+2*thetaBackwardExponent (2*m-n+(0))) := by
      simp only [pow_add, pow_mul]; ring
    _ = _ := by
      rw [latticeSign, hl, hq]
      norm_num [pow_add, pow_mul, Int.negOnePow_add, Int.negOnePow_neg, negOnePow_two]
      ring

/-- Coset 2: the orthogonal lattice map separates the quadratic exponents
into the indicated two fifth-level theta terms. Natural powers retain all
zero-parameter cases. -/
theorem class2Term (l q : ℂ) (m n : ℤ) :
    ramanujanThetaTerm (-(l^1*q^0)) (-(l^4*q^3)) (m+2*n+(0)) *
      ramanujanThetaTerm (-(l^2*q^1)) (-(l^3*q^2)) (2*m-n+(1)) =
    (-1 : ℂ)*l^2*q^1 *
      ramanujanThetaTerm (-(l^20*q^11)) (-(l^5*q^4)) (m) *
      ramanujanThetaTerm (-(l^5*q^2)) (-(l^20*q^13)) (n) := by
  have hl : thetaForwardExponent (m+2*n+(0))+4*thetaBackwardExponent (m+2*n+(0))+2*thetaForwardExponent (2*m-n+(1))+3*thetaBackwardExponent (2*m-n+(1)) = 2+20*thetaForwardExponent (m)+5*thetaBackwardExponent (m)+5*thetaForwardExponent (n)+20*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(0)),
      two_mul_thetaBackwardInteger (m+2*n+(0)),
      two_mul_thetaForwardInteger (2*m-n+(1)),
      two_mul_thetaBackwardInteger (2*m-n+(1)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hq : 0*thetaForwardExponent (m+2*n+(0))+3*thetaBackwardExponent (m+2*n+(0))+1*thetaForwardExponent (2*m-n+(1))+2*thetaBackwardExponent (2*m-n+(1)) = 1+11*thetaForwardExponent (m)+4*thetaBackwardExponent (m)+2*thetaForwardExponent (n)+13*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(0)),
      two_mul_thetaBackwardInteger (m+2*n+(0)),
      two_mul_thetaForwardInteger (2*m-n+(1)),
      two_mul_thetaBackwardInteger (2*m-n+(1)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  simp only [monomialTerm]
  calc
    _ = (((m+2*n+(0)).negOnePow : ℂ)*((2*m-n+(1)).negOnePow : ℂ)) *
        l^(thetaForwardExponent (m+2*n+(0))+4*thetaBackwardExponent (m+2*n+(0))+2*thetaForwardExponent (2*m-n+(1))+3*thetaBackwardExponent (2*m-n+(1))) * q^(0*thetaForwardExponent (m+2*n+(0))+3*thetaBackwardExponent (m+2*n+(0))+1*thetaForwardExponent (2*m-n+(1))+2*thetaBackwardExponent (2*m-n+(1))) := by
      simp only [pow_add, pow_mul]; ring
    _ = _ := by
      rw [latticeSign, hl, hq]
      norm_num [pow_add, pow_mul, Int.negOnePow_add, Int.negOnePow_neg, negOnePow_two]
      ring

/-- Coset 3: the orthogonal lattice map separates the quadratic exponents
into the indicated two fifth-level theta terms. Natural powers retain all
zero-parameter cases. -/
theorem class3Term (l q : ℂ) (m n : ℤ) :
    ramanujanThetaTerm (-(l^1*q^0)) (-(l^4*q^3)) (m+2*n+(1)) *
      ramanujanThetaTerm (-(l^2*q^1)) (-(l^3*q^2)) (2*m-n+(1)) =
    (1 : ℂ)*l^3*q^1 *
      ramanujanThetaTerm (-(l^25*q^14)) (-(l^0*q^1)) (m) *
      ramanujanThetaTerm (-(l^15*q^8)) (-(l^10*q^7)) (n) := by
  have hl : thetaForwardExponent (m+2*n+(1))+4*thetaBackwardExponent (m+2*n+(1))+2*thetaForwardExponent (2*m-n+(1))+3*thetaBackwardExponent (2*m-n+(1)) = 3+25*thetaForwardExponent (m)+0*thetaBackwardExponent (m)+15*thetaForwardExponent (n)+10*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(1)),
      two_mul_thetaBackwardInteger (m+2*n+(1)),
      two_mul_thetaForwardInteger (2*m-n+(1)),
      two_mul_thetaBackwardInteger (2*m-n+(1)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hq : 0*thetaForwardExponent (m+2*n+(1))+3*thetaBackwardExponent (m+2*n+(1))+1*thetaForwardExponent (2*m-n+(1))+2*thetaBackwardExponent (2*m-n+(1)) = 1+14*thetaForwardExponent (m)+1*thetaBackwardExponent (m)+8*thetaForwardExponent (n)+7*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(1)),
      two_mul_thetaBackwardInteger (m+2*n+(1)),
      two_mul_thetaForwardInteger (2*m-n+(1)),
      two_mul_thetaBackwardInteger (2*m-n+(1)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  simp only [monomialTerm]
  calc
    _ = (((m+2*n+(1)).negOnePow : ℂ)*((2*m-n+(1)).negOnePow : ℂ)) *
        l^(thetaForwardExponent (m+2*n+(1))+4*thetaBackwardExponent (m+2*n+(1))+2*thetaForwardExponent (2*m-n+(1))+3*thetaBackwardExponent (2*m-n+(1))) * q^(0*thetaForwardExponent (m+2*n+(1))+3*thetaBackwardExponent (m+2*n+(1))+1*thetaForwardExponent (2*m-n+(1))+2*thetaBackwardExponent (2*m-n+(1))) := by
      simp only [pow_add, pow_mul]; ring
    _ = _ := by
      rw [latticeSign, hl, hq]
      norm_num [pow_add, pow_mul, Int.negOnePow_add, Int.negOnePow_neg, negOnePow_two]
      ring

/-- Coset 4: the orthogonal lattice map separates the quadratic exponents
into the indicated two fifth-level theta terms. Natural powers retain all
zero-parameter cases. -/
theorem class4Term (l q : ℂ) (m n : ℤ) :
    ramanujanThetaTerm (-(l^1*q^0)) (-(l^4*q^3)) (m+2*n+(1)) *
      ramanujanThetaTerm (-(l^2*q^1)) (-(l^3*q^2)) (2*m-n+(-1)) =
    (1 : ℂ)*l^4*q^2 *
      ramanujanThetaTerm (-(l^5*q^2)) (-(l^20*q^13)) (m) *
      ramanujanThetaTerm (-(l^25*q^14)) (-(l^0*q^1)) (n) := by
  have hl : thetaForwardExponent (m+2*n+(1))+4*thetaBackwardExponent (m+2*n+(1))+2*thetaForwardExponent (2*m-n+(-1))+3*thetaBackwardExponent (2*m-n+(-1)) = 4+5*thetaForwardExponent (m)+20*thetaBackwardExponent (m)+25*thetaForwardExponent (n)+0*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(1)),
      two_mul_thetaBackwardInteger (m+2*n+(1)),
      two_mul_thetaForwardInteger (2*m-n+(-1)),
      two_mul_thetaBackwardInteger (2*m-n+(-1)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  have hq : 0*thetaForwardExponent (m+2*n+(1))+3*thetaBackwardExponent (m+2*n+(1))+1*thetaForwardExponent (2*m-n+(-1))+2*thetaBackwardExponent (2*m-n+(-1)) = 2+2*thetaForwardExponent (m)+13*thetaBackwardExponent (m)+14*thetaForwardExponent (n)+1*thetaBackwardExponent (n) := by
    apply Int.ofNat_inj.mp
    push_cast
    simp only [thetaForwardExponent_cast, thetaBackwardExponent_cast]
    nlinarith [two_mul_thetaForwardInteger (m+2*n+(1)),
      two_mul_thetaBackwardInteger (m+2*n+(1)),
      two_mul_thetaForwardInteger (2*m-n+(-1)),
      two_mul_thetaBackwardInteger (2*m-n+(-1)),
      two_mul_thetaForwardInteger m, two_mul_thetaBackwardInteger m,
      two_mul_thetaForwardInteger n, two_mul_thetaBackwardInteger n]
  simp only [monomialTerm]
  calc
    _ = (((m+2*n+(1)).negOnePow : ℂ)*((2*m-n+(-1)).negOnePow : ℂ)) *
        l^(thetaForwardExponent (m+2*n+(1))+4*thetaBackwardExponent (m+2*n+(1))+2*thetaForwardExponent (2*m-n+(-1))+3*thetaBackwardExponent (2*m-n+(-1))) * q^(0*thetaForwardExponent (m+2*n+(1))+3*thetaBackwardExponent (m+2*n+(1))+1*thetaForwardExponent (2*m-n+(-1))+2*thetaBackwardExponent (2*m-n+(-1))) := by
      simp only [pow_add, pow_mul]; ring
    _ = _ := by
      rw [latticeSign, hl, hq]
      norm_num [pow_add, pow_mul, Int.negOnePow_add, Int.negOnePow_neg, negOnePow_two]
      ring

/-! The five representatives are chosen to minimize their nonnegative
monomial prefactors; the last representative has residue -1 rather than 4. -/

/-- First coordinate of each representative of the determinant-five lattice. -/
def shiftA : Fin 5 → ℤ := ![0,1,0,1,1]

/-- Second coordinate of each representative, paired with `shiftA`. -/
def shiftB : Fin 5 → ℤ := ![0,0,1,1,-1]

/-- The class of `(u,v)` is the residue of `u+2v` modulo five. -/
def residue (p : ℤ × ℤ) : Fin 5 :=
  ⟨((p.1+2*p.2)%5).toNat, by
    have hp := Int.emod_nonneg (p.1+2*p.2) (by norm_num : (5 : ℤ) ≠ 0)
    have hq := Int.emod_lt_of_pos (p.1+2*p.2) (by norm_num : (0 : ℤ) < 5)
    omega⟩

/-- The five cosets of the orthogonal index-five lattice partition the full
integer plane. The inverse solves the two linear equations by division by 5;
the residue condition makes both divisions exact. -/
def latticeEquiv : (Fin 5 × ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun c := (c.2.1+2*c.2.2+shiftA c.1, 2*c.2.1-c.2.2+shiftB c.1)
  invFun p := let k := residue p
    (k, (p.1-shiftA k+2*(p.2-shiftB k))/5,
      (2*(p.1-shiftA k)-(p.2-shiftB k))/5)
  left_inv c := by
    rcases c with ⟨k,m,n⟩
    have hk : residue (m+2*n+shiftA k,2*m-n+shiftB k) = k := by
      apply Fin.ext
      fin_cases k <;> simp [residue, shiftA, shiftB] <;> omega
    dsimp
    rw [hk]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> omega
  right_inv p := by
    rcases p with ⟨u,v⟩
    dsimp only
    have hk : (u+2*v)%5 = ((residue (u,v)).val : ℤ) := by
      simp only [residue]
      exact (Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))).symm
    generalize he : residue (u,v) = k at *
    change ((u-shiftA k+2*(v-shiftB k))/5 +
        2*((2*(u-shiftA k)-(v-shiftB k))/5)+shiftA k,
      2*((u-shiftA k+2*(v-shiftB k))/5)-
        (2*(u-shiftA k)-(v-shiftB k))/5+shiftB k) = (u,v)
    fin_cases k <;> norm_num [shiftA, shiftB] at * <;>
      constructor <;> omega

end RNotes.SecondIdentity


