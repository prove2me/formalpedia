-- Prove2me | Definitions.hex_fd.hex_81.Def_RNotes_PartI_Chapter01_SecondIdentity
-- name    : RNotes_PartI_Chapter01_SecondIdentity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:33:00.711182+00:00
-- url     : https://prove2.me/theorems/fd81d1d7-34b6-5c1a-afc8-4cb6a3904169
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.SecondIdentity
-- statement:
--   Support module `RNotes.PartI.Chapter01.SecondIdentity` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.SecondIdentity of the rnote repository at 163a232e.

import Definitions.hex_a2.hex_d5.Def_RNotes_PartI_Chapter01_SecondIdentityLattice
import Definitions.hex_3e.hex_57.Def_RNotes_PartI_Chapter01_Entry_1_2_2_First

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 1.2.2: the second identity by an index-five lattice dissection

Source: Andrews--Berndt, *Ramanujan's Lost Notebook*, Part I, printed
pp. 16--18, full-volume PDF pp. 27--29, equations (1.2.11)--(1.2.17).
Our first coordinate is the book's `v` and our second is its `u`; hence the
book's `2u+v` is `u+2v` in the coordinate order used here.

The finite coset partition from `SecondIdentityLattice` is lifted to absolutely
convergent bilateral sums. The only analytic hypothesis is the natural
original-q domain `‖λ^5 q^3‖ < 1`; all monomial matching includes zero parameters.
-/

namespace RNotes.SecondIdentity
open scoped BigOperators
open RNotes.PartI.Chapter01.Entry_1_2_2

/-- Absolute convergence allows a weighted product of theta sums to be
expanded as a double sum. This is the analytic bridge used for each coset. -/
theorem weightedProduct (w a b c d : ℂ)
    (hf : ThetaSummable a b) (hg : ThetaSummable c d) :
    (∑' p : ℤ × ℤ, w*ramanujanThetaTerm a b p.1*ramanujanThetaTerm c d p.2) =
      w*ramanujanTheta a b*ramanujanTheta c d := by
  have hfg := summable_mul_of_summable_norm hf.norm hg.norm
  calc
    _ = w * (∑' p : ℤ × ℤ, ramanujanThetaTerm a b p.1 *
        ramanujanThetaTerm c d p.2) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro p
      ring
    _ = _ := by
      rw [← hf.tsum_mul_tsum hg hfg]
      exact (mul_assoc _ _ _).symm

/-- The polynomial second identity of Entry 1.2.2 follows from the five
cosets of an orthogonal integer lattice of determinant five. Unlike a
quotient formulation, it needs no nonvanishing assumptions. -/
theorem secondCleared (l q : ℂ) (hdom : ‖l^5*q^3‖ < 1) :
    NP l q * NQ l q = A l q ^ 2 - S l q := by
  have hdom5 : ‖(l^5*q^3)^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hdom (by norm_num)
  have small (a b : ℂ) (h : a*b=l^5*q^3) : ThetaSummable a b := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [h] using hdom
  have large (a b : ℂ) (h : a*b=(l^5*q^3)^5) : ThetaSummable a b := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [h] using hdom5
  let H : ℤ × ℤ → ℂ := fun p =>
    ramanujanThetaTerm (-l) (-(l^4*q^3)) p.1 *
      ramanujanThetaTerm (-(l^2*q)) (-(l^3*q^2)) p.2
  have hf := small (-l) (-(l^4*q^3)) (by ring)
  have hg := small (-(l^2*q)) (-(l^3*q^2)) (by ring)
  have hH : Summable H := summable_mul_of_summable_norm hf.norm hg.norm
  have hs : Summable (fun c : Fin 5 × ℤ × ℤ => H (latticeEquiv c)) :=
    hH.comp_injective latticeEquiv.injective
  have hsplit : S l q = ∑' k : Fin 5, ∑' p : ℤ × ℤ, H (latticeEquiv (k,p)) := by
    change (∑' m, ramanujanThetaTerm (-l) (-(l^4*q^3)) m) *
      (∑' n, ramanujanThetaTerm (-(l^2*q)) (-(l^3*q^2)) n) = _
    rw [hf.tsum_mul_tsum hg hH]
    change (∑' p, H p) = _
    rw [← latticeEquiv.tsum_eq H]
    exact hs.tsum_prod
  have h0 : (∑' p : ℤ × ℤ, H (latticeEquiv (0,p))) =
      (1 : ℂ)*l^0*q^0*ramanujanTheta (-(l^10*q^5)) (-(l^15*q^10))*ramanujanTheta (-(l^10*q^5)) (-(l^15*q^10)) := by
    calc
      _ = ∑' p : ℤ × ℤ, (1 : ℂ)*l^0*q^0 *
          ramanujanThetaTerm (-(l^10*q^5)) (-(l^15*q^10)) p.1 * ramanujanThetaTerm (-(l^10*q^5)) (-(l^15*q^10)) p.2 := by
        apply tsum_congr
        intro p
        simpa [H, latticeEquiv, shiftA, shiftB] using class0Term l q p.1 p.2
      _ = _ := weightedProduct _ _ _ _ _ (large _ _ (by ring)) (large _ _ (by ring))
  have h1 : (∑' p : ℤ × ℤ, H (latticeEquiv (1,p))) =
      (-1 : ℂ)*l^1*q^0*ramanujanTheta (-(l^15*q^8)) (-(l^10*q^7))*ramanujanTheta (-(l^20*q^11)) (-(l^5*q^4)) := by
    calc
      _ = ∑' p : ℤ × ℤ, (-1 : ℂ)*l^1*q^0 *
          ramanujanThetaTerm (-(l^15*q^8)) (-(l^10*q^7)) p.1 * ramanujanThetaTerm (-(l^20*q^11)) (-(l^5*q^4)) p.2 := by
        apply tsum_congr
        intro p
        simpa [H, latticeEquiv, shiftA, shiftB] using class1Term l q p.1 p.2
      _ = _ := weightedProduct _ _ _ _ _ (large _ _ (by ring)) (large _ _ (by ring))
  have h2 : (∑' p : ℤ × ℤ, H (latticeEquiv (2,p))) =
      (-1 : ℂ)*l^2*q^1*ramanujanTheta (-(l^20*q^11)) (-(l^5*q^4))*ramanujanTheta (-(l^5*q^2)) (-(l^20*q^13)) := by
    calc
      _ = ∑' p : ℤ × ℤ, (-1 : ℂ)*l^2*q^1 *
          ramanujanThetaTerm (-(l^20*q^11)) (-(l^5*q^4)) p.1 * ramanujanThetaTerm (-(l^5*q^2)) (-(l^20*q^13)) p.2 := by
        apply tsum_congr
        intro p
        simpa [H, latticeEquiv, shiftA, shiftB] using class2Term l q p.1 p.2
      _ = _ := weightedProduct _ _ _ _ _ (large _ _ (by ring)) (large _ _ (by ring))
  have h3 : (∑' p : ℤ × ℤ, H (latticeEquiv (3,p))) =
      (1 : ℂ)*l^3*q^1*ramanujanTheta (-(l^25*q^14)) (-(l^0*q^1))*ramanujanTheta (-(l^15*q^8)) (-(l^10*q^7)) := by
    calc
      _ = ∑' p : ℤ × ℤ, (1 : ℂ)*l^3*q^1 *
          ramanujanThetaTerm (-(l^25*q^14)) (-(l^0*q^1)) p.1 * ramanujanThetaTerm (-(l^15*q^8)) (-(l^10*q^7)) p.2 := by
        apply tsum_congr
        intro p
        simpa [H, latticeEquiv, shiftA, shiftB] using class3Term l q p.1 p.2
      _ = _ := weightedProduct _ _ _ _ _ (large _ _ (by ring)) (large _ _ (by ring))
  have h4 : (∑' p : ℤ × ℤ, H (latticeEquiv (4,p))) =
      (1 : ℂ)*l^4*q^2*ramanujanTheta (-(l^5*q^2)) (-(l^20*q^13))*ramanujanTheta (-(l^25*q^14)) (-(l^0*q^1)) := by
    calc
      _ = ∑' p : ℤ × ℤ, (1 : ℂ)*l^4*q^2 *
          ramanujanThetaTerm (-(l^5*q^2)) (-(l^20*q^13)) p.1 * ramanujanThetaTerm (-(l^25*q^14)) (-(l^0*q^1)) p.2 := by
        apply tsum_congr
        intro p
        simpa [H, latticeEquiv, shiftA, shiftB] using class4Term l q p.1 p.2
      _ = _ := weightedProduct _ _ _ _ _ (large _ _ (by ring)) (large _ _ (by ring))
  rw [tsum_fintype] at hsplit
  simp only [Fin.sum_univ_succ] at hsplit
  norm_num only [Fin.succ, Fin.reduceFinMk, Fin.sum_univ_zero, add_zero] at hsplit
  change S l q = (∑' p, H (latticeEquiv (0,p))) +
    ((∑' p, H (latticeEquiv (1,p))) +
      ((∑' p, H (latticeEquiv (2,p))) +
        ((∑' p, H (latticeEquiv (3,p))) +
          (∑' p, H (latticeEquiv (4,p)))))) at hsplit
  rw [h0, h1, h2, h3, h4] at hsplit
  simp only [pow_zero, pow_one, mul_one, one_mul] at hsplit
  have swap := Entry_1_2_2_Probe.ramanujanTheta_swap
  rw [swap (-(l^15*q^8)) (-(l^10*q^7)),
    swap (-(l^20*q^11)) (-(l^5*q^4)),
    swap (-(l^25*q^14)) (-q)] at hsplit
  unfold NP NQ A
  linear_combination hsplit

end RNotes.SecondIdentity


