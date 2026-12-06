-- Prove2me | Definitions.hex_cf.hex_03.Def_RNotes_PartI_Chapter01_Entry_1_2_2
-- name    : RNotes_PartI_Chapter01_Entry_1_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:35:14.716759+00:00
-- url     : https://prove2.me/theorems/cf03b775-c2cb-5d23-8385-d22f478995dd
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Entry_1_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter01.Entry_1_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Entry_1_2_2 of the rnote repository at 163a232e.

import Definitions.hex_3e.hex_57.Def_RNotes_PartI_Chapter01_Entry_1_2_2_First
import Definitions.hex_fd.hex_81.Def_RNotes_PartI_Chapter01_SecondIdentity
import Definitions.hex_26.hex_86.Def_RNotes_PartI_Chapter01_ThirdIdentityTheta
import Definitions.hex_97.hex_60.Def_RNotes_PartI_Chapter01_ThirdIdentityRotations

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 1.2.2: product identities and regular-locus formulas

The first-identity module supplies the common theta expressions and their
five-residue dissection. The remaining identities use a determinant-five
lattice decomposition and the homogeneous fifth-root product, respectively.
The ordinary quotients are recovered only on their explicit regular locus.
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_2

open RNotes

/-- Cleared (1.2.2), the book's second identity.  Multiplying `P Q` and the
right side of (1.2.2) through by `A^2` gives the polynomial statement
`NP * NQ = A^2 - S`. -/
theorem secondCleared
    (lambda q : ℂ) (hdom : ‖lambda ^ 5 * q ^ 3‖ < 1) :
    NP lambda q * NQ lambda q = A lambda q ^ 2 - S lambda q := by
  exact RNotes.SecondIdentity.secondCleared lambda q hdom

/-- Cleared (1.2.3), obtained by multiplying the printed identity by
`r^5*A^6`. With `X=NP`, `Y=r^2*NQ`, and `D=r*A`, its homogeneous form is
`A*(X^5-Y^5-D^5-5*X*Y*D^3-5*X^2*Y^2*D)=C`.
The fifth-root product in equations (1.2.18)--(1.2.20) supplies this form
without cancellation, including zeros of the common theta denominator. -/
theorem thirdCleared
    (lambda r : ℂ) (hdom : sourceDomain lambda r) :
    A lambda (r ^ 5) *
      ((NP lambda (r ^ 5)) ^ 5 - (r ^ 2 * NQ lambda (r ^ 5)) ^ 5 -
        (r * A lambda (r ^ 5)) ^ 5 -
        5 * NP lambda (r ^ 5) * (r ^ 2 * NQ lambda (r ^ 5)) *
          (r * A lambda (r ^ 5)) ^ 3 -
        5 * (NP lambda (r ^ 5)) ^ 2 * (r ^ 2 * NQ lambda (r ^ 5)) ^ 2 *
          (r * A lambda (r ^ 5))) = C lambda (r ^ 5) := by
  have hz := Complex.isPrimitiveRoot_exp 5 (by norm_num : (5 : ℕ) ≠ 0)
  have h := ThirdIdentityTheta.thetaProduct lambda r _ hz hdom
  rw [theta_rotation_product lambda r _ hz hdom] at h
  exact h

/-! ## Printed regular-locus statements (derived from the cleared cores) -/

/-- The printed (1.2.1) `P - Q = 1 + f(-q^(1/5), -λq^(2/5))/(q^(1/5) A)`. -/
theorem identity_121 (lambda r : ℂ) (hdom : sourceDomain lambda r) (hreg : regularLocus lambda r) :
    P lambda r - Q lambda r = 1 + T lambda r / (r * A lambda (r ^ 5)) := by
  rcases hreg with ⟨hr0, hA0⟩
  rw [P, Q]
  have hQn : NQ lambda (r ^ 5) / (A lambda (r ^ 5) / r) =
      r * NQ lambda (r ^ 5) / A lambda (r ^ 5) := by
    field_simp [hr0]
  rw [hQn]
  have hmain :
      NP lambda (r ^ 5) / (r * A lambda (r ^ 5)) -
        r * NQ lambda (r ^ 5) / A lambda (r ^ 5) =
      (NP lambda (r ^ 5) - r ^ 2 * NQ lambda (r ^ 5)) /
        (r * A lambda (r ^ 5)) := by
    field_simp [hr0, hA0]
  rw [hmain]
  rw [firstCleared lambda r hdom]
  field_simp [hr0, hA0]

/-- The printed (1.2.2) `P Q = 1 - S / A^2`. -/
theorem identity_122 (lambda r : ℂ) (hdom : sourceDomain lambda r)
    (hreg : regularLocus lambda r) :
    P lambda r * Q lambda r = 1 - S lambda (r ^ 5) / A lambda (r ^ 5) ^ 2 := by
  have hq : ‖lambda ^ 5 * (r ^ 5) ^ 3‖ < 1 := by
    have hp : ‖(lambda * r ^ 3) ^ 5‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (lambda * r ^ 3)) hdom (by omega : 5 ≠ 0)
    convert hp using 1 <;> (try rfl)
    congr 1
    ring
  have h := secondCleared lambda (r ^ 5) hq
  rcases hreg with ⟨hr, hA⟩
  dsimp [P, Q]
  field_simp
  linear_combination h

/-- The printed (1.2.3) `P^5 - Q^5 = 1 + 5PQ + 5P^2Q^2 + C/(q A^6)`. -/
theorem identity_123
    (lambda r : ℂ) (hdom : sourceDomain lambda r) (hreg : regularLocus lambda r) :
    P lambda r ^ 5 - Q lambda r ^ 5 =
      1 + 5 * (P lambda r * Q lambda r) +
        5 * (P lambda r ^ 2 * Q lambda r ^ 2) +
        C lambda (r ^ 5) / (r ^ 5 * A lambda (r ^ 5) ^ 6) := by
  have h := thirdCleared lambda r hdom
  rcases hreg with ⟨hr, hA⟩
  dsimp [P, Q]
  field_simp
  linear_combination h

end RNotes.PartI.Chapter01.Entry_1_2_2


