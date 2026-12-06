-- Prove2me | Definitions.hex_bc.hex_6f.Def_RNotes_PartII_Chapter03_Entry_3_4_1_FiniteAssembly
-- name    : RNotes_PartII_Chapter03_Entry_3_4_1_FiniteAssembly
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:47:51.478111+00:00
-- url     : https://prove2.me/theorems/bc6fa069-70d7-5b06-940b-8042b72c2fa4
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_1_FiniteAssembly
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_1_FiniteAssembly` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_1_FiniteAssembly of the rnote repository at 10f18208.

import Definitions.hex_a5.hex_bc.Def_RNotes_PartII_Chapter03_Entry_3_4_1_NegativeEight

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.1: fixed-radius Cauchy assembly

The preceding modules prove the four centered coefficient bridges without
cancelling finite products.  This module performs the logically separate
regular-locus step: it converts those cleared identities into quotient
identities, sums the nonnegative and strictly-negative blocks, and inserts
them into the exact terminating Watson transformation.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_1

open RNotes
open RNotes.Foundation.FiniteWatson
open Chapter02.LimitingSearsThomae

/-! ## Regularity for quotient reconstruction

The cleared coefficient identities remain valid at singular parameters.
Ordinary quotient notation requires more: the central and endpoint raw
denominators, the four correction denominators, and the two kinds of
very-well-poised endpoint factors used below must be nonzero.  Keeping these
requirements in a named finite-radius package prevents cancellation at a
singular coefficient from being hidden inside field simplification.
-/

/-- Finite-radius nonvanishing data needed to reconstruct all four centered
quotients from their cancellation-free polynomial identities. -/
structure CenteredCauchyQuotientRegular
    (a q t : ℂ) (N : ℕ) : Prop where
  scalars : a ≠ 0 ∧ q ≠ 0 ∧ t ≠ 0
  fourRawDen : ∀ k ≤ 2 * N, entryCauchyFourRawDen a q t N k ≠ 0
  eightRawDen : ∀ k ≤ 2 * N, entryCauchyEightRawDen a q t N k ≠ 0
  leftPositiveDen : ∀ n ≤ N, cauchyLeftPositiveDen a q t N n ≠ 0
  leftNegativeDen : ∀ m, 1 ≤ m → m ≤ N →
    cauchyLeftNegativeDen a q t N m ≠ 0
  rightPositiveDen : ∀ n ≤ N, cauchyRightPositiveDen a q t N n ≠ 0
  rightNegativeDen : ∀ m, 1 ≤ m → m ≤ N →
    cauchyRightNegativeDen a q t N m ≠ 0
  positiveVwp : 1 - a ^ 2 ≠ 0
  negativeVwp : ∀ m, 1 ≤ m → m ≤ N →
    1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m) ≠ 0

/-- A cross-multiplied equality of three quotients can be divided back on a
specified regular locus.  This elementary field lemma is the only generic
cancellation mechanism used in the fixed-radius assembly. -/
private theorem quotient_eq_quotient_mul_quotient_of_cross
    (X Y U V P Q : ℂ) (hY : Y ≠ 0) (hV : V ≠ 0) (hQ : Q ≠ 0)
    (hcross : X * V * Q = U * P * Y) :
    X / Y = U / V * (P / Q) := by
  field_simp [hY, hV, hQ]
  calc
    X * V * Q = U * P * Y := hcross
    _ = Y * U * P := by ring

/-! ## Quotient forms of the four term bridges -/

/-- On the regular locus, a nonnegative centered `4phi3` coefficient is its
central coefficient times the positive left Cauchy quotient. -/
theorem entryCauchyFour_positive_quotient
    (a q t : ℂ) (N n : ℕ) (hq : q ≠ 0)
    (ha : a ≠ 0) (ht : t ≠ 0)
    (hN : entryCauchyFourRawDen a q t N N ≠ 0)
    (hC : cauchyLeftPositiveDen a q t N n ≠ 0) :
    entryCauchyFourRawNum a q t N (N + n) /
        entryCauchyFourRawDen a q t N (N + n) =
      entryCauchyFourRawNum a q t N N /
          entryCauchyFourRawDen a q t N N *
        (cauchyLeftPositiveNum a q t N n /
          cauchyLeftPositiveDen a q t N n) := by
  have hnum := entryCauchyFourRawNum_pos_split a q t N n hq
  have hden := entryCauchyFourRawDen_pos_split a q t N n ha hq ht
  rw [hnum, hden]
  field_simp [hN, hC]

/-- On the regular locus, a strict-negative centered `4phi3` coefficient is
its central coefficient times the reflected left Cauchy quotient. -/
theorem entryCauchyFour_negative_quotient
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hK : entryCauchyFourRawDen a q t N (N - m) ≠ 0)
    (hN : entryCauchyFourRawDen a q t N N ≠ 0)
    (hC : cauchyLeftNegativeDen a q t N m ≠ 0) :
    entryCauchyFourRawNum a q t N (N - m) /
        entryCauchyFourRawDen a q t N (N - m) =
      entryCauchyFourRawNum a q t N N /
          entryCauchyFourRawDen a q t N N *
        (cauchyLeftNegativeNum a q t N m /
          cauchyLeftNegativeDen a q t N m) := by
  apply quotient_eq_quotient_mul_quotient_of_cross _ _ _ _ _ _
    hK hN hC
  simpa only [mul_assoc] using
    entryCauchyFour_negative_cleared a q t N m hm ha hq ht

/-- On the regular locus, a nonnegative centered square-root-free `8phi7`
coefficient is its central coefficient times the positive right quotient.
The nonzero very-well-poised factor is stated explicitly because the cleared
identity itself is also valid when that factor vanishes. -/
theorem entryCauchyEight_positive_quotient
    (a q t : ℂ) (N n : ℕ)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hK : entryCauchyEightRawDen a q t N (N + n) ≠ 0)
    (hN : entryCauchyEightRawDen a q t N N ≠ 0)
    (hC : cauchyRightPositiveDen a q t N n ≠ 0)
    (hV : 1 - a ^ 2 ≠ 0) :
    entryCauchyEightRawNum a q t N (N + n) /
        entryCauchyEightRawDen a q t N (N + n) =
      entryCauchyEightRawNum a q t N N /
          entryCauchyEightRawDen a q t N N *
        (cauchyRightPositiveNum a q t N n /
          cauchyRightPositiveDen a q t N n) := by
  have hcleared := entryCauchyEight_positive_cleared
    a q t N n ha hq ht
  have hcross :
      entryCauchyEightRawNum a q t N (N + n) *
          entryCauchyEightRawDen a q t N N *
          cauchyRightPositiveDen a q t N n =
        entryCauchyEightRawNum a q t N N *
          cauchyRightPositiveNum a q t N n *
          entryCauchyEightRawDen a q t N (N + n) := by
    apply mul_right_cancel₀ hV
    calc
      (entryCauchyEightRawNum a q t N (N + n) *
          entryCauchyEightRawDen a q t N N *
          cauchyRightPositiveDen a q t N n) * (1 - a ^ 2) =
          entryCauchyEightRawNum a q t N (N + n) * (1 - a ^ 2) *
            entryCauchyEightRawDen a q t N N *
            cauchyRightPositiveDen a q t N n := by ring
      _ = entryCauchyEightRawNum a q t N N * (1 - a ^ 2) *
            cauchyRightPositiveNum a q t N n *
            entryCauchyEightRawDen a q t N (N + n) := hcleared
      _ = (entryCauchyEightRawNum a q t N N *
          cauchyRightPositiveNum a q t N n *
          entryCauchyEightRawDen a q t N (N + n)) *
            (1 - a ^ 2) := by ring
  exact quotient_eq_quotient_mul_quotient_of_cross _ _ _ _ _ _
    hK hN hC hcross

/-- On the regular locus, a strict-negative centered square-root-free
`8phi7` coefficient is its central coefficient times the reflected right
quotient.  Here the endpoint factor depends on the reflection length `m`. -/
theorem entryCauchyEight_negative_quotient
    (a q t : ℂ) (N m : ℕ) (hm : m ≤ N)
    (ha : a ≠ 0) (hq : q ≠ 0) (ht : t ≠ 0)
    (hK : entryCauchyEightRawDen a q t N (N - m) ≠ 0)
    (hN : entryCauchyEightRawDen a q t N N ≠ 0)
    (hC : cauchyRightNegativeDen a q t N m ≠ 0)
    (hV : 1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m) ≠ 0) :
    entryCauchyEightRawNum a q t N (N - m) /
        entryCauchyEightRawDen a q t N (N - m) =
      entryCauchyEightRawNum a q t N N /
          entryCauchyEightRawDen a q t N N *
        (cauchyRightNegativeNum a q t N m /
          cauchyRightNegativeDen a q t N m) := by
  have hcleared := entryCauchyEight_negative_cleared
    a q t N m hm ha hq ht
  have hcross :
      entryCauchyEightRawNum a q t N (N - m) *
          entryCauchyEightRawDen a q t N N *
          cauchyRightNegativeDen a q t N m =
        entryCauchyEightRawNum a q t N N *
          cauchyRightNegativeNum a q t N m *
          entryCauchyEightRawDen a q t N (N - m) := by
    apply mul_right_cancel₀ hV
    calc
      (entryCauchyEightRawNum a q t N (N - m) *
          entryCauchyEightRawDen a q t N N *
          cauchyRightNegativeDen a q t N m) *
            (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) =
          entryCauchyEightRawNum a q t N (N - m) *
            entryCauchyEightRawDen a q t N N *
            (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) *
            cauchyRightNegativeDen a q t N m := by ring
      _ = entryCauchyEightRawNum a q t N N *
            cauchyRightNegativeNum a q t N m *
            entryCauchyEightRawDen a q t N (N - m) *
            (1 - a ^ 2 * (q ^ 2)⁻¹ ^ (2 * m)) := hcleared
  exact quotient_eq_quotient_mul_quotient_of_cross _ _ _ _ _ _
    hK hN hC hcross

/-! ## Centered source terms and finite quotient blocks -/

/-- The positive left quotient remaining after division by the central
`4phi3` coefficient. -/
noncomputable def finiteLeftPositiveQuotient
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  cauchyLeftPositiveNum a q t N n /
    cauchyLeftPositiveDen a q t N n

/-- The strict-negative left quotient remaining after division by the
central `4phi3` coefficient. -/
noncomputable def finiteLeftNegativeQuotient
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  cauchyLeftNegativeNum a q t N m /
    cauchyLeftNegativeDen a q t N m

/-- The positive right quotient remaining after division by the central
square-root-free `8phi7` coefficient. -/
noncomputable def finiteRightPositiveQuotient
    (a q t : ℂ) (N n : ℕ) : ℂ :=
  cauchyRightPositiveNum a q t N n /
    cauchyRightPositiveDen a q t N n

/-- The strict-negative right quotient remaining after division by the
central square-root-free `8phi7` coefficient. -/
noncomputable def finiteRightNegativeQuotient
    (a q t : ℂ) (N m : ℕ) : ℂ :=
  cauchyRightNegativeNum a q t N m /
    cauchyRightNegativeDen a q t N m

/-! ## Identification with deformation cores and corrections -/

/-- The positive left bridge has one target denominator that is not
definitionally the raw Cauchy denominator: reciprocal homogenization changes
its last finite product into an inverse-parameter deformation.  This finite
regularity extension records exactly that additional nonvanishing product. -/
structure CenteredCauchyDeformationRegular
    (a q t : ℂ) (N : ℕ) : Prop
    extends CenteredCauchyQuotientRegular a q t N where
  leftPositiveTargetDen : ∀ n ≤ N,
    Upstream.finiteQPoch (a * q) q (2 * n) *
      (Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
        inverseParameterDeformation (q ^ 2)
          (-a * t * (q ^ 2) ^ N / q) n) ≠ 0

/-- The positive left raw quotient is exactly the product of the homogeneous
left deformation and its finite Cauchy correction. -/
theorem finiteLeftPositiveQuotient_eq_deformation
    (a q t : ℂ) (N n : ℕ) (hn : n ≤ N)
    (hreg : CenteredCauchyDeformationRegular a q t N) :
    finiteLeftPositiveQuotient a q t N n =
      leftDeformationTerm a q t n *
        cauchyLeftPositiveCorrection a q t N n := by
  rcases hreg.toCenteredCauchyQuotientRegular.scalars with ⟨ha, hq, ht⟩
  have hcleared := cauchyLeftPositive_deformation_cleared
    a q t N n ha hq ht
  dsimp only at hcleared
  let V : ℂ := Upstream.finiteQPoch (a * q) q (2 * n)
  let Qd : ℂ :=
    Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
      inverseParameterDeformation (q ^ 2)
        (-a * t * (q ^ 2) ^ N / q) n
  let U : ℂ := (-a * q) ^ n *
    inverseParameterDeformation (q ^ 2) t n *
    Upstream.finiteQPoch (-a * q) (q ^ 2) n
  let P : ℂ := Upstream.finiteQPoch (q * (q ^ 2) ^ N) (q ^ 2) n *
    inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N) n
  have hVQ : V * Qd ≠ 0 := by
    simpa [V, Qd] using hreg.leftPositiveTargetDen n hn
  have hV : V ≠ 0 := fun h => hVQ (by rw [h, zero_mul])
  have hQd : Qd ≠ 0 := fun h => hVQ (by rw [h, mul_zero])
  have hcross : cauchyLeftPositiveNum a q t N n * V * Qd =
      U * P * cauchyLeftPositiveDen a q t N n := by
    calc
      cauchyLeftPositiveNum a q t N n * V * Qd =
          cauchyLeftPositiveNum a q t N n * (V * Qd) := by ring
      _ = U * P * cauchyLeftPositiveDen a q t N n := by
        simpa [V, Qd, U, P] using hcleared
  have hquot := quotient_eq_quotient_mul_quotient_of_cross
    (cauchyLeftPositiveNum a q t N n)
    (cauchyLeftPositiveDen a q t N n) U V P Qd
    (hreg.toCenteredCauchyQuotientRegular.leftPositiveDen n hn)
    hV hQd hcross
  calc
    finiteLeftPositiveQuotient a q t N n =
        U / V * (P / Qd) := hquot
    _ = leftDeformationTerm a q t n *
        cauchyLeftPositiveCorrection a q t N n := by
      dsimp [U, V, P, Qd, leftDeformationTerm,
        cauchyLeftPositiveCorrection]

/-- The strict-negative left raw quotient is definitionally the product of
the negative homogeneous core and its correction once its two denominator
blocks are known to be nonzero. -/
theorem finiteLeftNegativeQuotient_eq_deformation
    (a q t : ℂ) (N m : ℕ) (hm0 : 1 ≤ m) (hmN : m ≤ N)
    (hreg : CenteredCauchyDeformationRegular a q t N) :
    finiteLeftNegativeQuotient a q t N m =
      leftNegativeDeformationTerm a q t m *
        cauchyLeftNegativeCorrection a q t N m := by
  let Q : ℂ := q ^ 2
  let V : ℂ := Upstream.finiteQPoch (Q * t) Q m *
    Upstream.finiteQPoch (-q / a) Q m
  let Qd : ℂ := Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
    inverseParameterDeformation Q (Q ^ N / q) m
  let U : ℂ := Upstream.finiteQPoch (1 / a) Q m *
    Upstream.finiteQPoch (q / a) Q m * q ^ m
  let P : ℂ := Upstream.finiteQPoch (-a * t * q * Q ^ N) Q m *
    inverseParameterDeformation Q (Q ^ N) m
  have hDen :=
    hreg.toCenteredCauchyQuotientRegular.leftNegativeDen m hm0 hmN
  have hVQ := hDen
  change V * Qd ≠ 0 at hVQ
  have hV : V ≠ 0 := fun h => hVQ (by rw [h, zero_mul])
  have hQd : Qd ≠ 0 := fun h => hVQ (by rw [h, mul_zero])
  have hcross : cauchyLeftNegativeNum a q t N m * V * Qd =
      U * P * cauchyLeftNegativeDen a q t N m := by
    dsimp [cauchyLeftNegativeNum, cauchyLeftNegativeDen,
      U, V, P, Qd, Q]
    ring
  have hquot := quotient_eq_quotient_mul_quotient_of_cross
    (cauchyLeftNegativeNum a q t N m)
    (cauchyLeftNegativeDen a q t N m) U V P Qd
    hDen hV hQd hcross
  calc
    finiteLeftNegativeQuotient a q t N m =
        U / V * (P / Qd) := hquot
    _ = leftNegativeDeformationTerm a q t m *
        cauchyLeftNegativeCorrection a q t N m := by
      dsimp [U, V, P, Qd, Q, leftNegativeDeformationTerm,
        cauchyLeftNegativeCorrection]
      ring

/-- The nonnegative right quotient is the product of the positive
very-well-poised deformation core and its two-tail Cauchy correction. -/
theorem finiteRightPositiveQuotient_eq_deformation
    (a q t : ℂ) (N n : ℕ) (hn : n ≤ N)
    (hreg : CenteredCauchyDeformationRegular a q t N) :
    finiteRightPositiveQuotient a q t N n =
      rightDeformationTerm a q t n *
        cauchyRightPositiveCorrection a q N n := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  let V : ℂ := Upstream.finiteQPoch (-a) Q n *
    Upstream.finiteQPoch (A * Q * t) Q n
  let Qd : ℂ := Q ^ (2 * Nat.choose n 2) *
    Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
    Upstream.finiteQPoch (A * Q ^ (N + 1)) Q n
  let U : ℂ := Upstream.finiteQPoch (-a * Q) Q n *
    (-a ^ 3) ^ n * inverseParameterDeformation Q t n * Q ^ (n ^ 2)
  let P : ℂ := inverseParameterDeformation Q (Q ^ N / A) n *
    inverseParameterDeformation Q (Q ^ N) n
  have hDen :=
    hreg.toCenteredCauchyQuotientRegular.rightPositiveDen n hn
  have hVQ := hDen
  change V * Qd ≠ 0 at hVQ
  have hV : V ≠ 0 := fun h => hVQ (by rw [h, zero_mul])
  have hQd : Qd ≠ 0 := fun h => hVQ (by rw [h, mul_zero])
  have hcross : cauchyRightPositiveNum a q t N n * V * Qd =
      U * P * cauchyRightPositiveDen a q t N n := by
    dsimp [cauchyRightPositiveNum, cauchyRightPositiveDen,
      U, V, P, Qd, A, Q]
    ring
  have hquot := quotient_eq_quotient_mul_quotient_of_cross
    (cauchyRightPositiveNum a q t N n)
    (cauchyRightPositiveDen a q t N n) U V P Qd
    hDen hV hQd hcross
  calc
    finiteRightPositiveQuotient a q t N n =
        U / V * (P / Qd) := hquot
    _ = rightDeformationTerm a q t n *
        cauchyRightPositiveCorrection a q N n := by
      dsimp [U, V, P, Qd, A, Q, rightDeformationTerm,
        cauchyRightPositiveCorrection]
      ring

/-- The strict-negative right quotient is the product of the reflected
very-well-poised deformation core and its two-tail correction. -/
theorem finiteRightNegativeQuotient_eq_deformation
    (a q t : ℂ) (N m : ℕ) (hm0 : 1 ≤ m) (hmN : m ≤ N)
    (hreg : CenteredCauchyDeformationRegular a q t N) :
    finiteRightNegativeQuotient a q t N m =
      rightNegativeDeformationTerm a q t m *
        cauchyRightNegativeCorrection a q N m := by
  let Q : ℂ := q ^ 2
  let A : ℂ := a ^ 2
  let V : ℂ := Upstream.finiteQPoch (-1 / a) Q m *
    Upstream.finiteQPoch (Q * t) Q m
  let Qd : ℂ := Q ^ (2 * Nat.choose m 2) *
    Upstream.finiteQPoch (Q ^ (N + 1)) Q m *
    Upstream.finiteQPoch (Q ^ (N + 1) / A) Q m
  let U : ℂ := Upstream.finiteQPoch (-Q / a) Q m *
    (-(a⁻¹ ^ 3)) ^ m * inverseParameterDeformation Q (A * t) m *
      Q ^ (m ^ 2)
  let P : ℂ := inverseParameterDeformation Q (Q ^ N) m *
    inverseParameterDeformation Q (A * Q ^ N) m
  have hDen :=
    hreg.toCenteredCauchyQuotientRegular.rightNegativeDen m hm0 hmN
  have hVQ := hDen
  change V * Qd ≠ 0 at hVQ
  have hV : V ≠ 0 := fun h => hVQ (by rw [h, zero_mul])
  have hQd : Qd ≠ 0 := fun h => hVQ (by rw [h, mul_zero])
  have hcross : cauchyRightNegativeNum a q t N m * V * Qd =
      U * P * cauchyRightNegativeDen a q t N m := by
    dsimp [cauchyRightNegativeNum, cauchyRightNegativeDen,
      U, V, P, Qd, A, Q]
    ring
  have hquot := quotient_eq_quotient_mul_quotient_of_cross
    (cauchyRightNegativeNum a q t N m)
    (cauchyRightNegativeDen a q t N m) U V P Qd
    hDen hV hQd hcross
  calc
    finiteRightNegativeQuotient a q t N m =
        U / V * (P / Qd) := hquot
    _ = rightNegativeDeformationTerm a q t m *
        cauchyRightNegativeCorrection a q N m := by
      dsimp [U, V, P, Qd, A, Q, rightNegativeDeformationTerm,
        cauchyRightNegativeCorrection]
      ring

/-- Natural nonnegative centered indices on the `4phi3` side are the source
coordinates `N+n`. -/
theorem centeredWatsonFourPhiTerm_natCast_eq_entry
    (a q t : ℂ) (N n : ℕ) :
    centeredWatsonFourPhiTerm a q t N (n : ℤ) =
      entryCauchyFourSourceTerm a q t N (N + n) := by
  unfold centeredWatsonFourPhiTerm entryCauchyFourSourceTerm
  dsimp only
  rw [show Int.toNat ((N : ℤ) + (n : ℤ)) = N + n by omega]

/-- A nonnegative centered `4phi3` source term factors into its central term
and the finite positive left quotient. -/
theorem centeredWatsonFourPhiTerm_natCast_eq_cauchy
    (a q t : ℂ) (N n : ℕ) (hn : n ≤ N)
    (hreg : CenteredCauchyQuotientRegular a q t N) :
    centeredWatsonFourPhiTerm a q t N (n : ℤ) =
      entryCauchyFourSourceTerm a q t N N *
        finiteLeftPositiveQuotient a q t N n := by
  rcases hreg.scalars with ⟨ha, hq, ht⟩
  rw [centeredWatsonFourPhiTerm_natCast_eq_entry,
    entryCauchyFourSourceTerm_eq_raw a q t N (N + n) ha hq ht,
    entryCauchyFourSourceTerm_eq_raw a q t N N ha hq ht]
  unfold finiteLeftPositiveQuotient
  exact entryCauchyFour_positive_quotient a q t N n hq ha ht
    (hreg.fourRawDen N (by omega)) (hreg.leftPositiveDen n hn)

/-- A strict-negative centered `4phi3` source term factors into its central
term and the reflected finite left quotient. -/
theorem centeredWatsonFourPhiTerm_negSucc_eq_cauchy
    (a q t : ℂ) (N r : ℕ) (hr : r < N)
    (hreg : CenteredCauchyQuotientRegular a q t N) :
    centeredWatsonFourPhiTerm a q t N (Int.negSucc r) =
      entryCauchyFourSourceTerm a q t N N *
        finiteLeftNegativeQuotient a q t N (r + 1) := by
  rcases hreg.scalars with ⟨ha, hq, ht⟩
  rw [centeredWatsonFourPhiTerm_negSucc_eq_entry a q t N r hr,
    entryCauchyFourSourceTerm_eq_raw a q t N (N - 1 - r) ha hq ht,
    entryCauchyFourSourceTerm_eq_raw a q t N N ha hq ht]
  unfold finiteLeftNegativeQuotient
  have hm : r + 1 ≤ N := by omega
  have hk : N - (r + 1) = N - 1 - r := by omega
  rw [← hk]
  exact entryCauchyFour_negative_quotient a q t N (r + 1) hm
    ha hq ht (hreg.fourRawDen (N - (r + 1)) (by omega))
    (hreg.fourRawDen N (by omega))
    (hreg.leftNegativeDen (r + 1) (by omega) hm)

/-- A nonnegative centered `8phi7` source term factors into its central term
and the finite positive right quotient. -/
theorem centeredWatsonEightPhiTerm_natCast_eq_cauchy
    (a q t : ℂ) (N n : ℕ) (hn : n ≤ N)
    (hreg : CenteredCauchyQuotientRegular a q t N) :
    centeredWatsonEightPhiTerm a q t N (n : ℤ) =
      entryCauchyEightSourceTerm a q t N N *
        finiteRightPositiveQuotient a q t N n := by
  rcases hreg.scalars with ⟨ha, hq, ht⟩
  rw [centeredWatsonEightPhiTerm_natCast_eq_entry,
    entryCauchyEightSourceTerm_eq_raw a q t N (N + n) ha hq ht,
    entryCauchyEightSourceTerm_eq_raw a q t N N ha hq ht]
  unfold finiteRightPositiveQuotient
  exact entryCauchyEight_positive_quotient a q t N n ha hq ht
    (hreg.eightRawDen (N + n) (by omega))
    (hreg.eightRawDen N (by omega))
    (hreg.rightPositiveDen n hn) hreg.positiveVwp

/-- A strict-negative centered `8phi7` source term factors into its central
term and the reflected finite right quotient. -/
theorem centeredWatsonEightPhiTerm_negSucc_eq_cauchy
    (a q t : ℂ) (N r : ℕ) (hr : r < N)
    (hreg : CenteredCauchyQuotientRegular a q t N) :
    centeredWatsonEightPhiTerm a q t N (Int.negSucc r) =
      entryCauchyEightSourceTerm a q t N N *
        finiteRightNegativeQuotient a q t N (r + 1) := by
  rcases hreg.scalars with ⟨ha, hq, ht⟩
  rw [centeredWatsonEightPhiTerm_negSucc_eq_entry a q t N r hr,
    entryCauchyEightSourceTerm_eq_raw a q t N (N - 1 - r) ha hq ht,
    entryCauchyEightSourceTerm_eq_raw a q t N N ha hq ht]
  unfold finiteRightNegativeQuotient
  have hm : r + 1 ≤ N := by omega
  have hk : N - (r + 1) = N - 1 - r := by omega
  rw [← hk]
  exact entryCauchyEight_negative_quotient a q t N (r + 1) hm
    ha hq ht (hreg.eightRawDen (N - (r + 1)) (by omega))
    (hreg.eightRawDen N (by omega))
    (hreg.rightNegativeDen (r + 1) (by omega) hm)
    (hreg.negativeVwp (r + 1) (by omega) hm)

/-- The complete fixed-radius left Cauchy block, with nonnegative indices
followed by the strictly-negative indices of magnitudes `1,...,N`. -/
noncomputable def finiteLeftCauchySum
    (a q t : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1),
      finiteLeftPositiveQuotient a q t N n) +
    ∑ r ∈ Finset.range N,
      finiteLeftNegativeQuotient a q t N (r + 1)

/-- The analogous complete fixed-radius right Cauchy block. -/
noncomputable def finiteRightCauchySum
    (a q t : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1),
      finiteRightPositiveQuotient a q t N n) +
    ∑ r ∈ Finset.range N,
      finiteRightNegativeQuotient a q t N (r + 1)

/-- The left fixed-radius block in the deformation API used for the later
homogeneous endpoint and `N → ∞` arguments. -/
noncomputable def finiteLeftDeformationSum
    (a q t : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1),
      leftDeformationTerm a q t n *
        cauchyLeftPositiveCorrection a q t N n) +
    ∑ r ∈ Finset.range N,
      leftNegativeDeformationTerm a q t (r + 1) *
        cauchyLeftNegativeCorrection a q t N (r + 1)

/-- The right fixed-radius block in the same deformation API. -/
noncomputable def finiteRightDeformationSum
    (a q t : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1),
      rightDeformationTerm a q t n *
        cauchyRightPositiveCorrection a q N n) +
    ∑ r ∈ Finset.range N,
      rightNegativeDeformationTerm a q t (r + 1) *
        cauchyRightNegativeCorrection a q N (r + 1)

/-- The quotient-level left block agrees termwise with its deformation and
correction presentation. -/
theorem finiteLeftCauchySum_eq_deformation
    (a q t : ℂ) (N : ℕ)
    (hreg : CenteredCauchyDeformationRegular a q t N) :
    finiteLeftCauchySum a q t N = finiteLeftDeformationSum a q t N := by
  unfold finiteLeftCauchySum finiteLeftDeformationSum
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    exact finiteLeftPositiveQuotient_eq_deformation a q t N n
      (by simpa using Finset.mem_range.mp hn) hreg
  · apply Finset.sum_congr rfl
    intro r hr
    exact finiteLeftNegativeQuotient_eq_deformation a q t N (r + 1)
      (by omega) (by simpa using Finset.mem_range.mp hr) hreg

/-- The quotient-level right block agrees termwise with its deformation and
correction presentation. -/
theorem finiteRightCauchySum_eq_deformation
    (a q t : ℂ) (N : ℕ)
    (hreg : CenteredCauchyDeformationRegular a q t N) :
    finiteRightCauchySum a q t N = finiteRightDeformationSum a q t N := by
  unfold finiteRightCauchySum finiteRightDeformationSum
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    exact finiteRightPositiveQuotient_eq_deformation a q t N n
      (by simpa using Finset.mem_range.mp hn) hreg
  · apply Finset.sum_congr rfl
    intro r hr
    exact finiteRightNegativeQuotient_eq_deformation a q t N (r + 1)
      (by omega) (by simpa using Finset.mem_range.mp hr) hreg

/-- The centered conventional `4phi3` sum is its central coefficient times
the complete finite left Cauchy block. -/
theorem centeredWatsonFourPhiBlocks_eq_cauchy
    (a q t : ℂ) (N : ℕ)
    (hreg : CenteredCauchyQuotientRegular a q t N) :
    (∑ n ∈ Finset.range (N + 1),
        centeredWatsonFourPhiTerm a q t N (n : ℤ)) +
      ∑ r ∈ Finset.range N,
        centeredWatsonFourPhiTerm a q t N (Int.negSucc r) =
      entryCauchyFourSourceTerm a q t N N *
        finiteLeftCauchySum a q t N := by
  unfold finiteLeftCauchySum
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    exact centeredWatsonFourPhiTerm_natCast_eq_cauchy a q t N n
      (by simpa using Finset.mem_range.mp hn) hreg
  · apply Finset.sum_congr rfl
    intro r hr
    exact centeredWatsonFourPhiTerm_negSucc_eq_cauchy a q t N r
      (Finset.mem_range.mp hr) hreg

/-- The centered conventional square-root-free `8phi7` sum is its central
coefficient times the complete finite right Cauchy block. -/
theorem centeredWatsonEightPhiBlocks_eq_cauchy
    (a q t : ℂ) (N : ℕ)
    (hreg : CenteredCauchyQuotientRegular a q t N) :
    (∑ n ∈ Finset.range (N + 1),
        centeredWatsonEightPhiTerm a q t N (n : ℤ)) +
      ∑ r ∈ Finset.range N,
        centeredWatsonEightPhiTerm a q t N (Int.negSucc r) =
      entryCauchyEightSourceTerm a q t N N *
        finiteRightCauchySum a q t N := by
  unfold finiteRightCauchySum
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    exact centeredWatsonEightPhiTerm_natCast_eq_cauchy a q t N n
      (by simpa using Finset.mem_range.mp hn) hreg
  · apply Finset.sum_congr rfl
    intro r hr
    exact centeredWatsonEightPhiTerm_negSucc_eq_cauchy a q t N r
      (Finset.mem_range.mp hr) hreg

/-! ## Exact fixed-radius transformed identity -/

/-- Watson's terminating transformation after all four centered blocks have
been reconstructed.  The central coefficients and conventional Watson
prefactor are deliberately retained; their finite-product normalization is
the next algebraic bridge, independent of the termwise Cauchy splits. -/
theorem finiteWatsonCauchyQuotientIdentity
    (a q t : ℂ) (N : ℕ)
    (hwatson : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N))
    (hreg : CenteredCauchyQuotientRegular a q t N) :
    let Q := q ^ 2
    entryCauchyEightSourceTerm a q t N N *
        finiteRightCauchySum a q t N =
      watsonStandardPrefactor
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) *
        (entryCauchyFourSourceTerm a q t N N *
          finiteLeftCauchySum a q t N) := by
  dsimp only
  rw [← centeredWatsonEightPhiBlocks_eq_cauchy a q t N hreg,
    ← centeredWatsonFourPhiBlocks_eq_cauchy a q t N hreg]
  exact finiteWatsonCenteredIdentity a q t N hwatson

/-- The exact terminating Watson identity in the deformation API.  This is
the finite formula whose four correction factors later converge to one. -/
theorem finiteWatsonDeformationIdentity
    (a q t : ℂ) (N : ℕ)
    (hwatson : let Q := q ^ 2
      WatsonFiniteRegular
        (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
        ((a * q) * Q⁻¹ ^ N) (a * Q⁻¹ ^ N)
        ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N))
    (hreg : CenteredCauchyDeformationRegular a q t N) :
    let Q := q ^ 2
    entryCauchyEightSourceTerm a q t N N *
        finiteRightDeformationSum a q t N =
      watsonStandardPrefactor
          (a ^ 2 * Q⁻¹ ^ (2 * N)) Q
          ((1 / t) * Q⁻¹ ^ N) ((-a * q) * Q⁻¹ ^ N) (2 * N) *
        (entryCauchyFourSourceTerm a q t N N *
          finiteLeftDeformationSum a q t N) := by
  dsimp only
  rw [← finiteLeftCauchySum_eq_deformation a q t N hreg,
    ← finiteRightCauchySum_eq_deformation a q t N hreg]
  exact finiteWatsonCauchyQuotientIdentity a q t N hwatson
    hreg.toCenteredCauchyQuotientRegular

end RNotes.PartII.Chapter03.Entry_3_4_1


