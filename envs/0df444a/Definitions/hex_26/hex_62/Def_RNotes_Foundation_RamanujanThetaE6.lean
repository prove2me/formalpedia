-- Prove2me | Definitions.hex_26.hex_62.Def_RNotes_Foundation_RamanujanThetaE6
-- name    : RNotes_Foundation_RamanujanThetaE6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T16:12:03.255802+00:00
-- url     : https://prove2.me/theorems/26621db6-e037-5fa3-8241-0e62a7766180
-- title:
--   Lost Notebook formalization support module Foundation.RamanujanThetaE6
-- statement:
--   Support module `RNotes.Foundation.RamanujanThetaE6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.RamanujanThetaE6 of the rnote repository at latest.

import Definitions.hex_be.hex_00.Def_RNotesQseries_Pending_Chapter20_Eisenstein
import Definitions.hex_5f.hex_14.Def_RNotesQseries_Chapter19_JacobiTripleSignChar
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Ramanujan's theta-derivative identity for `E6`, without `native_decide`

`ramanujanThetaE6 : RamanujanThetaE6`, i.e. `2 θE6 = P*R - Q^2` as formal power series, with the
qseries package's definitions. The package's own `RamanujanThetaE6_all` depends on
`Lean.ofReduceBool`; use this one instead.
-/

namespace RNotes.Foundation.RamanujanThetaE6

/-! ## Kernel-checked Liouville boundary sums for E6.

The two finite power sums are proved by induction, without evaluating
Bernoulli numbers by the compiler. The six subsequent proofs reproduce
the corresponding symbolic arguments in the pinned qseries Liouville
module, but call the local kernel-checked versions along this dependency
chain. All other finite reindexing and polynomial lemmas are reused.
-/

namespace KernelE6

open RNotesQseries.Pending.Ch20LiouvilleConvolution
open scoped BigOperators

private theorem sum_Ico_pow_five_Q_kernel (M : Nat) :
    (∑ x ∈ Finset.Ico 1 (M + 1), (x : ℚ) ^ 5) =
      (2 * (M : ℚ) ^ 6 + 6 * (M : ℚ) ^ 5 +
        5 * (M : ℚ) ^ 4 - (M : ℚ) ^ 2) / 12 := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_Ico_succ_top (a := 1) (b := M + 1) (by omega)
      (fun x : ℕ => (x : ℚ) ^ 5), ih]
    push_cast <;> ring

private theorem sum_Ico_pow_six_Q_kernel (M : Nat) :
    (∑ x ∈ Finset.Ico 1 (M + 1), (x : ℚ) ^ 6) =
      (6 * (M : ℚ) ^ 7 + 21 * (M : ℚ) ^ 6 +
        21 * (M : ℚ) ^ 5 - 7 * (M : ℚ) ^ 3 + (M : ℚ)) / 42 := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_Ico_succ_top (a := 1) (b := M + 1) (by omega)
      (fun x : ℕ => (x : ℚ) ^ 6), ih]
    push_cast <;> ring

private theorem sum_liouvilleP15_P33_comboQ_antidiagonal_kernel (m : Nat) :
    (∑ b ∈ Finset.Ico 1 m, liouvilleP15P33ComboQ m b) =
      24 * (m : ℚ) + 480 * (m : ℚ) ^ 3 +
        504 * (m : ℚ) ^ 5 - 1008 * (m : ℚ) ^ 6 := by
  cases m with
  | zero =>
      simp [liouvilleP15P33ComboQ]
  | succ M =>
      let mm : ℚ := ((M + 1 : Nat) : ℚ)
      let s := Finset.Ico 1 (M + 1)
      have hcast :
          (∑ b ∈ s, liouvilleP15P33ComboQ (M + 1) b) =
            ∑ b ∈ s,
              (1008 * liouvilleP15Q (b : ℚ) (mm - (b : ℚ)) -
                17928 * liouvilleP33Q (b : ℚ) (mm - (b : ℚ))) := by
        apply Finset.sum_congr rfl
        intro b hb
        have hbm : b ≤ M + 1 := le_of_lt (Finset.mem_Ico.mp hb).2
        dsimp [liouvilleP15P33ComboQ]
        rw [Nat.cast_sub hbm]
      have hsum :
          (∑ b ∈ s,
              (1008 * liouvilleP15Q (b : ℚ) (mm - (b : ℚ)) -
                17928 * liouvilleP33Q (b : ℚ) (mm - (b : ℚ)))) =
            1008 * (∑ b ∈ s, (b : ℚ) ^ 6) -
              3024 * mm * (∑ b ∈ s, (b : ℚ) ^ 5) -
              11880 * mm ^ 2 * (∑ b ∈ s, (b : ℚ) ^ 4) +
              28800 * mm ^ 3 * (∑ b ∈ s, (b : ℚ) ^ 3) -
              11880 * mm ^ 4 * (∑ b ∈ s, (b : ℚ) ^ 2) -
              3024 * mm ^ 5 * (∑ b ∈ s, (b : ℚ) ^ 1) +
              1008 * mm ^ 6 * (s.card : ℚ) := by
        calc
          (∑ b ∈ s,
              (1008 * liouvilleP15Q (b : ℚ) (mm - (b : ℚ)) -
                17928 * liouvilleP33Q (b : ℚ) (mm - (b : ℚ))))
              = ∑ b ∈ s,
                  (1008 * (b : ℚ) ^ 6 -
                    3024 * mm * (b : ℚ) ^ 5 -
                    11880 * mm ^ 2 * (b : ℚ) ^ 4 +
                    28800 * mm ^ 3 * (b : ℚ) ^ 3 -
                    11880 * mm ^ 4 * (b : ℚ) ^ 2 -
                    3024 * mm ^ 5 * (b : ℚ) ^ 1 +
                    1008 * mm ^ 6) := by
                apply Finset.sum_congr rfl
                intro b _
                unfold liouvilleP15Q liouvilleP33Q
                ring_nf
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  Finset.sum_const, nsmul_eq_mul]
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                  Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                ring
      calc
        (∑ b ∈ Finset.Ico 1 (M + 1), liouvilleP15P33ComboQ (M + 1) b)
            = ∑ b ∈ s,
                (1008 * liouvilleP15Q (b : ℚ) (mm - (b : ℚ)) -
                  17928 * liouvilleP33Q (b : ℚ) (mm - (b : ℚ))) := by
              rw [hcast]
        _ = 1008 * (∑ b ∈ s, (b : ℚ) ^ 6) -
              3024 * mm * (∑ b ∈ s, (b : ℚ) ^ 5) -
              11880 * mm ^ 2 * (∑ b ∈ s, (b : ℚ) ^ 4) +
              28800 * mm ^ 3 * (∑ b ∈ s, (b : ℚ) ^ 3) -
              11880 * mm ^ 4 * (∑ b ∈ s, (b : ℚ) ^ 2) -
              3024 * mm ^ 5 * (∑ b ∈ s, (b : ℚ) ^ 1) +
              1008 * mm ^ 6 * (s.card : ℚ) := by
              rw [hsum]
        _ = 24 * ((M + 1 : Nat) : ℚ) +
              480 * ((M + 1 : Nat) : ℚ) ^ 3 +
              504 * ((M + 1 : Nat) : ℚ) ^ 5 -
              1008 * ((M + 1 : Nat) : ℚ) ^ 6 := by
              unfold s mm
              rw [sum_Ico_pow_one_Q, sum_Ico_pow_two_Q,
                sum_Ico_pow_three_Q, sum_Ico_pow_four_Q,
                sum_Ico_pow_five_Q_kernel, sum_Ico_pow_six_Q_kernel]
              simp [Nat.card_Ico]
              ring_nf

private theorem sum_liouvilleP15_P33_combo_antidiagonal_kernel (m : Nat) :
    (∑ b ∈ Finset.Ico 1 m, liouvilleP15P33ComboZ m b) =
      24 * (m : Int) + 480 * (m : Int) ^ 3 +
        504 * (m : Int) ^ 5 - 1008 * (m : Int) ^ 6 := by
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_sum]
  have hsum :
      (∑ b ∈ Finset.Ico 1 m,
        ((liouvilleP15P33ComboZ m b : Int) : ℚ)) =
        ∑ b ∈ Finset.Ico 1 m, liouvilleP15P33ComboQ m b := by
    apply Finset.sum_congr rfl
    intro b _
    unfold liouvilleP15P33ComboZ liouvilleP15P33ComboQ
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul,
      liouvilleP15_cast_Q, liouvilleP33_cast_Q]
    norm_num
  rw [hsum]
  rw [sum_liouvilleP15_P33_comboQ_antidiagonal_kernel]
  push_cast
  ring

private theorem eqPartBoundaryComboP15P33_eq_sigma_kernel (n : Nat) :
    (1008 : Int) * eqPartBoundaryActualWithZ liouvilleP15 n -
      17928 * eqPartBoundaryActualWithZ liouvilleP33 n =
        24 * sigmaPowZ 1 n + 480 * sigmaPowZ 3 n +
          504 * sigmaPowZ 5 n - 1008 * sigmaPowZ 6 n := by
  rw [eqPartBoundaryActualWithZ_eq_divisor,
    eqPartBoundaryActualWithZ_eq_divisor]
  unfold eqPartBoundaryDivisorSumWithZ
  calc
    (1008 : Int) *
        (∑ a ∈ Finset.Icc 1 n,
          if a ∣ n then
            ∑ b ∈ Finset.Icc 1 (n / a - 1),
              liouvilleP15 (b : Int) ((n / a - b : Nat) : Int)
          else 0) -
      17928 *
        (∑ a ∈ Finset.Icc 1 n,
          if a ∣ n then
            ∑ b ∈ Finset.Icc 1 (n / a - 1),
              liouvilleP33 (b : Int) ((n / a - b : Nat) : Int)
          else 0)
        = ∑ a ∈ Finset.Icc 1 n,
            if a ∣ n then
              24 * ((n / a : Nat) : Int) +
                480 * ((n / a : Nat) : Int) ^ 3 +
                504 * ((n / a : Nat) : Int) ^ 5 -
                1008 * ((n / a : Nat) : Int) ^ 6
            else 0 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          by_cases hdiv : a ∣ n
          · simp [hdiv]
            rw [Icc_one_sub_one_eq_Ico_one]
            calc
              1008 *
                  (∑ b ∈ Finset.Ico 1 (n / a),
                    liouvilleP15 (b : Int) ((n / a - b : Nat) : Int)) -
                17928 *
                  (∑ b ∈ Finset.Ico 1 (n / a),
                    liouvilleP33 (b : Int) ((n / a - b : Nat) : Int))
                  = ∑ b ∈ Finset.Ico 1 (n / a),
                      liouvilleP15P33ComboZ (n / a) b := by
                    rw [Finset.mul_sum, Finset.mul_sum,
                      ← Finset.sum_sub_distrib]
                    apply Finset.sum_congr rfl
                    intro b _
                    unfold liouvilleP15P33ComboZ
                    rfl
              _ = 24 * ((n / a : Nat) : Int) +
                    480 * ((n / a : Nat) : Int) ^ 3 +
                    504 * ((n / a : Nat) : Int) ^ 5 -
                    1008 * ((n / a : Nat) : Int) ^ 6 :=
                    sum_liouvilleP15_P33_combo_antidiagonal_kernel (n / a)
          · simp [hdiv]
    _ = 24 * sigmaPowZ 1 n + 480 * sigmaPowZ 3 n +
          504 * sigmaPowZ 5 n - 1008 * sigmaPowZ 6 n := by
          rw [← divisorQuotPowSumZ_eq_sigmaPowZ 1 n,
            ← divisorQuotPowSumZ_eq_sigmaPowZ 3 n,
            ← divisorQuotPowSumZ_eq_sigmaPowZ 5 n,
            ← divisorQuotPowSumZ_eq_sigmaPowZ 6 n]
          simp_rw [Nat.cast_pow]
          calc
            (∑ a ∈ Finset.Icc 1 n,
              if a ∣ n then
                24 * ((n / a : Nat) : Int) +
                  480 * ((n / a : Nat) : Int) ^ 3 +
                  504 * ((n / a : Nat) : Int) ^ 5 -
                  1008 * ((n / a : Nat) : Int) ^ 6
              else 0)
                = ∑ a ∈ Finset.Icc 1 n,
                    (24 * (if a ∣ n then ((n / a : Nat) : Int) ^ 1 else 0) +
                      480 * (if a ∣ n then ((n / a : Nat) : Int) ^ 3 else 0) +
                      504 * (if a ∣ n then ((n / a : Nat) : Int) ^ 5 else 0) -
                      1008 * (if a ∣ n then ((n / a : Nat) : Int) ^ 6 else 0)) := by
                  apply Finset.sum_congr rfl
                  intro a _
                  by_cases hdiv : a ∣ n <;> simp [hdiv]
            _ = 24 * (∑ a ∈ Finset.Icc 1 n,
                    if a ∣ n then ((n / a : Nat) : Int) ^ 1 else 0) +
                  480 * (∑ a ∈ Finset.Icc 1 n,
                    if a ∣ n then ((n / a : Nat) : Int) ^ 3 else 0) +
                  504 * (∑ a ∈ Finset.Icc 1 n,
                    if a ∣ n then ((n / a : Nat) : Int) ^ 5 else 0) -
                  1008 * (∑ a ∈ Finset.Icc 1 n,
                    if a ∣ n then ((n / a : Nat) : Int) ^ 6 else 0) := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
                  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
                    Finset.mul_sum]

private theorem boundaryP15P33MinusEqBDPowSix_eq_e6_sigma_rhs_kernel (n : Nat) :
    (1008 : Int) *
        ((∑ q ∈ eqPart n, liouvilleP15 (q.b : Int) (q.d : Int)) -
          ∑ q ∈ eqBDPart n, (q.b : Int) ^ 6) -
      17928 * (∑ q ∈ eqPart n, liouvilleP33 (q.b : Int) (q.d : Int)) =
        -1008 * (n : Int) * sigmaPowZ 5 n +
          504 * sigmaPowZ 5 n + 24 * sigmaPowZ 1 n +
            480 * sigmaPowZ 3 n := by
  have heq := eqPartBoundaryComboP15P33_eq_sigma_kernel n
  have hbd := eqBDPartBoundaryPowSix_eq_sigma n
  unfold eqPartBoundaryActualWithZ at heq
  unfold eqBDPartBoundaryActualWithZ at hbd
  calc
    (1008 : Int) *
        ((∑ q ∈ eqPart n, liouvilleP15 (q.b : Int) (q.d : Int)) -
          ∑ q ∈ eqBDPart n, (q.b : Int) ^ 6) -
      17928 * (∑ q ∈ eqPart n, liouvilleP33 (q.b : Int) (q.d : Int))
        =
          (1008 * (∑ q ∈ eqPart n,
              liouvilleP15 (q.b : Int) (q.d : Int)) -
            17928 * (∑ q ∈ eqPart n,
              liouvilleP33 (q.b : Int) (q.d : Int))) -
            1008 * (∑ q ∈ eqBDPart n, (q.b : Int) ^ 6) := by
          ring
    _ = (24 * sigmaPowZ 1 n + 480 * sigmaPowZ 3 n +
            504 * sigmaPowZ 5 n - 1008 * sigmaPowZ 6 n) -
          1008 * ((n : Int) * sigmaPowZ 5 n - sigmaPowZ 6 n) := by
          rw [heq, hbd]
    _ = -1008 * (n : Int) * sigmaPowZ 5 n +
          504 * sigmaPowZ 5 n + 24 * sigmaPowZ 1 n +
            480 * sigmaPowZ 3 n := by
          ring

private theorem e6_liouville_convolution_identity_kernel (n : Nat) :
    (12096 : Int) * liouvilleBD5Sum n -
      57600 * liouvilleB3D3Sum n =
        -1008 * (n : Int) * sigmaPowZ 5 n +
          504 * sigmaPowZ 5 n + 24 * sigmaPowZ 1 n +
            480 * sigmaPowZ 3 n := by
  have h15 :=
    twelve_mul_liouvilleBD5Sum_add_fourteen_mul_liouvilleB3D3Sum_eq_boundaryP15 n
  have h33 := four_mul_liouvilleB3D3Sum_eq_boundaryP33 n
  have hboundary := boundaryP15P33MinusEqBDPowSix_eq_e6_sigma_rhs_kernel n
  calc
    (12096 : Int) * liouvilleBD5Sum n - 57600 * liouvilleB3D3Sum n
        = 1008 * (12 * liouvilleBD5Sum n +
            14 * liouvilleB3D3Sum n) -
          17928 * (4 * liouvilleB3D3Sum n) := by
          ring
    _ = 1008 *
          ((∑ q ∈ eqPart n, liouvilleP15 (q.b : Int) (q.d : Int)) -
            ∑ q ∈ eqBDPart n, (q.b : Int) ^ 6) -
          17928 * (∑ q ∈ eqPart n,
            liouvilleP33 (q.b : Int) (q.d : Int)) := by
          rw [h15, h33]
    _ = -1008 * (n : Int) * sigmaPowZ 5 n +
          504 * sigmaPowZ 5 n + 24 * sigmaPowZ 1 n +
            480 * sigmaPowZ 3 n :=
          hboundary

private theorem e6_sigma_convolution_identity_kernel (n : Nat) :
    (12096 : Int) * sigmaSigmaConvZ 1 5 n -
      57600 * sigmaSigmaConvZ 3 3 n =
        -1008 * (n : Int) * sigmaPowZ 5 n +
          504 * sigmaPowZ 5 n + 24 * sigmaPowZ 1 n +
            480 * sigmaPowZ 3 n := by
  rw [sigma1Sigma5ConvZ_eq_liouvilleBD5Sum,
    sigma3Sigma3ConvZ_eq_liouvilleB3D3Sum]
  exact e6_liouville_convolution_identity_kernel n

end KernelE6

open RNotesQseries.Pending.Ch20Eisenstein
open scoped BigOperators

/-- Ramanujan's theta-derivative identity for `E6` (`2 θE6 = P*R - Q^2`). The qseries package's
`RamanujanThetaE6_all` rests on `native_decide` (`Lean.ofReduceBool`); this proof uses only the
standard axioms (proved in Entry 15.3.1, Q19224). -/
theorem ramanujanThetaE6 : RamanujanThetaE6 := by
  apply RamanujanThetaE6_of_arithmeticIdentity_all
  intro n
  unfold ramanujanThetaE6ArithmeticIdentityAt
  have h :
      (12096 : Int) * sigma1Sigma5ConvZ n -
        57600 * sigma3Sigma3ConvZ n =
          -1008 * (n : Int) * sigmaPowZ 5 n +
            504 * sigmaPowZ 5 n + 24 * sigmaPowZ 1 n +
              480 * sigmaPowZ 3 n := by
    simpa [sigmaPowZ, sigma1Sigma5ConvZ, sigma3Sigma3ConvZ,
      _root_.RNotesQseries.Pending.Ch20LiouvilleConvolution.sigmaPowZ,
      _root_.RNotesQseries.Pending.Ch20LiouvilleConvolution.sigmaSigmaConvZ]
      using KernelE6.e6_sigma_convolution_identity_kernel n
  nlinarith

end RNotes.Foundation.RamanujanThetaE6


