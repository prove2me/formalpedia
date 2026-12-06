-- Prove2me | Definitions.hex_a1.hex_e5.Def_RNotes_PartII_Chapter02_BoundaryLimitingSearsThomae
-- name    : RNotes_PartII_Chapter02_BoundaryLimitingSearsThomae
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:19:22.179483+00:00
-- url     : https://prove2.me/theorems/a1e58800-4790-591a-bd84-5d742dfed42d
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.BoundaryLimitingSearsThomae
-- statement:
--   Support module `RNotes.PartII.Chapter02.BoundaryLimitingSearsThomae` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.BoundaryLimitingSearsThomae of the rnote repository at 10f18208.

import Definitions.hex_d1.hex_ea.Def_RNotes_PartII_Chapter02_LimitingSearsThomae
import Definitions.hex_1f.hex_2a.Def_RNotes_PartII_Chapter01_Entry_1_7_4

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Abel extension of the limiting Sears--Thomae transformation

The proof of the limiting Sears--Thomae transformation in
`LimitingSearsThomae` assumes `‖A‖ < 1`.  That restriction belongs to the
chosen proof of the transformation, not to the transformed series: the left
series has quadratic decay, while the right series only needs `‖E / A‖ < 1`.
Several notebook specializations lie exactly at `A = -1`.

This file removes that artificial obstruction at the required boundary
point.  We approach `-1` through the explicit radial parameters already used
for the Abel argument in Entry 1.7.4.  Compact-disk bounds control the varying
finite q-Pochhammer, a theta majorant controls the quadratically decaying left
series, and a fixed geometric majorant controls the right series.  Thus the
extension is a theorem about convergent series; it does not assign a value to
any divergent boundary expression.
-/

namespace RNotes.PartII.Chapter02.BoundaryLimitingSearsThomae

open RNotes
open SearsThomae
open LimitingSearsThomae
open Filter
open scoped Topology

/-- We omit the zero first radial parameter so that every approximating upper
parameter is nonzero, as required by the interior transformation. -/
noncomputable def upperBoundaryParameter (N : ℕ) : ℂ :=
  Chapter01.Entry_1_7_4.boundaryParameter (N + 1)

theorem upperBoundaryParameter_tendsto :
    Tendsto upperBoundaryParameter atTop (𝓝 (-1)) := by
  exact Chapter01.Entry_1_7_4.tendsto_boundaryParameter.comp
    (tendsto_add_atTop_nat 1)

theorem upperBoundaryParameter_norm_lt_one (N : ℕ) :
    ‖upperBoundaryParameter N‖ < 1 :=
  Chapter01.Entry_1_7_4.boundaryParameter_norm_lt_one (N + 1)

theorem upperBoundaryParameter_norm_le_one (N : ℕ) :
    ‖upperBoundaryParameter N‖ ≤ 1 :=
  (upperBoundaryParameter_norm_lt_one N).le

theorem upperBoundaryParameter_ne_zero (N : ℕ) :
    upperBoundaryParameter N ≠ 0 := by
  intro hzero
  rw [upperBoundaryParameter, Chapter01.Entry_1_7_4.boundaryParameter] at hzero
  have hreal : (1 - (1 / 2 : ℝ) ^ (N + 1) : ℝ) = 0 := by
    exact_mod_cast neg_eq_zero.mp hzero
  have hlt : (1 / 2 : ℝ) ^ (N + 1) < 1 := by
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

/-! ## Pointwise continuity of the two tail summands -/

/-- Each left tail summand is continuous as the first upper parameter tends
to `-1`.  The only quotient depending on that parameter has nonzero limiting
denominator `(-1)*B`. -/
theorem tendsto_leftTailTerm_upperBoundary
    (B D E Q : ℂ) (hB0 : B ≠ 0) (n : ℕ) :
    Tendsto
      (fun N : ℕ => limitingLeftTailTerm
        (upperBoundaryParameter N) B D E Q n)
      atTop (𝓝 (limitingLeftTailTerm (-1) B D E Q n)) := by
  have hfinite := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := Q) upperBoundaryParameter_tendsto n
  have hden : (-1 : ℂ) * B ≠ 0 := mul_ne_zero (by norm_num) hB0
  have hratio :
      Tendsto (fun N : ℕ => D * E / (upperBoundaryParameter N * B))
        atTop (𝓝 (D * E / ((-1 : ℂ) * B))) :=
    tendsto_const_nhds.div
      (upperBoundaryParameter_tendsto.mul_const B) hden
  unfold limitingLeftTailTerm limitingLeftCoefficient
  have hcoefficient := (hfinite.mul_const
      (RNotes.Upstream.finiteQPoch B Q n)).div_const
        (RNotes.Upstream.finiteQPoch Q Q n)
  have hpower := ((hratio.pow n).mul_const ((-1 : ℂ) ^ n)).mul_const
    (Q ^ Nat.choose n 2)
  have ht := ((hcoefficient.mul hpower).mul_const
    (qPochhammerInfinity (D * Q ^ n) Q)).mul_const
      (qPochhammerInfinity (E * Q ^ n) Q)
  simpa [mul_assoc, mul_comm, mul_left_comm] using ht

/-- Each transformed tail summand is continuous at the same boundary point.
The endpoint condition `‖E‖ < 1` will later provide uniform geometric decay;
pointwise continuity itself only needs the endpoint denominator to be nonzero.
-/
theorem tendsto_rightTailTerm_upperBoundary
    (B D E Q : ℂ) (n : ℕ) :
    Tendsto
      (fun N : ℕ => limitingRightTailTerm
        (upperBoundaryParameter N) B D E Q n)
      atTop (𝓝 (limitingRightTailTerm (-1) B D E Q n)) := by
  have hfinite := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := Q) upperBoundaryParameter_tendsto n
  have hratio :
      Tendsto (fun N : ℕ => E / upperBoundaryParameter N)
        atTop (𝓝 (E / (-1 : ℂ))) :=
    tendsto_const_nhds.div upperBoundaryParameter_tendsto (by norm_num)
  unfold limitingRightTailTerm limitingRightCoefficient
  have hcoefficient := (hfinite.mul_const
      (RNotes.Upstream.finiteQPoch (D / B) Q n)).div_const
        (RNotes.Upstream.finiteQPoch Q Q n)
  have ht := (hcoefficient.mul (hratio.pow n)).mul_const
    (qPochhammerInfinity (D * Q ^ n) Q)
  simpa [mul_assoc, mul_comm, mul_left_comm] using ht

/-! ## Uniform majorants -/

/-- The varying finite upper product is uniformly bounded in both the radial
parameter and the product length.  Retaining the convergent compact-disk
product majorant is essential here: the cruder bound `2^n` would still work
on the quadratic side but would obscure the geometric transformed side. -/
theorem exists_upperFinitePoch_norm_bound (Q : ℂ) (hQ : BaseDomain Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ,
      ‖RNotes.Upstream.finiteQPoch (upperBoundaryParameter N) Q n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound 1 Q 1 hQ
  have hC0 : 0 ≤ C := by
    have hzero := hC 0
    exact le_trans (show (0 : ℝ) ≤ 1 by norm_num) (by
      simpa [Chapter01.Entry_1_7_1.pochDiskMajorant] using hzero)
  refine ⟨C, hC0, fun N n => ?_⟩
  have hfinite :=
    Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
      1 Q (upperBoundaryParameter N) 1 (by norm_num)
        (upperBoundaryParameter_norm_le_one N) n
  simpa using hfinite.trans (hC n)

/-- Factoring out the varying first upper product leaves the coefficient with
zero first parameter.  This isolates a fixed uniformly bounded sequence. -/
theorem leftCoefficient_upper_eq
    (A B Q : ℂ) (n : ℕ) :
    limitingLeftCoefficient A B Q n =
      RNotes.Upstream.finiteQPoch A Q n *
        limitingLeftCoefficient 0 B Q n := by
  simp [limitingLeftCoefficient,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The same factorization for the transformed coefficient. -/
theorem rightCoefficient_upper_eq
    (A B D Q : ℂ) (n : ℕ) :
    limitingRightCoefficient A B D Q n =
      RNotes.Upstream.finiteQPoch A Q n *
        limitingRightCoefficient 0 B D Q n := by
  simp [limitingRightCoefficient,
    Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- Dominated convergence for the quadratically decaying side.  The quotient
`D*E/(A*B)` is merely bounded along the radial sequence; arbitrary exponential
growth is absorbed by `Q^(n choose 2)`. -/
theorem tendsto_leftTail_upperBoundary
    (B D E Q : ℂ) (hQ : BaseDomain Q) (hB0 : B ≠ 0) :
    Tendsto
      (fun N : ℕ => limitingLeftTail
        (upperBoundaryParameter N) B D E Q)
      atTop (𝓝 (limitingLeftTail (-1) B D E Q)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_upperFinitePoch_norm_bound Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_limitingLeftTail_norm_bound 0 B D E Q hQ
  have hden : (-1 : ℂ) * B ≠ 0 := mul_ne_zero (by norm_num) hB0
  have hratio :
      Tendsto (fun N : ℕ => D * E / (upperBoundaryParameter N * B))
        atTop (𝓝 (D * E / ((-1 : ℂ) * B))) :=
    tendsto_const_nhds.div
      (upperBoundaryParameter_tendsto.mul_const B) hden
  obtain ⟨C₃, hC₃⟩ :=
    (Metric.isBounded_range_of_tendsto _ hratio).exists_norm_le
  have hC₃0 : 0 ≤ C₃ :=
    (norm_nonneg (D * E / (upperBoundaryParameter 0 * B))).trans
      (hC₃ _ ⟨0, rfl⟩)
  have hbound : Summable (fun n : ℕ =>
      (C₁ * C₂) * ‖thetaNatTerm (C₃ : ℂ) Q n‖) :=
    (summable_thetaNatTerm (C₃ : ℂ) Q hQ).norm.mul_left (C₁ * C₂)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖limitingLeftTailTerm
            (upperBoundaryParameter N) B D E Q n‖ ≤
          (C₁ * C₂) * ‖thetaNatTerm (C₃ : ℂ) Q n‖ := by
    apply Eventually.of_forall
    intro N n
    have hratioN :
        ‖D * E / (upperBoundaryParameter N * B)‖ ≤ C₃ :=
      hC₃ _ ⟨N, rfl⟩
    rw [limitingLeftTailTerm,
      leftCoefficient_upper_eq (upperBoundaryParameter N) B Q n,
      norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
    simp only [norm_neg, norm_one, one_pow, norm_mul, norm_pow]
    simp only [one_mul]
    calc
      ‖RNotes.Upstream.finiteQPoch (upperBoundaryParameter N) Q n‖ *
            ‖limitingLeftCoefficient 0 B Q n‖ *
            (‖D * E / (upperBoundaryParameter N * B)‖ ^ n *
              ‖Q‖ ^ Nat.choose n 2) *
            ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
            ‖qPochhammerInfinity (E * Q ^ n) Q‖ =
          ‖RNotes.Upstream.finiteQPoch (upperBoundaryParameter N) Q n‖ *
            (‖limitingLeftCoefficient 0 B Q n‖ *
              ‖qPochhammerInfinity (D * Q ^ n) Q‖ *
              ‖qPochhammerInfinity (E * Q ^ n) Q‖) *
            (‖D * E / (upperBoundaryParameter N * B)‖ ^ n *
              ‖Q‖ ^ Nat.choose n 2) := by ring
      _ ≤ C₁ * C₂ * (C₃ ^ n * ‖Q‖ ^ Nat.choose n 2) := by
        gcongr
        · exact hC₁ N n
        · exact hC₂ n
      _ = (C₁ * C₂) * ‖thetaNatTerm (C₃ : ℂ) Q n‖ := by
        simp [thetaNatTerm, norm_pow, Real.norm_eq_abs, abs_of_nonneg hC₃0]
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_leftTailTerm_upperBoundary B D E Q hB0) hdominated
  simpa [limitingLeftTail] using ht

/-- Dominated convergence for the transformed side.  Near `A=-1`, the ratio
`E/A` stays below the fixed real radius `(1+‖E‖)/2 < 1`; this is the exact
geometric condition that survives at the boundary. -/
theorem tendsto_rightTail_upperBoundary
    (B D E Q : ℂ) (hQ : BaseDomain Q) (hE : ‖E‖ < 1) :
    Tendsto
      (fun N : ℕ => limitingRightTail
        (upperBoundaryParameter N) B D E Q)
      atTop (𝓝 (limitingRightTail (-1) B D E Q)) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_upperFinitePoch_norm_bound Q hQ
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_limitingRightTail_norm_bound 0 B D Q hQ
  let ρ : ℝ := (1 + ‖E‖) / 2
  have hEρ : ‖E‖ < ρ := by
    dsimp [ρ]
    linarith
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    linarith
  have hratio :
      Tendsto (fun N : ℕ => E / upperBoundaryParameter N)
        atTop (𝓝 (E / (-1 : ℂ))) :=
    tendsto_const_nhds.div upperBoundaryParameter_tendsto (by norm_num)
  have hratioNorm :
      Tendsto (fun N : ℕ => ‖E / upperBoundaryParameter N‖)
        atTop (𝓝 ‖E‖) := by
    convert tendsto_norm.comp hratio using 1 <;> (try rfl)
    simp
  have hratioEventually :
      ∀ᶠ N : ℕ in atTop, ‖E / upperBoundaryParameter N‖ ≤ ρ :=
    hratioNorm.eventually (eventually_le_nhds hEρ)
  have hbound : Summable (fun n : ℕ =>
      (C₁ * C₂) * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left (C₁ * C₂)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖limitingRightTailTerm
            (upperBoundaryParameter N) B D E Q n‖ ≤
          (C₁ * C₂) * ρ ^ n := by
    filter_upwards [hratioEventually] with N hratioN
    intro n
    rw [limitingRightTailTerm,
      rightCoefficient_upper_eq (upperBoundaryParameter N) B D Q n,
      norm_mul, norm_mul, norm_mul, norm_pow]
    calc
      ‖RNotes.Upstream.finiteQPoch (upperBoundaryParameter N) Q n‖ *
            ‖limitingRightCoefficient 0 B D Q n‖ *
            ‖E / upperBoundaryParameter N‖ ^ n *
            ‖qPochhammerInfinity (D * Q ^ n) Q‖ =
          ‖RNotes.Upstream.finiteQPoch (upperBoundaryParameter N) Q n‖ *
            (‖limitingRightCoefficient 0 B D Q n‖ *
              ‖qPochhammerInfinity (D * Q ^ n) Q‖) *
            ‖E / upperBoundaryParameter N‖ ^ n := by ring
      _ ≤ C₁ * C₂ * ρ ^ n := by
        gcongr
        · exact hC₁ N n
        · exact hC₂ n
      _ = (C₁ * C₂) * ρ ^ n := by ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_rightTailTerm_upperBoundary B D E Q) hdominated
  simpa [limitingRightTail] using ht

/-! ## Boundary transformation -/

/-- The product-tail limiting Sears--Thomae transformation at `A=-1`.

The hypothesis is now the intrinsic endpoint condition `‖E‖<1`, because
`E/(-1)=-E`.  All other nonzero assumptions are inherited from the interior
transformation used along the radial sequence. -/
theorem limitingSearsThomae_tail_upper_neg_one
    (B D E Q : ℂ) (hQ : BaseDomain Q)
    (hQ0 : Q ≠ 0) (hB0 : B ≠ 0)
    (hD0 : D ≠ 0) (hE0 : E ≠ 0) (hE : ‖E‖ < 1) :
    limitingLeftTail (-1) B D E Q =
      qPochhammerInfinity (E / (-1 : ℂ)) Q *
        limitingRightTail (-1) B D E Q := by
  have hratio :
      Tendsto (fun N : ℕ => E / upperBoundaryParameter N)
        atTop (𝓝 (E / (-1 : ℂ))) :=
    tendsto_const_nhds.div upperBoundaryParameter_tendsto (by norm_num)
  have hratioNorm :
      Tendsto (fun N : ℕ => ‖E / upperBoundaryParameter N‖)
        atTop (𝓝 ‖E‖) := by
    convert tendsto_norm.comp hratio using 1 <;> (try rfl)
    simp
  have hratioEventually :
      ∀ᶠ N : ℕ in atTop, ‖E / upperBoundaryParameter N‖ < 1 :=
    hratioNorm.eventually (eventually_lt_nhds hE)
  have hequality :
      ∀ᶠ N : ℕ in atTop,
        limitingLeftTail (upperBoundaryParameter N) B D E Q =
          qPochhammerInfinity (E / upperBoundaryParameter N) Q *
            limitingRightTail (upperBoundaryParameter N) B D E Q := by
    filter_upwards [hratioEventually] with N hratioN
    exact limitingSearsThomae_tail
      (upperBoundaryParameter N) B D E Q hQ hQ0
        (upperBoundaryParameter_ne_zero N) hB0 hD0 hE0
        (upperBoundaryParameter_norm_lt_one N) hratioN
  have hleft := tendsto_leftTail_upperBoundary B D E Q hQ hB0
  have hproduct :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (E / upperBoundaryParameter N) Q)
        atTop (𝓝 (qPochhammerInfinity (E / (-1 : ℂ)) Q)) := by
    have hp := Chapter01.Entry_1_7_4.tendsto_qPochhammerInfinity_parameter
      (Q := Q) (c := 1) hQ hQ0 hratio
    simpa using hp
  have hright := hproduct.mul
    (tendsto_rightTail_upperBoundary B D E Q hQ hE)
  exact tendsto_nhds_unique (hleft.congr' hequality) hright

/-- Ordinary-series, denominator-cleared form of the boundary theorem.  The
proof joins each finite lower prefix to its infinite shifted tail and then
cancels only the nonzero `D` product, exactly as in the interior theorem. -/
theorem limitingSearsThomae_crossMultiplied_upper_neg_one
    (B D E Q : ℂ) (hQ : BaseDomain Q)
    (hQ0 : Q ≠ 0) (hB0 : B ≠ 0)
    (hD0 : D ≠ 0) (hE0 : E ≠ 0) (hEnorm : ‖E‖ < 1)
    (hD : DenominatorAdmissible D Q)
    (hE : DenominatorAdmissible E Q) :
    qPochhammerInfinity E Q * limitingLeft (-1) B D E Q =
      qPochhammerInfinity (E / (-1 : ℂ)) Q *
        limitingRight (-1) B D E Q := by
  have htail := limitingSearsThomae_tail_upper_neg_one
    B D E Q hQ hQ0 hB0 hD0 hE0 hEnorm
  rw [limitingLeftTail_eq_products_mul (-1) B D E Q hQ hD hE,
    limitingRightTail_eq_product_mul (-1) B D E Q hQ hD] at htail
  have hDinf : qPochhammerInfinity D Q ≠ 0 :=
    infinitePochhammer_ne_zero D Q hQ hD
  apply mul_left_cancel₀ hDinf
  calc
    qPochhammerInfinity D Q *
          (qPochhammerInfinity E Q * limitingLeft (-1) B D E Q) =
        qPochhammerInfinity D Q * qPochhammerInfinity E Q *
          limitingLeft (-1) B D E Q := by ring
    _ = qPochhammerInfinity (E / (-1 : ℂ)) Q *
          (qPochhammerInfinity D Q *
            limitingRight (-1) B D E Q) := htail
    _ = qPochhammerInfinity D Q *
          (qPochhammerInfinity (E / (-1 : ℂ)) Q *
            limitingRight (-1) B D E Q) := by ring

end RNotes.PartII.Chapter02.BoundaryLimitingSearsThomae


