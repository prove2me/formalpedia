-- Prove2me | Definitions.hex_f6.hex_31.Def_ECQit02
-- name    : ECQit02
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:15:59.516126+00:00
-- url     : https://prove2.me/theorems/f631401b-1884-508b-9a8d-3dc7832ae61d
-- title:
--   Matrix parallel sums, trace norms and marginal channels
-- statement:
--   For positive definite matrices $A,B$, the parallel sum $(A^{-1}+B^{-1})^{-1}$ is jointly concave. The trace norm has a variational formula over unitaries. Tensor products of channels act on each marginal by the corresponding local channel.
-- source:
--   QuAIR Team, Lean-QIT, Apache 2.0. Selected proofs adapted to Lean 4.33.1. https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/BinaryHypothesisTest/Classical.lean

import Definitions.hex_95.hex_7c.Def_ECQit01

/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT c1d59b133b56e3d79efb11ee46a728d290f761f5
with compatibility changes from 8a931d4bda61ba503cfc0728704cfef5dedf2cff.
Selected results grouped for Lean 4.33.1. The original theorem names are retained.
-/

/- QIT.Util.BlockMatrix -/
section
open scoped ComplexOrder MatrixOrder

namespace Matrix

universe u v

noncomputable section

variable {α : Type u} {β : Type v}

/-- Parallel sum in the asymmetric Schur-complement form used by the
Frank--Lieb route. For Hermitian `X`, this is the usual
`X : (Y) = X - X (X + Y)⁻¹ X`. -/
def parallelSum [Fintype α] [DecidableEq α] (X Y : QIT.CMatrix α) : QIT.CMatrix α :=
  X - X * (X + Y)⁻¹ * X

/-- Hypograph block characterization for `parallelSum`.

Under the positive-definite lower-right block `X + Y`, `Z ≤ X : Y` is
equivalent to positivity of the Schur block
`[[X - Z, X], [X, X + Y]]`. -/
theorem le_parallelSum_iff_fromBlocks_posSemidef [Fintype α] [DecidableEq α]
    {X Y Z : QIT.CMatrix α} (hX : X.IsHermitian) (hXY : (X + Y).PosDef) :
    Z ≤ parallelSum X Y ↔
      (Matrix.fromBlocks (X - Z) X X (X + Y) : QIT.CMatrix (Sum α α)).PosSemidef := by
  classical
  let : Invertible (X + Y) := hXY.isUnit.invertible
  rw [Matrix.le_iff]
  have hschur :
      (Matrix.fromBlocks (X - Z) X X (X + Y) : QIT.CMatrix (Sum α α)).PosSemidef ↔
        (X - Z - X * (X + Y)⁻¹ * X).PosSemidef := by
    simpa [hX.eq] using
      (Matrix.PosDef.fromBlocks₂₂ (X - Z) X (D := X + Y) hXY)
  rw [hschur]
  simp [parallelSum, sub_eq_add_neg, add_assoc, add_comm, add_left_comm]

/-- Positive definite matrices are closed under binary convex combinations. -/
theorem PosDef.convexCombination [Fintype α] {A B : QIT.CMatrix α}
    (hA : A.PosDef) (hB : B.PosDef) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t • A + (1 - t) • B).PosDef := by
  by_cases ht_zero : t = 0
  · subst t
    simpa using hB
  by_cases ht_one : t = 1
  · subst t
    simpa using hA
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
  have h1tpos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_one)
  exact Matrix.PosDef.add
    (Matrix.PosDef.smul hA htpos)
    (Matrix.PosDef.smul hB h1tpos)

/-- Convex combinations preserve the Schur-block hypograph condition for
`parallelSum`. This is the block-PSD closure step behind concavity. -/
theorem fromBlocks_parallelSum_hypograph_convex_posSemidef [Fintype α] [DecidableEq α]
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : QIT.CMatrix α}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h₁ :
      (Matrix.fromBlocks (X₁ - Z₁) X₁ X₁ (X₁ + Y₁) :
        QIT.CMatrix (Sum α α)).PosSemidef)
    (h₂ :
      (Matrix.fromBlocks (X₂ - Z₂) X₂ X₂ (X₂ + Y₂) :
        QIT.CMatrix (Sum α α)).PosSemidef) :
    (Matrix.fromBlocks
        ((t • X₁ + (1 - t) • X₂) - (t • Z₁ + (1 - t) • Z₂))
        (t • X₁ + (1 - t) • X₂)
        (t • X₁ + (1 - t) • X₂)
        ((t • X₁ + (1 - t) • X₂) + (t • Y₁ + (1 - t) • Y₂)) :
      QIT.CMatrix (Sum α α)).PosSemidef := by
  have hconv :=
    Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul h₁ ht0)
      (Matrix.PosSemidef.smul h₂ (sub_nonneg.mpr ht1))
  convert hconv using 1
  ext (_ | _) (_ | _) <;>
    simp [Matrix.fromBlocks_smul, sub_eq_add_neg] <;>
    ring

/-- Concavity of the parallel sum on PSD/PD pairs, obtained from the
Schur-complement hypograph block and PSD closure under convex combinations. -/
theorem parallelSum_concave_posDef [Fintype α] [DecidableEq α]
    {X₁ X₂ Y₁ Y₂ : QIT.CMatrix α}
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef)
    (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • parallelSum X₁ Y₁ + (1 - t) • parallelSum X₂ Y₂ ≤
      parallelSum
        (t • X₁ + (1 - t) • X₂)
        (t • Y₁ + (1 - t) • Y₂) := by
  have hXY₁ : (X₁ + Y₁).PosDef :=
    Matrix.PosDef.posSemidef_add hX₁ hY₁
  have hXY₂ : (X₂ + Y₂).PosDef :=
    Matrix.PosDef.posSemidef_add hX₂ hY₂
  have hblock₁ :
      (Matrix.fromBlocks (X₁ - parallelSum X₁ Y₁) X₁ X₁ (X₁ + Y₁) :
        QIT.CMatrix (Sum α α)).PosSemidef :=
    (le_parallelSum_iff_fromBlocks_posSemidef hX₁.isHermitian hXY₁).mp (le_refl _)
  have hblock₂ :
      (Matrix.fromBlocks (X₂ - parallelSum X₂ Y₂) X₂ X₂ (X₂ + Y₂) :
        QIT.CMatrix (Sum α α)).PosSemidef :=
    (le_parallelSum_iff_fromBlocks_posSemidef hX₂.isHermitian hXY₂).mp (le_refl _)
  have hXbar :
      (t • X₁ + (1 - t) • X₂).PosSemidef :=
    Matrix.PosSemidef.add
      (Matrix.PosSemidef.smul hX₁ ht0)
      (Matrix.PosSemidef.smul hX₂ (sub_nonneg.mpr ht1))
  have hYbar :
      (t • Y₁ + (1 - t) • Y₂).PosDef :=
    Matrix.PosDef.convexCombination hY₁ hY₂ ht0 ht1
  have hXYbar :
      ((t • X₁ + (1 - t) • X₂) + (t • Y₁ + (1 - t) • Y₂)).PosDef :=
    Matrix.PosDef.posSemidef_add hXbar hYbar
  have hblock :
      (Matrix.fromBlocks
          ((t • X₁ + (1 - t) • X₂) -
            (t • parallelSum X₁ Y₁ + (1 - t) • parallelSum X₂ Y₂))
          (t • X₁ + (1 - t) • X₂)
          (t • X₁ + (1 - t) • X₂)
          ((t • X₁ + (1 - t) • X₂) + (t • Y₁ + (1 - t) • Y₂)) :
        QIT.CMatrix (Sum α α)).PosSemidef :=
    fromBlocks_parallelSum_hypograph_convex_posSemidef
      ht0 ht1 hblock₁ hblock₂
  exact
    (le_parallelSum_iff_fromBlocks_posSemidef hXbar.isHermitian hXYbar).mpr hblock

section AndoResolvent

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Ando's resolvent integrand for the tensorized parallel-sum route:
`A ⊗ I * (A ⊗ I + r • (I ⊗ B))⁻¹ * (I ⊗ B)`. -/
def andoResolventIntegrand
    (r : ℝ) (A : QIT.CMatrix a) (B : QIT.CMatrix b) : QIT.CMatrix (a × b) :=
  Matrix.kronecker A (1 : QIT.CMatrix b) *
    (Matrix.kronecker A (1 : QIT.CMatrix b) +
      r • Matrix.kronecker (1 : QIT.CMatrix a) B)⁻¹ *
    Matrix.kronecker (1 : QIT.CMatrix a) B

/-- The Ando resolvent denominator is positive definite when `A ≥ 0`, `B > 0`,
and `r > 0`. -/
theorem andoDenom_posDef
    {r : ℝ} {A : QIT.CMatrix a} {B : QIT.CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosDef) (hr : 0 < r) :
    (Matrix.kronecker A (1 : QIT.CMatrix b) +
      r • Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef := by
  have hleft :
      (Matrix.kronecker A (1 : QIT.CMatrix b)).PosSemidef :=
    hA.kronecker Matrix.PosSemidef.one
  have hright₀ :
      (Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef :=
    Matrix.PosDef.one.kronecker hB
  have hright :
      (r • Matrix.kronecker (1 : QIT.CMatrix a) B).PosDef :=
    Matrix.PosDef.smul hright₀ hr
  exact Matrix.PosDef.posSemidef_add hleft hright

/-- Resolvent-complement form of the tensorized Ando integrand:
`r * (A ⊗ I) (A ⊗ I + r I ⊗ B)⁻¹ (I ⊗ B)` is the Schur-complement
expression `X - X (X + rZ)⁻¹ X` with `X = A ⊗ I` and `Z = I ⊗ B`. -/
theorem andoResolventIntegrand_smul_eq_resolventComplement
    {r : ℝ} {A : QIT.CMatrix a} {B : QIT.CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosDef) (hr : 0 < r) :
    r • andoResolventIntegrand (a := a) (b := b) r A B =
      Matrix.kronecker A (1 : QIT.CMatrix b) -
        Matrix.kronecker A (1 : QIT.CMatrix b) *
          (Matrix.kronecker A (1 : QIT.CMatrix b) +
            r • Matrix.kronecker (1 : QIT.CMatrix a) B)⁻¹ *
          Matrix.kronecker A (1 : QIT.CMatrix b) := by
  let X : QIT.CMatrix (a × b) := Matrix.kronecker A (1 : QIT.CMatrix b)
  let Z : QIT.CMatrix (a × b) := Matrix.kronecker (1 : QIT.CMatrix a) B
  let D : QIT.CMatrix (a × b) := X + r • Z
  have hD : D.PosDef := by
    simpa [X, Z, D] using andoDenom_posDef (a := a) (b := b) hA hB hr
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD.isUnit
  have hright : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hdet
  have hXD : X * D⁻¹ * D = X := by
    rw [Matrix.mul_assoc, hright, Matrix.mul_one]
  calc
    r • andoResolventIntegrand (a := a) (b := b) r A B
        = X * D⁻¹ * (r • Z) := by
          simp [andoResolventIntegrand, X, Z, D, Matrix.mul_assoc]
    _ = X * D⁻¹ * (D - X) := by
          congr 2
          simp [D, sub_eq_add_neg, add_assoc, add_comm]
    _ = X - X * D⁻¹ * X := by
          rw [mul_sub, hXD]
    _ = Matrix.kronecker A (1 : QIT.CMatrix b) -
        Matrix.kronecker A (1 : QIT.CMatrix b) *
          (Matrix.kronecker A (1 : QIT.CMatrix b) +
            r • Matrix.kronecker (1 : QIT.CMatrix a) B)⁻¹ *
          Matrix.kronecker A (1 : QIT.CMatrix b) := by
          simp [X, Z, D]

/-- Pointwise concavity of Ando's resolvent integrand in the positive
definite reference argument.

This is the Schur-complement/parallel-sum step needed before integrating the
Audenaert representation in the Lieb--Ando trace concavity route. -/
theorem andoResolventIntegrand_concave_posDef
    {A₁ A₂ : QIT.CMatrix a} {B₁ B₂ : QIT.CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
        (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂ ≤
      andoResolventIntegrand (a := a) (b := b) r
        (t • A₁ + (1 - t) • A₂)
        (t • B₁ + (1 - t) • B₂) := by
  let X₁ : QIT.CMatrix (a × b) := Matrix.kronecker A₁ (1 : QIT.CMatrix b)
  let X₂ : QIT.CMatrix (a × b) := Matrix.kronecker A₂ (1 : QIT.CMatrix b)
  let Z₁ : QIT.CMatrix (a × b) := Matrix.kronecker (1 : QIT.CMatrix a) B₁
  let Z₂ : QIT.CMatrix (a × b) := Matrix.kronecker (1 : QIT.CMatrix a) B₂
  have hX₁ : X₁.PosSemidef := by
    simpa [X₁] using hA₁.kronecker Matrix.PosSemidef.one
  have hX₂ : X₂.PosSemidef := by
    simpa [X₂] using hA₂.kronecker Matrix.PosSemidef.one
  have hY₁ : (r • Z₁).PosDef := by
    have hZ₁ : Z₁.PosDef := by
      simpa [Z₁] using Matrix.PosDef.one.kronecker hB₁
    exact Matrix.PosDef.smul hZ₁ hr
  have hY₂ : (r • Z₂).PosDef := by
    have hZ₂ : Z₂.PosDef := by
      simpa [Z₂] using Matrix.PosDef.one.kronecker hB₂
    exact Matrix.PosDef.smul hZ₂ hr
  have hYbar :
      r • (t • Z₁ + (1 - t) • Z₂) =
        t • (r • Z₁) + (1 - t) • (r • Z₂) := by
    ext i j
    simp [Matrix.smul_apply]
    ring
  have hps :
      t • Matrix.parallelSum X₁ (r • Z₁) +
          (1 - t) • Matrix.parallelSum X₂ (r • Z₂) ≤
        Matrix.parallelSum
          (t • X₁ + (1 - t) • X₂)
          (t • (r • Z₁) + (1 - t) • (r • Z₂)) :=
    Matrix.parallelSum_concave_posDef hX₁ hX₂ hY₁ hY₂ ht0 ht1
  have hscale :
      r • (t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
          (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) ≤
        r • andoResolventIntegrand (a := a) (b := b) r
          (t • A₁ + (1 - t) • A₂)
          (t • B₁ + (1 - t) • B₂) := by
    have hAbar : (t • A₁ + (1 - t) • A₂).PosSemidef :=
      Matrix.PosSemidef.add
        (Matrix.PosSemidef.smul hA₁ ht0)
        (Matrix.PosSemidef.smul hA₂ (sub_nonneg.mpr ht1))
    have hBbar : (t • B₁ + (1 - t) • B₂).PosDef :=
      Matrix.PosDef.convexCombination hB₁ hB₂ ht0 ht1
    have hXbar :
        Matrix.kronecker (t • A₁ + (1 - t) • A₂) (1 : QIT.CMatrix b) =
          t • X₁ + (1 - t) • X₂ := by
      ext i j
      simp [X₁, X₂, Matrix.kronecker, Matrix.kroneckerMap_apply, add_mul,
        mul_comm, mul_left_comm, mul_assoc]
    have hZbar :
        Matrix.kronecker (1 : QIT.CMatrix a) (t • B₁ + (1 - t) • B₂) =
          t • Z₁ + (1 - t) • Z₂ := by
      ext i j
      simp [Z₁, Z₂, Matrix.kronecker, Matrix.kroneckerMap_apply, add_mul,
        mul_comm, mul_left_comm, mul_assoc]
    have hleft₁ :
        r • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ =
          Matrix.parallelSum X₁ (r • Z₁) := by
      rw [andoResolventIntegrand_smul_eq_resolventComplement hA₁ hB₁ hr]
      simp [Matrix.parallelSum, X₁, Z₁]
    have hleft₂ :
        r • andoResolventIntegrand (a := a) (b := b) r A₂ B₂ =
          Matrix.parallelSum X₂ (r • Z₂) := by
      rw [andoResolventIntegrand_smul_eq_resolventComplement hA₂ hB₂ hr]
      simp [Matrix.parallelSum, X₂, Z₂]
    have hright :
        r • andoResolventIntegrand (a := a) (b := b) r
            (t • A₁ + (1 - t) • A₂)
            (t • B₁ + (1 - t) • B₂) =
          Matrix.parallelSum
            (t • X₁ + (1 - t) • X₂)
            (t • (r • Z₁) + (1 - t) • (r • Z₂)) := by
      rw [andoResolventIntegrand_smul_eq_resolventComplement hAbar hBbar hr]
      rw [hXbar, hZbar, hYbar]
      rfl
    have hleft_scaled :
        r • (t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
            (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) =
          t • Matrix.parallelSum X₁ (r • Z₁) +
            (1 - t) • Matrix.parallelSum X₂ (r • Z₂) := by
      rw [smul_add]
      calc
        r • (t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
            r • ((1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) =
          t • (r • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
            (1 - t) • (r • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) := by
            ext i j
            simp [Matrix.smul_apply]
            ring
        _ = t • Matrix.parallelSum X₁ (r • Z₁) +
            (1 - t) • Matrix.parallelSum X₂ (r • Z₂) := by
            rw [hleft₁, hleft₂]
    rw [hleft_scaled, hright]
    exact hps
  let L : QIT.CMatrix (a × b) :=
    t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
      (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂
  let R : QIT.CMatrix (a × b) :=
    andoResolventIntegrand (a := a) (b := b) r
      (t • A₁ + (1 - t) • A₂)
      (t • B₁ + (1 - t) • B₂)
  have hdiff : (r • R - r • L).PosSemidef := by
    exact Matrix.le_iff.mp (by simpa [L, R] using hscale)
  have hdiff_scaled : ((r⁻¹ : ℝ) • (r • R - r • L)).PosSemidef :=
    Matrix.PosSemidef.smul hdiff (inv_nonneg.mpr hr.le)
  have hdiff_eq : (r⁻¹ : ℝ) • (r • R - r • L) = R - L := by
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply]
    field_simp [hr.ne']
  rw [hdiff_eq] at hdiff_scaled
  exact Matrix.le_iff.mpr (by simpa [L, R] using hdiff_scaled)

/-- Nonnegative scalar multiples preserve the pointwise concavity of Ando's
resolvent integrand. This is the exact shape used under the positive
Audenaert integral weight. -/
theorem andoResolventIntegrand_weighted_concave_posDef
    {A₁ A₂ : QIT.CMatrix a} {B₁ B₂ : QIT.CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {r t w : ℝ} (hr : 0 < r) (hw : 0 ≤ w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • (w • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
        (1 - t) • (w • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) ≤
      w • andoResolventIntegrand (a := a) (b := b) r
        (t • A₁ + (1 - t) • A₂)
        (t • B₁ + (1 - t) • B₂) := by
  let L : QIT.CMatrix (a × b) :=
    t • andoResolventIntegrand (a := a) (b := b) r A₁ B₁ +
      (1 - t) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂
  let R : QIT.CMatrix (a × b) :=
    andoResolventIntegrand (a := a) (b := b) r
      (t • A₁ + (1 - t) • A₂)
      (t • B₁ + (1 - t) • B₂)
  have h : L ≤ R :=
    andoResolventIntegrand_concave_posDef hA₁ hA₂ hB₁ hB₂ hr ht0 ht1
  have hdiff : (R - L).PosSemidef := Matrix.le_iff.mp h
  have hscaled : (w • (R - L)).PosSemidef :=
    Matrix.PosSemidef.smul hdiff hw
  have hdiff_eq :
      w • R -
          (t • (w • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
            (1 - t) • (w • andoResolventIntegrand (a := a) (b := b) r A₂ B₂)) =
        w • (R - L) := by
    ext i j
    simp [L, Matrix.sub_apply, Matrix.smul_apply]
    ring
  exact Matrix.le_iff.mpr (by simpa [hdiff_eq, R] using hscaled)

/-- Positive fractional-power weights preserve Ando's pointwise
resolvent-integrand concavity. -/
theorem andoResolventIntegrand_rpow_weighted_concave_posDef
    {A₁ A₂ : QIT.CMatrix a} {B₁ B₂ : QIT.CMatrix b}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef)
    (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {p r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • ((r ^ (p - 1)) • andoResolventIntegrand (a := a) (b := b) r A₁ B₁) +
        (1 - t) •
          ((r ^ (p - 1)) • andoResolventIntegrand (a := a) (b := b) r A₂ B₂) ≤
      (r ^ (p - 1)) • andoResolventIntegrand (a := a) (b := b) r
        (t • A₁ + (1 - t) • A₂)
        (t • B₁ + (1 - t) • B₂) :=
  andoResolventIntegrand_weighted_concave_posDef
    hA₁ hA₂ hB₁ hB₂ hr (Real.rpow_nonneg hr.le (p - 1)) ht0 ht1

end AndoResolvent

end

end Matrix

namespace QIT

universe u

end QIT
end

/- QIT.States.TraceNorm.Variational -/
section
open scoped ComplexOrder MatrixOrder

open Matrix

namespace Complex

/-- Local source-shaped notation for the complex modulus. Mathlib's canonical
API uses `‖z‖`; the source and backlog state the variational theorem with
`|z|`, so this thin alias keeps the public theorem close to the source. -/
noncomputable abbrev abs (z : ℂ) : ℝ :=
  ‖z‖

end Complex

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

theorem complex_normSq_le_sq_of_abs_le {z : ℂ} {r : ℝ}
    (h : Complex.abs z ≤ r) :
    Complex.normSq z ≤ r ^ 2 := by
  have hz : 0 ≤ ‖z‖ := norm_nonneg z
  have hnorm : ‖z‖ ≤ r := h
  have hr : 0 ≤ r := hz.trans hnorm
  rw [Complex.normSq_eq_norm_sq]
  exact (sq_le_sq₀ hz hr).2 hnorm

private theorem transpose_referenceIsometry_matrix_mem_unitary
    (V : ReferenceIsometry a a) :
    Matrix.transpose V.matrix ∈ Matrix.unitaryGroup a ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  have h := congrFun (congrFun V.isometry j) i
  simpa [Matrix.mul_apply, Matrix.conjTranspose, Matrix.transpose, Matrix.one_apply,
    Finset.mul_sum, mul_comm, eq_comm] using h

private theorem trace_diagonal_mul_eq_sum (d : a → ℂ) (U : CMatrix a) :
    (Matrix.diagonal d * U).trace = ∑ i, d i * U i i := by
  simp [Matrix.trace, Matrix.diagonal_mul]

/-- For a positive semidefinite matrix, every unitary trace pairing is bounded
by the real trace. -/
theorem posSemidef_trace_mul_unitary_abs_le_trace_re
    (P : CMatrix a) (hP : P.PosSemidef) (U : Matrix.unitaryGroup a ℂ) :
    Complex.abs ((P * (U : CMatrix a)).trace) ≤ P.trace.re := by
  classical
  let E : Matrix.unitaryGroup a ℂ := hP.1.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal (fun i => ((hP.1.eigenvalues i : ℝ) : ℂ))
  let U' : Matrix.unitaryGroup a ℂ := E⁻¹ * U * E
  have hPdiag : P = (E : CMatrix a) * D * (E⁻¹ : Matrix.unitaryGroup a ℂ) := by
    have hspec := hP.1.spectral_theorem
    rw [show (RCLike.ofReal ∘ hP.1.eigenvalues) =
      (fun i => ((hP.1.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
    simpa [E, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hspec
  have htrace :
      (P * (U : CMatrix a)).trace = (D * (U' : CMatrix a)).trace := by
    calc
      (P * (U : CMatrix a)).trace =
          (((E : CMatrix a) * D * (E⁻¹ : Matrix.unitaryGroup a ℂ)) * U).trace := by
            simp [hPdiag]
      _ = ((E : CMatrix a) * D * ((E⁻¹ : Matrix.unitaryGroup a ℂ) * U)).trace := by
            simp [Matrix.mul_assoc]
      _ = (((E⁻¹ : Matrix.unitaryGroup a ℂ) * U) * (E : CMatrix a) * D).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = (D * (U' : CMatrix a)).trace := by
            rw [Matrix.trace_mul_comm]
            simp [U', Matrix.mul_assoc]
  have hdiag :
      (D * (U' : CMatrix a)).trace =
        ∑ i, ((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i := by
    simpa [D] using trace_diagonal_mul_eq_sum
      (fun i => ((hP.1.eigenvalues i : ℝ) : ℂ)) (U' : CMatrix a)
  have hsum_abs :
      Complex.abs ((D * (U' : CMatrix a)).trace) ≤
        ∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖ := by
    rw [hdiag]
    simpa [Complex.abs] using
      (norm_sum_le (s := Finset.univ)
        (f := fun i => ((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i))
  have hterm :
      (fun i => ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖) ≤
        fun i => hP.1.eigenvalues i := by
    intro i
    have hlambda : 0 ≤ hP.1.eigenvalues i := hP.eigenvalues_nonneg i
    have hentry : ‖(U' : CMatrix a) i i‖ ≤ (1 : ℝ) :=
      entry_norm_bound_of_unitary (show (U' : CMatrix a) ∈ Matrix.unitaryGroup a ℂ from U'.2) i i
    calc
      ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖ =
          hP.1.eigenvalues i * ‖(U' : CMatrix a) i i‖ := by
            simp [abs_of_nonneg hlambda]
      _ ≤ hP.1.eigenvalues i * 1 :=
            mul_le_mul_of_nonneg_left hentry hlambda
      _ = hP.1.eigenvalues i := by simp
  have hsum_le : (∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖) ≤
      ∑ i, hP.1.eigenvalues i := by
    exact Finset.sum_le_sum fun i _ => hterm i
  have htrace_sum : P.trace.re = ∑ i, hP.1.eigenvalues i := by
    have h := hP.1.trace_eq_sum_eigenvalues
    exact (congrArg Complex.re h).trans (by simp)
  calc
    Complex.abs ((P * (U : CMatrix a)).trace) =
        Complex.abs ((D * (U' : CMatrix a)).trace) := by rw [htrace]
    _ ≤ ∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * (U' : CMatrix a) i i‖ := hsum_abs
    _ ≤ ∑ i, hP.1.eigenvalues i := hsum_le
    _ = P.trace.re := htrace_sum.symm

private theorem contraction_column_norm_sq_le_one
    (K : CMatrix a) (hK : Kᴴ * K ≤ 1) (j : a) :
    (Finset.univ.sum fun i : a => ‖K i j‖ ^ 2) ≤ (1 : ℝ) := by
  have hnon : 0 ≤ ((1 : CMatrix a) - Kᴴ * K) := sub_nonneg.mpr hK
  have hpos : ((1 : CMatrix a) - Kᴴ * K).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp hnon
  have hq := hpos.dotProduct_mulVec_nonneg (Pi.single j (1 : ℂ))
  have heq :
      star (Pi.single j (1 : ℂ)) ⬝ᵥ
          (((1 : CMatrix a) - Kᴴ * K) *ᵥ Pi.single j (1 : ℂ)) =
        1 - Finset.univ.sum (fun i : a => star (K i j) * K i j) := by
    classical
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.single_apply]
  rw [heq] at hq
  have hqre : 0 ≤ (1 - Finset.univ.sum (fun i : a => star (K i j) * K i j)).re :=
    hq.1
  have hterm : ∀ i : a, (star (K i j) * K i j).re = ‖K i j‖ ^ 2 := by
    intro i
    rw [← Complex.normSq_eq_norm_sq]
    have h := Complex.normSq_eq_conj_mul_self (z := K i j)
    exact (congrArg Complex.re h.symm).trans (by simp)
  have hsumre :
      (Finset.univ.sum (fun i : a => star (K i j) * K i j)).re =
        Finset.univ.sum (fun i : a => ‖K i j‖ ^ 2) := by
    calc
      (Finset.univ.sum (fun i : a => star (K i j) * K i j)).re =
          Finset.univ.sum (fun i : a => (star (K i j) * K i j).re) := by
            simp
      _ = Finset.univ.sum (fun i : a => ‖K i j‖ ^ 2) :=
            Finset.sum_congr rfl (fun i _ => hterm i)
  have hqre' :
      0 ≤ (1 : ℝ) - Finset.univ.sum (fun i : a => ‖K i j‖ ^ 2) := by
    have hqre'' : 0 ≤ (1 : ℝ) -
        (Finset.univ.sum (fun i : a => star (K i j) * K i j)).re := by
      simpa [Complex.sub_re] using hqre
    have hsum_expand :
        Finset.univ.sum (fun i : a => ‖K i j‖ ^ 2) =
          Finset.univ.sum (fun i : a =>
            (K i j).re * (K i j).re + (K i j).im * (K i j).im) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← hterm i]
      simp
    simpa [hsum_expand] using hqre''
  linarith

private theorem contraction_entry_norm_bound
    (K : CMatrix a) (hK : Kᴴ * K ≤ 1) (i j : a) :
    ‖K i j‖ ≤ (1 : ℝ) := by
  have hsum := contraction_column_norm_sq_le_one K hK j
  have hterm_nonneg : 0 ≤ ‖K i j‖ ^ 2 := sq_nonneg _
  have hterm_le_sum :
      ‖K i j‖ ^ 2 ≤ Finset.univ.sum (fun x : a => ‖K x j‖ ^ 2) := by
    classical
    exact Finset.single_le_sum
      (fun x _ => sq_nonneg (‖K x j‖))
      (Finset.mem_univ i)
  have hsq : ‖K i j‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
    simpa using le_trans hterm_le_sum hsum
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 hsq

/-- For a positive semidefinite matrix, every contraction trace pairing is
bounded by the real trace.  The contraction hypothesis is the finite matrix
order form `KᴴK ≤ I`. -/
theorem posSemidef_trace_mul_contraction_abs_le_trace_re
    (P : CMatrix a) (hP : P.PosSemidef) (K : CMatrix a) (hK : Kᴴ * K ≤ 1) :
    Complex.abs ((P * K).trace) ≤ P.trace.re := by
  classical
  let E : Matrix.unitaryGroup a ℂ := hP.1.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal (fun i => ((hP.1.eigenvalues i : ℝ) : ℂ))
  let K' : CMatrix a := ((E⁻¹ : Matrix.unitaryGroup a ℂ) : CMatrix a) * K * (E : CMatrix a)
  have hPdiag : P = (E : CMatrix a) * D * (E⁻¹ : Matrix.unitaryGroup a ℂ) := by
    have hspec := hP.1.spectral_theorem
    rw [show (RCLike.ofReal ∘ hP.1.eigenvalues) =
      (fun i => ((hP.1.eigenvalues i : ℝ) : ℂ)) from rfl] at hspec
    simpa [E, D, Matrix.IsHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      using hspec
  have hK' : K'ᴴ * K' ≤ 1 := by
    have hK'eq : K'ᴴ * K' = (E : CMatrix a)ᴴ * (Kᴴ * K) * (E : CMatrix a) := by
      calc
        K'ᴴ * K' =
            (((E : CMatrix a)ᴴ * K * (E : CMatrix a))ᴴ *
              ((E : CMatrix a)ᴴ * K * (E : CMatrix a))) := by
                simp [K', Matrix.star_eq_conjTranspose]
        _ = (E : CMatrix a)ᴴ * Kᴴ *
              ((E : CMatrix a) * ((E : CMatrix a)ᴴ * K * (E : CMatrix a))) := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (E : CMatrix a)ᴴ * Kᴴ *
              (((E : CMatrix a) * (E : CMatrix a)ᴴ) * K * (E : CMatrix a)) := by
                simp [Matrix.mul_assoc]
        _ = (E : CMatrix a)ᴴ * Kᴴ * (K * (E : CMatrix a)) := by
                rw [show (E : CMatrix a) * (E : CMatrix a)ᴴ = 1 by
                  exact Unitary.coe_mul_star_self E]
                simp [Matrix.mul_assoc]
        _ = (E : CMatrix a)ᴴ * (Kᴴ * K) * (E : CMatrix a) := by
                simp [Matrix.mul_assoc]
    rw [hK'eq]
    calc
      (E : CMatrix a)ᴴ * (Kᴴ * K) * (E : CMatrix a) ≤
          (E : CMatrix a)ᴴ * (1 : CMatrix a) * (E : CMatrix a) := by
            -- matrix-order conjugation by a fixed matrix preserves positivity
            have hnon : 0 ≤ (1 : CMatrix a) - Kᴴ * K := sub_nonneg.mpr hK
            have hconj : 0 ≤
                (E : CMatrix a)ᴴ * ((1 : CMatrix a) - Kᴴ * K) * (E : CMatrix a) :=
              Matrix.nonneg_iff_posSemidef.mpr
                ((Matrix.nonneg_iff_posSemidef.mp hnon).conjTranspose_mul_mul_same
                  (E : CMatrix a))
            have hdiff :
                (E : CMatrix a)ᴴ * ((1 : CMatrix a) - Kᴴ * K) * (E : CMatrix a) =
                  ((E : CMatrix a)ᴴ * (1 : CMatrix a) * (E : CMatrix a)) -
                    ((E : CMatrix a)ᴴ * (Kᴴ * K) * (E : CMatrix a)) := by
              noncomm_ring
            exact sub_nonneg.mp (by simpa [hdiff] using hconj)
      _ = 1 := by
            calc
              (E : CMatrix a)ᴴ * (1 : CMatrix a) * (E : CMatrix a) =
                  (E : CMatrix a)ᴴ * (E : CMatrix a) := by
                    simp
              _ = 1 := by
                    exact Unitary.coe_star_mul_self E
  have htrace :
      (P * K).trace = (D * K').trace := by
    calc
      (P * K).trace =
          (((E : CMatrix a) * D * (E⁻¹ : Matrix.unitaryGroup a ℂ)) * K).trace := by
            simp [hPdiag]
      _ = ((E : CMatrix a) * D *
            (((E⁻¹ : Matrix.unitaryGroup a ℂ) : CMatrix a) * K)).trace := by
            simp [Matrix.mul_assoc]
      _ = ((((E⁻¹ : Matrix.unitaryGroup a ℂ) : CMatrix a) * K) *
            (E : CMatrix a) * D).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = (D * K').trace := by
            simpa [K', Matrix.mul_assoc] using
              (Matrix.trace_mul_comm ((((E⁻¹ : Matrix.unitaryGroup a ℂ) : CMatrix a) * K) *
                (E : CMatrix a)) D)
  have hdiag :
      (D * K').trace =
        ∑ i, ((hP.1.eigenvalues i : ℝ) : ℂ) * K' i i := by
    simpa [D] using trace_diagonal_mul_eq_sum
      (fun i => ((hP.1.eigenvalues i : ℝ) : ℂ)) K'
  have hsum_abs :
      Complex.abs ((D * K').trace) ≤
        ∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * K' i i‖ := by
    rw [hdiag]
    simpa [Complex.abs] using
      (norm_sum_le (s := Finset.univ)
        (f := fun i => ((hP.1.eigenvalues i : ℝ) : ℂ) * K' i i))
  have hterm :
      (fun i => ‖((hP.1.eigenvalues i : ℝ) : ℂ) * K' i i‖) ≤
        fun i => hP.1.eigenvalues i := by
    intro i
    have hlambda : 0 ≤ hP.1.eigenvalues i := hP.eigenvalues_nonneg i
    have hentry : ‖K' i i‖ ≤ (1 : ℝ) :=
      contraction_entry_norm_bound K' hK' i i
    calc
      ‖((hP.1.eigenvalues i : ℝ) : ℂ) * K' i i‖ =
          hP.1.eigenvalues i * ‖K' i i‖ := by
            simp [abs_of_nonneg hlambda]
      _ ≤ hP.1.eigenvalues i * 1 :=
            mul_le_mul_of_nonneg_left hentry hlambda
      _ = hP.1.eigenvalues i := by simp
  have hsum_le :
      (∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * K' i i‖) ≤
        ∑ i, hP.1.eigenvalues i := by
    exact Finset.sum_le_sum fun i _ => hterm i
  have htrace_sum : P.trace.re = ∑ i, hP.1.eigenvalues i := by
    have h := hP.1.trace_eq_sum_eigenvalues
    exact (congrArg Complex.re h).trans (by simp)
  calc
    Complex.abs ((P * K).trace) =
        Complex.abs ((D * K').trace) := by rw [htrace]
    _ ≤ ∑ i, ‖((hP.1.eigenvalues i : ℝ) : ℂ) * K' i i‖ := hsum_abs
    _ ≤ ∑ i, hP.1.eigenvalues i := hsum_le
    _ = P.trace.re := htrace_sum.symm

/-- The unitary-attainment half of the finite-dimensional trace-norm
variational characterization: there is a unitary matrix attaining
`|Tr(MU)| = ‖M‖₁`. -/
theorem traceNorm_variational_exists_unitary_abs_trace (M : CMatrix a) :
    ∃ U : Matrix.unitaryGroup a ℂ,
      Complex.abs ((M * (U : Matrix a a ℂ)).trace) = traceNorm M := by
  classical
  let P : CMatrix a := psdSqrt (Mᴴ * M)
  have hP_hm : P.IsHermitian := psdSqrt_isHermitian (Mᴴ * M)
  have hP_sq : P * P = Mᴴ * M :=
    psdSqrt_mul_self_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self M)
  have hGram : P * Pᴴ = Mᴴ * (Mᴴ)ᴴ := by
    rw [hP_hm.eq, hP_sq, Matrix.conjTranspose_conjTranspose]
  obtain ⟨V, hV⟩ :=
    ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
      (A := P) (B := Mᴴ) hGram (Nat.le_refl _)
  let W : Matrix a a ℂ := Matrix.transpose V.matrix
  have hW_unit : W ∈ Matrix.unitaryGroup a ℂ := by
    simpa [W] using transpose_referenceIsometry_matrix_mem_unitary V
  refine ⟨⟨W, hW_unit⟩, ?_⟩
  have hM : M = Wᴴ * P := by
    have h := congrArg Matrix.conjTranspose hV
    simpa [W, hP_hm.eq, Matrix.conjTranspose_mul] using h
  have htrace : (M * W).trace = P.trace := by
    calc
      (M * W).trace = (Wᴴ * P * W).trace := by simp [hM, Matrix.mul_assoc]
      _ = (W * Wᴴ * P).trace := by
        rw [Matrix.trace_mul_cycle]
      _ = P.trace := by
        change ((W * star W) * P).trace = P.trace
        rw [(Matrix.mem_unitaryGroup_iff.mp hW_unit)]
        simp
  have hP_trace_nonneg : 0 ≤ P.trace :=
    Matrix.PosSemidef.trace_nonneg (psdSqrt_pos (Mᴴ * M))
  calc
    Complex.abs ((M * W).trace) = Complex.abs P.trace := by rw [htrace]
    _ = traceNorm M := by
      have hnorm : Complex.abs P.trace = P.trace.re := by
        have hcoe := Complex.eq_coe_norm_of_nonneg hP_trace_nonneg
        have hre : P.trace.re = ‖P.trace‖ := by
          exact (congrArg Complex.re hcoe).trans (by simp)
        exact hre.symm
      simpa [P, traceNorm] using hnorm

/-- The universal upper-bound half of the finite-dimensional trace-norm
variational characterization: every unitary matrix gives
`|Tr(MU)| ≤ ‖M‖₁`. -/
theorem traceNorm_variational_unitary_abs_trace_le
    (M : CMatrix a) (U : Matrix.unitaryGroup a ℂ) :
    Complex.abs ((M * (U : Matrix a a ℂ)).trace) ≤ traceNorm M := by
  classical
  let P : CMatrix a := psdSqrt (Mᴴ * M)
  have hP_hm : P.IsHermitian := psdSqrt_isHermitian (Mᴴ * M)
  have hP_sq : P * P = Mᴴ * M :=
    psdSqrt_mul_self_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self M)
  have hGram : P * Pᴴ = Mᴴ * (Mᴴ)ᴴ := by
    rw [hP_hm.eq, hP_sq, Matrix.conjTranspose_conjTranspose]
  obtain ⟨V, hV⟩ :=
    ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
      (A := P) (B := Mᴴ) hGram (Nat.le_refl _)
  let W : Matrix.unitaryGroup a ℂ :=
    ⟨Matrix.transpose V.matrix, transpose_referenceIsometry_matrix_mem_unitary V⟩
  have hM : M = (W : CMatrix a)ᴴ * P := by
    have h := congrArg Matrix.conjTranspose hV
    simpa [W, hP_hm.eq, Matrix.conjTranspose_mul] using h
  let Z : Matrix.unitaryGroup a ℂ := U * W⁻¹
  have htrace : (M * (U : CMatrix a)).trace = (P * (Z : CMatrix a)).trace := by
    calc
      (M * (U : CMatrix a)).trace = ((W : CMatrix a)ᴴ * P * U).trace := by
        simp [hM, Matrix.mul_assoc]
      _ = (P * ((U : CMatrix a) * star (W : CMatrix a))).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
        simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = (P * (Z : CMatrix a)).trace := by
        simp [Z]
  have hP_trace_abs_le :=
    posSemidef_trace_mul_unitary_abs_le_trace_re P (psdSqrt_pos (Mᴴ * M)) Z
  calc
    Complex.abs ((M * (U : CMatrix a)).trace) =
        Complex.abs ((P * (Z : CMatrix a)).trace) := by rw [htrace]
    _ ≤ P.trace.re := hP_trace_abs_le
    _ = traceNorm M := by rfl

/-- The trace-norm variational upper bound for contractions.

This extends `traceNorm_variational_unitary_abs_trace_le` from unitary test
matrices to arbitrary finite-dimensional contractions, stated as `KᴴK ≤ I` in
the matrix order. -/
theorem traceNorm_variational_contraction_abs_trace_le
    (M K : CMatrix a) (hK : Kᴴ * K ≤ 1) :
    Complex.abs ((M * K).trace) ≤ traceNorm M := by
  classical
  let P : CMatrix a := psdSqrt (Mᴴ * M)
  have hP_hm : P.IsHermitian := psdSqrt_isHermitian (Mᴴ * M)
  have hP_sq : P * P = Mᴴ * M :=
    psdSqrt_mul_self_of_posSemidef (Matrix.posSemidef_conjTranspose_mul_self M)
  have hGram : P * Pᴴ = Mᴴ * (Mᴴ)ᴴ := by
    rw [hP_hm.eq, hP_sq, Matrix.conjTranspose_conjTranspose]
  obtain ⟨V, hV⟩ :=
    ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
      (A := P) (B := Mᴴ) hGram (Nat.le_refl _)
  let W : Matrix.unitaryGroup a ℂ :=
    ⟨Matrix.transpose V.matrix, transpose_referenceIsometry_matrix_mem_unitary V⟩
  have hM : M = (W : CMatrix a)ᴴ * P := by
    have h := congrArg Matrix.conjTranspose hV
    simpa [W, hP_hm.eq, Matrix.conjTranspose_mul] using h
  let Z : CMatrix a := K * (W : CMatrix a)ᴴ
  have hZ : Zᴴ * Z ≤ 1 := by
    have hZeq : Zᴴ * Z = (W : CMatrix a) * (Kᴴ * K) * (W : CMatrix a)ᴴ := by
      simp [Z, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hZeq]
    calc
      (W : CMatrix a) * (Kᴴ * K) * (W : CMatrix a)ᴴ ≤
          (W : CMatrix a) * (1 : CMatrix a) * (W : CMatrix a)ᴴ := by
            have hnon : 0 ≤ (1 : CMatrix a) - Kᴴ * K := sub_nonneg.mpr hK
            have hconj : 0 ≤
                (W : CMatrix a) * ((1 : CMatrix a) - Kᴴ * K) * (W : CMatrix a)ᴴ :=
              by
                have h :=
                  (Matrix.nonneg_iff_posSemidef.mp hnon).conjTranspose_mul_mul_same
                    ((W : CMatrix a)ᴴ)
                simpa [Matrix.conjTranspose_conjTranspose] using
                  (Matrix.nonneg_iff_posSemidef.mpr h)
            have hdiff :
                (W : CMatrix a) * ((1 : CMatrix a) - Kᴴ * K) * (W : CMatrix a)ᴴ =
                  ((W : CMatrix a) * (1 : CMatrix a) * (W : CMatrix a)ᴴ) -
                    ((W : CMatrix a) * (Kᴴ * K) * (W : CMatrix a)ᴴ) := by
              noncomm_ring
            exact sub_nonneg.mp (by simpa [hdiff] using hconj)
      _ = 1 := by
            rw [Matrix.mul_one]
            change (W : CMatrix a) * star (W : CMatrix a) = 1
            exact (Matrix.mem_unitaryGroup_iff.mp W.2)
  have htrace : (M * K).trace = (P * Z).trace := by
    calc
      (M * K).trace = ((W : CMatrix a)ᴴ * P * K).trace := by
        simp [hM, Matrix.mul_assoc]
      _ = ((W : CMatrix a)ᴴ * (P * K)).trace := by
        exact congrArg Matrix.trace
          (Matrix.mul_assoc ((W : CMatrix a)ᴴ) P K)
      _ = ((P * K) * (W : CMatrix a)ᴴ).trace := by
        exact Matrix.trace_mul_comm ((W : CMatrix a)ᴴ) (P * K)
      _ = (P * (K * (W : CMatrix a)ᴴ)).trace := by
        simp [Matrix.mul_assoc]
      _ = (P * Z).trace := rfl
  calc
    Complex.abs ((M * K).trace) = Complex.abs ((P * Z).trace) := by rw [htrace]
    _ ≤ P.trace.re :=
          posSemidef_trace_mul_contraction_abs_le_trace_re P
            (psdSqrt_pos (Mᴴ * M)) Z hZ
    _ = traceNorm M := by rfl

namespace State

end State

namespace ReferenceIsometry

universe w

variable {b : Type v} [Fintype b] [DecidableEq b]

end ReferenceIsometry

/-- The trace-norm variational maximum can be attained by a `ReferenceUnitary`
in the transposed matrix convention used by the Uhlmann route. -/
theorem traceNorm_variational_exists_referenceUnitary_sq (M : CMatrix a) :
    ∃ U : ReferenceUnitary a,
      Complex.normSq ((M * Matrix.transpose U.matrix).trace) = (traceNorm M) ^ 2 := by
  classical
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace M
  let V : ReferenceUnitary a := ⟨Matrix.UnitaryGroup.transpose U⟩
  refine ⟨V, ?_⟩
  have hAbs :
      Complex.abs ((M * Matrix.transpose V.matrix).trace) = traceNorm M := by
    simpa [V] using hU
  simp [Complex.normSq_eq_norm_sq, hAbs]

/-- Every `ReferenceUnitary` gives a squared trace expression bounded by the
squared trace norm, in the transposed matrix convention used downstream. -/
theorem traceNorm_variational_referenceUnitary_sq_le
    (M : CMatrix a) (U : ReferenceUnitary a) :
    Complex.normSq ((M * Matrix.transpose U.matrix).trace) ≤ (traceNorm M) ^ 2 := by
  classical
  have hAbs :
      Complex.abs ((M * Matrix.transpose U.matrix).trace) ≤ traceNorm M := by
    simpa using traceNorm_variational_unitary_abs_trace_le M
      (Matrix.UnitaryGroup.transpose U.matrix)
  exact complex_normSq_le_sq_of_abs_le hAbs

end

end QIT
end

/- QIT.Channels.Diamond -/
section
open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w x

noncomputable section

namespace MatrixMap

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]

/-- A finite matrix map is trace nonincreasing on positive semidefinite inputs
when it never increases the real trace of a PSD matrix. -/
def IsTraceNonincreasing (Φ : MatrixMap a b) : Prop :=
  ∀ X : CMatrix a, X.PosSemidef → (Φ X).trace.re ≤ X.trace.re

/-- Minimal finite-dimensional trace-nonincreasing completely positive map
interface used by CKR extraction maps. -/
structure TraceNonincreasingCP (Φ : MatrixMap a b) : Prop where
  completelyPositive : IsCompletelyPositive Φ
  traceNonincreasing : IsTraceNonincreasing Φ

theorem TraceNonincreasingCP.mapsPositive {Φ : MatrixMap a b}
    (hΦ : TraceNonincreasingCP Φ) :
    ∀ X : CMatrix a, X.PosSemidef → (Φ X).PosSemidef :=
  isCompletelyPositive_mapsPositive Φ hΦ.completelyPositive

/-- Kraus-form matrix maps are completely positive. -/
theorem ofKraus_isCompletelyPositive {κ : Type*} [Fintype κ]
    (K : κ → Matrix b a ℂ) :
    IsCompletelyPositive (ofKraus K) := by
  rw [IsCompletelyPositive, choi_ofKraus]
  exact Matrix.posSemidef_sum Finset.univ fun k _ =>
    Matrix.posSemidef_vecMulVec_self_star _

variable (a b)

/-- Matrix-map form of tracing out the first tensor factor. -/
def partialTraceA : MatrixMap (Prod a b) b where
  toFun X := QIT.partialTraceA (a := a) (b := b) X
  map_add' X Y := by
    ext i j
    simp [QIT.partialTraceA, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [QIT.partialTraceA, Finset.mul_sum]

variable {a b}

private def partialTraceAKraus (k : a) : Matrix b (Prod a b) ℂ :=
  fun j x => if x = (k, j) then 1 else 0

private theorem ofKraus_partialTraceAKraus :
    ofKraus (partialTraceAKraus (a := a) (b := b)) = partialTraceA a b := by
  apply LinearMap.ext
  intro X
  ext i j
  simp only [ofKraus, partialTraceA, QIT.partialTraceA, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.sum_apply]
  simp [partialTraceAKraus, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_ite_eq']

/-- Tracing out the first tensor factor is trace-nonincreasing CP. -/
theorem partialTraceA_traceNonincreasingCP :
    TraceNonincreasingCP (partialTraceA a b) where
  completelyPositive := by
    rw [← ofKraus_partialTraceAKraus (a := a) (b := b)]
    exact ofKraus_isCompletelyPositive _
  traceNonincreasing := by
    intro X _hX
    change ((QIT.partialTraceA (a := a) (b := b) X).trace).re ≤ X.trace.re
    rw [QIT.partialTraceA_trace]

/-- Slice formula for a matrix-map tensored with an identity channel.  The
`(b,r),(b',r')` entry of `(Φ ⊗ id)(X)` is obtained by applying `Φ` to the
`r,r'` reference slice of `X`. -/
theorem kron_idChannel_apply_slice {r : Type w} [Fintype r] [DecidableEq r]
    (Φ : MatrixMap a b) (X : CMatrix (Prod a r)) (br br' : Prod b r) :
    MatrixMap.kron Φ (Channel.idChannel r).map X br br' =
      Φ (fun i i' => X (i, br.2) (i', br'.2)) br.1 br'.1 := by
  classical
  rw [map_eq_sum_single Φ (fun i i' => X (i, br.2) (i', br'.2))]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  simp only [MatrixMap.kron, Channel.idChannel, MatrixMap.ofKraus, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
    Matrix.single]
  show (∑ x : r, ∑ x_1 : r, ∑ x_2 : a, ∑ i' : a,
      X (x_2, x) (i', x_1) *
        Φ (Matrix.of fun i'_1 j' => if x_2 = i'_1 ∧ i' = j' then 1 else 0) br.1 br'.1 *
        (∑ _k : Unit, Matrix.of fun i' j' => if x = i' ∧ x_1 = j' then 1 else 0) br.2
          br'.2) =
    (∑ x : a, ∑ x_1 : a,
      X (x, br.2) (x_1, br'.2) •
        Φ (Matrix.of fun i' j' => if x = i' ∧ x_1 = j' then 1 else 0) br.1 br'.1)
  rw [Finset.sum_eq_single br.2]
  · rw [Finset.sum_eq_single br'.2]
    · simp
    · intro y _ hy
      simp [hy]
    · intro hnot
      simp at hnot
  · intro y _ hy
    have hy' : y ≠ br.2 := hy
    simp [hy']
  · intro hnot
    simp at hnot

/-- Slice formula for an identity channel tensored with a matrix-map.  The
`(a,d),(a',d')` entry of `(id ⊗ Φ)(X)` is obtained by applying `Φ` to the
`a,a'` input slice of `X`. -/
theorem kron_idChannel_left_apply_slice {c : Type w} {d : Type x}
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (Φ : MatrixMap c d) (X : CMatrix (Prod a c)) (ad ad' : Prod a d) :
    MatrixMap.kron (Channel.idChannel a).map Φ X ad ad' =
      Φ (fun j j' => X (ad.1, j) (ad'.1, j')) ad.2 ad'.2 := by
  classical
  rw [map_eq_sum_single (MatrixMap.kron (Channel.idChannel a).map Φ) X]
  rw [map_eq_sum_single Φ (fun j j' => X (ad.1, j) (ad'.1, j'))]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  calc
    (∑ ac : Prod a c, ∑ ac' : Prod a c,
      (X ac ac' •
        (MatrixMap.kron (Channel.idChannel a).map Φ
          (Matrix.single ac ac' (1 : Complex)))) ad ad') =
      ∑ ac : Prod a c, ∑ ac' : Prod a c,
        X ac ac' *
          ((if ac.1 = ad.1 ∧ ac'.1 = ad'.1 then (1 : Complex) else 0) *
            (Φ (Matrix.single ac.2 ac'.2 (1 : Complex)) ad.2 ad'.2)) := by
        refine Finset.sum_congr rfl fun ac _ => ?_
        refine Finset.sum_congr rfl fun ac' _ => ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
        rw [single_prod_eq_kronecker_single]
        rw [MatrixMap.kron_apply_kronecker]
        simp [Channel.idChannel, MatrixMap.ofKraus, Matrix.kronecker,
          Matrix.kroneckerMap_apply, Matrix.single]
    _ = ∑ j : c, ∑ j' : c,
        X (ad.1, j) (ad'.1, j') *
          (Φ (Matrix.single j j' (1 : Complex)) ad.2 ad'.2) := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ad.1]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single ad'.1]
          · simp
          · intro i' _ hi'
            apply Finset.sum_eq_zero
            intro j' _
            have hne : i' ≠ ad'.1 := hi'
            simp [hne]
          · intro hnot
            simp at hnot
        · intro i _ hi
          apply Finset.sum_eq_zero
          intro j _
          rw [Fintype.sum_prod_type]
          apply Finset.sum_eq_zero
          intro i' _
          apply Finset.sum_eq_zero
          intro j' _
          have hne : i ≠ ad.1 := hi
          simp [hne]
        · intro hnot
          simp at hnot
    _ = ∑ j : c, ∑ j' : c,
        (X (ad.1, j) (ad'.1, j') •
          Φ (Matrix.single j j' (1 : Complex))) ad.2 ad'.2 := by
        simp [Matrix.smul_apply]

/-- Composition of two Kronecker-structured matrix maps acts by composing each
factor. -/
theorem kron_comp_apply_general
    {α β γ δ η θ : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    [Fintype η] [DecidableEq η] [Fintype θ] [DecidableEq θ]
    (Φ₁ : MatrixMap α β) (Ψ₁ : MatrixMap γ δ)
    (Φ₂ : MatrixMap η α) (Ψ₂ : MatrixMap θ γ) (X : CMatrix (Prod η θ)) :
    kron Φ₁ Ψ₁ ((kron Φ₂ Ψ₂) X) =
      kron (Φ₁.comp Φ₂) (Ψ₁.comp Ψ₂) X := by
  ext bd bd'
  rw [map_eq_sum_single (kron Φ₂ Ψ₂) X]
  simp_rw [map_sum]
  simp_rw [map_smul]
  simp only [Matrix.sum_apply]
  rw [map_eq_sum_single (kron (Φ₁.comp Φ₂) (Ψ₁.comp Ψ₂)) X]
  simp only [Matrix.sum_apply]
  change
    (∑ ef : Prod η θ, ∑ ef' : Prod η θ,
      (X ef ef' • (kron Φ₁ Ψ₁ ((kron Φ₂ Ψ₂) (Matrix.single ef ef' 1)))) bd bd') =
    (∑ ef : Prod η θ, ∑ ef' : Prod η θ,
      (X ef ef' • (kron (Φ₁.comp Φ₂) (Ψ₁.comp Ψ₂) (Matrix.single ef ef' 1))) bd bd')
  refine Finset.sum_congr rfl fun ef _ => ?_
  refine Finset.sum_congr rfl fun ef' _ => ?_
  simp only [Matrix.smul_apply]
  congr 1
  cases ef with
  | mk e0 f0 =>
  cases ef' with
  | mk e1 f1 =>
  rw [single_prod_eq_kronecker_single]
  rw [kron_apply_kronecker]
  rw [kron_apply_kronecker]
  rw [kron_apply_kronecker]
  rfl

section BlockCompression

variable {ι : Type x} {β : Type w} [Fintype ι] [DecidableEq ι]
variable [Fintype β] [DecidableEq β]

end BlockCompression

section SumInrCompression

variable {α : Type u} [Fintype α] [DecidableEq α]

end SumInrCompression

section SumInrBlockCompression

variable {extra : Type u} {α : Type v}
variable [Fintype extra] [DecidableEq extra] [Fintype α] [DecidableEq α]

end SumInrBlockCompression

section SumInrTraceDiscard

variable {r : Type u} {α : Type v} {β : Type w}
variable [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]

end SumInrTraceDiscard

section ReferenceIsometryChannel

variable {r₁ : Type w} {r₂ : Type x}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

end ReferenceIsometryChannel

variable {κ : Type x} [Fintype κ]

end MatrixMap

namespace ReferenceIsometry

variable {α : Type u} {β : Type v}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

end ReferenceIsometry

namespace Channel

variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]

/-- Channel form of tracing out the first tensor factor. -/
def traceOutLeft (a : Type u) (b : Type v)
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    Channel (Prod a b) b where
  map := MatrixMap.partialTraceA a b
  completelyPositive :=
    (MatrixMap.partialTraceA_traceNonincreasingCP (a := a) (b := b)).completelyPositive
  tracePreserving := by
    intro X
    exact QIT.partialTraceA_trace (a := a) (b := b) X
  mapsPositive :=
    (MatrixMap.partialTraceA_traceNonincreasingCP (a := a) (b := b)).mapsPositive

@[simp]
theorem traceOutLeft_applyState (ρ : State (Prod a b)) :
    (traceOutLeft a b).applyState ρ = ρ.marginalB := by
  apply State.ext
  rfl

end Channel

end

namespace State

/-- A channel applied to the left subsystem (tensored with the identity on the
right) preserves the right marginal. Single shared home for this marginal
identity (previously duplicated in `HypothesisTesting.DPI` and
`Information.Renyi.RenyiDPI.ConditionalMeasurementSource`). -/
theorem marginalB_applyState_prod_id {a : Type u} {b : Type v} {c : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (ρ : State (Prod a b)) (D : Channel a c) :
    ((D.prod (Channel.idChannel b)).applyState ρ).marginalB = ρ.marginalB := by
  apply State.ext
  change partialTraceA (a := c) (b := b)
      (MatrixMap.kron D.map (Channel.idChannel b).map ρ.matrix) =
    partialTraceA (a := a) (b := b) ρ.matrix
  ext j j'
  simp only [partialTraceA]
  let S : CMatrix a := fun i i' => ρ.matrix (i, j) (i', j')
  have htrace :
      (D.map S).trace = S.trace :=
    D.tracePreserving S
  calc
    ∑ i : c, MatrixMap.kron D.map (Channel.idChannel b).map ρ.matrix (i, j) (i, j') =
        ∑ i : c, D.map S i i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simpa [S] using
            (MatrixMap.kron_idChannel_apply_slice (a := a) (b := c) (r := b)
              (Φ := D.map) (X := ρ.matrix) (br := (i, j)) (br' := (i, j')))
    _ = ∑ i : a, ρ.matrix (i, j) (i, j') := by
          exact htrace

/-- A channel applied to the right subsystem (tensored with the identity on the
left) preserves the left marginal. -/
theorem marginalA_applyState_id_prod {a : Type u} {b : Type v} {c : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (ρ : State (Prod a b)) (D : Channel b c) :
    (((Channel.idChannel a).prod D).applyState ρ).marginalA = ρ.marginalA := by
  apply State.ext
  change partialTraceB (a := a) (b := c)
      (MatrixMap.kron (Channel.idChannel a).map D.map ρ.matrix) =
    partialTraceB (a := a) (b := b) ρ.matrix
  ext i i'
  simp only [partialTraceB]
  let S : CMatrix b := fun j j' => ρ.matrix (i, j) (i', j')
  have htrace :
      (D.map S).trace = S.trace :=
    D.tracePreserving S
  calc
    ∑ j : c, MatrixMap.kron (Channel.idChannel a).map D.map ρ.matrix (i, j) (i', j) =
        ∑ j : c, D.map S j j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simpa [S] using
            (MatrixMap.kron_idChannel_left_apply_slice (a := a)
              (Φ := D.map) (X := ρ.matrix) (ad := (i, j)) (ad' := (i', j)))
    _ = ∑ j : b, ρ.matrix (i, j) (i', j) := by
          exact htrace

/-- The left marginal of a state transformed by a channel on the left factor
equals the channel applied to the left marginal. -/
theorem marginalA_applyState_prod_id {a : Type u} {b : Type v} {c : Type w}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c]
    (ρ : State (Prod a b)) (D : Channel a c) :
    ((D.prod (Channel.idChannel b)).applyState ρ).marginalA =
      D.applyState ρ.marginalA := by
  apply State.ext
  change partialTraceB (a := c) (b := b)
      (MatrixMap.kron D.map (Channel.idChannel b).map ρ.matrix) =
    D.map (partialTraceB (a := a) (b := b) ρ.matrix)
  ext i i'
  simp only [partialTraceB]
  let S : b → CMatrix a := fun j => fun x x' => ρ.matrix (x, j) (x', j)
  have hsum :
      (fun x x' => ∑ j : b, ρ.matrix (x, j) (x', j)) =
        ∑ j : b, S j := by
    ext x x'


    simp only [Matrix.sum_apply]
    rfl
  change (∑ j : b,
      MatrixMap.kron D.map (Channel.idChannel b).map ρ.matrix (i, j) (i', j)) =
    D.map (fun x x' => ∑ j : b, ρ.matrix (x, j) (x', j)) i i'
  rw [hsum, map_sum]
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [S] using
    (MatrixMap.kron_idChannel_apply_slice (a := a) (b := c) (r := b)
      (Φ := D.map) (X := ρ.matrix) (br := (i, j)) (br' := (i', j)))

end State

end QIT
end

/- QIT.Information.BinaryHypothesisTest.Classical -/
section
namespace QIT

universe u v

noncomputable section

open scoped ComplexOrder MatrixOrder NNReal ENNReal Topology
open Filter Matrix Polynomial

namespace BinaryHypothesisTest

/-- A finite classical probability distribution. -/
structure ClassicalDistribution (α : Type u) [Fintype α] where
  prob : α → ℝ≥0
  sum_eq_one : ∑ x, prob x = 1

namespace ClassicalDistribution

variable {α : Type u} [Fintype α]

/-- Support containment for finite classical distributions. -/
def SupportedBy (r : ClassicalDistribution α) (p : α → ℝ≥0) : Prop :=
  ∀ x, r.prob x ≠ 0 → p x ≠ 0

end ClassicalDistribution

/-- A finite classical binary discrimination model with two probability vectors
on the same finite alphabet. -/
structure ClassicalBinaryModel (α : Type u) [Fintype α] where
  p : α → ℝ≥0
  q : α → ℝ≥0
  p_sum : ∑ x, p x = 1
  q_sum : ∑ x, q x = 1

namespace ClassicalBinaryModel

variable {α : Type u} [Fintype α]

/-- The `p` side as a finite classical distribution. -/
def pDistribution (M : ClassicalBinaryModel α) : ClassicalDistribution α :=
  { prob := M.p
    sum_eq_one := M.p_sum }

variable [DecidableEq α]

end ClassicalBinaryModel

end BinaryHypothesisTest

end

end QIT
end


