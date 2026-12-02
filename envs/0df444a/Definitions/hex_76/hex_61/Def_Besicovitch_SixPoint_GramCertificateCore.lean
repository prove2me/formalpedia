-- Prove2me | Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
-- name    : Besicovitch_SixPoint_GramCertificateCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:53:59.25719+00:00
-- url     : https://prove2.me/theorems/7661e4dc-4f62-551b-b3e3-4279a724757d
-- title:
--   Gram Certificate Core
-- statement:
--   Definitions and structural lemmas for Gram Certificate Core, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/GramCertificateCore.lean

module
public import Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace Besicovitch
abbrev Five := Fin 5
abbrev Three := Fin 3
def gramLambda : ℝ := 1 / 12
def gramMu : ℝ := 13 / 14
def gramFirstPenalty : ℝ := weightedFirstPenalty barC gramLambda gramMu / 2
def gramSecondPenalty : ℝ := weightedSecondPenalty barC gramLambda gramMu / 2
structure GramCertificate where
  /-- Lower bound for the second red radius. -/
  pLower : ℚ
  /-- Upper bound for the second red radius. -/
  pUpper : ℚ
  /-- Lower bound for the second blue radius. -/
  wLower : ℚ
  /-- Upper bound for the second blue radius. -/
  wUpper : ℚ
  /-- Tangent parameter for `e - p₁ - w₁`. -/
  alpha₀ : ℚ
  /-- Tangent parameter for `e - p₂ - w₂`. -/
  alpha₁ : ℚ
  /-- Tangent parameter for `e - p₁`. -/
  alpha₂ : ℚ
  /-- Tangent parameter for `e - w₁`. -/
  alpha₃ : ℚ
  /-- Tangent parameter for `e - p₁ - w₂`. -/
  alpha₄ : ℚ
  /-- Tangent parameter for `e - w₁ - p₂`. -/
  alpha₅ : ℚ
  /-- Multiplier for the red separation constraint. -/
  etaP : ℚ
  /-- Multiplier for the blue separation constraint. -/
  etaW : ℚ
  /-- The rank-three rational Gram factor. -/
  factor : Fin 3 → Fin 5 → ℚ
def tenThousandthFactor (entries : Fin 3 → Fin 5 → ℤ) : Fin 3 → Fin 5 → ℚ :=
  fun i j ↦ entries i j / 10000
def factorRow (certificate : GramCertificate) (k : Three) : Five → ℝ :=
  fun i ↦ certificate.factor k i
def factorGram (certificate : GramCertificate) : Matrix Five Five ℝ :=
  ∑ k, Matrix.vecMulVec (factorRow certificate k) (factorRow certificate k)
def targetOffDiagonal (certificate : GramCertificate) : Matrix Five Five ℝ :=
  !![0, certificate.alpha₀ + certificate.alpha₂ + certificate.alpha₄,
        certificate.alpha₁ + certificate.alpha₅,
        certificate.alpha₀ + certificate.alpha₃ + certificate.alpha₅,
        certificate.alpha₁ + certificate.alpha₄;
      certificate.alpha₀ + certificate.alpha₂ + certificate.alpha₄, 0, certificate.etaP,
        -certificate.alpha₀, -certificate.alpha₄;
      certificate.alpha₁ + certificate.alpha₅, certificate.etaP, 0,
        -certificate.alpha₅, -certificate.alpha₁;
      certificate.alpha₀ + certificate.alpha₃ + certificate.alpha₅,
        -certificate.alpha₀, -certificate.alpha₅, 0, certificate.etaW;
      certificate.alpha₁ + certificate.alpha₄, -certificate.alpha₄, -certificate.alpha₁,
        certificate.etaW, 0]
def pairSign (r : ℝ) : ℝ := if 0 ≤ r then 1 else -1
def pairVector (r : ℝ) (i j : Five) : Five → ℝ :=
  fun k ↦ if k = i then 1 else if k = j then pairSign r else 0
def pairCorrection (r : ℝ) (i j : Five) : Matrix Five Five ℝ :=
  |r| • Matrix.vecMulVec (pairVector r i j) (pairVector r i j)
def residual (certificate : GramCertificate) (i j : Five) : ℝ :=
  targetOffDiagonal certificate i j - factorGram certificate i j
def certificateMatrix (certificate : GramCertificate) : Matrix Five Five ℝ :=
  factorGram certificate +
    pairCorrection (residual certificate 0 1) 0 1 +
    pairCorrection (residual certificate 0 2) 0 2 +
    pairCorrection (residual certificate 0 3) 0 3 +
    pairCorrection (residual certificate 0 4) 0 4 +
    pairCorrection (residual certificate 1 2) 1 2 +
    pairCorrection (residual certificate 1 3) 1 3 +
    pairCorrection (residual certificate 1 4) 1 4 +
    pairCorrection (residual certificate 2 3) 2 3 +
    pairCorrection (residual certificate 2 4) 2 4 +
    pairCorrection (residual certificate 3 4) 3 4
def diagonal₀ (certificate : GramCertificate) : ℝ :=
  factorGram certificate 0 0 + |residual certificate 0 1| +
    |residual certificate 0 2| + |residual certificate 0 3| + |residual certificate 0 4|
def diagonal₁ (certificate : GramCertificate) : ℝ :=
  factorGram certificate 1 1 + |residual certificate 0 1| +
    |residual certificate 1 2| + |residual certificate 1 3| + |residual certificate 1 4|
def diagonal₂ (certificate : GramCertificate) : ℝ :=
  factorGram certificate 2 2 + |residual certificate 0 2| +
    |residual certificate 1 2| + |residual certificate 2 3| + |residual certificate 2 4|
def diagonal₃ (certificate : GramCertificate) : ℝ :=
  factorGram certificate 3 3 + |residual certificate 0 3| +
    |residual certificate 1 3| + |residual certificate 2 3| + |residual certificate 3 4|
def diagonal₄ (certificate : GramCertificate) : ℝ :=
  factorGram certificate 4 4 + |residual certificate 0 4| +
    |residual certificate 1 4| + |residual certificate 2 4| + |residual certificate 3 4|
def redFirstLower (certificate : GramCertificate) : ℝ := barC - certificate.pUpper
def blueFirstLower (certificate : GramCertificate) : ℝ := barC - certificate.wUpper
def positivePart (x : ℝ) : ℝ := max x 0
def negativePart (x : ℝ) : ℝ := max (-x) 0
def balance₀ (certificate : GramCertificate) : ℝ :=
  diagonal₀ certificate + certificate.alpha₀ + certificate.alpha₁ + certificate.alpha₂ +
    certificate.alpha₃ + certificate.alpha₄ + certificate.alpha₅
def balance₁ (certificate : GramCertificate) : ℝ :=
  diagonal₁ certificate + certificate.alpha₀ + certificate.alpha₂ + certificate.alpha₄ -
    gramFirstPenalty / (redFirstLower certificate + 1) + certificate.etaP
def balance₂ (certificate : GramCertificate) : ℝ :=
  diagonal₂ certificate + certificate.alpha₁ + certificate.alpha₅ -
    gramSecondPenalty / (certificate.pLower + certificate.pUpper) + certificate.etaP
def balance₃ (certificate : GramCertificate) : ℝ :=
  diagonal₃ certificate + certificate.alpha₀ + certificate.alpha₃ + certificate.alpha₅ -
    gramFirstPenalty / (blueFirstLower certificate + 1) + certificate.etaW
def balance₄ (certificate : GramCertificate) : ℝ :=
  diagonal₄ certificate + certificate.alpha₁ + certificate.alpha₄ -
    gramSecondPenalty / (certificate.wLower + certificate.wUpper) + certificate.etaW
def dualRadialBound (certificate : GramCertificate) : ℝ :=
  balance₀ certificate +
    positivePart (balance₁ certificate) -
    negativePart (balance₁ certificate) * redFirstLower certificate ^ 2 +
    positivePart (balance₂ certificate) * certificate.pUpper ^ 2 -
    negativePart (balance₂ certificate) * certificate.pLower ^ 2 +
    positivePart (balance₃ certificate) -
    negativePart (balance₃ certificate) * blueFirstLower certificate ^ 2 +
    positivePart (balance₄ certificate) * certificate.wUpper ^ 2 -
    negativePart (balance₄ certificate) * certificate.wLower ^ 2 -
    (certificate.etaP + certificate.etaW) * barC ^ 2
def GramCertificate.upperBound (certificate : GramCertificate) : ℝ :=
  -weightedConstantTerm barC gramLambda gramMu +
    (1 + gramLambda) ^ 2 / (4 * certificate.alpha₀) +
    1 / (4 * certificate.alpha₁) +
    (gramMu / 2) ^ 2 / (4 * certificate.alpha₂) +
    (gramMu / 2) ^ 2 / (4 * certificate.alpha₃) +
    (gramMu / 2) ^ 2 / (4 * certificate.alpha₄) +
    (gramMu / 2) ^ 2 / (4 * certificate.alpha₅) -
    gramFirstPenalty * redFirstLower certificate / (redFirstLower certificate + 1) -
    gramSecondPenalty * certificate.pLower * certificate.pUpper /
      (certificate.pLower + certificate.pUpper) -
    gramFirstPenalty * blueFirstLower certificate / (blueFirstLower certificate + 1) -
    gramSecondPenalty * certificate.wLower * certificate.wUpper /
      (certificate.wLower + certificate.wUpper) +
    dualRadialBound certificate
def GramCertificate.Valid (certificate : GramCertificate) : Prop :=
  barC - 1 ≤ (certificate.pLower : ℝ) ∧
    (certificate.pLower : ℝ) ≤ certificate.pUpper ∧ (certificate.pUpper : ℝ) ≤ 1 ∧
    barC - 1 ≤ (certificate.wLower : ℝ) ∧
    (certificate.wLower : ℝ) ≤ certificate.wUpper ∧ (certificate.wUpper : ℝ) ≤ 1 ∧
    0 < (certificate.alpha₀ : ℝ) ∧ 0 < (certificate.alpha₁ : ℝ) ∧
    0 < (certificate.alpha₂ : ℝ) ∧ 0 < (certificate.alpha₃ : ℝ) ∧
    0 < (certificate.alpha₄ : ℝ) ∧ 0 < (certificate.alpha₅ : ℝ) ∧
    0 ≤ (certificate.etaP : ℝ) ∧ 0 ≤ (certificate.etaW : ℝ) ∧
    certificate.upperBound ≤ -(1 / 2000)
end Besicovitch


