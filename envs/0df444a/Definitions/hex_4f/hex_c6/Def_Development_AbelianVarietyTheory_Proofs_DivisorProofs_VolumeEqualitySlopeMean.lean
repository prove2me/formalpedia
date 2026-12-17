-- Prove2me | Definitions.hex_4f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeEqualitySlopeMean
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:15:56.739729+00:00
-- url     : https://prove2.me/theorems/4fc6158c-3cce-5c2f-92a3-05c959af51a0
-- title:
--   Volume Equality Slope Mean
-- statement:
--   Definitions and structural lemmas for Volume Equality Slope Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeEqualitySlopeMean.lean

import Mathlib
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_a3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfInputs
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
import Definitions.hex_10.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitFamilyChangeFormula
import Definitions.hex_23.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerBoundFromExactAsymptotic
import Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
import Definitions.hex_79.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorAlgebraicStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory.CovHt (DeRhamMinusHodgeTateGoodPrimesAt DeRhamHodgeTateDifferenceKilledAt)
noncomputable section
namespace GlobalTheory.MeanOne
def TailAt {D : D7} (Y : ShimX D.what₂.Tau) (C5 : ℝ) : Prop := ∀ u g, WeightHyp Y u g →
  ∀ Qs : D.what₂.Tau → ℕ → MvPolynomial (Rt D.what₂.Tau Y.N) ℝ,
    (∀ τ k, 1 ≤ k → k ≤ Y.N → (Qs τ k).IsHomogeneous (dimY Y + 1 - k)) →
    linRoot u ^ (dimY Y + 1) =
      ∑ τ, ∑ k ∈ Finset.Icc 1 Y.N, pk D _ τ k * Qs τ k →
    ∀ B : ℕ, (∑ p ∈ (Finset.range (B + 1)).filter (fun p : ℕ => p.Prime ∧
        bigB0 Y u g < (p : ℝ) ∧ ¬ p ∣ 2 * dE D ∧ p ∉ Y.lev),
      Real.log p * ∑ τ, ∑ k ∈ Finset.Icc 2 Y.N, ∑' n : ℕ,
        |(Nat.factorial k : ℝ) * ((p : ℝ) ^ k)⁻¹ ^ (n + 1) *
          Y.chern (chLie Y.j (k - 1) (frobEmb D p (n + 1) (Sum.inl τ)) *
            Qs τ k) / (((dimY Y : ℝ) + 1) * geoDeg Y u)|) ≤
    C5 * jS Y * ∑ τ, ((⨆ i, u τ i) - ⨅ i, u τ i)
def TailWeakAt {D : D7} (Y : ShimX D.what₂.Tau) (C5 : ℝ) : Prop := ∀ u g, WeightHyp Y u g →
  ∀ Qs : D.what₂.Tau → ℕ → MvPolynomial (Rt D.what₂.Tau Y.N) ℝ,
    (∀ τ k, 1 ≤ k → k ≤ Y.N → (Qs τ k).IsHomogeneous (dimY Y + 1 - k)) →
    linRoot u ^ (dimY Y + 1) =
      ∑ τ, ∑ k ∈ Finset.Icc 1 Y.N, pk D _ τ k * Qs τ k →
    ∀ B : ℕ, (∑ p ∈ (Finset.range (B + 1)).filter (fun p : ℕ => p.Prime ∧
        bigB0 Y u g < (p : ℝ) ∧ ¬ p ∣ 2 * dE D ∧ p ∉ Y.lev),
      |Real.log p * (∑ τ, ∑ k ∈ Finset.Icc 2 Y.N, (Nat.factorial k : ℝ) *
        ∑' n : ℕ, ((p : ℝ) ^ k)⁻¹ ^ (n + 1) *
          Y.chern (chLie Y.j (k - 1) (frobEmb D p (n + 1) (Sum.inl τ)) *
            Qs τ k)) / (((dimY Y : ℝ) + 1) * geoDeg Y u)|) ≤
    C5 * jS Y * ∑ τ, ((⨆ i, u τ i) - ⨅ i, u τ i)
end GlobalTheory.MeanOne
end


