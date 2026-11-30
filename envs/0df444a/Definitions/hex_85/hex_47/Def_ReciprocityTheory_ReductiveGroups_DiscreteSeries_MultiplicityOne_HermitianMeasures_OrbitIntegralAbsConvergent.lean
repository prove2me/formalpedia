-- Prove2me | Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:12:28.75211+00:00
-- url     : https://prove2.me/theorems/8547ecf3-7151-4c92-b056-ffe2b7c99857
-- title:
--   Orbit Integral Abs Convergent
-- statement:
--   Definitions and structural lemmas for Orbit Integral Abs Convergent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/OrbitIntegralAbsConvergent.lean

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
def dimN (k r : ℕ) : ℕ := r * (2 * r + 2 * k + 1)
def bS (k r : ℕ) : ℝ := ((2 * r + k : ℕ) : ℝ) * (dimN k r : ℝ)
def q0 (k r : ℕ) : ℕ := min (k + r) (r + 1)
def bG (k r : ℕ) : ℝ := 2 * ReciprocityTheory.ChartRestriction.DS.Mult1.nR k r * (q0 k r : ℝ)
def muSL {k r : ℕ} (μW μN : Measure (Mt k r)) : Measure (Mt k r) :=
  (μW.prod μN).map fun p => ((Matrix.of p.1 * Matrix.of p.2 : Lap.Mat k r) : Mt k r)
def SIntFin : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μW μN : Measure (Mt k r)),
    inWb k r z → 0 < Tz k r z →
    Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW → Formalism.MainNotions.S.IsHaarOn (Nset k r) μN →
    ∀ b : ℝ, bS k r < b →
      (∫⁻ p : Mt k r × Mt k r, ENNReal.ofReal (gN (Matrix.of p.1 * Matrix.of p.2) ^ (-b)) ∂(μW.prod μN)) < ∞ ∧
      (∫⁻ p : Mt k r × Mt k r, ENNReal.ofReal (gN (Matrix.of p.2 * Matrix.of p.1) ^ (-b)) ∂(μW.prod μN)) < ∞
def HaarOnBridge : Prop :=
  ∀ (k r : ℕ) (U : Set (Mat k r)) (μ : Measure (Mt k r)),
    Formalism.FourierDecayAlt.B.IsHaarOn U μ → Formalism.MainNotions.S.IsHaarOn U μ
variable {k r : ℕ}
def BesselOrbitHypotheses {Vp : Type*} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (u : Fin k → ℝ) (π : Lap.Mat k r → (Vp →L[ℂ] Vp))
    (μW μN μG : Measure (Mt k r)) (f : Lap.Mat k r → ℂ) (a : ℝ) : Prop :=
  Lap.IsBData z c u π μW μN ∧ Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG ∧
    ContinuousOn f (UH (Hpk k r)) ∧ (∃ C : ℝ, ∀ g ∈ UH (Hpk k r), ‖f g‖ ≤ C * gN g ^ (-a)) ∧
    4 * max (bG k r) (bS k r) < a
def OrbitIntegralAbsConvergent : Prop :=
  ∀ (k r : ℕ) (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (u : Fin k → ℝ) (π : Lap.Mat k r → (Vp →L[ℂ] Vp))
    (μW μN μG : Measure (Mt k r)) (f : Lap.Mat k r → ℂ) (a : ℝ),
    BesselOrbitHypotheses z c u π μW μN μG f a → ∀ (ξ : Vp), ∀ x ∈ UH (Hpk k r),
      Integrable (fun p : Mt k r × Mt k r => f (Matrix.of p.1 * Matrix.of p.2 * x) •
        Lap.chiInv (Formalism.MainNotions.S.psiGen k r z c) π (Matrix.of p.1) (Matrix.of p.2) ξ) (μW.prod μN)
def OrbitIntegralContinuous : Prop :=
  ∀ (k r : ℕ) (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (u : Fin k → ℝ) (π : Lap.Mat k r → (Vp →L[ℂ] Vp))
    (μW μN μG : Measure (Mt k r)) (f : Lap.Mat k r → ℂ) (a : ℝ),
    BesselOrbitHypotheses z c u π μW μN μG f a → ∀ ξ : Vp,
      ContinuousOn (Lap.sInt μW μN (Formalism.MainNotions.S.psiGen k r z c) π f ξ) (UH (Hpk k r))
def OrbitIntegralEquivariant : Prop :=
  ∀ (k r : ℕ) (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (u : Fin k → ℝ) (π : Lap.Mat k r → (Vp →L[ℂ] Vp))
    (μW μN μG : Measure (Mt k r)) (f : Lap.Mat k r → ℂ) (a : ℝ),
    BesselOrbitHypotheses z c u π μW μN μG f a → ∀ ξ : Vp,
      Formalism.MainNotions.S.IsSPsiEquiv z (Formalism.MainNotions.S.psiGen k r z c) π (Lap.sInt μW μN (Formalism.MainNotions.S.psiGen k r z c) π f ξ)
def OrbitIntegralMemL2 : Prop :=
  ∀ (k r : ℕ) (Vp : Type) [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp] [CompleteSpace Vp]
    (z : Fin (2 * r + k + 1) → ℂ) (c : Fin r → ℂ) (u : Fin k → ℝ) (π : Lap.Mat k r → (Vp →L[ℂ] Vp))
    (μW μN μG : Measure (Mt k r)) (f : Lap.Mat k r → ℂ) (a : ℝ),
    BesselOrbitHypotheses z c u π μW μN μG f a → ∀ (ξ : Vp) (ν : Measure (Mt k r)),
      Formalism.MainNotions.S.IsQuotMeas μG (muSL μW μN) ν →
      Lap.sInt μW μN (Formalism.MainNotions.S.psiGen k r z c) π f ξ ∈ Lap.equivariantL2Space z (Formalism.MainNotions.S.psiGen k r z c) π μG ν
def OrbitIntegralProperties : Prop := OrbitIntegralAbsConvergent ∧ OrbitIntegralContinuous ∧ OrbitIntegralEquivariant ∧ OrbitIntegralMemL2
def SOrbBound : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μW μN : Measure (Mt k r)),
    inWb k r z → 0 < Tz k r z →
    Formalism.MainNotions.S.IsHaarOn (UWset k r z) μW → Formalism.MainNotions.S.IsHaarOn (Nset k r) μN →
    ∀ b : ℝ, 0 < b → 4 * bS k r < b → ∃ M : ℝ≥0∞, M < ∞ ∧ ∀ x ∈ UH (Hpk k r),
      (∫⁻ p : Mt k r × Mt k r, ENNReal.ofReal (gN (Matrix.of p.1 * Matrix.of p.2 * x) ^ (-b)) ∂(μW.prod μN)) ≤ M
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0


