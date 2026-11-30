-- Prove2me | Definitions.hex_56.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2OfHypotheses
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:08:03.865872+00:00
-- url     : https://prove2.me/theorems/5691123c-539e-5db7-a23c-3608d8b3ac9f
-- title:
--   Wave Packet L1 L2 Of Hypotheses
-- statement:
--   Definitions and structural lemmas for Wave Packet L1 L2 Of Hypotheses, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/WavePacketL1L2OfHypotheses.lean

import Definitions.hex_1b.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_StarOfInv
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal Classical
namespace WlocSk
namespace AQ
variable {k r : ℕ}
local instance instAlgCLM (n : ℕ) :
    Algebra ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := ContinuousLinearMap.algebra
local instance instModCLM (n : ℕ) :
    Module ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := ContinuousLinearMap.module
section Int
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp]
  [InnerProductSpace ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)}
end Int
section Main
variable {z : Fin (2 * r + k + 1) → ℂ} {c : Fin r → ℂ} {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ}
  {b : Fin (2 * r + 2) → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mat k r → (H →L[ℂ] H)} {Vp : Type} [NormedAddCommGroup Vp] [InnerProductSpace ℂ Vp]
  [FiniteDimensional ℂ Vp] {π : Mat k r → (Vp →L[ℂ] Vp)} {w : H}
  {μG μS ν μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)}
def wcoef (σ : Mat k r → (H →L[ℂ] H)) (w' w : H) (e : ℝ) (y : Formalism.QuantumDeterminants.Mt k r) : ℝ≥0∞ :=
  {y : Formalism.QuantumDeterminants.Mt k r | Matrix.of y ∈ Gr k r}.indicator
    (fun y => ENNReal.ofReal (‖⟪w', σ (Matrix.of y) w⟫_ℂ‖ * opn (Matrix.of y) ^ e)) y
def aF (σ : Mat k r → (H →L[ℂ] H)) (w' w : H) (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)) (x : Mat k r) : ℝ≥0∞ :=
  ∫⁻ p, wcoef σ w' w 0 (fun i j => (Matrix.of (mulP p) * x) i j) ∂(μW.prod μN)
def Fq (σ : Mat k r → (H →L[ℂ] H)) (w' w : H) (μW μN : Measure (Formalism.QuantumDeterminants.Mt k r)) (ξ : Vp)
    (y : Formalism.QuantumDeterminants.Mt k r) : ℝ≥0∞ :=
  wcoef σ w' w 0 y * (‖ξ‖ₑ * aF σ w' w μW μN (Matrix.of y))
end Main
end AQ
end WlocSk


