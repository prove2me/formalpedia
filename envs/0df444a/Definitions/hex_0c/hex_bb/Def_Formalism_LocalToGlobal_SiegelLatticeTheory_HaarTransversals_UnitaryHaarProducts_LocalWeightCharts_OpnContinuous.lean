-- Prove2me | Definitions.hex_0c.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_OpnContinuous
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_OpnContinuous
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:29:26.445052+00:00
-- url     : https://prove2.me/theorems/0cbb17d8-e8c9-5477-bcf0-f16f9e678d4a
-- title:
--   Opn Continuous
-- statement:
--   Definitions and structural lemmas for Opn Continuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/OpnContinuous.lean

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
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
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.SplitPrimeNormLemmas Matrix
open scoped ENNReal
namespace WlocSk
abbrev CSp (m d : ℕ) := (Fin m → ℂ) × (Fin d → ℝ)
instance instAddHaarCSp (m d : ℕ) : (volume : Measure (CSp m d)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure _ _
def NCoordHaar : Prop :=
  ∀ (k r : ℕ) (μN : Measure (Formalism.QuantumDeterminants.Mt k r)), IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μN →
    (∀ K : Set (Formalism.QuantumDeterminants.Mt k r), IsCompact K → μN K < ⊤) →
    ∃ (m d q : ℕ) (Φ : CSp m d → Formalism.QuantumDeterminants.Mt k r) (c : ℝ≥0∞) (κ : ℝ),
      1 ≤ q ∧ ((q * (2 * m + d) : ℕ) : ℝ) < N1H k r ∧ 0 < κ ∧ c ≠ ⊤ ∧ Measurable Φ ∧
      μN = c • (volume : Measure (CSp m d)).map Φ ∧
      ∀ t, 1 + ‖t‖ ≤ κ * Formalism.L2.SG.WuDecay.opn (Matrix.of (Φ t)) ^ q
def NChart : Prop :=
  ∀ (k r : ℕ), ∃ (m d q : ℕ) (Φ : CSp m d → Formalism.QuantumDeterminants.Mt k r) (κ : ℝ),
    1 ≤ q ∧ ((q * (2 * m + d) : ℕ) : ℝ) < N1H k r ∧ 0 < κ ∧ MeasurableEmbedding Φ ∧
    Set.range Φ = {x | Matrix.of x ∈ Formalism.QuantumDeterminants.Nset k r} ∧
    (∀ m₀ ∈ Formalism.QuantumDeterminants.Nset k r, ∃ T : CSp m d → CSp m d, MeasurePreserving T volume volume ∧
      ∀ t, Formalism.QuantumDeterminants.lmulM m₀ (Φ t) = Φ (T t)) ∧
    ∀ t, 1 + ‖t‖ ≤ κ * Formalism.L2.SG.WuDecay.opn (Matrix.of (Φ t)) ^ q
def NUniq : Prop :=
  ∀ (k r : ℕ) (μ μ' : Measure (Formalism.QuantumDeterminants.Mt k r)), IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μ →
    IsHaarOn (Formalism.QuantumDeterminants.Nset k r) μ' → ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ μ = c • μ'
local instance instAlgCLM (n : ℕ) :
    Algebra ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := ContinuousLinearMap.algebra
local instance instModCLM (n : ℕ) :
    Module ℂ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := ContinuousLinearMap.module
end WlocSk


