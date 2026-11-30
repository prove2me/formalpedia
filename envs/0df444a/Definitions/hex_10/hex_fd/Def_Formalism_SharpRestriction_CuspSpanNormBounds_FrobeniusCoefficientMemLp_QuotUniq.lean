-- Prove2me | Definitions.hex_10.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:41:14.177057+00:00
-- url     : https://prove2.me/theorems/10fda62b-60c3-529e-8ec3-51625beb4fa3
-- title:
--   Quot Uniq
-- statement:
--   Definitions and structural lemmas for Quot Uniq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/QuotUniq.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_07.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuotientInvariantMeasurability_MeasurableAvgS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
namespace Formalism.MainNotions.S.Pv.QuotUniq
open Formalism.QuantumDeterminants Formalism.MainNotions.S
def QuotUniqS : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μG μS ν ν' : Measure (Mt k r)), inWb k r z → 0 < Tz k r z →
    IsHaarOn (UH (Hpk k r)) μG → IsHaarOn (Sset k r z) μS → IsQuotMeas μG μS ν → IsQuotMeas μG μS ν' →
    ∀ F : Mt k r → ENNReal, Measurable F →
      (∀ s ∈ Sset k r z, ∀ x : Mt k r, Matrix.of x ∈ UH (Hpk k r) → F (fun i j => (s * Matrix.of x) i j) = F x) →
      ∫⁻ x, F x ∂ν = ∫⁻ x, F x ∂ν'
def QuotLeftNorm : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (μG μS ν : Measure (Mt k r)), inWb k r z → 0 < Tz k r z →
    IsHaarOn (UH (Hpk k r)) μG → IsHaarOn (Sset k r z) μS → IsQuotMeas μG μS ν →
    ∀ t ∈ UH (Hpk k r), (∀ s ∈ Sset k r z, t * s * t⁻¹ ∈ Sset k r z ∧ t⁻¹ * s * t ∈ Sset k r z) →
      μS.map (fun x => fun i j => (t * Matrix.of x * t⁻¹) i j) = μS →
      ∀ F : Mt k r → ENNReal, Measurable F →
        (∀ s ∈ Sset k r z, ∀ x : Mt k r, Matrix.of x ∈ UH (Hpk k r) → F (fun i j => (s * Matrix.of x) i j) = F x) →
        ∫⁻ x, F (fun i j => (t * Matrix.of x) i j) ∂ν = ∫⁻ x, F x ∂ν
section General
open PI PI.QuotInvW
variable {m : ℕ} {G S : Set (Matrix (Fin m) (Fin m) ℂ)} {μG μS ν ν' : Measure (MtM m)}
end General
end Formalism.MainNotions.S.Pv.QuotUniq
end


