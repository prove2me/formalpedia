-- Prove2me | Definitions.hex_a5.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ConjInvOfExists
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ConjInvOfExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:59.621426+00:00
-- url     : https://prove2.me/theorems/a5e2f359-b599-585e-a0f9-2ea7d9f0af79
-- title:
--   Conj Inv Of Exists
-- statement:
--   Definitions and structural lemmas for Conj Inv Of Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ConjInvOfExists.lean

import Mathlib
import Definitions.hex_36.hex_54.Def_Formalism_PeriodIntegrals_VolSemiDirect
import Definitions.hex_5c.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ClosedStep
import Definitions.hex_fd.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SubgroupLocallyCompactHolds
import Definitions.hex_a7.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_LocallyCompactAdelicUnitary
import Definitions.hex_ec.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_DiscAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolSemiDirect.W.Cj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
def ModOne : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ (r : ℕ) (P : Frame E M r) (T : F), 2 * r + 3 ≤ M → P.IsStd σ J T →
    ∀ h ∈ Hsub (AF F) σ J P, ∃ μ : Measure (FrameUnipotentSubgroup (AF F) σ J P), μ.IsHaarMeasure ∧
      ∀ f : HA (AF F) σ J → ENNReal, Measurable f →
        ∫⁻ n, f (h * (n : HA (AF F) σ J) * h⁻¹) ∂μ = ∫⁻ n, f (n : HA (AF F) σ J) ∂μ
end PI.VolSemiDirect.W.Cj


