-- Prove2me | Definitions.hex_a6.hex_a1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_MeasurePrjFPreimage
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T15:28:04.421275+00:00
-- url     : https://prove2.me/theorems/a6a17cae-1a82-5ecd-8b07-77cee5c8adc5
-- title:
--   Measure Prj FPreimage
-- statement:
--   Definitions and structural lemmas for Measure Prj FPreimage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/MassComputations/MeasurePrjFPreimage.lean

import Mathlib
import Definitions.hex_d6.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_BcTensMapInclR
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
import Theorems.hex_12.hex_d1.Thm_MassDataMassesW_haMap_stabT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Set
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal Pointwise Matrix
namespace MassDataMassesW
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r)
def prjF : Hsub (AF F) σ J P →* Hsub (Af F) σ J P :=
  ((haMap σ J (sndA F)).comp (Hsub (AF F) σ J P).subtype).codRestrict (Hsub (Af F) σ J P)
    (fun g => haMap_stabT σ J (sndA F) (tupH P) g g.2)
variable [FiniteDimensional F E]
end Gen
end MassDataMassesW


