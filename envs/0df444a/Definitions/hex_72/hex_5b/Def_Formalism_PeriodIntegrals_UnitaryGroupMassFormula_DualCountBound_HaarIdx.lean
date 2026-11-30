-- Prove2me | Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:16:49.869156+00:00
-- url     : https://prove2.me/theorems/725b99bf-f3da-5a98-a93f-82a5bc4631c3
-- title:
--   Haar Idx
-- statement:
--   Definitions and structural lemmas for Haar Idx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel MeasureTheory
namespace PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
section Split
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Split
def LocOOpen : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type) [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), IsOpen (L.O : Set E)
end PI.NGStepBBW


