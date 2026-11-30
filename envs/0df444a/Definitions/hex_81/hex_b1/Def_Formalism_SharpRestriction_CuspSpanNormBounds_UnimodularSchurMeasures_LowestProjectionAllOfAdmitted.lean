-- Prove2me | Definitions.hex_81.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LowestProjectionAllOfAdmitted
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LowestProjectionAllOfAdmitted
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:33.030051+00:00
-- url     : https://prove2.me/theorems/81b1b8d9-af8f-5ae2-ada4-a1aad4f7b2e0
-- title:
--   Lowest Projection All Of Admitted
-- statement:
--   Definitions and structural lemmas for Lowest Projection All Of Admitted, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LowestProjectionAllOfAdmitted.lean

import Definitions.hex_c1.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
namespace BData
variable {X : BData}
variable (X) in

def SquareIntegrabilityBound (B : X.H → X.Vp) : Prop := ∀ χ, X.IsCut B χ → l2SG X.ν (X.Wf B χ) < ⊤
end BData
def BesselFinalFacts : Prop :=
  ∀ X : BData, X.Hyp → X.LowSmooth ∧ X.SmoothCyc ∧
    ∀ B : X.H → X.Vp, X.IsFun B → X.CutStep B ∧ X.SquareIntegrabilityBound B ∧ X.Repro B ∧ X.Exchange B
def LowProjAll : Prop := ∀ X : BData, X.Hyp → X.LowProj
end Formalism.MainNotions.LeviCoordinates
end


