-- Prove2me | Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:49:48.963259+00:00
-- url     : https://prove2.me/theorems/8a57e182-f6c8-5f3c-99c8-7f8fd46ebbc4
-- title:
--   Log FGLDepth Stages Low A
-- statement:
--   Definitions and structural lemmas for Log FGLDepth Stages Low A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFGLDepthStagesLowA.lean

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
namespace GlobalTheory.DepthStages
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
end
end GlobalTheory.DepthStages
namespace GlobalTheory.DepthStages
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
def StageInv (G : LogFGL v d) (p : ℕ) {h : ℕ} (ty : Fin d → ZMod h) (j K : ℕ)
    (γ : Fin d → Fin d → PowerSeries C) (dp : Fin d → ℤ) : Prop :=
  IsBasis G p ty γ ∧ (∀ a, -1 ≤ dp a ∧ dp a ≤ K) ∧ (∀ a, Odd (ty a).val → dp a = -1) ∧
    (∀ i : ZMod h, Even i.val → ∀ l : ℤ, l < K →
      (Finset.univ.filter fun a => ty a = i ∧ dp a = l).card ≤ j) ∧
    ∀ a, 0 ≤ dp a → G.lc p (γ a) 1 = 0 ∧
      G.lc p (γ a) 2 ∈ Submodule.span C
        (Set.range fun b : {b // ty b = ty a + 2 ∧ dp a - 1 ≤ dp b} => tangent (γ b.1))
end
end GlobalTheory.DepthStages
namespace GlobalTheory.DepthStages
end GlobalTheory.DepthStages
namespace GlobalTheory.DepthStages
end GlobalTheory.DepthStages


