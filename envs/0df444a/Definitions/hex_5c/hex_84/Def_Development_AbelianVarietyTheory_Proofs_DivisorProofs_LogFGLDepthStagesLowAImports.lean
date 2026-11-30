-- Prove2me | Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:25:15.130327+00:00
-- url     : https://prove2.me/theorems/5c845450-086c-50d6-aa58-60e0d0761cce
-- title:
--   Log FGLDepth Stages Low AImports
-- statement:
--   Definitions and structural lemmas for Log FGLDepth Stages Low AImports, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogFGLDepthStagesLowAImports.lean

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.DepthStages
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
def rebase (G : LogFGL v d) (X : Matrix (Fin d) (Fin d) C) (γ : Fin d → Fin d → PowerSeries C) :
    Fin d → Fin d → PowerSeries C :=
  fun a => G.sumF fun b => rescaleCurve (X a b) (γ b)
def glue {ι : Type} (lab : Fin d → ι) (S : ι → Finset (Fin d)) (x : ι → Matrix (Fin d) (Fin d) C) :
    Matrix (Fin d) (Fin d) C :=
  Matrix.of fun a b => if a ∈ S (lab a) then x (lab a) a b else if a = b then 1 else 0
end
end GlobalTheory.DepthStages


