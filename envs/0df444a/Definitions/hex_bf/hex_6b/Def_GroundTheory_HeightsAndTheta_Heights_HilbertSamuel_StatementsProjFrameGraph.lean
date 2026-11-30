-- Prove2me | Definitions.hex_bf.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGraph
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameGraph
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:51:52.057233+00:00
-- url     : https://prove2.me/theorems/bf6bac3d-0f6f-5601-a1c0-2c29fd9f6be3
-- title:
--   Statements Proj Frame Graph
-- statement:
--   Definitions and structural lemmas for Statements Proj Frame Graph, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsProjFrameGraph.lean

import Mathlib
import Definitions.hex_4f.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopPullFS
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open Classical in

def projMat {κ : Type} {D : ℕ} (e : Fin (D + 1) → Ix κ) : ∀ _ : Unit, Fin (D + 1) → κ → ℤ :=
  fun _ k i => if (e k).2 = i then 1 else 0
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


