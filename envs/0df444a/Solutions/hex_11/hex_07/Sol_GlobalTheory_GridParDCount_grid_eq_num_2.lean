-- Prove2me | solution 2 for GlobalTheory.GridParDCount.grid_eq_num
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:53:14.764667+00:00
-- url     : https://prove2.me/submissions/6716f26b-d49e-4dc9-b898-aa94b9377de0

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Definitions.hex_ba.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridMinimalGapEqChiGridGapGammaOne
import Definitions.hex_b0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParameterRegularCardEqRankFormula
import Theorems.hex_ed.hex_97.Thm_GlobalTheory_GridJoin_gap_eq_chiGap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridParDCount
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.GridParDCount
theorem _root_.solution (τ : D.what₂.Tau) : GlobalTheory.Grid.grid D τ = num D 1 τ := by
  have h := GlobalTheory.GridJoin.gap_eq_chiGap D
  unfold GlobalTheory.Grid.grid GlobalTheory.Grid.gridOf GlobalTheory.Grid.cen num GlobalTheory.ChiGrid.cen
  rw [h]
  rfl
end GlobalTheory.GridParDCount
