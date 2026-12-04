-- Prove2me | Definitions.hex_bc.hex_dc.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSob
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSob
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:06:26.640289+00:00
-- url     : https://prove2.me/theorems/bcdcd3dc-8cac-527e-8c9d-60e48111f184
-- title:
--   Grow Sob
-- statement:
--   Definitions and structural lemmas for Grow Sob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowSob.lean

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_cc.hex_b9.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSobA
import Definitions.hex_40.hex_85.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSobB
import Definitions.hex_3d.hex_91.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSplit
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThKF0.Split
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
def lineA (a : V F κ) : ℝ →+ (κ → AF F) where
  toFun t := splitE F κ (t • a, 0)
  map_zero' := by rw [zero_smul]; exact map_zero (splitE F κ)
  map_add' s t := by rw [← map_add, Prod.mk_add_mk, add_zero, add_smul]
end PositivityTheory.ThKF0.Grow


