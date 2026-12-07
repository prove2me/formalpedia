-- Prove2me | Definitions.hex_a2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalTorusAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameLocalTorusAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:47:28.945005+00:00
-- url     : https://prove2.me/theorems/a2f631e0-aa97-55a7-be35-9a9f68dc2b73
-- title:
--   Adapted Frame Local Torus Action
-- statement:
--   Definitions and structural lemmas for Adapted Frame Local Torus Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameLocalTorusAction.lean

import Mathlib
import Definitions.hex_15.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocIdeleEqIdl
import Definitions.hex_2d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplMapSplitProj
import Theorems.hex_c5.hex_57.Thm_GlobalTheory_Div_CoordOpp_incM_map_piW
import Theorems.hex_26.hex_ce.Thm_GlobalTheory_Div_CoordOpp_piW_cA
import Theorems.hex_1d.hex_c7.Thm_GlobalTheory_Div_CoordOpp_piW_inclR
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_FourSumComposition_piW_cA
import Theorems.hex_9d.hex_c9.Thm_GlobalTheory_SplitGLLift_piW_inclR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit
open GlobalTheory.LineFrame
noncomputable section
namespace GlobalTheory.LeviFrameSplit
end GlobalTheory.LeviFrameSplit
namespace GlobalTheory.LeviFrameSplit
open GlobalTheory.Div.CoordOpp (piW_inclR piW_cA incM_map_piW)
end GlobalTheory.LeviFrameSplit


