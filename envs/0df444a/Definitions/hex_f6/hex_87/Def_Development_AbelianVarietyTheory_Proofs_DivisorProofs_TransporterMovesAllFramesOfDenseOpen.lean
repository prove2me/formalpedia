-- Prove2me | Definitions.hex_f6.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransporterMovesAllFramesOfDenseOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransporterMovesAllFramesOfDenseOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:14:04.389391+00:00
-- url     : https://prove2.me/theorems/f687e748-c62f-5170-989a-afc71564fcbe
-- title:
--   Transporter Moves All Frames Of Dense Open
-- statement:
--   Definitions and structural lemmas for Transporter Moves All Frames Of Dense Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransporterMovesAllFramesOfDenseOpen.lean

import Mathlib
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspOfMovesAt
import Definitions.hex_c8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransporterMovesNearbyFramesOfDenseStatement
import Definitions.hex_d7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransporterMovesAtOfMovesAtOpenSetStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.FrameWeightGapBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.CovTop Formalism.L2.Pj GlobalTheory.FormTies GlobalTheory.Shares
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA GlobalTheory.ShareOn
namespace GlobalTheory.ShareOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.ShareOn
end


