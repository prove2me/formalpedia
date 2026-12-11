-- Prove2me | Definitions.hex_7a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransporterMovesAtOfMovesAtOpenSet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransporterMovesAtOfMovesAtOpenSet
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T22:11:30.684745+00:00
-- url     : https://prove2.me/theorems/7ac32bfb-a9b0-5951-9477-eda5a7a76a81
-- title:
--   Transporter Moves At Of Moves At Open Set
-- statement:
--   Definitions and structural lemmas for Transporter Moves At Of Moves At Open Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransporterMovesAtOfMovesAtOpenSet.lean

import Mathlib
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspOfMovesAt
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_b8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarOfBorelMovesOpenFramesStatement
import Definitions.hex_1e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCandidateBorelMoveOpenFramesBaireStatement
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


