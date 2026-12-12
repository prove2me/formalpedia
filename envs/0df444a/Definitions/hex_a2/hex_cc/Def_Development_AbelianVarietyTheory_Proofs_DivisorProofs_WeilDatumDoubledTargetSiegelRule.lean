-- Prove2me | Definitions.hex_a2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumDoubledTargetSiegelRule
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumDoubledTargetSiegelRule
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:09:48.084593+00:00
-- url     : https://prove2.me/theorems/a2ccdf49-0b52-56d4-88fc-7161603b7a46
-- title:
--   Weil Datum Doubled Target Siegel Rule
-- statement:
--   Definitions and structural lemmas for Weil Datum Doubled Target Siegel Rule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumDoubledTargetSiegelRule.lean

import Mathlib
import Definitions.hex_d3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReindexDblIncM
import Definitions.hex_de.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainRationalMatricesTower
import Definitions.hex_4e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrInt
import Definitions.hex_5a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalLagrangianInvariantFormUniqueStatement
import Definitions.hex_24.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilSectionLawDiagonalLagrangianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
end


