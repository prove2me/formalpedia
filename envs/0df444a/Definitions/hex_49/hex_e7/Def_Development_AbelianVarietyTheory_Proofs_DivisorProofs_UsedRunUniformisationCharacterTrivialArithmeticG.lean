-- Prove2me | Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunUniformisationCharacterTrivialArithmeticG
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UsedRunUniformisationCharacterTrivialArithmeticG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T13:45:52.983099+00:00
-- url     : https://prove2.me/theorems/49e703a9-c53b-570c-927d-1936171dfcc4
-- title:
--   Used Run Uniformisation Character Trivial Arithmetic G
-- statement:
--   Definitions and structural lemmas for Used Run Uniformisation Character Trivial Arithmetic G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UsedRunUniformisationCharacterTrivialArithmeticG.lean

import Mathlib
import Definitions.hex_5f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatPIffMulVec
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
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


