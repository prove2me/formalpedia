-- Prove2me | Definitions.hex_71.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowEHasTie
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowEHasTie
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:59:36.081671+00:00
-- url     : https://prove2.me/theorems/71cefbab-b5b1-55fa-83ad-4f8bbc8948f7
-- title:
--   Row EHas Tie
-- statement:
--   Definitions and structural lemmas for Row EHas Tie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RowEHasTie.lean

import Mathlib
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Definitions.hex_79.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IsLinked
import Definitions.hex_4c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPins3RealTOf
import Definitions.hex_9c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealPinsRealTOf
import Definitions.hex_51.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RecursionLocalRowConditionStatement
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Definitions.hex_d8.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleWitnessZeroSectionEqLocalStatement
import Definitions.hex_81.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleWitnessConstantEqStatement
import Definitions.hex_77.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleWitnessPlacesEqImageStatement
import Definitions.hex_56.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLevelConjugateCharacterStatement
import Definitions.hex_28.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowLocalLevelCharacterStatement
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
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.Lev
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Fc.TieOfLink
variable {hL : GlobalTheory.Published.LocalLanglandsGL} {p : Prm hL} {K : Ctx}
end GlobalTheory.Fc.TieOfLink


