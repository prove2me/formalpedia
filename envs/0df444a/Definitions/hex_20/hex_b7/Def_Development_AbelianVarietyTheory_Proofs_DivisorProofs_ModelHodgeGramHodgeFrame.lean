-- Prove2me | Definitions.hex_20.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramHodgeFrame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramHodgeFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:02:42.959533+00:00
-- url     : https://prove2.me/theorems/20b7d51c-b25e-5d2b-a32e-96c61bf117b2
-- title:
--   Model Hodge Gram Hodge Frame
-- statement:
--   Definitions and structural lemmas for Model Hodge Gram Hodge Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelHodgeGramHodgeFrame.lean

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_63.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGramPosDefQuotientStatement
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory.HodgeLocGeo
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HodgeLocGeo
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ContDiff
end GlobalTheory.HodgeLocGeo


