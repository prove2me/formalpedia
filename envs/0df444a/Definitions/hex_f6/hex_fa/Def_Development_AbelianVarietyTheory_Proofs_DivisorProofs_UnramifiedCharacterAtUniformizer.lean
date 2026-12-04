-- Prove2me | Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterAtUniformizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCharacterAtUniformizer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:19:08.048908+00:00
-- url     : https://prove2.me/theorems/f6fa39fc-6515-5c12-9dcf-31d0c3afe582
-- title:
--   Unramified Character At Uniformizer
-- statement:
--   Definitions and structural lemmas for Unramified Character At Uniformizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnramifiedCharacterAtUniformizer.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ChrWUnif
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local instance locField (v : Pl F) : IsNonarchimedeanLocalField (Fv F v) := GlobalTheory.LocalData.isLocalField v
end GlobalTheory.ChrWUnif


