-- Prove2me | Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleEmbeddingLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompatibleEmbeddingLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:47:16.998466+00:00
-- url     : https://prove2.me/theorems/513c80cc-746a-56ff-b8b5-c71edcd25122
-- title:
--   Exists Compatible Embedding Level
-- statement:
--   Definitions and structural lemmas for Exists Compatible Embedding Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompatibleEmbeddingLevel.lean

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_82.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IterateFinrank
import Definitions.hex_ae.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusOrderOnMaxUnramified
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open scoped Formalism.Per
namespace GlobalTheory.ConjPeriod.CompatEx
variable {l : ℕ} [hl : Fact l.Prime]
end GlobalTheory.ConjPeriod.CompatEx
end


