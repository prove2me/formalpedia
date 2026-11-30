-- Prove2me | Definitions.hex_75.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSup
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModelSup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:53:40.190504+00:00
-- url     : https://prove2.me/theorems/758119fa-2e88-4f0f-9a03-f78aba428940
-- title:
--   Model Sup
-- statement:
--   Definitions and structural lemmas for Model Sup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ModelSup.lean

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
namespace GlobalTheory.Models.SupModel
variable {k G : Type} [Field k] [Group G]
variable {l n : ℕ} {R : RingPG k l}
end GlobalTheory.Models.SupModel


