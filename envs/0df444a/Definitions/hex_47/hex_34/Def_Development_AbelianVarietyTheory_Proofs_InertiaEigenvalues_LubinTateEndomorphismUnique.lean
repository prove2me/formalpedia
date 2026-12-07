-- Prove2me | Definitions.hex_47.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUnique
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateEndomorphismUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:20:53.409561+00:00
-- url     : https://prove2.me/theorems/47342c62-59aa-5ed9-9bb4-689bf0e1ccc2
-- title:
--   Lubin Tate Endomorphism Unique
-- statement:
--   Definitions and structural lemmas for Lubin Tate Endomorphism Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LubinTateEndomorphismUnique.lean

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
namespace GlobalTheory.PZ
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
end GlobalTheory.PZ
end


