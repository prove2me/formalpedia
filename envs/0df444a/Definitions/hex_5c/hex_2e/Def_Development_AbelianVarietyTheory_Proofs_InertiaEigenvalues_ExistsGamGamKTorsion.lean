-- Prove2me | Definitions.hex_5c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGamGamKTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGamGamKTorsion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:14:18.80897+00:00
-- url     : https://prove2.me/theorems/5c2eeca4-6425-4dc7-a69e-b85b7fce096b
-- title:
--   Exists Gam Gam KTorsion
-- statement:
--   Definitions and structural lemmas for Exists Gam Gam KTorsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGamGamKTorsion.lean

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
namespace GlobalTheory.PadicUnitSub
variable {l : ℕ} [hl : Fact l.Prime]
end GlobalTheory.PadicUnitSub


