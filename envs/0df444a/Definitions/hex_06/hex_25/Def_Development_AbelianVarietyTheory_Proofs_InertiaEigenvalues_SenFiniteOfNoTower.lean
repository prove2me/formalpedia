-- Prove2me | Definitions.hex_06.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenFiniteOfNoTower
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenFiniteOfNoTower
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T03:40:11.550665+00:00
-- url     : https://prove2.me/theorems/0625caac-954c-58fe-8632-cd6f20a429cb
-- title:
--   Sen Finite Of No Tower
-- statement:
--   Definitions and structural lemmas for Sen Finite Of No Tower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SenFiniteOfNoTower.lean

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_9b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCongruenceFiltrationGaloisRepStatement
import Definitions.hex_3a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteImageOfTrivialOnOpenStatement
import Definitions.hex_af.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongrFiltrationDetectingCharactersCoboundaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon
open scoped Formalism.Per
namespace GlobalTheory.PMon.Ram
end GlobalTheory.PMon.Ram


