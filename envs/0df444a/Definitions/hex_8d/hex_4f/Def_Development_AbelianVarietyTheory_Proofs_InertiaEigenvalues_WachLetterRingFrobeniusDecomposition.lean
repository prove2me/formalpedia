-- Prove2me | Definitions.hex_8d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLetterRingFrobeniusDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLetterRingFrobeniusDecomposition
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:19:33.84437+00:00
-- url     : https://prove2.me/theorems/8d4f5b29-cd94-58c5-9b1f-83e5c11370a3
-- title:
--   Wach Letter Ring Frobenius Decomposition
-- statement:
--   Definitions and structural lemmas for Wach Letter Ring Frobenius Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachLetterRingFrobeniusDecomposition.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_69.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiFree
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
namespace GlobalTheory.NL.PhiDec
end GlobalTheory.NL.PhiDec


