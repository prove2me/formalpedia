-- Prove2me | Definitions.hex_42.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableCocycleOfFrobeniusMonodromyPair
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableCocycleOfFrobeniusMonodromyPair
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:21:40.190609+00:00
-- url     : https://prove2.me/theorems/429f254f-7cf8-5ac2-9ea5-2e3aae1508e8
-- title:
--   Semistable Cocycle Of Frobenius Monodromy Pair
-- statement:
--   Definitions and structural lemmas for Semistable Cocycle Of Frobenius Monodromy Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableCocycleOfFrobeniusMonodromyPair.lean

import Mathlib
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_4e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCocycleOfSemistableCoboundaryStatement
import Definitions.hex_ea.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActVdRMemTensorDeRhamFiltrationStatement
import Definitions.hex_b8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantLogSemistableToDeRhamStatement
import Definitions.hex_7c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LTensorSemistableToDeRhamEquivariantStatement
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonodromyFrobeniusSolutionFilStatement
import Definitions.hex_76.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqTmulOneOfMonodromyFrobeniusFiltrationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N GlobalTheory.Pst GlobalTheory.PMon TensorProduct Module
open scoped Formalism.Per


