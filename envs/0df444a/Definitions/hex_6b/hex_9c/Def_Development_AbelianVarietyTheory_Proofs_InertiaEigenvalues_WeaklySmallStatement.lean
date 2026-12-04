-- Prove2me | Definitions.hex_6b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeaklySmallStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeaklySmallStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:35:27.13574+00:00
-- url     : https://prove2.me/theorems/6b9c56b7-f38e-5d6e-9c1d-bc2bff59e46a
-- title:
--   Weakly Small Statement
-- statement:
--   Definitions and structural lemmas for Weakly Small Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeaklySmallStatement.lean

import Mathlib
import Definitions.hex_26.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeaklySmall
import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000


