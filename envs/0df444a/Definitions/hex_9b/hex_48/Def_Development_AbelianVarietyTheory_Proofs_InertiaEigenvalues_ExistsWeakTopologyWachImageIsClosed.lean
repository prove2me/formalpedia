-- Prove2me | Definitions.hex_9b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWachImageIsClosed
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWachImageIsClosed
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:14:54.653894+00:00
-- url     : https://prove2.me/theorems/9b4866e8-d85b-5a86-ab71-8d84583b4433
-- title:
--   Exists Weak Topology Wach Image Is Closed
-- statement:
--   Definitions and structural lemmas for Exists Weak Topology Wach Image Is Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWachImageIsClosed.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_29.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleComparisonPiWachLatticeClosedWeak
import Definitions.hex_66.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JDANEqRange
import Definitions.hex_3c.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisOrbitWittTensorLatticeWeakTopoloStatement
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOneTmulStatement
import Definitions.hex_27.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactSpaceATopStatement
import Definitions.hex_46.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousWittCbInclusionSmulWeakTopologyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology
namespace GlobalTheory.WeakClosedX
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
end GlobalTheory.WeakClosedX


