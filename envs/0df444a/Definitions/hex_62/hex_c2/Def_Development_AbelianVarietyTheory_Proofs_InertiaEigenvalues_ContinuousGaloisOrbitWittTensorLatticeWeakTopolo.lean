-- Prove2me | Definitions.hex_62.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisOrbitWittTensorLatticeWeakTopolo
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGaloisOrbitWittTensorLatticeWeakTopolo
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:06:42.996834+00:00
-- url     : https://prove2.me/theorems/62c265bc-9c04-5374-8224-fc47ba676ce4
-- title:
--   Continuous Galois Orbit Witt Tensor Lattice Weak Topolo
-- statement:
--   Definitions and structural lemmas for Continuous Galois Orbit Witt Tensor Lattice Weak Topolo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ContinuousGaloisOrbitWittTensorLatticeWeakTopolo.lean

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_f3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAutCbCbTop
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
noncomputable section
open Filter Topology
namespace GlobalTheory.WeakClosed
end GlobalTheory.WeakClosed


