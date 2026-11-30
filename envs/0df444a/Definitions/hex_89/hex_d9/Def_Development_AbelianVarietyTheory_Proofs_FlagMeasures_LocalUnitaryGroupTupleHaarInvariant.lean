-- Prove2me | Definitions.hex_89.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTupleHaarInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTupleHaarInvariant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:19:48.426963+00:00
-- url     : https://prove2.me/theorems/89d9273d-6822-5443-b272-b23db53e56fe
-- title:
--   Local Unitary Group Tuple Haar Invariant
-- statement:
--   Definitions and structural lemmas for Local Unitary Group Tuple Haar Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalUnitaryGroupTupleHaarInvariant.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_90.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_OrthogonalInvarianceOfStableRankOne
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
namespace GlobalTheory.LocalUnitaryHaar
open PI.VolSemiDirect.W.Cj Measure
open scoped NNReal Matrix
end GlobalTheory.LocalUnitaryHaar


