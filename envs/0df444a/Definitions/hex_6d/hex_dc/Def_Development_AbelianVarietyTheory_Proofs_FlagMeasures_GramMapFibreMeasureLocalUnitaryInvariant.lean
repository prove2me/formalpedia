-- Prove2me | Definitions.hex_6d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureLocalUnitaryInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureLocalUnitaryInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:55.555092+00:00
-- url     : https://prove2.me/theorems/6ddc2cf7-61cb-523d-a1df-a30f25fd4337
-- title:
--   Gram Map Fibre Measure Local Unitary Invariant
-- statement:
--   Definitions and structural lemmas for Gram Map Fibre Measure Local Unitary Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GramMapFibreMeasureLocalUnitaryInvariant.lean

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_f9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTuplesTopologicalFacts
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreFamilyUnique
import Definitions.hex_7b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalUnitaryGroupTupleHaarInvariantStatement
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
namespace GlobalTheory.LocalFibreInvariant
end GlobalTheory.LocalFibreInvariant


