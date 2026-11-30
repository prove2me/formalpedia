-- Prove2me | Definitions.hex_66.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TopFacts
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TopFacts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:02:57.177655+00:00
-- url     : https://prove2.me/theorems/663aa816-9500-5652-9f8e-d0f08ce07b48
-- title:
--   Top Facts
-- statement:
--   Definitions and structural lemmas for Top Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TopFacts.lean

import Mathlib
import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FullySplitStabilizers
import Definitions.hex_d8.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_HermitianMassFormula
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SgAlg GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ENNReal
namespace GlobalTheory.ArchUnitaryTop
end GlobalTheory.ArchUnitaryTop


