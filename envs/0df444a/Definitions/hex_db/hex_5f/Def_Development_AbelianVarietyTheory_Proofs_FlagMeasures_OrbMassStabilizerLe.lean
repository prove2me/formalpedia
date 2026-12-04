-- Prove2me | Definitions.hex_db.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbMassStabilizerLe
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbMassStabilizerLe
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:46:50.162274+00:00
-- url     : https://prove2.me/theorems/db5f1811-f03b-500a-b5d6-1d4fad85459a
-- title:
--   Orb Mass Stabilizer Le
-- statement:
--   Definitions and structural lemmas for Orb Mass Stabilizer Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OrbMassStabilizerLe.lean

import Mathlib
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassSubspaceCyclicDiscriminantLe
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PrimitiveSublatticeMeanCountBound
import Definitions.hex_dd.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassLatticesOrbitsSubspacesSharpExponentStatement
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotalMassIntegralLatticesBoundedDetLineStatement
import Definitions.hex_83.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardHermitianLatticesGluedAlongLineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory
open scoped ENNReal Classical
namespace GlobalTheory.Mass.PrimMeanOne
open GlobalTheory.Mass.FixedSub GlobalTheory.Mass.PrimMean
end GlobalTheory.Mass.PrimMeanOne


