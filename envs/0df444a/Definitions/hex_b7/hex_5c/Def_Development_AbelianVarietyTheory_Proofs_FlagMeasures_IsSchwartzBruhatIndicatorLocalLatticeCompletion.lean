-- Prove2me | Definitions.hex_b7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSchwartzBruhatIndicatorLocalLatticeCompletion
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsSchwartzBruhatIndicatorLocalLatticeCompletion
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T01:22:22.281047+00:00
-- url     : https://prove2.me/theorems/b75cdb44-e0fc-5b98-b0db-7e9187f12a6e
-- title:
--   Is Schwartz Bruhat Indicator Local Lattice Completion
-- statement:
--   Definitions and structural lemmas for Is Schwartz Bruhat Indicator Local Lattice Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsSchwartzBruhatIndicatorLocalLatticeCompletion.lean

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_8f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSmulEqInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
namespace GlobalTheory.LatticeIndicator
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end GlobalTheory.LatticeIndicator


