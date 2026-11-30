-- Prove2me | Definitions.hex_da.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousDensitySelfDualLatticeIndicatorAtUnit
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousDensitySelfDualLatticeIndicatorAtUnit
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T15:00:06.153197+00:00
-- url     : https://prove2.me/theorems/da917e57-ae59-4c0d-a978-08dfac7a0bdf
-- title:
--   Continuous Density Self Dual Lattice Indicator At Unit
-- statement:
--   Definitions and structural lemmas for Continuous Density Self Dual Lattice Indicator At Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousDensitySelfDualLatticeIndicatorAtUnit.lean

import Mathlib
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_3a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsSelfDualLatticeIff
import Definitions.hex_27.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalDensityOfSelfDualLatticeLemmas
import Definitions.hex_8a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticesUnramifiedPlaceNoHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
namespace GlobalTheory.LatticeContDensity
end GlobalTheory.LatticeContDensity


