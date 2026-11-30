-- Prove2me | Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFlagBlockFixingLattice
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFlagBlockFixingLattice
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:04:46.626052+00:00
-- url     : https://prove2.me/theorems/e6ef900a-cbd4-5930-af22-e7ac5cd99e65
-- title:
--   Exists Rational Flag Block Fixing Lattice
-- statement:
--   Definitions and structural lemmas for Exists Rational Flag Block Fixing Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsRationalFlagBlockFixingLattice.lean

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_8c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagsConjugateOfSameAdaptedModels
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdaptedBasisChangeModels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
noncomputable section
namespace GlobalTheory.LeviRat
open GlobalTheory.AdaptedMove GlobalTheory.FlagConj GlobalTheory.PointEquivariance
end GlobalTheory.LeviRat


