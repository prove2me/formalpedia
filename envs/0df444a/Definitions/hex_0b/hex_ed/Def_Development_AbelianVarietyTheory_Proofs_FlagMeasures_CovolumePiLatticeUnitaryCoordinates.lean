-- Prove2me | Definitions.hex_0b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumePiLatticeUnitaryCoordinates
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumePiLatticeUnitaryCoordinates
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:07:42.59675+00:00
-- url     : https://prove2.me/theorems/0bed6d7f-d34b-5e13-bc81-84169a5b5272
-- title:
--   Covolume Pi Lattice Unitary Coordinates
-- statement:
--   Definitions and structural lemmas for Covolume Pi Lattice Unitary Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolumePiLatticeUnitaryCoordinates.lean

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_c6.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurePreservingOfNormSqEqSumComplexCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
namespace GlobalTheory.CovPi
open GlobalTheory.HomCovolume
attribute [local instance] haar_two haar_three
end GlobalTheory.CovPi


