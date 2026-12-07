-- Prove2me | Definitions.hex_a1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormDerivCharacterSymplecticPairingRealLine
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormDerivCharacterSymplecticPairingRealLine
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:53:12.073591+00:00
-- url     : https://prove2.me/theorems/a116e807-631c-5e98-8590-1acaf69bc17a
-- title:
--   Norm Deriv Character Symplectic Pairing Real Line
-- statement:
--   Definitions and structural lemmas for Norm Deriv Character Symplectic Pairing Real Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/NormDerivCharacterSymplecticPairingRealLine.lean

import Mathlib
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_93.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StdCharAnnihilatorOpenSubgroupFinPartCompact
import Definitions.hex_62.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteAnnihilatorOpenSubgroupInBox
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctional
import Definitions.hex_2a.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergVacuumCommutantPreservesLatticeVacua
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LatSum
end GlobalTheory.LatSum


