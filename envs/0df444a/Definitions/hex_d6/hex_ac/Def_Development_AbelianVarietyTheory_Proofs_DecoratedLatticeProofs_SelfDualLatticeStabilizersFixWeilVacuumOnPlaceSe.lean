-- Prove2me | Definitions.hex_d6.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSe
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSe
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T00:55:17.720482+00:00
-- url     : https://prove2.me/theorems/d6ac5906-7748-5f72-af90-46c882b76f89
-- title:
--   Self Dual Lattice Stabilizers Fix Weil Vacuum On Place Se
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Stabilizers Fix Weil Vacuum On Place Se, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSe.lean

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_61.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumIffPlacewiseStatement
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizerStatement
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPlaceStabilizerPartialProductsFiniteSetStatement
import Definitions.hex_4b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TendstoUnitaryAdelicPointsAgreeOnGrowingFinsetStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology
namespace GlobalTheory.StabSetFix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.StabSetFix


