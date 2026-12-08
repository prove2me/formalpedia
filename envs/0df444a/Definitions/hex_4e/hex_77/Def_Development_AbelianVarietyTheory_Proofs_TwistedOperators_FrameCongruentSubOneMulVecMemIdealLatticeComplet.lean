-- Prove2me | Definitions.hex_4e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameCongruentSubOneMulVecMemIdealLatticeComplet
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameCongruentSubOneMulVecMemIdealLatticeComplet
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T01:36:00.908056+00:00
-- url     : https://prove2.me/theorems/4e77b629-a63b-5081-b604-2b392423e0fd
-- title:
--   Frame Congruent Sub One Mul Vec Mem Ideal Lattice Complet
-- statement:
--   Definitions and structural lemmas for Frame Congruent Sub One Mul Vec Mem Ideal Lattice Complet, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FrameCongruentSubOneMulVecMemIdealLatticeComplet.lean

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel Matrix NumberField
open scoped Pointwise TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FinPl.FrameCong
variable {D : D7}
end GlobalTheory.FinPl.FrameCong


