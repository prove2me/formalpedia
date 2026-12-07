-- Prove2me | Definitions.hex_b9.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqOfSplitPartAgreeSupportedAtSplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqOfSplitPartAgreeSupportedAtSplitPlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T20:56:55.044888+00:00
-- url     : https://prove2.me/theorems/b90b95c5-5e5d-56b2-9ae5-7c86d0b4caab
-- title:
--   Eq Of Split Part Agree Supported At Split Place
-- statement:
--   Definitions and structural lemmas for Eq Of Split Part Agree Supported At Split Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EqOfSplitPartAgreeSupportedAtSplitPlace.lean

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel ValuativeRel
open scoped Pointwise
noncomputable section
namespace GlobalTheory.UnitSplit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
end GlobalTheory.UnitSplit
end


