-- Prove2me | Definitions.hex_a8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePointMemCongruenceSubgroupOffPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePointMemCongruenceSubgroupOffPlaces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:11:05.956093+00:00
-- url     : https://prove2.me/theorems/a8ec17da-dfbb-5e51-9469-f5b13c22fbcb
-- title:
--   Finite Point Mem Congruence Subgroup Off Places
-- statement:
--   Definitions and structural lemmas for Finite Point Mem Congruence Subgroup Off Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FinitePointMemCongruenceSubgroupOffPlaces.lean

import Definitions.hex_a6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabOfMemCongLev
import Definitions.hex_c2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartMemFrameStabilizerIffLocalStabilizer
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows GlobalTheory.CoreOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CongOff
open Matrix
open scoped TensorProduct
variable {D : D7}
end GlobalTheory.CongOff
namespace GlobalTheory.CongOff
open Matrix
open scoped TensorProduct
section General
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
end General
end GlobalTheory.CongOff
namespace GlobalTheory.CongOff
open Matrix
open scoped TensorProduct
variable {D : D7}
end GlobalTheory.CongOff
namespace GlobalTheory.CongOff
end GlobalTheory.CongOff


