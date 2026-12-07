-- Prove2me | Definitions.hex_6a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedPlaceOfUnramifiedOnePrime
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedPlaceOfUnramifiedOnePrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T21:02:49.699906+00:00
-- url     : https://prove2.me/theorems/6aaa80f2-b492-5756-a60f-9f4f9a6a4bca
-- title:
--   Hecke Char Unramified Place Of Unramified One Prime
-- statement:
--   Definitions and structural lemmas for Hecke Char Unramified Place Of Unramified One Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharUnramifiedPlaceOfUnramifiedOnePrime.lean

import Mathlib
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_29.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjWeilDatumViaAdjointExchangedPair
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilDatumAtPlaceEqLatticeIntertwinerMulDetChar
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.UnramFromOnePrime
open GlobalTheory.IdemSupport GlobalTheory.ResLoc
variable {D : D7}
end GlobalTheory.UnramFromOnePrime
namespace GlobalTheory.UnramFromOnePrime
open GlobalTheory.IdemSupport GlobalTheory.ResLoc
end GlobalTheory.UnramFromOnePrime
end


