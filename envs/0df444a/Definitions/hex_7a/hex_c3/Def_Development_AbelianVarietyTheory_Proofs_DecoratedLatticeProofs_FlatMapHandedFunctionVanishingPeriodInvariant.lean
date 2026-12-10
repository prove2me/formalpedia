-- Prove2me | Definitions.hex_7a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapHandedFunctionVanishingPeriodInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapHandedFunctionVanishingPeriodInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T12:23:46.576625+00:00
-- url     : https://prove2.me/theorems/7ac36b9b-751d-5ce5-9d6f-1062c3acbb46
-- title:
--   Flat Map Handed Function Vanishing Period Invariant
-- statement:
--   Definitions and structural lemmas for Flat Map Handed Function Vanishing Period Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlatMapHandedFunctionVanishingPeriodInvariant.lean

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_2c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentAnisotropicProjectionEqOne
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_23.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MixModel MeasureTheory Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.FlatRInv
variable {D : D7}
end GlobalTheory.FlatRInv


