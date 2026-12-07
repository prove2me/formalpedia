-- Prove2me | Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFiringRowAtConcreteLifts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFiringRowAtConcreteLifts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:10:10.350388+00:00
-- url     : https://prove2.me/theorems/9371e3dd-1483-59f8-ad1f-7cc969e6aadd
-- title:
--   Theta Firing Row At Concrete Lifts
-- statement:
--   Definitions and structural lemmas for Theta Firing Row At Concrete Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaFiringRowAtConcreteLifts.lean

import Mathlib
import Definitions.hex_4d.hex_13.Def_Formalism_LocalToGlobal_IndefiniteReal_ThetaFireRow
import Definitions.hex_c9.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaPToLiftReal
import Definitions.hex_36.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResInjLToLiftReal
import Definitions.hex_a0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaAdjointAtLiftEqLowestKTypeRestrictionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ThetaFireAssembly
end GlobalTheory.ThetaFireAssembly


