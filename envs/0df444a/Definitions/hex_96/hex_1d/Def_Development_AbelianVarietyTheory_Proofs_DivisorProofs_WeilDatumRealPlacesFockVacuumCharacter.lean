-- Prove2me | Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacter
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacter
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T23:25:15.217924+00:00
-- url     : https://prove2.me/theorems/961d9a1f-80b0-5ec8-9479-b2f6b9200b22
-- title:
--   Weil Datum Real Places Fock Vacuum Character
-- statement:
--   Definitions and structural lemmas for Weil Datum Real Places Fock Vacuum Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumRealPlacesFockVacuumCharacter.lean

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_94.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTildeStatement
import Definitions.hex_1f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTwistHeckeCharactersStatement
import Definitions.hex_d2.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumUniqueOnThetaFunctionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.WeilParts MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.WeilVacChar
variable {D : D7}
end GlobalTheory.WeilVacChar
end


