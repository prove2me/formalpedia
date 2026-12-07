-- Prove2me | Definitions.hex_4d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LawsT
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LawsT
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:37:45.677122+00:00
-- url     : https://prove2.me/theorems/4dba30ff-639c-5d84-bd68-f865b83f9a1a
-- title:
--   Laws T
-- statement:
--   Definitions and structural lemmas for Laws T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LawsT.lean

import Mathlib
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRecTLocRecT
import Definitions.hex_5e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LpDimLocParT
import Definitions.hex_a6.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyUnrT
import Definitions.hex_83.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsLocEqOfIsLocComp
import Definitions.hex_05.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHasSatakeOfUnrT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip GlobalTheory.CuspRep GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.Mem.Chr hiding HChar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.BasicNotions GlobalTheory.CuspRep.ParLaws
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.CuspRep.ParLawsT
end GlobalTheory.CuspRep.ParLawsT
end


