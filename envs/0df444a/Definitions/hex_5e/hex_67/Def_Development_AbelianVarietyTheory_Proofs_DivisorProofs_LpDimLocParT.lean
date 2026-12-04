-- Prove2me | Definitions.hex_5e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LpDimLocParT
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LpDimLocParT
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:20:58.034091+00:00
-- url     : https://prove2.me/theorems/5e672353-3401-565f-a318-5e40f8a6801b
-- title:
--   Lp Dim Loc Par T
-- statement:
--   Definitions and structural lemmas for Lp Dim Loc Par T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LpDimLocParT.lean

import Mathlib
import Definitions.hex_26.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRecTLocRecT
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SatakeFlip GlobalTheory.CuspRep
  GlobalTheory.CuspRep.ParLawsT
open GlobalTheory.Mem.Chr hiding HChar
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.CuspRep.ParLawsT
end GlobalTheory.CuspRep.ParLawsT
end


