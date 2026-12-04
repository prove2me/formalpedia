-- Prove2me | Definitions.hex_f3.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqRec
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwJqRec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:06:41.677147+00:00
-- url     : https://prove2.me/theorems/f3e9deda-35a9-5e03-a2cd-54b1bb21ccf2
-- title:
--   Iw Jq Rec
-- statement:
--   Definitions and structural lemmas for Iw Jq Rec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/IwJqRec.lean

import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_ff.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TameParahoricRepSplitsAsProduct
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


