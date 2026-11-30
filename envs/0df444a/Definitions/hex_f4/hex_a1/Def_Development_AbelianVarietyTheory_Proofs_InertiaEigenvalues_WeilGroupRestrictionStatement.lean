-- Prove2me | Definitions.hex_f4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestrictionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestrictionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T06:17:49.365138+00:00
-- url     : https://prove2.me/theorems/f4a1e45f-d35d-50e4-88fe-7f61d375071d
-- title:
--   Weil Group Restriction Statement
-- statement:
--   Definitions and structural lemmas for Weil Group Restriction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilGroupRestrictionStatement.lean

import Mathlib
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


