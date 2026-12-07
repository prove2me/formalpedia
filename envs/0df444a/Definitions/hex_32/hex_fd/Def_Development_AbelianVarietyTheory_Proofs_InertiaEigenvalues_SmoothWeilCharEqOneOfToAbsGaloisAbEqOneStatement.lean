-- Prove2me | Definitions.hex_32.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmoothWeilCharEqOneOfToAbsGaloisAbEqOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmoothWeilCharEqOneOfToAbsGaloisAbEqOneStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:58:23.861894+00:00
-- url     : https://prove2.me/theorems/32fd669c-082a-5bd6-b0e4-17e807878341
-- title:
--   Smooth Weil Char Eq One Of To Abs Galois Ab Eq One Statement
-- statement:
--   Definitions and structural lemmas for Smooth Weil Char Eq One Of To Abs Galois Ab Eq One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmoothWeilCharEqOneOfToAbsGaloisAbEqOneStatement.lean

import Mathlib
import Definitions.hex_8a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmoothWeilCharEqOneOfToAbsGaloisAbEqOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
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


