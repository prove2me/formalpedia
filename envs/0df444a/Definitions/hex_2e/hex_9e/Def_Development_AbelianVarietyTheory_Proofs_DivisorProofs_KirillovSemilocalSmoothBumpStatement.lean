-- Prove2me | Definitions.hex_2e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalSmoothBumpStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalSmoothBumpStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T20:49:39.144474+00:00
-- url     : https://prove2.me/theorems/2e9eacd0-fbcf-5e73-a69f-5a6555ae53c3
-- title:
--   Kirillov Semilocal Smooth Bump Statement
-- statement:
--   Definitions and structural lemmas for Kirillov Semilocal Smooth Bump Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KirillovSemilocalSmoothBumpStatement.lean

import Mathlib
import Definitions.hex_cd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovSemilocalSmoothBump
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
open scoped ContDiff


